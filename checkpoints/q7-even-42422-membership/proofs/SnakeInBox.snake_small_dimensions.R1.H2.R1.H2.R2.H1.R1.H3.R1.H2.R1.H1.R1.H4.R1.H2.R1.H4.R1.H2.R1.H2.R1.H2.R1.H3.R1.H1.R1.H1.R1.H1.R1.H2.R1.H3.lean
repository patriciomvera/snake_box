import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s688616 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712114361) (lf 90117) (lf 90117)) (node (lf 1286289) (lf 3457393) (lf 1286289) (lf 1286289)) (lf 12819325087) (lf 68725718556701)) (node (node (lf 9597722763) (lf 9445881521099197104318) (lf 9597722763) (lf 9597722763)) (lf 129204227498123) (lf 118211393151111) (lf 1925351)) (node (node (lf 113809185431691) (lf 3522841) (lf 113809185431691) (lf 113809185431691)) (lf 16174686383) (lf 131406606491847) (lf 16846250187)) (node (node (lf 5972893719) (lf 3342661) (lf 5972893719) (lf 5972893719)) (lf 66524279021593) (lf 16577716439) (lf 202317723713644))) (node (node (node (lf 13221601413) (lf 139105067032763) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 3506553) (lf 99517145063557) (lf 99517145063557)) (lf 1564857) (lf 9298167940976811278492)) (node (node (lf 15944059559941) (lf 9482770506747171700960) (lf 15944059559941) (lf 15944059559941)) (lf 11068316684945203691532) (lf 58829979623499) (lf 7986864231)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (lf 1532085) (lf 132505178595473) (lf 68726792429645)) (node (node (lf 102815008776331) (lf 3457359) (lf 102815008776331) (lf 102815008776331)) (lf 4228341787) (lf 66526963769417) (lf 139104933028069))) (node (node (node (lf 13355835527) (lf 14020088513050675216444) (lf 13355835527) (lf 13355835527)) (node (lf 100616656707719) (lf 3383707) (lf 100616656707719) (lf 100616656707719)) (lf 55531042054213) (lf 123710025195727)) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (lf 34637770743847) (lf 59928551710733) (lf 16175128745)) (node (node (lf 46732801187861) (lf 3506477) (lf 46732801187861) (lf 46732801187861)) (lf 12416622741) (lf 14631485652) (lf 69826438324271)) (node (node (lf 10478164998020038606860) (lf 3359067) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 68723570860077) (lf 6241869899) (lf 66528440148023))) (node (node (node (lf 2751668241) (lf 69827243728959) (lf 2751668241) (lf 2751668241)) (node (lf 12416524455) (lf 1835104) (lf 12416524455) (lf 12416524455)) (lf 1026937276696404100) (lf 1843297)) (node (node (lf 43431850270731) (lf 3490065) (lf 43431850270731) (lf 43431850270731)) (lf 131403384971407) (lf 936861435992506508) (lf 1080990369708572840)) (node (node (lf 30238650327047) (lf 3506485) (lf 30238650327047) (lf 30238650327047)) (lf 7986405399) (lf 16443416773) (lf 140203773485263)) (node (node (lf 10551960982613777399830) (lf 3342691) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12684992669) (lf 14698504347) (lf 1144050110474928310)))) (node (node (node (node (lf 1138823) (lf 69827377979499) (lf 1138823) (lf 1138823)) (node (lf 1843345) (lf 3178869) (lf 1843345) (lf 1843345)) (lf 17114325175) (lf 139103053766861)) (node (node (lf 11476787339) (lf 141304359002353) (lf 11476787339) (lf 11476787339)) (lf 837765199746654346) (lf 1646665) (lf 7315693637)) (node (node (lf 113810124972175) (lf 3440925) (lf 113810124972175) (lf 113810124972175)) (lf 11879686289) (lf 8191291231262545068174) (lf 68727060930667)) (node (node (lf 10330573028832560988180) (lf 3424585) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16711622839) (lf 9076798002144061472918) (lf 16175194289))) (node (node (node (lf 1105927) (lf 1144052860663316666) (lf 1105927) (lf 1105927)) (node (lf 1026915284316102788) (lf 3244411) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 17248526521) (lf 69825498701915)) (node (node (lf 42334217707533) (lf 3219847) (lf 42334217707533) (lf 42334217707533)) (lf 90673421238057828838834188) (lf 12175328513094859710474) (lf 7986798631)) (node (node (lf 11879456911) (lf 3326247) (lf 11879456911) (lf 11879456911)) (lf 4094107701) (lf 132505178579089) (lf 110016824868412175078228012)) (node (node (lf 15944730714125) (lf 3195219) (lf 15944730714125) (lf 15944730714125)) (lf 8254873627) (lf 123709622509769) (lf 139104664461525))) (node (node (node (lf 891803995751956615) (lf 139105067245757) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1035927981531660455) (lf 3506559) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 11953868503918762827780) (lf 140202833862863)) (node (node (lf 112711552868493) (lf 3358987) (lf 112711552868493) (lf 112711552868493)) (lf 61027123585063) (lf 12249052438445024641036) (lf 16712081637)) (node (node (lf 99516071190661) (lf 3440943) (lf 99516071190661) (lf 99516071190661)) (lf 16443220149) (lf 6241820741) (lf 61029808201775)) (node (node (lf 8117414155484147122316) (lf 3375457) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570810909) (lf 6376087579) (lf 13798732086666477748310))) (node (node (node (lf 9740205152083657146372) (lf 14093884496544902529118) (lf 9740205152083657146372) (lf 9740205152083657146372)) (node (lf 1400875) (lf 2080894) (lf 1400875) (lf 1400875)) (lf 56630151028807) (lf 193520556818524)) (node (node (lf 25840603766799) (lf 3293461) (lf 25840603766799) (lf 25840603766799)) (lf 8781442908838841073806) (lf 1695823) (lf 7315742795)) (node (node (lf 118207768879239) (lf 3522871) (lf 118207768879239) (lf 118207768879239)) (lf 16577454263) (lf 1761367) (lf 140203773452463)) (node (node (lf 14966579355) (lf 3391851) (lf 14966579355) (lf 14966579355)) (lf 139100905971869) (lf 68725987057755) (lf 1693419988264583224)))) (node (node (node (node (lf 172037) (lf 13946306041455445753914) (lf 172037) (lf 172037)) (node (lf 24741763391493) (lf 3252619) (lf 24741763391493) (lf 24741763391493)) (lf 105015911243935) (lf 139103322218709)) (node (node (lf 7453250302387237781643) (lf 17249067249) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 59926403964965) (lf 14564270279) (lf 13134604257418382180388)) (node (node (lf 113811198697611) (lf 3359007) (lf 113811198697611) (lf 113811198697611)) (lf 132503030800529) (lf 8781650092016033906830) (lf 68726792478765)) (node (node (lf 1269787) (lf 3293515) (lf 1269787) (lf 1269787)) (lf 16711622837) (lf 53332287348761) (lf 68727597867109))) (node (node (node (lf 581639) (lf 68727732084845) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 3375485) (lf 30239724216359) (lf 30239724216359)) (lf 1515697) (lf 53332690001951)) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (lf 103915460010125) (lf 129206509478091) (lf 1892551)) (node (node (lf 14027202705) (lf 3506473) (lf 14027202705) (lf 14027202705)) (lf 4094074901) (lf 8855446076609772716176) (lf 62129856929839)) (node (node (lf 51129237069837) (lf 3342675) (lf 51129237069837) (lf 51129237069837)) (lf 16845873339) (lf 123709622493385) (lf 1117027413064843444))) (node (node (node (lf 2751668231) (lf 1153060609606975676) (lf 2751668231) (lf 2751668231)) (node (lf 1384489) (lf 1277980) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 140202699579599)) (node (node (lf 112711552966797) (lf 3178765) (lf 112711552966797) (lf 112711552966797)) (lf 11142328842320922066958) (lf 12249124504285601103884) (lf 16711983273)) (node (node (lf 954848893111279748) (lf 3162419) (lf 954848893111279748) (lf 954848893111279748)) (lf 9002857885867424645268) (lf 5704818709) (lf 132507192090831)) (node (node (lf 52228882915351) (lf 3490145) (lf 52228882915351) (lf 52228882915351)) (lf 12685107357) (lf 104576584825608357357895706) (lf 140204444672215))) (node (node (node (lf 2885787659) (lf 14093884494345342271550) (lf 2885787659) (lf 2885787659)) (lf 32438747488267) (lf 56630151012359) (lf 15101305049)) (node (node (lf 43432789794827) (lf 3277079) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526761) (lf 12322920488879339913230) (lf 7449960491)) (node (node (lf 963870386419859607) (lf 3244349) (lf 963870386419859607) (lf 963870386419859607)) (lf 9076653869361651826838) (lf 5973401623) (lf 9372026984762366017710)) (node (node (lf 8191210140077751713934) (lf 3244397) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 69823216705583) (lf 53332555767885) (lf 1693419988130136120)))) (node (node (node (node (lf 4630683653) (lf 140204713140443) (lf 4630683653) (lf 4630683653)) (node (lf 10773348927599102173188) (lf 3408249) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 140200551768223) (lf 139103053717661)) (node (node (lf 42332338626571) (lf 17249050849) (lf 42332338626571) (lf 42332338626571)) (lf 33538124849165) (lf 1663051) (lf 16443547845)) (node (node (lf 113811198828687) (lf 3490079) (lf 113811198828687) (lf 113811198828687)) (lf 483381) (lf 114912858316945) (lf 62129722662957)) (node (node (lf 50029725442059) (lf 3490125) (lf 50029725442059) (lf 50029725442059)) (lf 16711622809) (lf 66526963769429) (lf 66528305913909))) (node (node (node (lf 4764917767) (lf 68727732019261) (lf 4764917767) (lf 4764917767)) (node (lf 10847144912192706764806) (lf 3473789) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1613893) (lf 69825364451359)) (node (node (lf 95117487743115) (lf 3350935) (lf 95117487743115) (lf 95117487743115)) (lf 846773498580123788) (lf 129207314768011) (lf 16040911015)) (node (node (lf 29139004497941) (lf 3326251) (lf 29139004497941) (lf 29139004497941)) (lf 7852171285) (lf 185823505596500) (lf 69826572574799)) (node (node (lf 51131384569877) (lf 3539285) (lf 51131384569877) (lf 51131384569877)) (lf 16845856939) (lf 136903761928345) (lf 69827109511255))) (node (node (node (lf 4899086341) (lf 1153060609204125884) (lf 4899086341) (lf 4899086341)) (node (lf 1333096278779019300) (lf 1425454) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 125907571875973) (lf 8265145767599913156766)) (node (node (lf 7527046286980976582788) (lf 3375377) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 105015105904807) (lf 121510062301325) (lf 16174882985)) (node (node (lf 1237015) (lf 3309875) (lf 1237015) (lf 1237015)) (lf 4228309015) (lf 16443449557) (lf 132507192058031)) (node (node (lf 52228882882575) (lf 3195235) (lf 52228882882575) (lf 52228882882575)) (lf 139100906021021) (lf 14832853147) (lf 140204310192311))) (node (node (node (lf 2885902347) (lf 140204310257855) (lf 2885902347) (lf 2885902347)) (lf 96218878664843) (lf 118211393167559) (lf 876645)) (node (node (lf 43433863667727) (lf 3408153) (lf 43433863667727) (lf 43433863667727)) (lf 11879702697) (lf 113813078204559) (lf 109412288176133265261412394)) (node (node (lf 1677910037) (lf 3547567) (lf 1677910037) (lf 1677910037)) (lf 66524279136281) (lf 14967054551) (lf 1974385)) (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 69823216672799) (lf 53332555702301) (lf 17249018103))))) (node (node (node (node (node (lf 141837671120900) (lf 17249018073) (lf 141837671120900) (lf 141837671120900)) (node (lf 1843357) (lf 3482023) (lf 1843357) (lf 1843357)) (lf 17114325179) (lf 68725718491165)) (node (node (lf 10403029131) (lf 9445881518900173848766) (lf 10403029131) (lf 10403029131)) (lf 102816082649227) (lf 127007486173319) (lf 15705358564)) (node (node (lf 96216999387271) (lf 3244315) (lf 96216999387271) (lf 96216999387271)) (lf 11879686313) (lf 122609439662223) (lf 16846250155)) (node (node (lf 3825410069) (lf 3211591) (lf 3825410069) (lf 3825410069)) (lf 11511308765289750364200) (lf 14967038103) (lf 24696987758))) (node (node (node (lf 11074183301) (lf 140204578791643) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 3539321) (lf 125906229469349) (lf 125906229469349)) (lf 1564849) (lf 9298167940976408625308)) (node (node (lf 24740152582149) (lf 3162371) (lf 24740152582149) (lf 24740152582149)) (lf 11068532865973856059428) (lf 50032947060747) (lf 7449927751)) (node (node (lf 1140973581) (lf 3326245) (lf 1140973581) (lf 1140973581)) (lf 1532087) (lf 123709085556937) (lf 68726792429613)) (node (node (lf 981871590655615114) (lf 3490127) (lf 981871590655615114) (lf 981871590655615114)) (lf 8254906427) (lf 53332287234073) (lf 139104933028053))) (node (node (node (lf 11208417415) (lf 14020088513050138345532) (lf 11208417415) (lf 11208417415)) (node (lf 127004935774343) (lf 3408255) (lf 127004935774343) (lf 127004935774343)) (lf 46734143692805) (lf 140202833862875)) (node (node (lf 95117487743109) (lf 3547567) (lf 95117487743109) (lf 95117487743109)) (lf 61026049810471) (lf 59929625468997) (lf 16711999689)) (node (node (lf 10182981059645284720644) (lf 3522861) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 16443187381) (lf 1744981) (lf 61030076637231)) (node (node (lf 10478164998020038557708) (lf 3391835) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 68723570860061) (lf 6241869851) (lf 69826975162455))) (node (node (node (lf 4899151889) (lf 69827243663455) (lf 4899151889) (lf 4899151889)) (node (lf 11879653541) (lf 1966192) (lf 11879653541) (lf 11879653541)) (lf 1026937276964839556) (lf 53332690051161)) (node (node (lf 17043571204103) (lf 3522833) (lf 17043571204103) (lf 17043571204103)) (lf 105015105872015) (lf 990906280989769868) (lf 1925227)) (node (node (lf 47830836371463) (lf 3522869) (lf 47830836371463) (lf 47830836371463)) (lf 93696104730989123407757334) (lf 14295802005) (lf 140203773485231)) (node (node (lf 10551960982613777399822) (lf 3391845) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 16980091053) (lf 9224371956933029609626) (lf 2039929)))) (node (node (node (node (lf 9262121092) (lf 69827377979483) (lf 9262121092) (lf 9262121092)) (node (lf 1008893188419813520) (lf 3277173) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 12819226783) (lf 121510733389981)) (node (node (lf 13624270987) (lf 141304359002337) (lf 13624270987) (lf 13624270987)) (lf 1053944578930204810) (lf 1477229061188665412) (lf 7852564549)) (node (node (lf 113811198713999) (lf 3473693) (lf 113811198713999) (lf 113811198713999)) (lf 16174686381) (lf 8781587041621250719886) (lf 62129722712141)) (node (node (lf 14563877015) (lf 3457353) (lf 14563877015) (lf 14563877015)) (lf 136901614297241) (lf 1777753) (lf 17248952497))) (node (node (node (lf 122887) (lf 1135045110511911098) (lf 122887) (lf 122887)) (node (lf 1026919682362613892) (lf 3277179) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1548465) (lf 53332690034719)) (node (node (lf 24740957888517) (lf 3227907) (lf 24740957888517) (lf 24740957888517)) (lf 11068532865973856010252) (lf 12175328519691929477130) (lf 6912794663)) (node (node (lf 14026940559) (lf 3408169) (lf 14026940559) (lf 14026940559)) (lf 3825639445) (lf 132505178546321) (lf 1957999)) (node (node (lf 33537051025429) (lf 3227987) (lf 33537051025429) (lf 33537051025429)) (lf 94905178124558541550600218) (lf 136903762043081) (lf 139104664461493))) (node (node (node (lf 1677860871) (lf 139105067049149) (lf 1677860871) (lf 1677860871)) (node (lf 1035923583082487942) (lf 3539327) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 11953940561512800755716) (lf 140202699612367)) (node (node (lf 95118293049477) (lf 3440907) (lf 95118293049477) (lf 95118293049477)) (lf 61026049777679) (lf 12249124496039062568972) (lf 16175112393)) (node (node (lf 117108257235077) (lf 3457327) (lf 117108257235077) (lf 117108257235077)) (lf 12148056213) (lf 7852499029) (lf 69826438094895)) (node (node (lf 1302559) (lf 3408225) (lf 1302559) (lf 1302559)) (lf 68723570745373) (lf 8255135819) (lf 13798705064517816729654))) (node (node (node (lf 1138699) (lf 14093884496544902529086) (lf 1138699) (lf 1138699)) (lf 32438747504683) (lf 43435608825863) (lf 193520556818520)) (node (node (lf 43432789811215) (lf 3326229) (lf 43432789811215) (lf 43432789811215)) (lf 8781505959783715651726) (lf 12322920488879339946054) (lf 7315742763)) (node (node (lf 118209782161559) (lf 3178809) (lf 118209782161559) (lf 118209782161559)) (lf 12282290327) (lf 6376071255) (lf 131407143362735)) (node (node (lf 10671546511) (lf 3441003) (lf 10671546511) (lf 10671546511)) (lf 9298010295745849426076) (lf 53332555816989) (lf 13872496543863466033208)))) (node (node (node (node (lf 303109) (lf 13946297033705294348346) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 3277175) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 139103322218701)) (node (node (lf 1155085) (lf 17249067233) (lf 1155085) (lf 1155085)) (lf 33538124898317) (lf 119311039013061) (lf 2007269)) (node (node (lf 96217938911367) (lf 3408159) (lf 96217938911367) (lf 96217938911367)) (lf 16174686353) (lf 114912858317001) (lf 59930564993069)) (node (node (lf 17044376608779) (lf 3342667) (lf 17044376608779) (lf 17044376608779)) (lf 136901614280857) (lf 66526426882121) (lf 68727597867093))) (node (node (node (lf 1543626759) (lf 68727732084829) (lf 1543626759) (lf 1543626759)) (node (lf 25841275035655) (lf 3391869) (lf 25841275035655) (lf 25841275035655)) (lf 2105529) (lf 69825498701903)) (node (node (lf 81000833945388945089052676) (lf 3293443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 6936768500368374268044) (lf 113813212455051) (lf 1892519)) (node (node (lf 936845489248256140) (lf 3522857) (lf 936845489248256140) (lf 936845489248256140)) (lf 7852236853) (lf 712789) (lf 69826572574823)) (node (node (lf 51131384569883) (lf 3391829) (lf 51131384569883) (lf 51131384569883)) (lf 12819325099) (lf 136903762026697) (lf 1135041811574325428))) (node (node (node (lf 4899151879) (lf 9445872513900345000124) (lf 4899151879) (lf 4899151879)) (node (lf 2751782949) (lf 1294366) (lf 2751782949) (lf 2751782949)) (lf 125907840344261) (lf 122609976598687)) (node (node (lf 6346382602072256233604) (lf 3244301) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11142328850567594852366) (lf 121509793849541) (lf 15369576617)) (node (node (lf 954862087519273109) (lf 3195187) (lf 954862087519273109) (lf 954862087519273109)) (lf 1499191) (lf 7852433429) (lf 132507192090799)) (node (node (lf 52228882915343) (lf 3514795) (lf 52228882915343) (lf 52228882915343)) (lf 16980091067) (lf 14967087323) (lf 140204444672183))) (node (node (node (lf 5033271307) (lf 140204578889951) (lf 5033271307) (lf 5033271307)) (lf 10994736881380184383498) (lf 12027736546106405347334) (lf 15101305041)) (node (node (lf 25840603750407) (lf 3293463) (lf 25840603750407) (lf 25840603750407)) (lf 11879702701) (lf 131405666967751) (lf 8255266891)) (node (node (lf 963870386017198214) (lf 3211583) (lf 963870386017198214) (lf 963870386017198214)) (lf 1515577) (lf 5839052823) (lf 8855513644349823500462)) (node (node (lf 10671595665) (lf 3260781) (lf 10671595665) (lf 10671595665)) (lf 69823216705567) (lf 68725987057749) (lf 16712130805)))) (node (node (node (node (lf 4630814725) (lf 140204713140411) (lf 4630814725) (lf 4630814725)) (node (lf 99517413531813) (lf 3424633) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 139103053652125)) (node (node (lf 24740957888523) (lf 17249018097) (lf 24740957888523) (lf 24740957888523)) (lf 59927477723173) (lf 50033081294923) (lf 16443547813)) (node (node (lf 6420178585566483398790) (lf 3522847) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 483383) (lf 123709085573321) (lf 68727060930637)) (node (node (lf 50031738740763) (lf 3359055) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 53332287332377) (lf 68727329300565))) (node (node (node (lf 4765048839) (lf 68727329366109) (lf 4765048839) (lf 4765048839)) (node (lf 100617059377319) (lf 3506557) (lf 100617059377319) (lf 100617059377319)) (lf 46734412161093) (lf 52232641437727)) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (lf 846771849111306380) (lf 1053962173263995018) (lf 16577781927)) (node (node (lf 46731190542357) (lf 3391789) (lf 46731190542357) (lf 46731190542357)) (lf 93091568025198314593222676) (lf 1761493) (lf 69826572574767)) (node (node (lf 10478020865789331144716) (lf 3359063) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 9224227824150619963546) (lf 8265118743802991411352) (lf 69827109511223))) (node (node (node (lf 2751668229) (lf 2089087) (lf 2751668229) (lf 2751668229)) (node (lf 101716168335525) (lf 1638472) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 9371954918371161194654)) (node (node (lf 1171471) (lf 3408145) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 121509793800333) (lf 16711753897)) (node (node (lf 17044108140551) (lf 3326259) (lf 17044108140551) (lf 17044108140551)) (lf 7986470967) (lf 14832804037) (lf 140203907735759)) (node (node (lf 52231030431767) (lf 3228003) (lf 52231030431767) (lf 52231030431767)) (lf 12685058221) (lf 14967070923) (lf 1144050661371723990))) (node (node (node (lf 5033385995) (lf 9445881521099734106334) (lf 5033385995) (lf 5033385995)) (lf 129204361732267) (lf 127007486189767) (lf 876647)) (node (node (lf 81605370723237347941498886) (lf 3424537) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524493969) (lf 131406606491851) (lf 16846282987)) (node (node (lf 31337759301653) (lf 3178821) (lf 31337759301653) (lf 31337759301653)) (lf 31339638497305) (lf 16577667287) (lf 202317723713644)) (node (node (lf 1843359) (lf 3375473) (lf 1843359) (lf 1843359)) (lf 69823216607263) (lf 68725987057693) (lf 16712130777))))) (node (node (node (node (node (lf 1106053) (lf 9445854497302812229816) (lf 1106053) (lf 1106053)) (node (lf 1253521) (lf 3506545) (lf 1253521) (lf 1253521)) (lf 12819292335) (lf 123709890977997)) (node (node (lf 11476770955) (lf 9408965512754617893054) (lf 11476770955) (lf 11476770955)) (lf 129205167055019) (lf 1035945575462789254) (lf 1876069)) (node (node (lf 113809185431687) (lf 3375389) (lf 113809185431687) (lf 113809185431687)) (lf 97318390276241) (lf 131405532684431) (lf 15772246187)) (node (node (lf 5972893717) (lf 3293511) (lf 5972893717) (lf 5972893717)) (lf 12416639145) (lf 16577650887) (lf 24696987756))) (node (node (node (lf 13221798021) (lf 140204578791611) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 3187075) (lf 125906229502117) (lf 125906229502117)) (lf 2105535) (lf 1826911)) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (lf 11068532857727317475340) (lf 50033081278475) (lf 7449927719)) (node (node (lf 149534722342924) (lf 3211559) (lf 149534722342924) (lf 149534722342924)) (lf 12483739828) (lf 132505178579145) (lf 59930162339885)) (node (node (lf 981886983952621706) (lf 3539279) (lf 981886983952621706) (lf 981886983952621706)) (lf 3959775259) (lf 66526963769369) (lf 139104933028021))) (node (node (node (lf 13355901063) (lf 14020088509751603462204) (lf 13355901063) (lf 13355901063)) (node (lf 100617059360903) (lf 3441023) (lf 100617059360903) (lf 100617059360903)) (lf 55531042086981) (lf 123710025162959)) (node (node (lf 112709673787525) (lf 3383707) (lf 112709673787525) (lf 112709673787525)) (lf 34637770743823) (lf 59928551661581) (lf 16711999657)) (node (node (lf 10182981059645553156100) (lf 3359023) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 12685058213) (lf 5973385285) (lf 69826438291535)) (node (node (lf 14832345243) (lf 3539291) (lf 14832345243) (lf 14832345243)) (lf 33538661785629) (lf 6376087627) (lf 69826975162423))) (node (node (node (lf 4899282961) (lf 69827243532351) (lf 4899282961) (lf 4899282961)) (node (lf 12416524453) (lf 2031736) (lf 12416524453) (lf 12416524453)) (lf 1630279) (lf 1585320401457348696)) (node (node (lf 25839664226311) (lf 3178773) (lf 25839664226311) (lf 25839664226311)) (lf 7010555477762724118670) (lf 990904631520952460) (lf 7449976939)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (lf 12819292327) (lf 16443416725) (lf 131407411798191)) (node (node (lf 10551960982613777367054) (lf 3424613) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 16980091037) (lf 1810525) (lf 66528440393785)))) (node (node (node (node (lf 1089541) (lf 69827377979451) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3309941) (lf 1351717) (lf 1351717)) (lf 17114325167) (lf 139103053766813)) (node (node (lf 11476885643) (lf 17249067261) (lf 11476885643) (lf 11476885643)) (lf 1053944579064422538) (lf 13490512069) (lf 7852564517)) (node (node (lf 96217938911371) (lf 3490077) (lf 96217938911371) (lf 96217938911371)) (lf 11879653521) (lf 8781650092566125297806) (lf 62129722712109)) (node (node (lf 14563877013) (lf 3244363) (lf 14563877013) (lf 14563877013)) (lf 12416622761) (lf 53332287348809) (lf 1153054011731607728))) (node (node (node (lf 188423) (lf 1144052309766652090) (lf 188423) (lf 188423)) (node (lf 1026919682631049348) (lf 3309947) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 17248526513) (lf 53332690001999)) (node (node (lf 42333143932933) (lf 3252619) (lf 42333143932933) (lf 42333143932933)) (lf 97318390292645) (lf 12175328519692063694858) (lf 1958119)) (node (node (lf 11879456909) (lf 3424553) (lf 11879456909) (lf 11879456909)) (lf 7852204085) (lf 8265082710607389065360) (lf 69826572574827)) (node (node (lf 51129237069845) (lf 3277139) (lf 51129237069845) (lf 51129237069845)) (lf 12819341499) (lf 119311441666201) (lf 139104664330421))) (node (node (node (lf 2751602695) (lf 139104664395965) (lf 2751602695) (lf 2751602695)) (node (lf 1035927981128999046) (lf 1179664) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11953940565910847266820) (lf 122610245034143)) (node (node (lf 112710479093893) (lf 3457291) (lf 112710479093893) (lf 112710479093893)) (lf 11142112669538808283150) (lf 12249124504285601153036) (lf 16175112361)) (node (node (lf 117110136316053) (lf 3506479) (lf 117110136316053) (lf 117110136316053)) (lf 16443154597) (lf 6241820693) (lf 110621361574202983892762670)) (node (node (lf 17044242358287) (lf 3440993) (lf 17044242358287) (lf 17044242358287)) (lf 11658900734477227950124) (lf 6107521051) (lf 13798732086115580952630))) (node (node (node (lf 1006739467) (lf 14093884496544902398014) (lf 1006739467) (lf 1006739467)) (lf 25841543503883) (lf 56630687899719) (lf 193520556802136)) (node (node (lf 43433863553039) (lf 3211543) (lf 43433863553039) (lf 43433863553039)) (lf 8781505959783715618958) (lf 12322848423038629232654) (lf 8255299691)) (node (node (lf 819742003801809030) (lf 3473723) (lf 819742003801809030) (lf 819742003801809030)) (lf 16577388711) (lf 5973401671) (lf 140203773255855)) (node (node (lf 14966579351) (lf 3457387) (lf 14966579351) (lf 14966579351)) (lf 1564735) (lf 68725718605901) (lf 13872496543863466033208)))) (node (node (node (node (lf 1409392645) (lf 13946306040904549089338) (lf 1409392645) (lf 1409392645)) (node (lf 55528357404677) (lf 3309943) (lf 55528357404677) (lf 55528357404677)) (lf 105015642808479) (lf 139103053717709)) (node (node (lf 15944059559947) (lf 17249050873) (lf 15944059559947) (lf 15944059559947)) (lf 59927477723179) (lf 14564270277) (lf 1876165)) (node (node (lf 113810124955783) (lf 3440927) (lf 113810124955783) (lf 113810124955783)) (lf 8855234388183685070992) (lf 123709085573325) (lf 68727060930661)) (node (node (lf 32437673631771) (lf 3391821) (lf 32437673631771) (lf 32437673631771)) (lf 12416524441) (lf 66526426882073) (lf 68727597867061))) (node (node (node (lf 4764852231) (lf 68727732084797) (lf 4764852231) (lf 4764852231)) (node (lf 56628003282983) (lf 3416479) (lf 56628003282983) (lf 56628003282983)) (lf 2105521) (lf 53332689936415)) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 846773498580123812) (lf 129207314784459) (lf 16577847527)) (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (lf 3557072917) (lf 745557) (lf 62129856897103)) (node (node (lf 33537050976269) (lf 3424597) (lf 33537050976269) (lf 33537050976269)) (lf 16845889723) (lf 119311307448473) (lf 2023543))) (node (node (node (lf 1677860869) (lf 1153060609606779068) (lf 1677860869) (lf 1677860869)) (node (lf 3825541159) (lf 1376296) (lf 3825541159) (lf 3825541159)) (lf 112713432342661) (lf 140202699579551)) (node (node (lf 7526974222789667537028) (lf 3244303) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 11142328850567594819598) (lf 112713566560397) (lf 16712081609)) (node (node (lf 954862087250813060) (lf 3227955) (lf 954862087250813060) (lf 954862087250813060)) (lf 3825655831) (lf 102762974726248130400518164) (lf 140203907735783)) (node (node (lf 52231030431771) (lf 3539297) (lf 52231030431771) (lf 52231030431771)) (lf 103916399599773) (lf 14832853195) (lf 140204310323415))) (node (node (node (lf 2885804043) (lf 140204578889919) (lf 2885804043) (lf 2885804043)) (lf 10994736881380318601226) (lf 12027736550504451858438) (lf 9445746397716005191888)) (node (node (lf 43432789794823) (lf 3326231) (lf 43432789794823) (lf 43432789794823)) (lf 97318524526737) (lf 122609439695047) (lf 8255266859)) (node (node (lf 963870386419851398) (lf 3326271) (lf 963870386419851398) (lf 963870386419851398)) (lf 31339772715033) (lf 7986667543) (lf 9372026984762365821102)) (node (node (lf 1302685) (lf 3260783) (lf 1302685) (lf 1302685)) (lf 34638307647519) (lf 53332555767837) (lf 136905775554777)))) (node (node (node (node (lf 10000375941) (lf 139105067163867) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 3449251) (lf 95119098552453) (lf 95119098552453)) (lf 1564861) (lf 8265136760400524181660)) (node (node (lf 42333143932939) (lf 17249018081) (lf 42333143932939) (lf 42333143932939)) (lf 59926403915789) (lf 58829174317131) (lf 15369543845)) (node (node (lf 7600770206283894702214) (lf 3227941) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 168229171806260) (lf 132505178595529) (lf 68727060930605)) (node (node (lf 10404369013426366930954) (lf 3408207) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4094124059) (lf 66526426865737) (lf 13724918087123332661300))) (node (node (node (lf 10134610055) (lf 68727329366077) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 3539325) (lf 96218610196615) (lf 96218610196615)) (lf 55530505183301) (lf 69825364418591)) (node (node (lf 95118293049483) (lf 3449251) (lf 95118293049483) (lf 95118293049483)) (lf 846773498580074636) (lf 1053962173398212746) (lf 16712081639)) (node (node (lf 29139004465157) (lf 3440941) (lf 29139004465157) (lf 29139004465157)) (lf 12685090997) (lf 1794261) (lf 62129856700463)) (node (node (lf 10478164980977407000588) (lf 3424599) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1548349) (lf 9150593986187843240088) (lf 66528440279127))) (node (node (node (lf 4899151877) (lf 69827243729007) (lf 4899151877) (lf 4899151877)) (node (lf 11342766245) (lf 1671244) (lf 11342766245) (lf 11342766245)) (lf 117111747289221) (lf 9371954918371161129118)) (node (node (lf 17043571204107) (lf 3440913) (lf 17043571204107) (lf 17043571204107)) (lf 131403384971431) (lf 990906280989769924) (lf 1117024664420122824)) (node (node (lf 30238650343447) (lf 3391797) (lf 30238650343447) (lf 30238650343447)) (lf 3691307031) (lf 16443482325) (lf 140203907735727)) (node (node (lf 10551816850382935736334) (lf 3260771) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 12685058205) (lf 16846151899) (lf 1144050661371723958))) (node (node (node (lf 5033517067) (lf 9445881521099734106302) (lf 5033517067) (lf 5033517067)) (lf 102815948431499) (lf 113812943986823) (lf 194620672491620)) (node (node (lf 81605370723245044522893318) (lf 3473689) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 132503030849705) (lf 122609439694991) (lf 16040943819)) (node (node (lf 48929945346069) (lf 3260741) (lf 48929945346069) (lf 48929945346069)) (lf 66524279119913) (lf 14564384919) (lf 202317723713644)) (node (node (lf 1286297) (lf 3408241) (lf 1286297) (lf 1286297)) (lf 11732696719070832541742) (lf 68725718556749) (lf 16712130745))))) (node (node (node (node (node (lf 1138821) (lf 2056315) (lf 1138821) (lf 1138821)) (node (lf 1843353) (lf 3539313) (lf 1843353) (lf 1843353)) (lf 12819292319) (lf 139103322218715)) (node (node (lf 13624254603) (lf 141304359002361) (lf 13624254603) (lf 13624254603)) (lf 129204361715851) (lf 1035945575865442438) (lf 7852630117)) (node (node (lf 96217938927759) (lf 3391773) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833321) (lf 8781650092566125297862) (lf 1126030764498567338)) (node (node (lf 5973155865) (lf 3342663) (lf 5973155865) (lf 5973155865)) (lf 12416639129) (lf 14430036119) (lf 17248952559))) (node (node (node (lf 882795696851353733) (lf 140204578660539) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 125905692565637) (lf 3219847) (lf 125905692565637) (lf 125905692565637)) (lf 1548473) (lf 53332690034767)) (node (node (lf 42333143965709) (lf 3195139) (lf 42333143965709) (lf 42333143965709)) (lf 11068532865973856059404) (lf 12175328519692063703115) (lf 7986798663)) (node (node (lf 9731956877) (lf 3309863) (lf 9731956877) (lf 9731956877)) (lf 1482805) (lf 114912724066449) (lf 68726792233005)) (node (node (lf 1286173) (lf 3162451) (lf 1286173) (lf 1286173)) (lf 8254873643) (lf 66526426767385) (lf 136905641205941))) (node (node (node (lf 13356032135) (lf 139105067245789) (lf 13356032135) (lf 13356032135)) (node (lf 127005338427527) (lf 3473791) (lf 127005338427527) (lf 127005338427527)) (lf 46734412128261) (lf 140202833862871)) (node (node (lf 112710479126669) (lf 3178761) (lf 112710479126669) (lf 112710479126669)) (lf 61026049810447) (lf 12249124504285601153092) (lf 15503794345)) (node (node (lf 99516339658901) (lf 3408175) (lf 99516339658901) (lf 99516339658901)) (lf 12685058197) (lf 5973385237) (lf 69826438291503)) (node (node (lf 14832345229) (lf 3318163) (lf 14832345229) (lf 14832345229)) (lf 68723570810925) (lf 8255168603) (lf 69826975031351))) (node (node (node (lf 4899282969) (lf 69826975227999) (lf 4899282969) (lf 4899282969)) (node (lf 828759099802173604) (lf 2064508) (lf 828759099802173604) (lf 828759099802173604)) (lf 47834058006599) (lf 1585320401457348696)) (node (node (lf 43431850270727) (lf 3277077) (lf 43431850270727) (lf 43431850270727)) (lf 8781505959783715651750) (lf 990906280989720716) (lf 8255283307)) (node (node (lf 10256777044238889312262) (lf 3424567) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12819292311) (lf 9003002018649834291348) (lf 140203773452495)) (node (node (lf 10671579279) (lf 3506533) (lf 10671579279) (lf 10671579279)) (lf 139100905971885) (lf 53332555817037) (lf 1693419988264583256)))) (node (node (node (node (lf 106501) (lf 69827243499579) (lf 106501) (lf 106501)) (node (lf 29140078370853) (lf 3211639) (lf 29140078370853) (lf 29140078370853)) (lf 17114325151) (lf 123709890928845)) (node (node (lf 13624500363) (lf 17249067257) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 14027399367) (lf 6778560549)) (node (node (lf 113810124955787) (lf 3522845) (lf 113810124955787) (lf 113810124955787)) (lf 16174686377) (lf 8781650092566125265038) (lf 68726792478797)) (node (node (lf 972878684850667668) (lf 3260747) (lf 972878684850667668) (lf 972878684850667668)) (lf 12416622745) (lf 66526963769431) (lf 2007157))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 3342715) (lf 1368103) (lf 1368103)) (lf 2105533) (lf 69825498701911)) (node (node (lf 42334217674757) (lf 3260675) (lf 42334217674757) (lf 42334217674757)) (lf 95119232770189) (lf 120410416455883) (lf 2023655)) (node (node (lf 14026940557) (lf 3457321) (lf 14026940557) (lf 14026940557)) (lf 4094074917) (lf 8855446076609906933904) (lf 62129856929871)) (node (node (lf 33537051025421) (lf 3293523) (lf 33537051025421) (lf 33537051025421)) (lf 12685107371) (lf 136903762043033) (lf 1135043461982748884))) (node (node (node (lf 4899086343) (lf 1153060609606975708) (lf 4899086343) (lf 4899086343)) (node (lf 1035927981531652230) (lf 1245208) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11953940565911115702276) (lf 140202699612319)) (node (node (lf 112711552835717) (lf 3490059) (lf 112711552835717) (lf 112711552835717)) (lf 11142328850567594852390) (lf 100344827939107644646129676) (lf 16711983305)) (node (node (lf 117110136283269) (lf 3522863) (lf 117110136283269) (lf 117110136283269)) (lf 16443154581) (lf 7852433477) (lf 140203907735787)) (node (node (lf 34636696870935) (lf 3473761) (lf 34636696870935) (lf 34636696870935)) (lf 12685107373) (lf 8255135771) (lf 140204444672231))) (node (node (node (lf 1812045835) (lf 14093884496544365527102) (lf 1812045835) (lf 1812045835)) (lf 58827026571307) (lf 56630687948871) (lf 15101321437)) (node (node (lf 25840603750411) (lf 3227927) (lf 25840603750411) (lf 25840603750411)) (lf 8781505959233624260750) (lf 12322920488879339945998) (lf 7449960523)) (node (node (lf 963857191877664902) (lf 3506491) (lf 963857191877664902) (lf 963857191877664902)) (lf 16577388695) (lf 7986683991) (lf 9372026984762366017742)) (node (node (lf 14966579343) (lf 3178861) (lf 14966579343) (lf 14966579343)) (lf 34638576082975) (lf 68725718605853) (lf 1693419988264353848)))) (node (node (node (node (lf 2483200005) (lf 140204713140459) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923201055662084) (lf 3342711) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200551833775) (lf 121510330736797)) (node (node (lf 24740152582155) (lf 17249050865) (lf 24740152582155) (lf 24740152582155)) (lf 59926403964941) (lf 972891882211819716) (lf 1876133)) (node (node (lf 113811198697607) (lf 3473695) (lf 113811198697607) (lf 113811198697607)) (lf 450613) (lf 132505178595533) (lf 62129722662989)) (node (node (lf 50029859676187) (lf 3457357) (lf 50029859676187) (lf 50029859676187)) (lf 16711622825) (lf 53332287332425) (lf 66528306045013))) (node (node (node (lf 2617434119) (lf 68727732019293) (lf 2617434119) (lf 2617434119)) (node (lf 56628003266567) (lf 3441021) (lf 56628003266567) (lf 56628003266567)) (lf 1153025970829459632) (lf 69825498701855)) (node (node (lf 81000834017453136196747268) (lf 3326211) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 792728653582860428) (lf 129206509461643) (lf 16040911047)) (node (node (lf 15944596496389) (lf 3309867) (lf 15944596496389) (lf 15944596496389)) (lf 7852171301) (lf 745559) (lf 62129856897071)) (node (node (lf 51129237020685) (lf 3490133) (lf 51129237020685) (lf 51129237020685)) (lf 12550758555) (lf 136903762026649) (lf 69827109511271))) (node (node (node (lf 2751602693) (lf 1139548161054572732) (lf 2751602693) (lf 2751602693)) (node (lf 3825541157) (lf 1409068) (lf 3825541157) (lf 3825541157)) (lf 125908377215173) (lf 140202699514015)) (node (node (lf 7527046286980976582794) (lf 3326223) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 91277957943849737030778894) (lf 121509793849485) (lf 16712081577)) (node (node (lf 954862087519248516) (lf 3277107) (lf 954862087519248516) (lf 954862087519248516)) (lf 7986421815) (lf 14832836821) (lf 132507192058063)) (node (node (lf 34636696838159) (lf 3162467) (lf 34636696838159) (lf 34636696838159)) (lf 139100906021037) (lf 16846135515) (lf 140204310323383))) (node (node (node (lf 5033287691) (lf 140204578693311) (lf 5033287691) (lf 5033287691)) (lf 102816082665643) (lf 12027736550504854511622) (lf 843877)) (node (node (lf 43433863536647) (lf 3375385) (lf 43433863536647) (lf 43433863536647)) (lf 132503030849709) (lf 131405532717255) (lf 7181262891)) (node (node (lf 1253401) (lf 3350935) (lf 1253401) (lf 1253401)) (lf 66524279136297) (lf 103367511432038939215052822) (lf 9372026984762097385646)) (node (node (lf 1302681) (lf 3285391) (lf 1302681) (lf 1302681)) (lf 69823216672815) (lf 68725987057741) (lf 136905775554745)))) (node (node (node (node (lf 11074117765) (lf 139105067163835) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 3473785) (lf 125905692598437) (lf 125905692598437)) (lf 17248542909) (lf 9298167940976811344028)) (node (node (lf 42334217674763) (lf 17248952545) (lf 42334217674763) (lf 42334217674763)) (lf 59927477723149) (lf 43435877294091) (lf 1892455)) (node (node (lf 7600842271574514024582) (lf 3260709) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1499317) (lf 114912858284177) (lf 62129722466349)) (node (node (lf 10404369013426501148682) (lf 3440975) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 8254890043) (lf 66526426865689) (lf 13724936101521842143284))) (node (node (node (lf 11208351879) (lf 14020088513050675347548) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 3359103) (lf 127005338443943) (lf 127005338443943)) (lf 42336097181701) (lf 69825364353055)) (node (node (lf 112710479093899) (lf 3482023) (lf 112710479093899) (lf 112710479093899)) (lf 1433647) (lf 1679437) (lf 16175128777)) (node (node (lf 46731190509573) (lf 3457325) (lf 46731190509573) (lf 46731190509573)) (lf 12416622757) (lf 1794263) (lf 69826438324303)) (node (node (lf 10478164998020038606868) (lf 3490135) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 33539064438813) (lf 1794139) (lf 66528440279095))) (node (node (node (lf 4899282949) (lf 69827243728991) (lf 4899282949) (lf 4899282949)) (node (lf 11879653543) (lf 1687630) (lf 11879653543) (lf 11879653543)) (lf 125907840311429) (lf 9371954918370892693662)) (node (node (lf 25839664226315) (lf 3457297) (lf 25839664226315) (lf 25839664226315)) (lf 131404458746027) (lf 8117504253868195217548) (lf 1117024664420122792)) (node (node (lf 47830836387863) (lf 3424565) (lf 47830836387863) (lf 47830836387863)) (lf 7986405415) (lf 14832803989) (lf 132507191861423)) (node (node (lf 10551960965571011592206) (lf 3309923) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 16980091061) (lf 16846119115) (lf 1117028512710705334))) (node (node (node (lf 80396297311661228071944203) (lf 9445881521099733975230) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 129205167038635) (lf 127008023109831) (lf 1925349)) (node (node (lf 96216999387275) (lf 3490073) (lf 96216999387275) (lf 96216999387275)) (lf 11879702673) (lf 131405532717199) (lf 16040943787)) (node (node (lf 3825410071) (lf 3293509) (lf 3825410071) (lf 3825410071)) (lf 66524279119897) (lf 14967038151) (lf 202317723713644)) (node (node (lf 15100780697) (lf 3441009) (lf 15100780697) (lf 15100780697)) (lf 12819325103) (lf 51132995575837) (lf 16712114393))))))
set_option maxRecDepth 524288 in
private def p688616 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbae1758a5896871e0c3f386a114d9277e39e878290fb21f453448b39166271c4ef4aab9556297213dc27b14b1268650189a094f729ec561439d90820e744224989943a262211dc2f105da0bac11d827706492d0639587809223000c488897a8fa3145c52f47538fa229a2360c63310e109ee36086cd0d060c1c3a9827b05ce097415b4b3f961e19a236aca6514c61b540328a5a958b2b140a14b3d8a2e12c42704b3b915a236259cc31d1172256a59bc5790b06063a59ac72b0f052cce2f2866c8c47151c2c789a68c43188c29e862095bf18d45348a5915be297a4d3c9a70285266e520899a966302d4468c00311a2244651288a2918b24444628b2f939219a2596c7a507ce2142595c66d16532bb43c04b258f062c6e576866c96271ce43c14ae984f62962571ca2513ad2b262848a5e83e7293452881f314a525164fe87848353251452089fa802b06a4528820300291aae35582388d7b1af45714aab94f6297a3acca630f1a29643ac8a5491ff274c47f49039592298a43fc64710fe0ec457948bd95d20d2440248ad948224422a6cac3102e214440087a50a9922ae1b98381086e295410d840c914b295411d8a588a9b103421b43a584660b320cec805109221f20a2c8ab0005005658d8a61035229440378191002a04d404981fd03ea293c529814507ca07242f2861b14ba02a452b854d0cda27244e688c5117a244450d83a51626060c025806102f2000c52a88a511560c0c19c88ad1206067431581e507da1fc45328895072e10da352c40d086e0e5c54587b115551036201840906490e960d48a51026a024c0c8814507ca07242f28a611636153433689c9118a251430d8a5d0152295c0fa8a5303fa293c037801506360e6c1d283a1164a18dc0e98a69111a012c030800314aa229c5458303115210dc492840d14b20b4c35282cc964f295410d82bc964b06a45288145026a024c0c883e5039207d452983a10bca29842a6866d1392231448881fd149e2c4c590c17903c92a0636a8a809627048c58d4b0b8ebe1e322a6c1a914a207f40c28a4e873b1b9c40a4145835229440fe8a4f163601bc00a854d028a0e7419888a48eaf1d443ab8682914b2c2c45288e51641153652881fd0a9a293a551ca6314b6297c3c687510eae2a8a0a2ca67035229440fa8a5303fa293c58d8a6100de00540a24b1187a20f741924145961622944728b110cd219b4315859b162605144d5831916492c4658588a511ca272c45d8a3316222c9c18b8b21828a14d45904b0b91462c2a593cb11164e0ce442085cf16432c840ce4b27863a05144aa8535164b22b4481819c96230c645884b23942226aa2a6c54d16152c8648188ad11562c2e02580028b871b3436086828a9b170c2a688a3161622aa58fc4af09c52c2e45288ad11ca240c5854b1d8b46169458bcb1714b52c2e0ce831902891d563aa8b0a963706a4100ca510402293258cca5714aa087415e4b178daa2992295c52b14b51b6e36d8a5492a3254418e4ac591ce246654780029183230448c475b8ca21d6c2834a9f8d962a7a4d3c53911ca28944d347598eb21d4c5624b158eb21d4c3414b138b22166c29c4b11828a0ea42a98840961f273c46fca0311bd24be501892e95f72bec3364aa993a22aa44214b0d8e3e1e04576866896171d3c3414b09918227443344b0785a62724582ca4112892c0e4818b019422255257fca331176272c3344afd8cd22bee576878495f3280c5004af794be1d6c5314af593a6274247dca1d11f52bce323887f11061bec4154933918624ca578ca41147d2bbe51a8a3295db280450189ce95d721fc5344ae9900a157434987b295cf174c2ab8ae58af21502571c6c90d052b3e38d87848c23201435686930d050ace1598a56882f1cac39c8acf05d5104e209841687d320641f446078c22181c2a04ae18c922b7e3b6888087d3190c44043d987d20f641924add8ec6205c43e4adb8d861b1452d806514a9105e20b832495b31e8442c4ad7826e04ec5484ad5887e10ec548c003152214e2569c6b109092b463e88588959f042c52f4acd820603fc005427184e203bc1694ac980c2018c5644aa58d9a1b2c5524acb80ba016c564ca5b0db31b6452a4ac78d5a138c27386fd0d2a1a0a36bc6d714a90c4618886c10f1a1d3c562c6cd0d052b0e36786c30d051da63b187690d051b5e36b8a649583299436a86d715492afe3c887f0957b242c49fca03127d2aee0928ab991c21ce44608a050f052ade4838a3514312ad62068a58956719942688ab193962abe51a8994955b042c0994aab90362142554c9d314752a9e36086bf154b29540338a5a95471b2c3414aa18f1a298a54fc6bf0d052a764ef867c953709ac1694a7f8bf629fc2a589a7144a282236dc6db14b52a6630285408d4b1a9411c4a9781d2049254ac003116a22ca549c6370cd52a464d68a8f93ee22ba546c87b14d12a2e1c2838d06492a263a98a58950f272c542ca35120d2a0e25a84e295031fc453245b18b5216c42a04a7f8bd617d429c4a7d8bf619b2098c1311499152e2a5879e94f712c427145658aca0d3c3d8423f94aa08fc52c4a798a26115428384b3001529de2d0848a94eb295452b821f057929ce293845309cd022e04584bc94e31c7c3c24a6f8a1e144428c84ba94db1fc43f383570f9929ae245803108ed) (q (ReplayFast.packedGroup 6 0xfaa209ca69082629621ebca6707ae295a1e7c3cf14ad09de52c827714ad0f4e1e98a66904f209c53448219042299a204c40914d1100e2018a6885c70b8c52c43ff87fe2962202c40514b110665348a5308322962207ca53081e29a255acab514d1102e529840b14b1101e2038a528803100452945078a0e297a287c50f14bd14462888a5e88bf117c52e445394ba114c52d4a7994ba297c53c8a5a88b7116c52e445194ba114452d445d88ba297222aca5d08aa296a22bc45714b5116622c8a5a891b123452d48a1905e1f8c330885b0ef2228220bca4d082e2962402c80514c9063e0c78a4e856b0ad452b42bb8576295a42cc85914cd215642a8a6685730ae452b489d94ca2b64533452f8cc204842748779091214ba296c661024212fc24484e90a5914c63308779091212fc0908530856f0adc52b4315857e1de40908251051e0c52115c251045508a6128828f04511b7e12887e30ef21b7a269c4d314b9135626a8a5c896f12dc52f44bb897e12ea25ec4e9097912d625a8a5c896729742598a5e82df05dc0e5816e81a7069c147812101a5047627481210396047208dc2bf0396048408d41f183e2294a286c50d14bd118e25f846282af069c0ab415582ee05520a8c1a702ee0542230c48908c116ae52d85ab14c90f8652b83e114a10f8e53383e314ad032e52b80cb14a1032652e8a4d0192295a182ca5714aa0c1452642f194b2295c1788a548617295c1858a62861329341848a5685e7295c1798a58819f295c0678a5c818729340618a5685eb295c52682f514b1047e15f84e90396047a099c1331499033652e80cd14a1146652e8a4d0a32297a28aca5d14c2145452f40c194ba030452b40bb94ba02ec52640c594ba0314526452794b629342938a5c8a4b298c52d852514b914a65318a4d0a52297230dc61b14a1135e26b8a5c89b7136c52e461994ce1864528460794ce181c530460994ba1824533460594ba1814530461794ba185c528461594ba185453344d989b229720e3c1c714a1184e52e8a610c26299a30ec1a7097e198430e461f8cc220bc0d3861e8c1b299c3068a508c1729743058a508c4320bc0d38661097e1882328ca690ca2297a322ca5f0c8a2982323ca690c8e298232aca690caa294a321ca690c862982337c66f14c1196633081cb09d2196232ec4e90cc2216c0e5865c8cb7198442d81cb0cb51936529864d14bd194e529865314bd195e52f8a690cae294a327ca690c9e294a0f4c1e914a507be0f78a528ceb19d4530430194b20c0453142ff949a0bfc52c41fb94a607ec530488f94ca223c534476b94ca2274530430f94c60c3c52a431394c60c4c5264209949a082453047658eca1dac3414bb9908a210c3ca880d06392ede3f789cd1103287450d487b91020da443d4bb58e3a1c7c30dca670c3629725d9c12500c203a417c4bb1824a018407682f994aa0be452c4baf902e1d8444048839106192c32885409107143c28688830b0a12bc2a04bad866a050a0cec3d307be0c943e9819c975703ac09242ed85ca0bb437f8baa87230e441c4832497571ab43b74b798f721edc23a853916f2260a131c2b904c60aea4a7c7930f222dc2216c2b7085a0aea459c235046622ca461c8c3129d197e369865e975303ac31f81e48a1311e42844ba78f062e960928ba3940a23864e988e0974307040df80a1012a2e7e09c8a8e973b2a643f487e706fe167c4ad48bb8efa27f445d8a331737210c422880d10162a663c9879512b5183e3078a9897331ab4357888492b7256c18e4b978b4a19aa5cac5f70cd12e4e13b83ff05cd2e46031826714b6087c32fc6c70d05197632e853f0cbd2d5615382ab04d609bc107821316890e1e1c38b5487ab0f541eb8620971f086c1a84b6f96de2962480c8c312012e361c48b5c971706540c98a8e915f057c45749ad935a14e219fc33f04552d6e3908b5a971317bc5c3c19703812c0e404880b1315067e18e8b03033d2e1621e84d096d714e41398b6b135522be29c89ad13ee056c45780029707065c0c98ad489cf0324273485390a6299a451c4e714b910561768a588823228c001439394b2104420a438b87160e4c19248e39186238a3c6c3070f190ba61748a5897030c1c36687570f192dfe284850f0dfa12ea177c2ef14b12df624c84ee96b71e4442248b191622d6a59dcb3b03c52dee29c88ed16f3289c4d448b38cfa22cc0014b7794d2299c40b885492530d3411548b9917224a25bac953144e23b25b9c86f10e220244058b718f721edc4c54b6f84ee0b925b6c49b15a92dae508893485ef0bdc5314b69893612744c5c5390cfa262c4d64b678e7a1dfa5b2c88114d10af615e8a5696c7295c38182b4878f1c9c1e382aa96c308c41fb82d496bf09ac1f882d296bb0f3c1ed832496b7277433e4b5993b619f25abc46709e12d561c7832491d318543048540916b22d44744b538e3a1e1258fc513163d29ee2898a7a96171e941f388588a2f145c585495b92b614e445c89b096a3255c18e4b4f864a0f643d28858969b220c5344a8f951e0c72556c2fb15592d2e039806d09dd06860d083ba96931d9452c4b479186246a45bc003117222da3b3c76714d122a64548982882b10541924b45863a19f44ab898b93ee277245fc8bf131527d645889f495c71e7433e8ae314112a3e0018a8f12ad) (ReplayFast.packedGroup 6 0x21d453447d78fae29a23e7ca690f9e29923d4c7a914cd1fd63fa8a648fe71fcc53247f78fee29923d3c7a714c91eae3d58a668f4329943d08a66908f21245334829908e299a172c2e514b11f663ec8a688fa729943e98a688f4b29943d28a668f5b1eb453343dd87ba29420e5c82f10b620a20d2c1cb0349052e0a58a4e828f29440a38a4e829b053452741498292293a0b5c16b149d062e0c58a4e8a0b141452f45018a02297a279c4f314bd11ee52d847b14bd11fe23f8a5e8ea71d4c532481994d22064533476d94be29643b68a6890ef21dc534487990f229a240dca691036299a1caca4f072a29521c7c38f149d0e261c48a64873329941cc8a4e958f2b1c52e47fb8ff629923ffc7ff14c91b3e53286cf14b51b1e52d86c714a91b0e52d86c314c91b4e52d86d314a92b0656d8a648d8b29943628a548ffb1ff4532480190022992364ca630d922992365ca630d96296a552caa514c52a9e5658a6295172b0453146bf94c61afc52d4a83954e298a1f3ca6707ce295a1edc3db14ad0f7e1ef8a6687b329441ec8a6687cb299c1f28a509097212c533484d909a299a1e8c3d114a116e652d8a650b72293a539cb1714c5089e1138a56843f295c10f8a5484cb099452a4225844a295a111c22314a9097612e8a54892f125c52d46d194aa1b4453246db8db62992133c26714a9086e52a821b14ad087652b821d14a908861108a54871b0e3452a4385870a295244fca8b14a90e5e532839714a91b3653186cd14a91b5e36b8a628db3296c36c8a628623298c5348a4d06222952270c4e114b913962728a5c82d305a452744838906297a27cc4f914bd140e2818a5e81ff296407f8a4c820729640818a4c820b297c0828a4c8203297c0808a4c822f297c08b8a58822329640888a5e821b29640868a52822729640898a52822b297c08a8a5283cf079c529410f94a6043c52f41eb83d6294a083ca5314b2041c52641ed83da294a3d1ca650f46299a2daca5b0b6a293a2dbca650b6e293a324ca6114d2192452f447994be11e452d44b194be12c452e44f789ee297a27ac4f514bd13ee27d8a5e89fb13f452f44ff89fe297a23eca5b08fa297a240c48114bd042e52f8a590216293244dcaf714d11d7e52f8a630ebe296208cca5f14b20464529410994be29340848a528ebb29a452c875d14c504a60948a4c85f7296452a82fb14990c0e52b830314a90bde52b82f714b11e263c48a6285fb296453182fd14a90c36526830d14a90c1e52b8a63060e295244cca8314b912be52e84af14bd192e534864b14bd190652f864114c1138e2718a5c89bb137452e44df89be29723f1ca5b149a29cc52e45bb94ca2b44534418d831a293a24ac49514b5124e2498a5a8b5b293c2d68a5a8b5f293c2d78a648b5329842d48a5a8b63296c2d88a608b6729942d98a5a8923124452d41778cc205dc24485ba8b7b05dc33087e30b7903465288a5d01a2295a063ca5114ba031c52642af855e295a158c2b114ad02f652b80bd14a102e652b80b9149904b60968a4c817f297405f8a50891f123c52d451f94b6293428f8a5e8a37298452f851b14b5144e52e8a5b0a26297a291ca5d14c2148c52d451d94c6296c28e8a5e8fa3298c3e88a5c8a57298c2958a4c8a43298c526852114bd07d652981f514a107e652981f9149907de52981f7149d19c63388a60838b0714528420394a2080c53041fd94a207f45274205949a08145274207949e081c5304127824e29320ffca51149e07fc530412b82562932097c12f149919ce3398a608ff31fe45324803900629923c3c78714c5222e5348a611116299a44bca651136298a443ca6914ca221c533489594ca2254533488d94d22234533488994c629a44448a669127298c44b8a669123298c4488a688fb7299c44c8a608f5f298444f8a628f1729844498a688dbb1e2c53145658fc61592147c7e310b61f6a116c82f0fc61eba0d3c4890fc61de436e4121851e08b206cc28f034e048425f80d881ab069c25f812101a91f8652c8acd1499035e0d3828f097e048406b420b834e19840bb81cb0242082a3b7c4e90ef2216c3b747dd90b61f82370c4890ef20944370448589121212243c4e9090d1dce3f1885b0fb90afe15f877909d21dca3bbc2bf09d2216c3bc87768ee30afc3bc885b0ee11da6534876914b11ece41787b28f631f8c3d8450b8a16297a1f4ca6714d20fa453042e785ce2962561ca651586296a415c82f1055022e274808a8eeb0afc274885b0ef21dd2537ca4d14de297a416c85b105922164428a6895c329a452c8a5f15c229820d1c1cb034e068a56eca5914ce2b7453441c983922942142c28514b10a2e147828a84ff09fc52b4ad995d2295a170c2e114b10ab61568a5685bf0b7c52c42818502295a13cca5704f22962141c28314b10a1e1438a5884fb09f452b4289857e0a3c144428d857e0a3242bc85714cd21464288a66909f213c533426184c2295216dc2db14b10b7616e8a5885b30b6452c425b84b6295211eca59047a2952126c2510499097e12f8a54848f091c52c424384862952127c2bf049d09061208a54848b091452c424b857e0944125441b857e072c42d841a8493094415f82488fbf1f8c3ef4175839605d20b8c177039605c20b9c17702e505b60bb81cb02d9054e0bb81a702a50fae0d3882f051e))) (q (q (ReplayFast.packedGroup 6 0x2942fd8b3f17550476173808902390ebe1d7828a985f16843364b0f961e2a4a616c111001530ae2fb8c298cd2309e5878124915319f423a88a913b1309611a82311689308e28582e905d611f4202824c984317dc3364c1f956a0b9a4bec9f712f9300607580e3180212b260ec5790cb5306e061800a935f26bc29c4c19881a10da60bc6490a1d305613b82b8982709dc1c34c118cd219b431a85a10a39303e3eb8a60981b036c20a4bb997720f0c1e4831c949b01845264c0b913e08fc58b4c0992e60ff24a1c97912852dbe5b782d2980f17342e281de980b0f04601c26b054d0f1e10783c692b3256418e4c01916e264a5ffcb0f0cd92ff60548b3f152d2fee1f5843692a328944a84411944a10425fcc40f16992fde31a8631095a2c8e29c8b2313192dbe16a826f16dd2fd60ab818e880f19042a044018802101a580c31d160225c2203c40706492f6e31b83fb01d2078a4a5c7a5081924b650e892c8d3b0ebc146456380ca1b5a1b3c92900ca170a140c69d08c109f6501894a839312c438341a5807a063a0aac5e502aa224c1f18859034a0ad415c801f04a20a020d2c5e502aa0f8c449885510b20a045e98007010a094415e41558bca17dc2fd836707c20ae415e828102aa0724146867f0e0a138c2728525004a06920e4c007011e023427184e50392149434e856308c105561f08321076e09fc13e81c903fa008c0aa822b0a7a116c45184e5097a1f421b3c5f70bf60342140c5e506ce0a0444983e317b62152140c3670bca17dc2fd83e10196034414082bc86cf0d9c2fb85fb167b0f8406882b886cf179444983e310b2215415a8b3d043e170c36c836717e7018c0fe4bf18bb6142a5f7c2b505ca086c5f44bed869a1a6c0904be987fe2fa25f5c50f0a16176c25d4be9880a0c925f3c89f086d2f9655a841497c70ba420a83b305152f4e38183b905192f4656c82b8817b02f40054b19913e2f4419242af84ee0abc44f8266817b02f45e940cb81962c625f0c7b912b52f7e04082e497bb21d438182e692eb25dc4ba4bdb8e06170a5b1c56108c10d9e40f8325113e10dc36b8367080e082c2b287b10ab2063a59ecb3d04362d8a5ecc89f080a10da5ebc53d0f612f560608bd384f20ae22f0c0cf1631094634d8250834b08ac1a581c903ea069429e85e108c213925bdcb7b02cd0a0610f8bd30b861b64382828109ca118429e8563039206940fa4bd384fe170a5e8c405114a1ab411d803d0d5e0dc25e7c0eb09dd2f36008854715892f2e5d187829793205c56144178e76105a5e3c22f00912f163c787f090bf217c4204bc38c52199a5e0c47d0a152efe5528756977b2a84552875497771cec3c14bb59016210a5d7c5f916372c6c5384b9984d20baa5c9c6570a192e462c5866c971f16945c6c5a30db528064e78a0314021e0a5c0c4b10907120c3414b7f939624ee51a893a96eb205c4284b6f84da22ca5aec62503e12d3e2d086d8819b03340054b498932142a59ec3e70642086c58582b5010a0a3259bc78f0fd92cb6550874f0b852c9e55086cd0ead2c7e5638aa08cc3086c15a86610dfe170a54fc0ed024929a610d8a688c1b18643068540950f18cc31b81090c4a18cc2874a6995b20ad21a2c343069a099a19ec33d068a099a533c625169929963ee880494c71f840994a5f8d96293a4f8c47d0a1d276e33e89f11422276a4cac9cb139e28d4501899514021bba2d9c4d1087616ca52ec15900911bbe385877b0dde13324cbca03132d296e3f7886b1437286c50e8a4494b3205c2e14a578f6e21a252ac85110b2175c4164953944e254c18e4a5196ea0c72244c50b0a1a15fc2444883950e070a2d9c4d1099a10f45b445ab8b5616cc2a0476594be1d9452c487b90f629a242dcbb514a11de652f8a67175e29a2274ca5d14d2220c52f419d94ce29a40ce8a6485db13a43bc8a5910b60bb21c8c39114c9098e52b826314a910b62168a569253298c54f8a5a8cbf296c32f8a5484a30944494433f84a20cfa58aca57171a2992527ca63162a29621c5ca4f07162992284ca5f0a12296a3abca5f0eae298a2e1ca630b86295225fca5f097e2dfa3aaca690eaa298a529cb9914d10e4e1c98a52963b29545c78a56834306845294b1794b22e4c52b4b1196de295a530cb5d14ad293652a8b9114ad1e365318a5514ae2e0452f44e794ba29342738a568cc3298c52b878d14a90e1e1c38a4e8c1f29743078a6087ab198425f83d514ad2c2e5938a568477295c52c823b14a92bde5328a671616295a35eca630d7a299213dca6314aa09ec52b4af3966e293a574ca5b14be2c7c52e4a7b94ba296c5328a7b14bd2b4e5328a51169e299a244c48915a52b6e52f8a63167a297228bca6314b2297c28b8a5c955b297c52a8a4d155a2962568ca6514ce2cb452b48e994ba23a4533475b94c629a43ad8a5e9503296c5408a628a9b29945348a5b0a9a299a455ca691156295a206c40d14d12b365888a50905f29a44178af314c121fe4178a6110fe29a2565cb1d14c51a965338a690d4a295245ec82f117a2992308c61114c91d9e3b38a5e95132d2452f476194be1d84534476394b21d8c53448759512298a3a8ca5f0ea2298a3a7ca690e9e298a412c82514d1208e4118a68903b2074533481f903e299a40bca67102e29a23eac7d514d121ce4398a689093) (ReplayFast.packedGroup 6 0x32763bf8b551937250c5034c9987be0f4c19287d30722225459087610ece18443d085af0b6e213c64bc8190a812c861e9839107be10340ce85af16413256368876710fa205c62c47678ece1d84341412184ce1a5c5f6812107be2162649c9af142a1f2a648c2a50546026c1df8a8e991f199c4ea8b47191b078c0f28193032a322e0ae8a8e99072254641885510360e42644c92d1291318e38c821318c5321e082810100153216500866896430f4c1ef83250fa60e6444a819d0b6e2c845a64c83912a10dc4a58858990318dc334444f8a9e113a62dc51509c62b1c5ac8c5b181531fe42a881b113d31f628989e70a0d31ee2898b1711d231e65748540962f185458b4c77912a2ad40ce843698eb26b429c891911ea03740c9812511b222b40f181df07f2059a513c117144d31ce1f082bc98e319042578ac898df155c30f853f02ed31b62e98ac898d7168c59543ab832a0fcc1e183ab121a06ea35bc4f708f21374010845308a21adc2a04c69892e1ab434a86de98cf243c4d44c6595322e744d78a2312b20dfc1e481390675318e3be8c61936627fa35bc6b708fa1a0c00586fb0106178a62fc6fd0cbd317637e8ac2987704ec2cf879312ce28843f349e9987627a462d850708f2183c27184dd010200840054c5b93d212bc27c85b114f2125a4f4c041007a27a261dc64509fa190430785411873114426e49e98a0e12bc25885b1092e1a54228868313d215022b3c3f30755021e61c847d08f611e43078c3b010e12bc25884d5001616c42a08683003a1a4c2b34c3b8c1e143426e8641187530e6287850b0c82135461c43ab832a0f0c40683aa98b31b44362868298af165462ac7b90fdd302e5ac850f0a1a11f423c84b30016183c600c45511452d6632286410c1e150458bc45111452b0622a84e1114612bc27c8a418c3e28d62ab8496944f08f415782e8944b142c50ec4af09aa28464f68496819f0304067800a850300941404a038d2e04824fbc6d113e72b0434149ed8b6a16b42a049eb93d61384271845508a6114430f85d30bae141c020847b00161a0c04481c893d712bc25884f909fa26f430f8541114616b42298a790d0600f44f4c6af0b11279e258865e937b11442da8496848f10541758245048e29844de82bc93cb1384271850d08a2278e2e9861e93c317ec4ecc5a315f5275e082847d0a16274e2588ac2938f168c10249c58732223c5a684370fa629824e1c7a7047527064708a050f091e9e1ed8b0a8447088c3d38350937f138c286850b0afe314a4dec27717aa2b643418227044a002c1928117048a10522a6c88d0a9925de17c8b1691af25dc46b48eb92ee23aa491c977124524e64bb893891eb25dc47a49af938e26ba4c8c9c7132126164e3898492ff271c4bf48f3938e23ca4ddc9f713e5263e4fb898e923f27dc48f49b194222d624b0ca1112c10c76508831c828b28440a2491d942224724d5ca271361257e513895e8007289c0014979944a26aa1b1c97906c50cee4bc833a921f25e4487457793a615da4b3c9d312cd01fe4e9807e9333274c4cc49a393a6268a486c9d3121926de50189b6914f280c45349b3943a26ca4b6ca1d12d9258e50e896292ab28744aa48c9943a23224dcca3513711a4651a86908ba328d42e84555946a1552466ca35119925be520896e92d329044b448cf9482233a183ca41060d1be64f586f8937327a437c49b793da1be2348c9e30d2126d64f3869093672794348467d93c219f24d8c9d90cf926ae4eb867c8ba3270c2e849a9938a17424b7c9c10ba115de4df857692db26f42bb4969937615da2aac9b30aa9259e4db855492cb26e42aa4963936a155229cc9b10a7125864d5853892bf26a429c43ab92de0eaa4aec96d07550d8e4b4836292ab259c1b148cf92ca0d8a19dc963067523364ae833a9197258419d48c992be0cea18ec955063901fe467807e914f233403f4661919601fa183c8c900fd000e4538002838f0c1c1f38b0b04360ad40428321051a1a0418f88930cc22f4c42a84d9113e04bc0e380d5000a093c13346a5911a1a9259fc635167d2fbe17c8bee833b221c0ce454d87c615325fbc88710a920be29f882e90ff14fc43f4bd980ee30025e6c2f1181517162e28bf694d30bc45344b1786462f62311c5a50c4509c61f78270913306145e6488b8a4a2a82444c2f3162d0fa644583e88eb3182444c44e78a52139a17ec2fd0eb10c464448310975b005c5d64bf988160baa066c6250c662fe205fc0bf0199314e30b860b0a81314620581190829313e22a800a821f043c0054c4d8966142a242c50d0a0e01042424c4b85860962624c98d09552c3e5878a96987711442a0475b8eb630ea623c7d710f9300e1df8c02988b1054044828a9887057c31881e498831ed40ac8588987f16945494c3d87be0f4c1924c3b8a0e2c86325854092372dc43f749078cce272c4ea8a3512f2241c48d8b21038530e62d88496986f07040f189d1915a24124abc3fb0cce255c4e487b70e8e29044e84c23826e070a5dcc635172d28fe3af8c229467199c3db8bb693bb1eec3f749d1947e21c24abc5a50c6e17ec33389cb13a228d44e98a331442211442187910f26202c4048b710cfa27744fb895717720de43f74bfd8c6e2ff261ac3b9051530ce0758635185530c62558167131a23be50888ee967f)) (q (ReplayFast.packedGroup 6 0x16845878bbf80c62ef605281fc8eab017c366c89115421d5403286cc976b179426e4a638c6226ba52fc4b30a19139e43784e710e1293e2f288a2938f18cc335496d8156308a02fc05f03f125561db828a8a5317ac5e14487827617d40e140ff935e28343cf87f080bf017c07f8a72823f17a45da4103901a21b207fc20900be2ef431b811f0b9e224c07f8093018e03140648ca10bf61f841e58029040a169433389cb139a2a140e181c111de04dc09c8195032615a40af87b9152a25644b6835306f20fe44aa846502e22f1a07fc52900be047c2e78893149e271c10081330fc2040c07f848689cf2dc437a84e6949f14a445186e788aa298a2e7ca5f1115047e102852900be047c6508029018e03240498bbd07f618dc2d28a4f0dce03e4449888b12521b2c37d86fd0ac217943338907139a0ef444088510f1e2b022b0c84f10aa13742b083490f61047e1028201177a017c4e3874b01f219741fd86370a5216942e7889311162c7c49485e511d21bf433384e113aa27242468495168e2bc408f81e48b9f16941fd86370bf6199c4ea89c9139a2d1c578888103c60794621886f032a173c0ae8a9915831b641c08a80938f14a43a88201112604cc5608c868ea3222c3a88928912f03c40c981e280bf017c10445178bde2ed214ec7f1129e1fba10ac26d01360a9a045c7930c02211202fc52900be022c44b829d1541022e294808b1942017c10285a30a2e00a406380c901262ef431b8b9713962734542821511de224c03382fc91df17ec1e581c10386065c35ec19315ad08560af84670f7225b202fc5170116328401480c7019203140498bbd0c6e14a41fd80f90e96085444b8aa10dae1af437186fb0dfa23bc4e38bbf0bca19944ea89cf11862d1c4d082d303c613bc136819700be33425dfc84f19861372477c2150e9603e41fd86370bf60f2c4e38667186e272c4ea89cf1392065c0c98a8511862d1c4d08af103862d8416a81e509de21c411a857519a204fc64942158e9603e41fd86370b4219ac4ea89cf139227345a389a115e2078c0f284f109de21c44378197032a064c2ba84690de61eec66884ab131a23bc4d88961063a059c10a813b0f2e0dfc5cfc3c51191145e0458ca10052031c06480930a52339410285a1149e1d7c28b842500ce327a527cbbd0a5233943738893177e2a824abc84f09ba21642ef83b110591b9e1fd86370bf60f2c4ab86670e221c8c4e589c9150a2bc40e181c1026e04ec0c988b716e61d1c33e44e78dce0a9a05ac5c30d9a12c4285850d09ba120405a429d90ea1af2045c529011604ca08fcc4110e102d6230853d0cb5022e5de852901b6022c05a811f0b42293c07f87e1053a10bc2734a4f8c6e01ec33546c9914a099a273c52905720af456c802509c23064273429d9542293c1708697056d01ee4ea89cf13922d1c4d08af100f502d604580db177a14a4643810b001a0fec10282010b4602d444983e315420af41138756816b2ef4102863719ce199c4ea8b4703c607940c9815b191e05141e488d3016a241a045c52919d2022c08fc897163e2a8436486bd149e1bf4270855b08c20014003811e811733a406d8bbd0c6e14a42d0866b13aa273c4e48b4713422bc403d829d11262c7c55088750116293a14ec29d0796080214ec63701b6168433589d5168e273c4d089c915e201ec3f0800d040a24044e58aef150a0a741f983f9040217ec5cf81df037e07040ad813901362a3a5cfc3f907e6073c0cb8193173e0dfc6754b9f8312014c5cf429d968e168431b81e303ca310c0ad815d040217ec0cb8195191e0a745cd407b8e960fec27884ef10de078c234846b093201ec2e686f309c2138c2558cd10ab6263400689b10d0a1182675cb3912b2264c54a846b09e213b439f84aa99d314a46748893154213fc3ab869509c133a62948ce5040a321c006810b01b62ef46738ce899cb225c6728aa099d3168410083fb0c6e199c4ea8b4703ca05740ad8c4303c60f2c4ab8195032e323c14eca9906fe04e419d829d120d339e2fd820099cb1b243ab448788aa13842ea8c190c3e1a0429d8557090e125a671c21d056d338659c8a170f991a7615b869d0579337e22a8ada8ddb1bb44214cdd8f2229b2045c69501151d3e550874f1251336e4488aa119b31d545528204811713842ea808b02652ef610288910a522ef260cc5d509790ac610d82b11831335e4c8893699ab0f8c42c4b1187fe2c42669ca9519a22a744058a5699a322dc4c984aa999f26c42388144999b2ad43b482ea99972ad43b484149993236446f899b139e13b433584650b16125a323c4510b6215043238674998f00fc01e8370998b30f43e9888d0c2206723b7c06300c2197a35cc2e505d61ae43b74cc38f461e842304cc188f214242bc8496997f03bc136819300fe253416846f9997a285454e87cd0e1a09bc3f788810df132f639b8731153932ee446885910aa10dc40b840d0f561a0a63fc88d084e31fa65cc81b10a932de4468ab5114a32d661e8436996717d42f5853899631ee462b8a1b943621a2657c86f14b6292c5228a490f7224cc4408af514ff09643f88667041e29fa5f0c7f10fce0de45f04cad8a26114c26e4cab847a0e54654c69704cd329e08b851308fa2892652c0050012034a651ca01172d328606280bb0015327e08b823d0829) (ReplayFast.packedGroup 6 0x1234283864d07f61894285849508aa29cc371805f0db22b8c0aa89e31556024c0678029007a015c0308433085e063c09a815706960c9c15a826907560d8413d86670b1e01fc0cb89d197b627440de407f935e258429c8959131a22dc11884a703260b3403f894c84f7272c4e48a8504f6064c0de4a418962149456d84dd01a2033c23e85070ba62902571c07b0a4a222c3a880db12521e1c258850b08fa12340678ada946f24044b2488b80f6149402f8ae31116024c052861b11262c7a445cae300be28dc076863300f629cc49486cb0a4a224c44586fb0dfa15842f28c2895c728dc02f807b15c61b62581c74b160a266c57884f109de22a46698aff846a09b41684ae380c22d7a528c3fb10e128de03d8751146e224a299c479091a0e9647484dc84f70fec4568b0515e2079416683a5046209ea1b0ca730db214cc29a85990cce27544e68b47110207941f8836106ee2942540c8b116062d443dd886c8c532c143144a3780f6017c4bec13d0db2250e03081fc8c471e5442042c5918229220ccc92908fa123405f8ada827b0b1449484b10d961d5c53986d9027a06641fd844980c207da0cfc95111ca050a0ccc3cb0bf60294371819f0e8e112434688b1153a239c02b804d00c22a541368623054225044868af50382199c0cc858f10c716644d6462384a60b344a3894d150a2bd40e186670b322eb2224c3cb0bf6029451e8a3b146e243c4a18af503860704030866700ae01342cc8623033222dc4be89810891188e2cc858f0c4614e410788d1116d067e431868d00ae2dbc4a6827d15ea291c0cf4863947a28c4461862995e20b4c4378269100e1c1a09ec0a5058a24a453986e30db204f409243f192521b8c53987ef129e2a0209ec62f0c5218dc1e585fb11b623645428aef160a070c0e0868d027a1d1c43188b110821e4c4d642c5925212c4365875714e61b8c36c852501b603a407280df0a16143423e848d0c4a193456d84dd0a86024c05f85e507962b8c1f883f7058a2a3c58482a0951f08441078a8e95c72bfc5718b0996122502571c3cb0d1a037c0728ae316e62c245244ae38e8e0b1c54e82a104222a52346c7910e46211219bc0a50bf60a9c15581c3108a09bc19b868d0aa62b8a67dc47909ee23a46564cf9916e32cc3364cf784fa245a67ac6690cd6163c4934b5f8c6603b40fe8865814a33d20cfc6670b322dca09ecb6116be0f2c2fd86290c5e2a64420886516de000409e819e99eb17ec6144cf38ca61422676c48712da2a4262fcc5f195933ae1cb843699bb0e4c11d4bf381b603ac5fc42df85720b7c15c843704ee0e42591c80b0a2e1a1c420407b80be019403d44138f4a1fcc2098adc9633193c32a88e90a821e8c427407b80f61b5a492cb230955234613682a084f7000c54a88ed12b2059c40687b910d9071e2f08bd5001501ee02f806517e6071c03d8093073a2984202827a873b1e9c2f08bd505720af40058ad904ee087c58c86828563086c133407b80be01ec3e885a1177e24920e3c05f00c601941ca8059009e2fcc03d87d10b42055407681c7056230bc04989cb13aa273c4e489cd0f4e2a145778b4713422bc444081f70c6a07f404a8ceb0006051454a8ced112223b45148437077a29841a988d1032e06541ce48d183c6077c0df83ef02ce25642ba879506561faa0e3c05f01da05541ca889307c607dc0e384370c6a07f41f6840d0cca1d2c4ea89cf13922d1c4d08af103c62f3c437819703262342158c05f17e605540318065072a0164027807b0fa2168461789cb13aa273c4e489cd150a2bbc4618b4713422bc444089250c6a07f4675889105621e9c2068437077a29840e08b8906a6064c0ca8145152a28a41cec9590f2a0e72158c89100be03b406782b104ce170c11782410dc6298421b82b507da09a40f182d7032e064c3a48cd100062a542768a0f153a119c66e4ceb99d6064c5ed4cf180e602da677cab5080a29541a6832491a31bcc668436182ce0ddc1b040b791a202da675c0eb0c6a1d2c5ed83fb19d533b607583ed081a078c3a58ceb832e2f3c278886f08d620246684ce9901a21021b0c3610fdd330e2a1854097e7249402f807b0fa22fcc05285a1177d3106130841497e72fcc02f4c23967232ca5dfc63501d6309c3354b7b96f6077c0f2819507f92d164ea88e317552cb61c3842719712c3e22f800a8c9b19343298540944f1e544068809168926ce19587f092fb2a545628a9d0f2a0cd439189b2924f17cc2f4853880f701ec492c05f00c607da48fc891165923c64be89ac8f1b08f408984148eab025c54a46ab96a2247c10c43558006249205ac467131501ee02f8065016a168402f875515262754471807b05fa1e1c1aa8093019e2eac51343558b862b6413d841f04c501ee05a85a100be1d5454989cd1102273c45f89d511c62d1c461863701d20fec5ed812503ca018c0278059012601bc03d8919152a05143c68927126e234c44980b7032a170c3718adb11e209cc21c8355059a1aac24540b580be019402f85a10eaa2c3c54989d511c60bf42e18787177e024c09280db01d612c428684890a1615fc0028ca518a602d25dfc5a1152627544718bc7177e049260cc02509c12f1e06d80eb09622aac286850b0afe2f0e2e9865a91e323c43f787f10f761ee43ca894f16a2059c0cd81e0961f)))) (q (q (ReplayFast.packedGroup 6 0xe402f830b061e095c271849909de26944cd88e313920e3c67a4257827a017c01c8525061603b419f830f0bca314c2b489290dc603b43198669139e272457a804d00c2015c4d08257160610e43c887230eb50d3e0d08324827b0d3c09e87d100722aac1b3413d827a0d3e189805e827b119423f88e90c3618542f2805f12fa00e436c888b10ce24a409e86e315b6115436e805f0616018405283fb0c4a15a4215843115e604d40ab834f064e214440384950cce166402680571352064c4e849a9916e264c29c84a9032e2f6c5a389a8892b02944e589c9150a2bc40de886d009a015c3dd8b8a89073174270447f936a125222ec9911539116e23f854108ba116c241800a82ab13840aa89be9503045c00549e59016065c2e849bf93ca26fa0e4c4b309c2114c2ad8c530a82278c4f285d70a0e022423d81c894df04446264a578c9a0424537447f88fe1204587868294832034405895a947f08cc54749e98f461502413c19507de078a01cc05f007204b2383c19319a100e601c865380be01fc18740e581ca037c48c403980be00e4096460b8c122064427403980be00e418045b78b6e15022eec8270bba0c943e98b4c851307940ad8c8c8073017c1878061007104f63e8805f0f1224a443384b10ca500e602f830f00ca07f430580ed027a017c187830b0dba024c09288d9115a2c144cd81f700721e2449486cb14e6205c144842b10a90a2630a84d70e0e0214144832107a61ec442840398c6a03b43a583fb17b62f3c5b084f117520b4c0cb81930ae600e41378c308c1704f430589b580be25f6032830e8c171f4402f830b1116219c49484b10a66194c28580810c16046a329c6530c9a23a461c488b8f12017a433c7d1125212c42998506827b017c18780650279182e65281fc8b6b020408d413d827a29ca19fc63310c904f6292805f061e0c2c049886701d204f431a8a97177e236c46c88df0b1e1664582899b139e19a42f285e9135a26bc4c789290dc60cfc21c8199153a1e44391869083331d2411a84ef05a201f4255413d80be0c3c030813d017e11f4292805f0f1224a42588199092e0d8424ac05f12fa0c2a0ccc49513da182c26e413d90ce03a4292805f061e0c2c36e8093079632943c4813d12520d8425884dd111601842da849708f2108c218818f02b205d41a9836f169a21f431289e3100e150c2fd804d00ae26d448989cb03be199c0cb8193033126d65428aef038221043ca8b8a9117157c00e89e301a6020428645b5892216d44f1850690cf017c224830e8f0f164c62a459d8f2616743f846dd8dba017a25ac4b512b11d064d78a2d10251a46109869089cf14a433385f516e21d0427341c983921a0a388c26f0e220a9a3adc2131369173e3c9855489db084c15544b584da2a52232c56314e510b603181fe880f19f4005800d116d0fc649d8946876b1fbc3f888670f261e44540407b9012210a02fc07b040e017c03183b486ab0d5411c408793d2021c60543dd8c8a101a1dac07b00be0eae36c807f80c2081a03dc07b0a4a01fc448874e871f0384026837d80ae22da070c09701c204921bbc11917250d8649484b10a4a1144246875a850f166433640e780c21b6203fc07b00fe173c07388928457329c06741cb80120a1c04082e905d60d9412641998b1e2a42073c07b00be1b64030805f01ce0d84319807b0a4a01fc2e7892915b22cf42fd8669139e26843c38bf30d961b640cc845503960ae421683db0455072e03d85cf019e109401fc2eb007e0b9a0ccc257019e066456c84dd0e0e175c4f681cb092e011c444436180f6149403f875f0db224a435f8ad90962290451f815588aa045c61640e780f629cc03d805f0db2018402f807b00fe173c0aa878701ce07f20a3c3dd071e051c1a8433f89ba228c24c80931992049212bc4e10333126425a84ed13da119424b40e78db218cc05285fb0796219433480e701c22fcc4e589cd04d22a1449d888103860a840308011041e095c56288990a6a0fc20aac07f00f606642fd8154833324a4258875f0a4a06642858117022202fc66f800a82ab01ec02f86d900c201ec49484b10a4a01fc3af815513d627920aac3cb00be029403d852500fe1d7c49484b102aa1b64652833f01b60464088800b001a007401084dd009a0ddc2c5836086ef1b6433389cb139a2a1444081c1171206540c983f112320df41bb8b5086c301ec292807f0ebe24a425881550dc61afc36c858f0b320eac1da81c904d20a141c3818f02b20d845c481970ea3241445681de86c314e44d688b7131e0d821dac1cb06460ed41268bdc87571b8c2df85d70a7226b40e488b7131e09a41b0c193094e0704453890a867f12c4285850d08f2123426e85d30cb607da0aac6250c6e0464286407f80f629cc49486e300be1b64445815500fe18cc076874b0cd227544e789c900ae013447189a115e2049427884ef00e622dc66889870a6e172c52b847480ff01ec03f88930ea101fe445807f0c661d2c02f80ed02aa01ec29286d912521b8c33489d5139e015c026806111c6268409284f109de024c03980b708ca12642718cd1137a16fc30f407f80f624a4258852511161d443c38a41091a141c22a805f0db21b2c03f80d118e62aac115834b067e314c0308af284f724cc4ea407f80f6222c49485250ea21e1c52084510962) (q (ReplayFast.packedGroup 6 0x273444087ed00ce22ac5db8310954b1a7c5524bb7825e0af259bc52b0e9d2966189872108e20f8c51985a50d3e1ed43508b3688e31c842d2869f062611c45198a590f6a1a843db8b378d4e2cdc552c817154a1a0a5d4c9cd0cc92cde31a88550bca19944e789a109e203e455a875d10f92966189872108e228cc31a85a514b21d145cb89c9139a2bc44408871151721a41f68807086e21441b98b3694b32a2c189872108e228cc31a80390b4a0c44100852b0bf202c433289cb139a2a14029888100ba2964428878f0fda060c1bf8379171606f2545c3130e4211c451986350702296e2d28bb7172d28ce2d28521164e2a841c0872b11361d7c3ab83fb0f6e1a4c52d880710a111c639085a5062600e41de83e5187a17e41a984710a422c9c55083811136250c5194471816217e42d286350cca272c4e48a85090e25b40e081c3032a065c09c8b39171614e40ad84710f7a25a2390ca8b04091c3e390870f0cf92e962fc820096c3057c4b44b5f877e070259ec31316792c260e08b0903852d761f98958967b14846724b2184d20ad258fcb2119321d841c788e888bf1d9c27f845f09c12c5e474885895b71c7c56d4b0f865a0ca44224b0986562e2a0d4c2d503521e0a581c4b501f21cf41684ae38d5e1f7256dc0b116ce326c15545938b26119c3dc896895a726645024abb971606fa3d9c8050d261eca4f2c7391909274605c8c1a936b2a1455781c3099210ec0a144b584d612d24d4c88715a60f6465c495581f2078a036c1e103ba18c40368a90928718dc31a889a91ab1bdc2568cd704e9161e06e891883df21f411687de83d7036c053814f974a1e12086cab505f210da083c73b0e720462046c14f085e07dc04682f900c20bfa046c14f187a102c0fc808d06d607ac20a82e50dfe1dba046c14f020e30f40fd83e503f2029421383d308160234030810c83d331dc3b18cc4821b22941b886d10fa6161c17687650829023603088a503d2023408682e10b0e07bc145870316c9023620a872b0dfe328c0468b5c90cf018436d44938926138a3c6c10d00151ae6247867c8b0f036c55d8118891f1c643c244498bea166c336443386da1aec2c087dc88271c7c3bf42858e5a1c343bf42838fe6104c3ff861110f9053e0a782ff08920be20a7c40b029e225416e8cea83431e84428414f83f2041c0fa80a503ee07ec0a7806b0342255407e80550b4a237c4e7866d0bea14a45cb862f03cf14e402588b681fb049401580fd00aa051446a41a18816223421b8061113e0a0c40d81a0829f053c0f3828503f21dbc0fb434388fa002a0f3c14f081607ec0f381f9020e07d405281f707760b7440d881f06862fe435c8765076f018c369434381b60464092863311be07c64e78b96829f102c0fc81fb029e0b7444f8437111a07dc4aa811910ce2fe20f4c2e505ce036c3958ba6829f041c145867f0e06053c219885510a20d0c0b9c55d0f61053e0fc81f700c2102c21b888d020e0a2c38286ff03f6079c0fc81f5014a07dc0a78325114a105462880db1575053e3c6800b063e08844aa8119029e19340f885110b0e05ca0a7c7ad029e0d420f3c1f9020e07dc20581fb03ce07a41db875b12862fe420a808d0cfe1a043828449113e32dc0d389550a1a123c28849558c661ce46514943881607ec1db875b03f207dc16e889f086e219c446488b8da61d92433c06310cd208e025805515290ede0f381f903ee102c0fd83b705ca2fe44118437112a223403182dd10cf1cac32f8ca30c662a22411c1f9089209821a7c72b194502360468954820f041c16ec1f700c207e2083c10705e60f8c20582dd069e09dc13c889f001610dc11e878d111a0bb43b28789843e099a1a7c2dd05e60f8c20582e517f2229411f823d00161afc34186fb14d20d3a35fc21f05690b7617983e3043a0ad4205821d0f12203c45287d1003a0f8c13b8ad905ba0c9434187ab0d7d203e17982af05c91e2617983e30579041e1f18113021a002c08387888fa308fc17982670d5a2f323c4c21d05e60af415a82db055d041e22481068eb70e4444a84368d7f337444f8b1c85ef036c3b6841483970bdc01c86d90d7e24a456c82b9056a072c00f80d48eb3013454a4723980a2d421b1c23106c5017e2ab85bc8073017c01c83128dbb026c0c981c0821f045408746538bde156e31c89e48073194c02f8039062514962a98339134d00e64da8038892b1f3c341447f8c4e17ac332446587da22121c7c5af0ea618421b0c79314d900e602f8039060108a62af861e819b176c066413d812a22dc65986690cda189c2cc8538819b177c54640398a4a04f401c805f1122033458b87891252205c3ac838e819b29cc02f831306c20c3c09e88910616149401c878912521b2c0668228871f1504211822d96ca160443e422981da21944a1414784620962066c6250c6a103c0668b65104a208c38084e309c2156c22a861f0a8208b411487d9064a01840a34361827a226c01c836115b624a209ec05f027a0c0207bc0f704660b521b3c13915ae24644078b50827b017c09e8312867f084c12c4257827204dc59c89590a72129454a413d936a149412b813d01da1d2c319803900be0c2c1878061067e138c24c84ef134a238c5de8124867f179430d8669014a309a12bc05f12fa29cc02f897d0a4a04f4076874b0c66) (ReplayFast.packedGroup 6 0x11b647588b7032607040de83c50285119e3158668862306545af40fb8066119c4be84670066158c233803300ca1224448846d11362a84188812b006600e405385f90b86128433289cd1102148440b85250fda1ed407d887c8a4b272c5428039014e1e3c42883bd04ca0ce40e14521807217e401984a10cca273444089d5168e272c557812b072a2244236889b1542119c18880a70fde1fc43ca8265077a20f421b810d09a20fb407481e503c600b42ba8b8289432244236889b0b861b8c2448aa108ce0c4409580330072029c2fc86250c5618c42508c2f139a22042ce8abf0fde1fc44d78795153a09943df83c31531128644880fb0ef1122601c85f917fd11b62338033007214b43664467912200cc01c80a70bf2119c3a7851d0c6a2d143324467806600e405385f917fe0b1a188c0390bf219b41b98891025600cc01c80a70bf2272c4ea8a8511c60b1c1888ab50eba10dc55083bd03860cac5d5826486232a5c01942c7952e0c02132c9cb150a00e405381c1032e064c28e8065058e066e0538059009e10440a288e5131a12b44da412b841600ca07dca97156903d6413813902fa077c0f2819707ea256a042c2b5057a21440428bd2813b10341928bfd07fd00ce01c87210a4a04ac10080fb0066224c04e82050b4a11b44e6888101ea0d4c3dd83f9187a21b4403848881eb00e418987210256080401988930336081429285a508da03d402e89cb150a17e413283bd0386070409c80531715099601c83130e4204ac10080331126066c04e82050a4a169423680f500ba273444089cf139603ec2fc831104ca122440387f10f1e21642eb861d0a86119c2908aa10e561d7c1fd886e88cf22043c388bf155e00e402985b30e4a1c4c5b484670ba2246a244c5a505f90996449826505fb2f1442842659126201c3f8878f19aa175c13283b90e0620b2132c89306260ae415a806704ca0c4c21b812f07da2a84395886e8337024c05883e3057a0ae40b983b90e062954416834d0d362f5a0b9c85110aa0d3434d817281eb00e429287210256080410285a508da27344408033112617e4189852b15422b0449486cb0eae1e3c43a86fb01f221441fd83bd07c602c4483409d840a00e42928721025608041b9809d08da272c5428033112617e41898379070203d41f683fb086e0bf41de83e30a5602c44b68053161103d6390837f07020de401c85250402027423689d5168e00cc449819b02f604dc0f081e5171603cc07a852105f9066e390837906fe14940958201007217e407d8033013a11b44e58a8513aa2d1c0cd831d12e225644498489094207940158aa7171512860cb837f06f211b44e58a850bf2057c0ad8b8b135e111c0568555090e1e3c3f283bd10a2201c4364489837e06f405883cc83370dcc4498313073606541f981e102f606fc0de83bd077e0e7c049843710de0af415c874515b233ba019c7210a4a04ac10080fb007217e41888033013a11b44e589d5139a2a145a38881040a0de41bf819b0e1e2ce40ca83f307860ed60df817b03c1066e01c8aef06f20dfc1c0874907862ce436c819b107e1e4433e82c78dc6170a0cdc3c31016202441a867d087a2f8409d85ce81f72bc424440338e421494188812b040200cc04ec5a5040900ce01c85f908da272c4ea89c9139a2bd45a38881157e2bbc54284a1076a1fc446b80390f2a1e4c5b987ef0f76066c59c81950ace0f0c0e081e103c60b1c04e803301f5128657780390e1e19f4404883f0f26128462a8538894312842ad43b587f20fcc59c83c90f2a210443087ea83371e443c9885d0f722bc439f8b69076a253c0cd896e8e932d6c4218a2710891d16395874b0e8904ae01c8ba502560814448831319b21d242908721166e168429283110cca27544e789cd168e22fc029889106262cdc01c806700ba2a0c2e186e30402119c48f8437070a227c41281ee923f0fb44aa8ab482570814448831319b21d242908721166e1684292831100720ef448f8665139627544e789cd150a2d1c45f805304021074097812b00ce01742e186e31466119e0c98197152a246454e843d0916119c56b89ad0f2e258a519c1c1037e02c40bc89c301f2077a4a1c37f06f2060c55d491f8bee17e41f247498626336a3a3c0670409149618986370c6a250c448874486230c441024489807217e45974471908a14940e1446d8bf2199a188c721062600e42d28311112622442fb86370cce27244e6888108e22bc43db846d0e5629443af446d8a422bc43db87e70fde1e543c9838106f2170c36c846d148221a4436874707da042c64f82eb0e0a1222236c15f08da25a2188c313062218d44a187458a422a82188c721062200e42fb83130e8a2cdc61789cf117e26842d287490d421a9c3de848b00ce014c48f8a330a411d263908311007217dc1898745166e30bc4e788bf1342272c54289c90b4a296c1b9838106fe0de448f852108d2014c245805d030605fc4b48a330e9204341de8abb040128ce27884eb01e22db23a2c0390bee169431b87b70cce27244e6888108e21fbc2908381164d11c657887b70c6e16943a286c110d20fe41f9880b173a11bc5b043118e421694189847107c628cc31a83110e8a1edc5cb89c9139a2bc44408a8b0d810c46189872108e20f8c51986350b4a296459b8aa510a221543c785e50cca))) (q (q (ReplayFast.packedGroup 6 0x29416f809300c201942898c7b0b5a11e43288507023614b20a0c0950142029c01c84410916156c052809301d61ce439e8061111a0f8c0a082f303960e1c21b448b814e029424588870aea019424580a505be2f24443822d15a210322cec66b0cd21634659448b814e0b7c01c809309161ce439d806513a6144c63d84e108f211542c9c50b14de2a02245c0a7007211040508095091603ac02688b70f0612dc6428a07036232cc5a3857103bd122e05380390882024c0328a7b0bca321216fc0a7014a0254050803908821cac24585870ab6019464280390126179453d889507c60b7c42a86fb0ee90b7e1f182f305bd122e39580a70072110424585878bf63212245c0950142029c01c84410e56156c245456781d603a43b6455b896e32142c78cb3009a22da245c0a5111a029c03285750ad21d4c36787690ece03a405280a7012a028422080650e5600e4030804d0b720e640018a9511da260c2ad825504a608c411a856716ce122c4d28b47104e25640b3880503be1e3c00a81af067515d61f188e919aa21543d18c968acf281c4fd8a05168e266c57a84f108ea15b42b986650362077a2adc145126a00e42ad8b67140e27ec5a388c31336209c16884ef0ac71bdc139455b828a24d42ad89a5091713c424584ee8ab72d1c461882705a21bac139448b8dd2334429b8411000627bc4c187290cee11d2220c0a70142025404986350c6e11043b3848b00ca144c22984e1095e13dc0308a10891718d431b87670da600e43958631091616843c18a0515ea013c67c448b8c6a18dc23bc6d10ecd1106318862b014e028405280950126052c2b18093014e02940a586370c6218ac31a803901420254032804f000622dc54a89830a7232cc33689cf15f211dc2ad80390cda273c45f8af909161e0c2208cbd05e218dc55a856688ef11dc35187828adf1a2c53645678c6e189410589c48ac7165c4d6804f1231156e01c8c2f0b42273c4e68af9117e220453b804f0f0a1044001868912f6283c2278b42860f103420e830683930bcc665414b8c6e18d43128169095e12cc25881c913da197c08d852d08fa11e423d800b0a82052c341452d8a26143c24b811714f1072631a862502d212c40e4806118f9072631a847b0d06018436941698a26141c23e847909c231ec27184550392002a08dc039095e12cc2588ac3023611f423c847b0016150436f814b8296089a08dc4b3095e27b425885130a1e26f424b811b0a82114c0b486830faa1622183c303161505062078ab50e7a18d455a840d064e103c1f68783096e32140d48a070b1e08c41198b4703fa0c1c659413f838607040cb8193032a26b40a0813f16a222cc1fa82d48a571ce431f84f08a4b154400c89a68a431c34397877e89db1c64276451d8d661b8205ac469016912de500866a894703142938c0088e318dc31a876c8687143428784b70685116623c854087af002423e8bea844f11641138026819b177c066887b0fbd0c065f8850e83970f5c60a403589d613bc01a847482cb09dc192416394d22fa20b0c3a3102500ce0198903013a07f207dc7d30ea618344d4409d82c2027429a847102ca03ec31b80330072029c2fc80e901c6037407583010cd222dc3af851d139627346728aa1155e22042cc889312521e4c37187e717b21edc38784cc813b11c407d8637006600e405385f9013a058407480eb060219a43af851d13962a84542889303860f2c1de81ca82c303ec31b80330072029c095c5f9185102760b280fb0c6e04ac019809d0946050e0a188b50942239c24481e503c6064c0ca8ac502c60582251c0fb0c6e00e42fc88c489430fe45ae448981c6161a04ec165013a03ec31b80330072029c2fc833106720cac24486691396273454288810382064c0cb804d12321fa43f8856f135912265398471813a019401941618286269c47288e7032e25441fc81e103c605842c3419b838206f41988ac482cb027402b8032813b00cc36c809d00b2059204ec0390066029c04e80fb0c6e03746154165807200cc2fc80a70256027407d86370cd2272c5428aaf0db2013c2e186e3116e264c0b281c1037a0f245628c330a6a10ec25684c882cb00cc01c80a70bf203ec31b809d0cd21b6402788b70256272c5578aef0dae170c37185a1139a22044e48197053a059438787b70fce20f43ca8c33033505960cb88b7132613442668b0f15aa12b45c581650b250d2e53082790569047e08f8470861f0d2c0ab42c784fe0eea132c65d0bc5027636b8893061e03ec31b812b006600e405385f90cd2272c4ea89cd150a238c4408b4f0db2170c1638aa10a5a02741de826503860ce44d9409d806600e42fc80a701f618dc33489cb150a0c3c09583951126170c4ea88e30db21b8c1638aa10a5a12242508311169e273c45f843712ee0fb404e832709461edc3dc87bb1672261c33e843d14d5128e4e6888113922bc43f3886d100e1492250c3e3086e29a44bb83ff0649122601c80a7152d0b1e54b887481f703ec1638b4f0dad11b62e9861c861701f446a42c7858e1b54019430791ea059c59c819503b90b1e01980fb0b422244163874f0a3a03ac01c80a70bf2049446f89cf18210b1e07d85990b1e04ac0198039014e17e41858301058e03a446d88d9150a013402b846d0a72065c0e081bd078a226413684a3060d) (ReplayFast.packedGroup 6 0x298211bc02d00fe08da0e7c1cf02b622bc2f78ba0846f081c03186da806f024c05380a5005a01fc01c80a1012a1a6420f82bf046e00dc36d42378e760fec074863f13be06a40178a0713f605145a388c3133624d44138562806f024c05280a7005a046c03f8039012a0284131841f057e1cec1fd86990a4603a41038c5b16b21794307856908f231f436985a90e2a1c2401b87930276167c21484390aaa259c4a38a3b19d20b4c16a8273126a26c411b8144806f00e438487150e760fec34d88c30bbe0b5401b88af088218e45218b728d37288c5258b730c7226bc5b8892110d6085c418880d18ca0de43f445df87f62d1c46181e503ba0b4c31c819516d516a601680a70126029408d807f012a0284131869918b6183c2b485e5083e081c01c82bf0e761df44fe8aef0096022c03d8440857f1a6436d83030f4e103429183030f4e1a6c15f86430cde191c45142bf82360afc2d487d70d6a298419286f116c916a62918aeb0b52183c27188a30bbe191a2d4c82f10fe1bc215fc523007216a415f86fb0dfe1bf457582b909c629843ec860e8b532d345b285a90c1e1f6453083250de30ee415c45a98a4619d427188a30c8e16a4066469b8a46316c5ac869a8ddb21c416281e48dd7012c48c46c78a46316c5ac860f08f231f4314c6ff0cbd10a635684e109621a0a20fc41f014e00e40168bbb0f15107e0538039005a1e2c39d83fb01d20294049807f0606281c46182d304d20ae42148093014e0294016807f012a028413186990f160fec5038b4701d200e439d88c305aa08bc10382d304d227fc44089fb133627f43b585230606046c32f86c70572298420f86eb0c7e1ddc5be86288dd70d4c3718aef155612c42f2860f09c215a421c86eb02b2056c1b884410f6a30ea375c1dd03ca065c0ca8b9d1532217a374c21d04cd1b5e4708a0513bd09463e98aeb169a1bec308411b8c261f6c1f1825102351b5602888b68d9b115426f4441828a22dc4c684410a711b2e399878288c3115424b44418952194a159c2f304ee0aca03fc02d00fd098e01682630096081a08dc44108c2046a34dc60f08f2188e63e82ad8da61d9a131c02d040e02540508a950126029c052802d077a0ab408d84bd0786051449a81af02ba188c07483f503ba245c13e869b0462098a34dc2cd05aa1bc4139456381d21cf45e7856305a5188e04980a5077a0ab417982b8855b024c05380a5005a02540508a950c4606bc1de8461097a0ab434cc063040d0ab6134869b064a09dc1d980e907ea0ab415e869906050ab61fa82690072083415686cb06e61b341ca8231059a322412c46cd87ea148c01c815d03ba245c13e82d30e561cf404346cb87ea10dc3c582070e7605741698cf703b91a6e03f86888d3308c4166894d118207740ae82068d130c0c3d344618c261f6c66a885507720c941a687ad0f560af41798bd3000e023c27184e508c2148a311c3bd06a612f430987db0882094666a885502362f4c003808f09c61394291869916c5046e3ed861310aa335415c82bb06060944003802509ca228c2ef8701023511061798441057112f61e183c912b1110656c8279063e2fa417983230c261f6c3ad82bd19aa25dc34d82510f62009429e84e51146046e25e8514805b188c07480a700720294016811b0882024c18183e30f4e0ae41348689081a22341058395086d1a2639d83fb05a625344608af503c606c4640465d84360f9c15e4623814e024c052811b005a16ca2e1c2670cbe27dc10e821f034e002c3578cc68b670bc41f1839c805b1104053802d00721c5416fc5fb15f900b60538039088217ec33489cf15f227545a389cb15de028404a82df01d2209c2d987810e7632f43988737152a22c40168a2b03be065c0d78815108516ce04980a7012a028401c844105be03a42fd866913aa16cc5a3882713962bbc38485c30e761cf465e8737152a22c4027804b005a28ac28981df03ca27ac0cb81af07ea26fc40a8b510c46274a2e1c587007116ce01c85fb0e56321216fc0a7007211042fd82df190901ee384807a8b5b333c62443a18e121dea16fc11b014a0bc405384410bf619a44ea8b4713962bbc049872b05be2ad42d980db0f4e178c44485c3113e0c9434f83a10fae25cc66389ab038e0ef42d645e385e208f44528a61038d170e178872b183e222456c889f0f121a0a1d0cab5179a08fc444832506a61f5c1b8815903be07941d083fc8b670bc44e1435983c60d640ef45ad8dca1bb216fc0a70072028404a872d0e6619f445b80a700721ce439584410236029404982de85b7087413382db056d0b7e07182f10bf619a44ea8b47009e00b4025851303ca0fb43d389eb0475046e22080a700720284052809501260b7c08d85fb0b0e19a44e78af90ab616b402688b7048e1cb4399867c848f0bcc01c855b156a019403087850dca19f434f87350a2627ac0aa82eb082a091c25784b3096209dc126800b105627b41b68455110a13d424b45ad8eb232f22adc7150f09122e4478ab505e610dc1de8a610fa621f440288070f1e21020a0c753073216bc40287a10f4a10341168b4d102e206c2c18ac3064a14741b8411b814e029416f80390882028404a80930916156c0a0811b0e76019463d83e305e6072c15e8061070e14ec28985ad08f2125c2968455061e2bca08dc141014e)) (q (ReplayFast.packedGroup 6 0x23844e78a0502ce0c0c2b586250bd20f8c2e7894b086d17a62fd86688ad700cc2f484670bf619b4334856b18b21b6c3c287830dc6165c38a87371315059e1038033152e238450288db15de24ec54281fd02ce17a419bc71d07960cdc39b87808bd3223c2db83950baa1e943d1840d0a8209443a9832518b2207c57545d5911e20143e98c59187a2dd20b3c20701d216dc0fe862502ce21942e745b78b5e16da0b3c20703fa00cc074862510ca2a5c4708a0511b2266c45688db150a223c3d287a3081a15042b486510e7a316436d84f1179e1dfc290881708d611a438c871f045a2a7437f899111e617541a9816703be301c0c984aa8bab0e5461e832510aa0eec2f2819115e604d40de45cf911e0e5440285318fa621cc288cc3d10a1121640c858b151a1f3c3fa88530bca175447486650a6218d4242404582ea011401e85108b3f17745b24563935e1e1438c8cbd0f0515562c786310cd5119e2f484668a931acc1274533877a0f842fd88831901132e26582668a2f1dec39582e68a1329a432f44cb85b20ad2254c0330f5d117625985130a6629ba225c63711be23844e78a05190219ac3c185eb0bea163c399898a888317d45b8442d896214cc2854429841a099a213c73315390ede24b869508c50eae39c878086d314242a0435f899613342a4844c86bb151c0de4069805e00cc1ae842d00d10d7603480e70d310d562ff813b03790cee301872710850afe1e282aa83ff153c2a287e680d301a4073802f075504ae54782a081cf00b4017803901d218dc0954069805e00cc0734031806201a2073c1ff005e039a14ec71b09990a3e3dc863d10e1098e30085ce846f1c643be41e78efa2be450f402f805e03a411b88e103ce049211bca051775079e016820283af04ec09c895a839f0da457141b18f022b4c2684071832e18e40f1402f8e7601c40178bcb00f303a4007812480e318dc39d83fb01d201c4169894d11c22304092806f17b501c6038807916760492017c0e907f61cec31b81b1039e00bc119800311da1e0c25b8a07168e01840f2857102cd06c639d83fb01d206a2017c6370e760fec07481b1039e00bc1aa41cf86be0d7437641b18d521e0c4388af113f505be3688768824719fc34086e080ff1ce403f410388ba12aa034c411118e01a2050c78300710256291808680ff18fc5e740378f061e1438a8cbc805b00b401b820680f717bc30089ae806f028404a81cf006e08dc2ca802d02de1e2c31e87b9014e024c052811b00f62454460888114921fbc1bf841f0942040a03dc03702be00b40b7878b0c7a01ec0d8812280f700dc0af82370b2a00b40b7878b0c7a14dc05380390126029408d8263024600540ca841f031223e447f8aef144201ec14e4037805a05bc3c580a70072024c052811b046e01fc13180a1012a00dc29a86010f2604ec2cf81cf1242075c0ad815d03ce01ec4208845101a1c5420f8959042e233450c829c83cf167c09d8a3d1476243c4b381bf032a2e2c20f833b0d1e0afa0ebc59f0276180402581d7147a243c48089430311075e2cf879300722104422880d0e2a107c15f8a370311073e0258a94806f00dc016816f0f16028404a81e70c72065c0e78a9501c6056c0ef41cf8126029c052802d023605bc3c581e71016065c31c83b7006e08dc13180a1012a048c0ad815d028a26340eb81e307e612840e78795121a28ec42041d79016065c31c803901d60a3c0eb8a4310de1cb439984a9153a25bc5188b228247048c0ef41e7814202540f3441f86f20dfc4ac43b7805a029c04980a50236028404a85ef03cd00de016816f0f16029c04980a5023608dc13180a1012a0edc01b863903cd0a3e577803901d6038c2448441135a17bc03d4037814e0254050826301260294016811b046e0edc0b7803700fe0a3c0f343b792262bbc5a380390c021e4c09d859f0116259438a82bf80c6012c488844a851f2304524891315de1e2c01c811b0bc60c0c2f7865300f62c8c3d38be9076e00e4395873905ce018c363416f814e00e404980a5005a046c11b807f006e178c18182630142025410382bf0ac61b8c3408ad917a20adc5308427083a0d4c17282e70e562a2437e863f02de14ec2b4841f0502148c27185e5051e10a448b88c1134229245e783b78096334a147c093014e00b4052811b00fe00dc2b18ad90606178c5e8841d05ce1bf420f8439046e081c04a80a104c60afc3408a61084e0b940b78569151218fc39580db06a60adc10686e300720edc38a828f0a6a065c0f181df07e6056c0e78a95121212843ca837f02722322147c63f00720a3c30087930276167c2aa899d0a5616b45e7441f89c219cc272428f915e2dc40ef819518c905be1478371198e05ba1dbc093014e025405280a1005a098c08d807f006e08dc15f856315b20c0c2f18bd1083a0b9c544863f0e560b9406d8a6106a6109c3408207083e022c28b88af03be06c44228b9b0f2a15a45c5828f00520eda20fc41f0071158e04980a500fe00dc1818563113e109c60a45df968e0a222d4c15b03c9158e05280a7005a01fc01b85e3040e0c0c52644298e2a22ea20fca3915f21e021dbc16f06e10afe2f1830302362ad41db8769057e22241738643113e2b645a6810d181e1a0a1dbc3b7040d0afe55a83030ed22224173889f15b20434341882b188e) (ReplayFast.packedGroup 6 0x273c50284670aaa19b42cc8031935e00da008c011072a0c0c3e88267114a298411e803104f22b64060800b0d0605243498b1c80630e541818267114a298415a40118606081c019839504362fa40088681047e1ab411d82e7111209e42e183248023086c5f4821f060607f410380590bf6001401983950d062b6412e81a705ca0b9c06d87690eca228464084371396273c1de8533150a26840e0852b0326004401840c184ee1b24192405980b20f8c18181fd040e0e5408f85e50bf2058c034888d086e2154206821b0d120ad40608bd282c7016410381fd023e17e41f1830300660e540a185e3038e32ac1ce8267055e086c5f78be9022e2ae4027411f80b20f8c1038033072a047c0a18c81139627544e78aaf11c62eac09280db01ba038c57c816302ce086c10f81758eca08ea0b3c30304ce22942f1823d0dde1e143c187170e660d2c20341638606055e5f4821b0995050e446810c823f01641f18303072a03a40348a97111a236421b8b0507da103410d8267045e047a02cc207006600140fe805905f22a5c46f88e1139e28142aa80830cd219b431585990ac5020e2fa85eb0ac5020633e87bb167101661038033000a07f402c808111b6237c470893b139e28142aa87850f061c3438c872b01061cdc45881430c56158c2fa8286828719ac33485990bd626b2069c5e511d230bc23c8c7c810722341ca8cb7021a307c1de826908520a82040c395152e2eac0928ab5196e0bda02cc069008a2eac09280db01ba038c0408083139e2be414287850f061c7c39587330cfa22dc00680590a26197c22e80d3178d020e0348c81152617e42d085130cbe2a24216408180d21a1438c87650f0a281457a8c81152617e42d08513085a197a022c8e1140a0a140228784809f2eac09287651819011638c844a800b081c01981fd0102013c04080450a7e081c0198395111e050c40c8005021a2a5c46f88e1139e281404187a510a617942e985d50b1606342dc86650446121431a87668107223c2068083003f206400f8b648107206429f872b17ee104c474401f8ba62152002c04502862064002888f040e00cc040853d072a10ac20e83df187a020c3e988e10da221f45758c95140a1da42e985db0db6099c0908b67050214bc00f871f09bd050e002888f040e00cc040804503fa0e5459f864b016a0be455a810d0eda0cf42cf40b5952e236c4708a8512762bbc5028336808710ac19e4005911e081c04080450a7e07f41ca8005063e010c17c8ab5021a08f465b834702ea2cfc325876d169a1fec0c74043800a0c7c4478081008a081c01981fd152e236c4708a8512762bbc5028043066e1e942884043900e20642fd871d003b0f2c4214005911e081c0198081008a07f41ca840d0106236446f88e1160a273c502801d021a03a400288190bba1c745a04005800a18942e985e910a90016117853d15d62d943e787d30e56093c19282d1000a010c13481570776063c2ec858b14fa2fda041ca9717561db4325859e803b103444782070066020402281fd072a007461e83250bd22cfc1d8862508ee2d9200ec53d064622943e9836b07d62a5c40c8c9511c221f45758a050ba6213c3ff86db16ce14bc0c7871f158e00740ab4081808a14f410381fd072a0c0c040888f016a03a454b88d911be2c144e780830286103421b8a6107c61f4c2fd8b910f65050e117888f06060e541ed821b086e0fb408fcb2105990026002800901a9020e181853d072a0ac4447840d086e298404183e2816b223c1ca8ab5023e043453083db114a020e3e9837103161eca040cc5900d2047c1038637008a16fc019839502862fa404083bd14c202d4452818b0ff60dc2040c069008a050c5f48ad9040e07f408f83030a7a0e5421b8bd1056a007c0ab8081001608f440788030349020656c80c109720204041862105d61bec1328a88828701a41ed8a68823f0c0c1ca889502c501161ca804500d20be408f88950286058e1f1843717d229a462c4143840e00cc02281fd009f1b6c31b804f00b2050c06e812511be273c6408a930bea17ac2c68c748287316436d86e300b222dc54a859d139e2be43c287830e32109a08fcc5903fa01140348143077a0f2c0b1804500d207f40a183cb077a29a40fe8207006601140348143077a0f2c08f86370bd2273c57c82f902ce2d0411d416795b2273c57c8517047a0ad410e800b01022f4208fc2f9072a10dc56c871b023e071c5ea85e3007e068c17287f90df6331c1638324828719fc10381fd0066011431b85e9139e2be44ea8b4713962bbc54285fb00d20be42db83951712070c09a80b502ce2fa40f48ad902861c6c0e385e3034a0b920a1c8450aa60ce4008814283d317a44e5893b10ca1c7459f82a701b61d945cc41678f0a047e38e8a68816b1b8c10381fd0bd2273c4d089cb15de2a142fd82f9072a10bc20e811f100a1e3c1a486db108a1ecc38a871d0e36150c56c85e305ca0b9c06d872b151202d4278411f8bf6070c09a868102ce29843ee871d0ad2004408f4167872a0dbc0c740458b6e081c01981fd072a223c0b382f9156a04341de81e918b21d8c2b586250c6a09445b28b4d0e020ec43a98045064a0d1c0c7456b8bd2272c49d8aef0bf619fc3b1848b10ca1c7406d82a704d233320f4cab503d1059e44785b7040e07f41ca8a9711be))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c3b2872b040a00e427184e107d62d6421c845508a204cc2a0864d0ad2160c0e2800b00520124117825f04920d4c10083fb0a8215a42f2861f061210ac21a88510f1e129c09c8137171612d4167894d11822bd40f0817d0ccd129e2488197032612742cd89631751127620989ac89230fec24881e103c603bc23b81810ccd07161fd85e500d602440c881c5061211dc3338185092206040f044919226245c542848595f211743be4477939627544e789c9150a2d1c57c8af103c21df4437815d02b611741b3c13706cd11760df829f03790a5628c847d091a12446508406846f16fc29e86ad0d061bec25886e30ece1d9439582050a3200e427184dd0126328406480c7087212340148c711592189432683fb085a0ea436d85a50ac20c3421788570f1e1ec41a28327045e1104438844b127a27fc4a489cd0efa08dc167829509cd112e2d28881089617d409d896288972dc45f082370e3227f449d8c02888329145238a4911022be457a87e7046e110433343a980721cac28c86ad0d0612c427180930192031c65080290eca1d9c5648625085a137421c86fb0dc61b7c1d4442d8bf61c743be89fd140a2a1457a88ef0b22199a1d4c0390052225442a884f077a30f43c7835318c60ea42cd8591135e26b454e898f046a129c214ccbf0827016c48c43a987f600a41d48905150a2c1457889cb10de199c20985f5045e297421443a980520ea4243815902be01244d6822f131e129c65f805b115d0ea624383fb085223dc4e486670752292c5a381e1035a062402d837b17150ea61fd886f10e2109c5148813075206ec0f08137122e09f42098271116510a64568af103c221bc4388195102628a4213c9610f8626c2209c2cf05aa09ac03a88131452016c0a2440789c213dc24b436988a2134c1b44361953a22c44d78a1306c1100e1e589fd140a2bbc57a808b0d1a199c5318a9c87d712bc6368ae887a326f4287850b060227b42a085830072274c259800b08fa012424b86b308a61b7a1d8c6250c6a1d9c546439d908e21f21b7c5f906dd0e56182813286df18dc642434b88fa11e46508c7a86932ca45ca43398c6e1cec25b43378c6a19944e589cf150a26840e084f109de064c2d643358dee09b4255432f8a761ecc3da87530c6e0fec39d887085ef17ec57d42cd8be626b2165c71d0e36032415c42c98f022bb42f442c78c6e12da161c0f909dd0abe118823519c103de3cf89af1419006600c83350d1e1aaa04ec0f90c6a02c42fc80f707de027438f873d0562266c277849b05860abc0e1890b150a265c4e584d10a8a1992157c5470aa22aca07bc0330bf202c431a80f9186e064c0cb81950e3e1cf407b823105aa251c4a68a85155e23040e184d103ca154415740f78e7a1c7c1588b0501ee2a3c56d42c381f218d405885f907ea027438f873d0562266c27882c30ada11bc3328b7f16a90b0e29c8b39041e2b6a158c9fb16cd0abe05885f9128e2534542893b15ea070c332857102fa14e44758bad013a1c7c15542a5893a1d0c2774287950a24ec4688cec846708cc168423b854228fc16841e9902e1d8443e41c7988a0b9a0c6c88703d2071c40b818d10a20f4c61e839108120a1c40241c783d2221c0e3823b187a1024143884f103216dc561806718b10a761f7895c850f23a4425857915d508ee0e3888704761b44305828715850a2e105808c838f071c561423b8d0608ec36242239036100c429822315d508ee34181e9110e2b0c356823b10320a1e03385b6850309b404d8193114e242c0de4279846208cc16582c30592324414488c1128109963c28aed0cd508ee5468853044715e447442199036100c43e41c783d200e444381c7100a0e44091881b07a6100c0d0887d0d5a1a0a0f4c8870fa61d4c61e8b16838f221c1cb88050ea63164474818c834b1cac3c18a0515ea2ccc42c418d902e213a0bbc53f0a7a05da0c5cb290cd505d6359826682df126425780a70c060a720b3c54904cd058e0538124802727544e788e315f20a14365848f153a004c0b180a5009607f20b1c01301461d52009c013024a00140a4c02b01ba015c54a401380d20184009411198fa143423e80bf0221050e2e085cd03790166603870703bd005e10d821f17d205d2009c005002e016438e84670026320454985f30b2226b44e080c1824a0154244401385f2001455a8013111e33ac1058acd07a222943e9816f01132ad4044887c80272ad4002801700b20be45cb8bb90b4a004c31284710cda308464f85e5017e018c63e851308f611e406087df110a044428682eb096612c461a41118a26044427c86cd0015022655a8c1f082a0224381828a8183144c55a82f9114a105427c815480b301641cb889f187e2e5c201881b111a189456f405980b230fc5c68a9280b3050c10583e4802f2754471812501c603740028055116e018c07580db139e2be417c87850e3a1c3438c871f0cfa144c00b83df187a2fa4452838504ce1a5c02740178f061cac3998ab5111a050c274820b0c2e31fa008c2a5054e0cbc10c4005840e07f4019800500b217ec01b80110e3a0f2c00989cb13aa2a1449d8aef11c607040e182ab011604940c98335002e038c562401387961c742fd84670bd215543368599135a0304092848903a6004c0e0811f957a0aaa060c71d138100de54b88df11c2) (q (ReplayFast.packedGroup 6 0x32f20d1c71d0e1a1c64446867d153a213c40381a300b6084445b813901de09b40c9818911f619820f3c667139627545428901038225b40f3405f851a0004102851900720ea406d8109190e042c00684550946021c27085e5093212bc25884fd09f2274c32f8683092e169434f86af00be15a4135870d0e32216c4588a9d01fe26b409d828684d7081422a8519092e017c2b485570b4a00e432f83810bca003400083b3040209ec30f80ff064e0f7c4468a8d169a201c41483ed084209ac1068213004e054465e8135050f0a040288a9484d716941c082870efa27f450389ff127624cc44082a304b21fbc13582ae850f16941c083eb11fa245c50f87f10fde092c0ae82310312077412c8051002a0a1c49543eb927e24bc62582a2851b000410285190072032418483a901b6042464381010216115425184e1095e12c427e84f913a61a0c24b8557051a021a13dc201081a187c13d43b3950e1cec5948666851b17942d282010c3e0f8c15c826984d20a345e983b314a62a1c1fd873b160e199a1d4c519026509e6285848d09c1085610982a2842326bc0af83a8836f016c0db877d13fa281c49d8933054609640288231096906de13c8259125624c449d88ff042a0aac45781b70311047e10880ab023e25b21d4c4b517162a54077809b08250b3e0f081ab03110a561f683fb04f722345a6424b8e761cc43e68a0f12be1e5c4d542238702062447e88f711fe2be44568a210efa07743f8873b07da0fbc1fa8b4d1532223207fc62b0bd6065c33380ff13aa0fec5a3807083cf064c5c588af034b04e40c440ff8bd6199c4e589d50ba22d1c403846503c5000628c8001190e13fc062845509c10006356872b040a146401c80010d0a19fc34a86970d9e1a4c3698295034a0b3c27083eb093213ec099849705fe1dc40fc8201007219c402f857d0af615a42ab858b0bca0e0430f888d0612108c218842b15d6088c4038151064a0d4c1b8822f049600a413d83a9027204ec0f38667139627342e8888101fd079e09d862b03ce026c56b43a9870210a41d481bf037a0f1405582988853199c0e28485139d09ee0cb8193032a2b5c54782d504b209ec3334151864e0d4409a8151001a0a6433389cb13aa273c542890115f206243be815d02b62e2c22e429983aa076422e81bf0efa0efc4fe8a07126606f4149829913720926612825883b324144848b0511f607640c441d583a607540e8824916dd0b3e102851909ae330424b805f0c1d069600086d3034a0b7214ec3bd0796223442c4237911a30f442c41a58072000436785190d2a13742578295158e125c2d88205018e162c36980c9194200a4049849907021a4c33f86850d5a1cac11b81a500721374257849907021cac238876d085a255c212842f10ae201c4168cb107360ee4172822f038a32bc1fc829d027204ec09b84a116722e2c4d78cb30a5225bc4e4429d853a064c0dd81bd078a308a14eca8f04b224c447f8af5031214a4333805b0bea22ba11bc0010d9e146434a84dd095e0a5456384970da6032465080c701261264349867f0d0a081401c85b10b1600a41c086ad0e560bfc0d2c771034a15042a181e7085a22344278859100e0ef461e81a306a608dc0af82cf046a0a740c488f9150a24ec0dd8b5503261c3402d88b2853b04e409b8b8b096a0a74077841383be229c48b429d896a22cc54a870d12b226dc14e42cf997e104c2148139026e2d445c584b507de257413e82ce8853062447c88fd150a24bc0dd8259032a2a3a11bc039070226bc4d686f9046a10a20f3c039070218c431589af135a28542148231046a2a743e6870d03ce1fba0d2c6ad0ee2162c01483810e5615a42be8049045e32fc11b862b15ae0b541d481bb11de0ef444681a4875324144848b0511f6062402d81d983b2076c5b742d583a607540e882d50493062447f894c846f0e04216888d109e216440383bd03460714243849c838b2424542892d1102272c53f41a3832e17ac633825e82fb174c26d85ab092d000601c817d0192328401480c701261ab434184b10a320a5456486250e56081410481f9085a000426d8cc111d100063b3876503f20fec01c82050e5605f404980c9194200a410480c70d5a1a0c2588519052a2b24312842d0df61b8c11b865b0ad2068c1de83c5077e215442b88950f1e16940e285290492275400080ef0bbd0716220886f10e2204c3dd8b39145d068e0fc86ad0d0612c428c829515921d9c10482370cb615a43b283fb00720814395817d012603246508029018e189421686e303461df44fe89fb150a24ec5788487180621bc12f874083471d9c3b281f907f600e4104817d018e032404986ad0d0612c428c82951592189439582050e32068c4858a47090e21c40e2825f832e17ac0e041c583f208243568683052a1b8c3b3820507522dc436d41a382fa032401c871919421ab434182950962146456481f90ece082411b865b0b06012411785690176031c0d184dd08721d941fd82050e56024c0148625085a1bfc37d86e3127e24bc13e82d5059e03bc14881c50db609042d28561187a10941dd8857064a1e3c1938249088221c4273844b139909260cb85eb08ee14a20e2c0390eca1ab434184b10a322b2431287670e560ea412c81970bd6060c248417d8d5a1a0c2588519052a2b2431286ff0df6) (ReplayFast.packedGroup 6 0x8141868519019204ac0848c870202041410e81b9072e099c0ba8c59049e0db42f08aab07c610bc63788bc837300e434e81b78cfe1a040d341b5811214640da850d0a1e2e0400541b5811214640808a5e835f00e43c287830d0e1cdc65e897f130a113c53541ad8e3a0bda0d1c7a3031905de0238ca081131ab4044415182ee3072084c0c9072902260fc8001040a019c0448151000208242d0830d02110226100820502a2000410480c51942032409680670b421cac01c8783096e02245028637111a2bd433685e518fe04840b8ccbb048230f20acc23504b105460a88208821300e4395851902660b1c0844151840a00042d180390e561e0c25b8a050c6e2bd43b3866d19ce0242095c10b05ea04ca084c519190e049c22f40ff8402031e2fd8c6a81671d9c048c7a1031902262fd871d18d5021e1b485d900d71154229800b0d061bfc048405f861a04ca000c5190002021c02486970d2a19fc000851900be03243f184e1025612bc259800b004e157c2a08479092e15e4287810b06121a7202fc0490d2e1a5433f80010a32017c08484e1095e12cc095800b004e157c2a0847914ae146402486950002017c08484e1095e1a5c259812b0016009c2af854108f2125c2bc850f0216036c2bd8569026a00342f286d30072081436785a507021a140358051152a051465e88d3018e186c42d80b30efa27f44ff8a051276220457a8c050fe2022433340c78a32012434a800100be042427084af0d2e12cc095800b004e157c2a08479092e15e4287810b0d0a00e4035800d040a1b4c36783810b4a014454a8cbd145a036c2bd84990bca1a4c06381530c3e03fc19383470682323c0a883fb07de2042095c0490d2a146427084af0002041423e8171092e2b9428741098a32031465084d7190e2f02063c62500921a54000851909c212cc0638c8713e2002a063c0490d2a146427084af093201ac102862b0c621b4c01c80c715ae18dc312805f0bca1b3c2d283810d2e1a14000800d004e2a542af8a2d0a82187c0a98479064e143c0858cbd053207540ec8811077e06fa063c20500920144369406b80be012434b8695000214640358201018e1894084847d0696328400584e1004e12bc11441098bca1464283850f0932135c06d8c870216009c09a8280818f080404d8193040a017c2f280490d9e169436983810d2a1a1400085190cce272c4ea89cd150a2d1c44086dd037a0c443f883cb078a154c1a588e90f3e125c504857912a2143c06d835881131e4c2d283810c5607b454c405f80921b4c10286cf0b4a0e0434986950d0a000428c84a309ba1f8c6438499095e024c65080c7005211f428784970c4a15e42a0854300be195c14e81090bf605640af812b0fde1ed40d18193011203bc1368412834701243678039040a000434286930da6128c64387e301263284063847d0a32143c34a84dd095e125c2bc85410a86017c32b8159070216940148625053a04240af812b0fde1ef43e087b50bf612640d18089911a022411b41a3853a068c02d8b55152a24ec65e89fd0ef904ae2fd829d0c4a00a450c8a23127624045a3818900b604e40d6888d046e07840ef884f06a621cc04480ef096a0fbc0954089864602220acc3810052189414e81090bd617ec2d28cb3135e283450a81590fde28645118a85168e016c4468237116e213c1918353032621cc0dd813902f22ce40f083ef0111056665985fb053a00a42d283810f6a05642a587f11446230c02d888d046e22dc10c83530f9a2ce4350827101130bfc122808882b316941c0831702721f3402d86a9116e07140c981ba8213169433389cb139a2a14440825f038607043f781e703261f0456b405f8a3201242518c8700021f8c650847d0a1e1a5426e84af092e15e432d81f88093000410285190072017c1de824b0212031465080c9018e321c23e83cb078a0efc043850b0602143c2d284d50962135c31284970cbe1a0c2bc83810d661504024855902b20a7442b865b100e023439d8cb1035e06e46598189167223dc1fb82310f76233a0d7c667076627543868719053624cc12441098496017c1de8001040a146401c81b701b6042464381010216003422a84a3010e13842f285a5093212c427e84f90cbe1a0c0b884970d3e1abc2de80510ad204a413482b904020f141df80ff036a2a1c0d741b587960a5464741af83a20a7c0d781b50136322c11141ed82ba08c44d78223197a0b520e8c62b0b4a0e0402883cb078a0efc4468b4d07da09ac09d81ed050206f454a81d117160624118821084d726b44d7891912b209b40c9815d114e245c0ee41b7800214640998279096206dc341424b80021464125405f8002146402f824b93a6275c65084e108aa1234643850a80bf017c18680390002017c36f81b788f61acc0db421191fa0b54497833f197907b62d2838112122a1447d8881139606243f887ef0cce0574125879703b106de28c8129025a0c04285850f096605c42a085790b06125c0248c4e82e3114451a88a280bf0a3400082050a3200e402f8093018a328405d80c7190e00a423e89d7010e0c04285850f0b4a126426a84b109ae189424b865f0d0615e42de855907021a7c359854317c601240ac81ed02e2196c1a981a316aa016c49e8941127623ec4868af513fa062412f86670efa04e40db82110426))) (q (q (ReplayFast.packedGroup 6 0x281c50288e315ea0c842aa89ac867307dc103803303fa00b400285f50bd606cc2aa89ad06422384502878303ee081c0fe802d000a00cc2f585f5036615544d6832111c2281446e8881135e285450687190e1a22c42fd87330d420a0433181f7040e07f401680050bd617d44d6832111b222b4659897500ae013424488b716f6064c1ac4321824a015c24441b38e321c342fd85f5005a27544e789cd11c62be444081250f06038c06e805706421224123858f14162a7435081b30fcd0cb6146830113da0bda193c5550cd219b4315886286430df4659404591c2281446f89cf008a2c4c6408a930bf2162c2d082f7051b11e423e828c85032d0c0d9c7ef065a1e7a0a4c48f050a1b2c54e81490d96123c14289b1126a22c431b802d024a236c46c88df127622b44e78c81152617ac2fa89ad0ae207940ef83f307f2064c0d9827505022d42123c0e301ba2a52115c22b048d0c7e034802d0066223444785fb006d0c3e3da81e8861b168457d42f78a26118463482df8a2629bc005811707a10b5623e8ca70a2631a215fc5550ac50aee044840c8567114426f42af8e561cf40b442a38c66161a14ec5fb1649006e00d829c853f1b8c32f429d81460aaa0e7c1cf10090a6e37988128533115426e42958fa6193c575428d819e31ea143c5f90e3e2caa140c20f054103b6076873d174d09ee3198739059109e65578aef09a220fc3c8844c84e31c7c2fc8afc84d7126c24f8a90829f029c38d814e84d322cc0a282d1126a09ca12cc71b0691008e01182ba84af1cac39d8b64849f1c9c38e8038849717942fd885483af0c440e081c3032e075a0acc9af01ee285410781590f99036603285b881af06f409d81c10662256a003c0d7000e03620ccc67b0331034e0698648810f021c28641118a260442124c0ef050105064478140848b04ec12b424387fe33ba120c4f30d6d08de2898a2482fb13640be401f910e007a066c53f019908d64438b1884632234596422f8a46191a114c6370761088e1e5833a844303ac2954219912a15d2108c2f9196d07b60168baa83d3223410c41e7879e0aca0edc76d06ed07661798b1083ab1454638402380460c3a0e8c7850f061c6c39e8000838b206c400885083731cd43c1416b902e206440d8ac30d061504192851d0d6205ac2dd887706e105c60c687d302e2213a0dac693100906be0b8888710a5059e10d81668353215442c881d13d1068638b8b8482ef0d9412e82b5075a0f9c192417190a22b441ea8324826f229461e4025826e06840128bc9026e00940b887d3187a05da0b8c171110e2f245464025826e00940d0c7a50f42103407dc767110e2d343bc8494804b03ec44381a9100a00941c8876710360f4c0d041a98fa630f43e787530ffa05dc40b881910361a0c2a083250d2e08dc2af835082ef221c428415198062af418840fb800203ec2c58bae81f704dc44381510f4a1e843b380fb081a2d320a8c3e5110e05442f2885882a3000409b81510e3e05dc0d488190a82206c40b81af110e316440280670b5d06be4ec838a8353221c54681a10ecd05de44387530fa6150430683d91032214a0a8c8870c320f9442c4137840a0544033813702e31b3c3b341518c9619442a087a3110e0e5c1868151100a2b9c62c881703d210744294151910e21e43e98cb4826f194432585410f46081444380670b5614c4012411f823e13b42264121878a04e40e1410587ea0dd40ae836281ff083c15f4025910e08641c888048003009400040d380721894328864b0a82068c05dc71d05bd02263d2818c808f22c45098a6c804b1d1c01240438ca2192c4f4818c804b0804104830d0112000428c80390372010c012810b155a011c05d81b717c5009601c8043000206e410285a303f20ce4069888d0049034e01c800103f2081438e815101fd00960828039000208140fc85a3008606e419c80890a32048465187830c4a281457a80d3004904860828039000208140fc85a3008606e419c85190e621cdc0a8871911622a74509898502e22e5c4e589cf139a2a1457c88bf110200942f288e90ad229b40ba81af032e04dc22e4025861a31fc1338121004a03144514175942629ac536854f135905c650985a30c6218ac4d68449139e273445f888114d6153c53641518e6e168c19c82650f0a18c431589ff140a26244408af50892257c4d78983141e32f42b78a6a820b00e4000820503f2168c02181b906720c340a887310e6e05c4446810482e31c742fd82650f0a18ac20141058072000410281f90b460ce418681050ca223a463f81751942090c0b841758a32017c27e84e2820b0c340448177190e04140d2824f0d76086444f8325044205d20d2c36506da2d320bbc0890a3205da0a8c22f007200042d180890a32328c3c186250c6218ac5038a0512022bd43368449196626bc0a881a901b605de09981770a1d05461fa83ef03b62ce420f81a48087010c62c40478a322ab411e8ca080870e5c0dc81f9040a0c3404480010a3219fc34084b1038a03146508127036a142c023848104ce2fb45018321063e010c0e88415199610940a88a6483a3168c01c81d1086e106c0c6871d13c1074619c888e838b12c40dc8001040a07e401c830d0a32017c5568c87020a306434083970b46099c1278323063e0d941b68339111e2fec0f441b98002) (ReplayFast.packedGroup 6 0x29c4179401d80460e6400d802103ee081c01981fd005a001406c8031190219a43368467156a223c312863108e22d944038037147a122c127801c806f00b4471890f024a0c840e9835d135900c64e78af9159e273c57c802d13aa238c09287830e56019406d81ed0a26274c285850d08fa00c40a480d28063144c06781548047006c01081f7040e00cc0fe802d000a019401887850f06008c38a87090e56093c38d803713aa238c0f6812501c6037402b8247116e2a74365822a806f19a433686350296162c16a80ce8063281c50288e315ea0c84193402383ee081c0fe802d000a00cc010806500361e0c39580310cd2275447181ed024a036c01b85130046004c196402383ee081c0fe802d000a00cc0108065006219a44ea88e303da00dc289812500ae091c4fc80dd01b6272c54289c9009a1e0c39587850dca006c55a888d0e9a13a435186a10a86185422889bd033613740cb81cd09ea008c2c78968806f07dc0fe802d040e00cc0028021006219a44ea88e3024a015c12380db0f061cac3c286e500361c7c38b83e305e62a743658ab5111a0bac6098436806307dc103803303fa00b400287830e561e1400d80210c4a18d431586310c6e2ad44468b6510360e1c011871f07c60bcc21b40238f061cac5b2881900ca27b401182f70a861162011c7830e562d9440c8b4d0f6a1de43c286e5135a26bc4dd89f50642283450a874d11ba237c33b869f1102273c39482810d0630bc2c582f708f223a42a087df195a1ea40d284b309f221641d782ee803700840fb8207006607f40168a9711be23844e78a05003600dc61785550cd219b4193878513be1e0c312862b0b161664372872b0e6e158c45887170a260a340a5850709aa125a00dc1f7040e00cc0fe802d152e238450288df139e0c7c03480050732006c0228023011217a42338a7d01b2189431a86310062165c02085130ea611e40da8ac30ece08a43808506808300b454b88df139e17a431a862514fa238450288db155e150c2cb85410a2605bc3c1872b055e14342838041019d008e1cc81f7040e00cc0fe802d152e238450288df139e2364578831f00d2001420680230bd2119c2ad80d90c4a18c419787830e5632f412b85dd198626ba011c1f700d21034022801b0732081c0fe831f005a001401983e30432068c04885af02821d4c0b588550c222bac09186ff0afe2bcc0be8022808b006c1cc81f7040e00cc0fe802d152e238450288df139e236c557831f00d20084002804f07c6011405980b50646206c0d787a30fe6206c1f18aeb08da215205ac3250fa62e4412881b5100a1e8c236816b10a902ce5c887a5100a05c43e78753102e20643418541044a05341a8404580360e640fb820703fa00b454b88df139e0c7c0348021008a1032027c5e908ce29f42ad871b0f0218c465e89af0a8a1342022cb910f4a2014424817080370e640fb8207006607f40168a9711c2281446f89cf11b22c1445688db155e24ec542831f00d203a40108005016a0c54022871f099a134407f801b086e0fb420687a5009e02cc0de8143032604d4081866503ca15142b889ad131e2d9c256413584de1cc416941038c6a12b42e28991088a111c65e8b6e816706ac0f1862b0c621492027c93b150a070c1558135041a0d4200dc93b03ee07f4016800501fe00845428311077a30f40e1801b06a615440cf404583ee081c01981fd005a001418a8021152e236c5428311016a0e6446f89cf11b2266c582893b063e01a407482bb086e0ef461e8b1f04be1b7427683530cda18d439e823b09de13c413783350ada263c09f4021840e07f42fd8045112a1794059802110b206a43d089f28043040c059818f040e07f42fd8045112a0e642fc85e503ee00cc016800508560f7c61e841d046205245038a0511c62bd40f68a9300ca162c4e9851318f632b426e804f004211441b58bf4846302440c687d30ed20e72081c18f040e07f42fd8045112a0e642f585f90bca07dc019802d000a03a40348a97062a236c46c8c83127622b44cd83bd187a2c7c27683530c6a1cf45e784f1104e06cc2b9846f03be2d540c9870d020506ce2fa85eb0bf232cc4d68b39131e083c19a82a08167063c10381fd0bf601142fa85eb0bf217940fb8033005a00142b489ad135e263c19088db11b2238449d8b05133628140d980e900d20c540a08c8301660ef431a81990a4213b454e41b383ee081c0fe802d000a00cc2f585f50ad226b419088e1140a063c2fd8045112a0e640a48ab502821d4c56e838e831f081c0fe85fb008a22541cc85f90bca07dc016800500660f8c44e8cd504962bdc3d1818f0b5e1fcc0b5806905e62fa421b418f87c608642a0806910420bcc5f4875a808b081c0fe85fb0bea17ac2fc81f7006600b4002833b0f061cac0d980450ad215542c789d5177e238c09280db00ca0a3411b8c7a808b081c0fe85fb03660f8c0fb8033005a00142f585f50bca26b4190818f05e6011455a888d046210da0c7c20703ee07f40168005006617ac2fa89ad0642237419d87850bf606cc3c186e50bf226ec394806511021a1c3428677135e28541f1872b0bca01a418f89df046229b466a824b051a162c2b288190a2611844de83d1092e063c2a0803d0ca229e20d9c1f7040e00cc0fe802d000a17ac2fa833b0f0a06cc15f83388677)) (q (ReplayFast.packedGroup 6 0xc40fc406b9596027c2f2806b01871ce43198c8480d717945c78acb015e027c2d288950b462b0c37186c30b36164440b840d10a21e3c14187f30f461cf418a887d15d607e4098812d02521bf4312846d01f2138421c80e5120a27ec5b3809b09de26944cf8b47104e03d40c0845d049207940c8819707ea01ac069802912b22a3c1bd8b9e813703e439e80d9122e268413e84f1030a026c22e81430185039607c873d0b36164445680e3933613bc06cc18103be301c061c193124902ae38c821318c22d9a04dc0f90e7a026c05580b316ce27f454286910156026c07c85ad1166065c1688293037d02ce38c829711660b42057c5a5112a168c56183e3015e153440b830915a22154428840d0aba1fcc575820b08da08d2057c3e30b46169404f889515861b8c565859b0b221ce43198c850bca17e412585eb15ee201c40f8961064a26341a98783140e27ec471899b15e221a44378c9307da1a9c3ad84eb06122ec403984aa813f168c5c7809f01470184013409f8b4a22542d18ac31596027c012820b081e195c3bc409f971e2b2c2d285a30d9e018402485f9006e07e204bcacb049e168c2cd85910bee018410083cb04e225140588a8512762abc0e084d10b9223c408f408b8e6a1cbc54e4079911e043202bc057012e028c3754057824a0154072404f952e01e404b86ea8043009c05a80af000a080400080b10c06093c1e5802100ae013c4fe8a8512762abc5778b8906221b74153808b04460c2c37a84cf04ea047c4bf893680af008408582ff004e02d405782010002147c10482710c4a18dc238850f17ca223c23d847d034a0932027cb53004d00860138201000202bc0588021128224ec4cc8af513fa0824301804e8043009c05a80af04020004002809f0412008402b8271050e18ac069409f815e080405a80270002027c00240af8a3e0c4c059409f879602c412782ab04261c4454e860302a20f1c4ac8a2d197a02c4127860302a20f2c3be89fd140e2a1457781051712088c3e2881480af030c2fb809f128224fc57a8a3908ce19b40698056813f1cdc39885f7013e036451c8a3b15f22bd4247866d01a62a7204fc7370e62030c38f853708ce27544e78af9091e22c454e8a130f920414028809f078e1c8a04fc0af013e2a5206cc0c30bee1c7c02b8afb01a7166c2c889ae80af1cc42fb871f145a32f402b848f0f361a2c4fe8a05155e2bd426884c70cd2027c2e240c38e7618dc12c40b98bca200442c40b5816a0802010c5a5004102d636c8209000a1b6c2d280010bf22c6c013403f88423102013c51f0002001418481f90402082405985f901a6169433689cb13aa273c5778b4715f200fc05c813301b6321c08080b5043a197c34480c3091a1414281802702a6150c00285a50cda272457889cb15de0adc15e8bd3077a10bc1f1841d16ca2d6c12b83fb0c6e2dca061c6e3056e0af437f8705077a0f8c53085070e360d4c312877b0e6e010a05ac3090172147c0028001040208240fc80b301a600fc09981010bf2169433689cd1102273c57c80b5070207443f8888d07c61e3c15c8bd310a102e61848209000208042fc851f03f202cc06980050b4a19b44e78af913962abc04981270172030c4e8847d01c612fc06c86510a8203ec24b8ae70ab22cd423e850b0932133438d888d19a903ee21c845709921d9c5a440e38a7e14f418085bd18d2125c3698462807f0c2410480010a3e07e405980d3000a042c09580b90186274423e803f01b214fc29e83010b7a1d9463486d281b312fc32d853b0af20eda01fc76d156a00fc56c83d681a70c2428f81f90166082400082010bf21b3c06c80b5111e15343b3871b03a22bec502858b15ea034c33484210ffa299a06ccac30d861b3c36d83090a3e042c3b28ad905d20bac2108405049a11f418085ab15861b3c184851f01a6042c3b28ad905d20bac6668425083a2fa45e882b501860d341a184331009034e56186e30db60c2428f81f90166082400082010bf2001405a888f0a9a1c6c0e88afb13fa281c502859b0b222a145778af508ce14e44b089af1452036425e80d310860c6440a40d98636041440a87b5107e1e3c40240d3967212f40ca8185037d02d6000873b03f208041b78208816712a4551408986ea0dec25a407d82b20c5c07b4023940e27ec461899b09e213bc2e0895f135a260c4c7802280cb0fbc54d4005800a081202bc24f107e21141e08814809b18ec5ab40458c6a0b22021c84510861e543c888b116a206541d181e2807722e449c804305ae00ec11c404380fa09ca020c7150ef500de31b8c8504e21ce40004031800218d407c873d0f06321450389fb0bd6230c4cd896112be13bc278898d1306008e0cc8335046611d2010cbaf0002007631a873d096d006e31a84b6800b008c00e88950732006c01081f7040e00cc0fe802d000a036401889d5139e238c57c81ed024a038c06e805700ca2a543678765006e052436583e305e610dc5f487a5039e201456185850b021e14371852d0e2e2a7201bc01b03ee081c01981fd005a001401080230732007406c803113aa238c0f680650d9e1d9402b812501c6037445b8981139e2be44e58aaf156a050463b80fb05e6010c325848f0e3e15042688543089900c60198c810cd219b455a86250c6a18ac318847101f600dc63b8091140e) (ReplayFast.packedGroup 6 0x8441e9806c80f300e40be800502a600040c789cf15f22c4a038c1530002011409482f90269013618787ee8027004c5494045808e05f401c824f02a6000402682010e7a0114104404d82a60824002804d0072054c0008047049e05f40c789cb139e2a145778af90ef6014c10083cb0bf625b436e868d152a022a036c1b7038d01360a9820902520e5c0a98001008e093c002817d0072063c4e589cf150a2bbc57c804d156a223c03c8201077a17ec4b686dd108a210c3bd88070bf6063c4ea8b4713962a14395872f16ca08b432c85bf00a62a54516808b102a1e6c0ca83a3062222bc036404d807205f40a98001000a063c4e78af9008e093c1d54047800a05f409480390606054c00080c9013603e4100873d008e0f8c08d8a75033a197431a89d5139e27245a388c313422bc427884ef08d200ec446840d0d4a10dc30a8c7e8077209c1fd807110de079414d86f302ba00ec5174047808e0ef4002817d02a6000404d820100721cf407c82090c6a17a42fd89cb139e2a144d0804d09e211ac082805d02dd011e0a980010072026c39e817d0252080407c80c9000a048c09d82090b4e18d42f485fb018e272c4e789cd0e2a1c2454289a115f2220402684f109de014c234804706c219f408284a5001e22da09dc303060e0392091c153000200e404d817d0252048c10480050b4e00e40a9800102fa18fc04d83fb04021cf407c85e9018e272c4ea89cf13921c543848b4713422bc45b981e30176014c09d82630886064c66941238c7e0fec00282010e7a03e410485e913aa273c4e48b471186268457881e5104e310c05d852b10de21c40ae846910121f2c01d8a168137054c06481290b6604a42f181530606026c53083850246056465481c8824704a404d8a61070a10142f1815300020c0c01c819905d9026e09485e302a6032418181230136227c0ac8a750391056637487e08137222404d81e6824705940a980c9000205f4094803902b2048a0b2c1530411056639c8303000a063c4e78af911421dec4bb82cb0d120592091c1290bc6054c0648001060600e41cb81590332048a0cec18f000901ae64f806a833700141bc837f12a630220a1c14304090666064830505b61f820c8c0230035063e31a80230cd506160118bbe82e305c401c417d82a607e20b8c5e305d905be0008b4b166103ee07d8b5082d7037c45b416185e2099c04b82ec82b30bc4585415380c60012023c04118d61c2441e804682a30b34336414d86661fc20a4c7310e6e19f20a1c023028318cc39c84b6827f276c3944065904e33dc03241358072023444a8005004604b455a80910ed204c43ad881b003d04c655a8895046230f2096c739058d04ae17f889507c603245e882bd0396090c3ad412980ce0012091cbe905d9041e3958739020e143208fcab50f1608b2082c1c103862e2435e41038a261cac01c8783140a2bd4336858b080d040628984e281ff0a1436586b881f71cb439988b081eb225467540e5911e33aa071c28b0009036600280d300c20822069c73d01a600040028023175e019c01340d3800a082c16e40cb80c20012061c7310f0502f661e87d308122baa05dc63f058502e639d82fb082d02ce06d8125021502be031800081470bd406485270265027e39783a0813b06e433e409b843e1da204bc21d0f1901ae17880cb017901261788a750ec9009638b878480471694011839700c2008603585a500462b2c2d1859b0b2207e40108635004a17ec2f489cb139e2abc57c8049006e1c6c3c0855b0e6a1cbc5b48979099a131c4bd80ad0899012603581f9004218d456580bb004900de1c88b1506120122012c5a500460e441c485a3187a009418480370093032415c827f158500de03585f9004a0c242d281f9004218d456585a313ca1532012c5a5004622541c48c3d004a07141c8401f96ca007c1168658804b16940118389187a225405c8acb03f200dc035402183f201ac2d28acb0b46009c00080210bf200dc01240318bf22c32011cb8f0062012456580230b46169456186e3171e166c2fd8097049e0f2c3c289fd140a24ec5778af5108a210c2f485c701a628b4506881506320e9c10a879c812f168c5c780a300922b2c01185a5171e162c03085fb03f218d42f489cb139e2bbc57c878303a21cac245404980d62b2c01180490e720a8a024c5a30092028c5c7404980d62b2c01185a50b461b3c5c78061049e09ec04b804880d700c45c74023971e008c018c0610401008e5c78acb015e027c2d288950b462b0c371858b00620ef461e83df06a601ac40b840d0fa609440ce880515ba1cac3c787a3109a008c04e8655052a1502011c5a50b22166c2d180230c4a08d407c80c316ce026c277899d134a2a14461896d0dba02cc0eb409b8b46166c2c880e5120a075c04d8061012610e429388a2818703e450389fb168e038a011c6250bf21e0c11a80f9004501ae2d185a515861b8c2cd85910e7218cc3c18271190a27ec2f5899b15e2034c4b08a2d131a01ac061886902c21b02061c6a7192501ae27584f100ee12aa018cacb013e169444a85a3158600c43d2885910a21794061881680632e3c56580af013e169444a85a30b361644035843717d2103420080610c6609c4018406b971e2b2c057809f0b4a22542d18ac30b3616440358855102e018431982ff04e2)))) (q (q (ReplayFast.packedGroup 6 0x12cc25784b1010e02ac00e851308a21154229854100161a0c32887d50a1e00f42c440ab80da024400e8513092d01b6043801d0a2601b2043c045010e12bc0488001003a02ac063c06113d902f60308000815700e400080ab005e018406340ab803a144c24b801d0a26114422a864d021e143a048c4b3095e12c400e851308f211ec23e845b0a821a0c00588a30abe089a043c03900020074289816909c2114422a864d005e164c326801d08f22f0c63c4045803a01140438093019e00dc1568089803a11f40008513003e31f428586250cae192c3288117152e150446f81f11379021e022801d055a011400e8513006e01b60b4864b0ca2150422884e0808b00742898001003e0114067847d00ca00dc2858ac900da2b9c2bc80870b7a0012043c01d187101b600e847d0a26000424b865f08a22a24034864c80cb045c0348114808b011401b8063803a144c000810109c2114422a84530eca01a4326810f159211ec23e8086808b007402289e7003a144c000816909c2138c228845513c6193414680e70b25011600e8045055a011401b80d1003a144c0b480598c96194462982b30a810116000803903ea00bc01b80d1008a007428984e302aa186a022c01d111500de00e89e6803f007c0228208803f0244447800500da007401c8045000204c40c6878f025607e401b8063003e0ef461e8847109a0d4c05e81350b56176c0918093194200a402c899d134a266c4d1893b11860ac4276808880b304c4048818d003e00740228527109a223c42380bd026a16ac2ed84dd0872048c0498c3d06a60ef403180370f1e01b401c80010e7a02ac02c867b0e1a327202cc00500c6016c022800100da00740488131031a07e407c863500721cf4277801f109a04d44478847017a16ac2ed8123194200a404985bf077a04ac668819300ca251c4a68a85118206ec0bc805880cb00dc036801d026a16ac2df8045026202440c6801f109a223c42380bd0bb6048c6508029000a018c02d800103f203e431a80390e7a13bc668826d09e204ac03283bd0f1e050c168815f184a0954129805902722304465413580da00e402280010256001400e80910262063415d81f9006e223c00f8c3d0fa6211c43e838906a621341de80630f1e149c6628ac70dfa024c65084dd005210e40558135133a26944cd89a31276230c158808981f21cf402d8b6f01120b0412982a0811303e439e82d116060a44044813b8272232a09ac12b008a00040fc8635007201b401b873d01f20194002806300b60114000806d003a0244098818d057607e407c863500721cf427784f10f1e00dc00f8c3d0712149c426888f0fa6211c43e8cc50dfa137421c80ab158e328401486e306a60ef4095813502be11bc02c867d11822ce409c820f06f6232a09ac045000201b400e80910262063415d81f901f218d401c873d09de13c40028023025604d4332847f0f1e018c01b801f187a0e24293884d111e1f4c423887d198a1bf426e843901562b1c04986e306a60ef40a183f1036504d601c8091026206343c7806d00c600dc00f8c3d0712007402280010a4e213415d888f0fa6211c43e8cc50dfa137421c80ab158e328401480930dc60d4c1de81f901f218d4002812b0e7a008c4e589d5139e2a1449d8b471342209c27781350366057c02d8058826b097c4b68336803f0244098818d100200e40368037008a000400e80910262063415d81f901f218d4002812b0e7a008c44781350bca182447488290cca16ac2b48753003e272c4ea89cf0c222a145a388c313422be4371882709e213bc5b387190276050e031803900da00dc0228001003a07e407c873d000a014402d88a915fe334209dc197180e11741ac815b048904d600e8131158602444478b76806f024409882bb008a223c00e830907c600dc21b4131808a000403680390e7a04ac0028023053904ae02282008247007424984e4809f093c3c0818b140e2814315863111c62bd40278150815f093c5948a7c81471b5c0f64091808a082401c804502860002036c0450412011417f806d112a028c55a81310122063421b875b0ed21fdc0f440a3808a01b40958039015e0014000818f139e2be44d089d5168e080431a801d00c6123c0dc82850cfa2a744c2805100b622dc07881930a56077c0af847480db00e40578005008a00040c789cf15f2272c54282010bf6028c1e586dd12da018c36a806c8147011400e85270192028c091876908a6120a091c0a3111e2ad402282010bf602bc0028001031e272c57782ff003a04d421b848b14c20f6c2d587d3024504d600e80368247177443e40a3808a02bc0028001031e048c06d801d0145048e022800100721ce44e789a1015e18d42778499008a032417f801d0a4e1b9c270411b92ea27545a389cb150a0bfc002805100b604cc45b80db0326078c0ef835907fa05e41e181be818f0074289846105bd02be0fc8045808a001204fc7390c66062a04dc023028200e203cc24f1382093c01180e10096015445b8afb124e18b41324071955219b2036c48f013e0272031c01d0db50116433801d800a00740318208803b00e4022800502fa008c00e80af0009011e4c28174808b054c1048153000204a40228047000a05f401c80230c6a01c40c789cd110201e41a7806d009b0dcc026889e80db2ad444682f9086e) (q (ReplayFast.packedGroup 6 0x2a74454807b020a14ac4d0890a809f000431f804500721c2439c801f007a01345c5804f003607044828909115a22040ef81810fdd006e41d88370035013e000863f007a007c3db87b9006e2a741f9807b186d0136000863f00721ce400f803d07f21eec14482c510e1011601e801f06fe0de40c1817f17161d440dd404380721c240008739003e00f41e483c3107a20e401b88690036291444081870fcd00de3db80808037286c3f4400d803a0bc42f1865f15b20b9c2028be914c229a2000c00500020184006400f801607ea006c037000200f4021800b003a003c2d886410c0a00340228ca50035010e007800b003a16c430284af008500de00e800b0a46003c2d886050c82003425780750532043a007c01d001600dc007860f0c8a11e463e804d00c6188a026c01d0016148c26d8496801f00dc00e800b0a46003c61c83dc801f0004005801d0a4607ec33a800f0f150116257800b0c0a000400e8523019e11f40ea850700ca01ca021c01d008632b43b24043803a002c04a401b8b6a006a007c00b003a01a400780948037002c00e85b10c0a003425785230035003600e800b001900f600582028057148c451400d95d216c2005c0390016003400f802b007a18d400280230702063c651804514b604b413289d5139a1cac39e872f0e6a1ed41278719168e22044588a9d0fe2284c3c78201156a22345a6860b0cb215a43e6835b00a2016c44b8a94807b00340658000805700e4005800d003e00140118381007a06b401580010282023439e8ca30f0618b43138a0713fe2814499888115ea1fc43f78449135e01f450a86770426051c3e6403d83e600ae0028061001b00ac01c803d0002003439e81910009003601e801d05f6013c00680c519421f8411e86d319950036027802b007a000431a8005003a0bec100801f031e273444089cf1342008c293805f01b61f84373800d0086015c24c84ef0e560134108865f0e0a307a02bc01d0a4e1382021c635003e063c4e789a113aa2d1c4e58aef150a008c005824f079617ec03886dd108a1a343ca82890746066c02184ef09e2172c37985ac808717ec00583cb049e00e400f818f13aa2d1c4e58aef0c6a1cbc39a804306b6296a027c03d0002026c002403d805600f431a8045000900f602c802b001600e400f8005004600f40168a9711be23844e78a050aaa020c336403d805601a402780370c36007401e404f804600ac0058039009e1cac01b802b00d201b400e851300d2015c63e847918a6138a01ec03d012602fc0448073995a1d9a01ec61b00790166015800500b218d40224059807200ac00580050046004c10580370eda007402c805700db024c04480be80b3044463e847918a5015e00e851300b100ae0fc8005001607d4052806d00e600140fa806d0056008c01b801d0a26002c052805701b6043c092845511be273c5da866c80af195c00e8513001600e45c98ac90e5601e43b3402b8016029401c805713aa273c4718af900aa049407f802b02d5015e011801f172e1124294862f00ad01d600e85130037143400d8ac880db00e4002806d003a144c01b81db02320074289800b03ea029401c80050046007c67980870c4a19345cb8451139627544e7893b11c62be402a80fd024a03fc24780751246004412783a4810f046400e8513001600e42868ac9020e1d9403cc0af19f501ce0228a9f0c5a189c46f8057139e1122036c08d001601e401c40578072002c4d685631746015a022c0390016008c00f8b9713aa273c4718af900aa0384025848f152a022c25b403d803a040200dc5010481003e00e8c5f0ec9002e00780c90196003c064800b000a024c0c2800f0192024c005803901da033c00e823d05e2044c00d833d0a11006e1788cdd072618a4172400f8016001400d863500da003a00dc00b0072003c002804503f1003e0028023007a1cac0058039001e006c16e400f807a021c0028023001601cc3b489c713aa238c048872b0c66273c4d08bcf000a002c0c2804b03da003c6784091807a01cc3b485e30016024444f81d903ce044c04b40918816178c179803902e2044c0b04087803a149c084830505c2338c3f04073803a1b4a037c6d30ed100f6005806f0c6a007401e85270072007c0028023031e273c4e68af9110201cc1c08ca30372050413287f10e7a1cbc3438201027e0274673811a80e700e400f800b00de001401e863500e61cf46514073803a149c08483090bc6222444f815880df07e401ec0cb003a00f40a580050072002c0c789cf134227545a388e3060603ac0c281ed0096003c05b807300de13bc0f1873d07da178c44482e7113e2b64526403d8196002c01c8005007a011636b800b00da00e439e804b153e003c022800b0c5a007c09e81f480db00e439e8ca3003d01164e78af9014100f6002802305e2002c01c801d0cbe050456c841905ce097415b400b8072007c00e80010a2601140058093019e11f40438091007a1cac63487830b16281c25b88e30c4a049406d8ac8807b007423e803d00d9024600e85131439021e05e804480db000400e85130a0e192c328854100c226f201ec01d08fa00040328061046d002e022801d0a26002c01e876708a6293c081403d8072007c000801d0a26018c25784f7018e31a2005c045003a01b4257800b017a27b2005c06d0122) (ReplayFast.packedGroup 6 0xf8c17c872b0e7201a464f802b15b2018c00b8a750fa21a0a03ac013003a023431b8ca3000901c61bf814c80cb0194038405f952a0042012c093004900de3db8959006e261402f8a6a801b0104008898514d6020403c8b87001901c607884ee804f00cc02540018002009a036c001016901a600080b880c700044e8406180022cf202ac001024d014e000812e809b0004184404b800207e2017c001040100b600082fe805700040854025800204ca010c05d00a62a5200fc37913b900760008201000207e400080050056004c019802100fd004e0008208800f06f40bd81dc800725444b583828003054c00280610db602240658069005a00bc17c8001012601ec03e83e117a2197a000c02d01120094002800700d20074038804b0182049406e80551046000c0a284110026260c4c6897b13fa281455780010cee19e4239804d095a007c03a89ad115e16543dc863d0aed013629a806d1016029a000c0cb053e0224034800500e2012c02a812501ba10444bd802d1046004c4fe8aaf000e007404d89ff11022a745ec808b00da1ccc000402d800a001c034801d005a01f40268202805b0224012800500d2001c031851b0f1619240388bb3024a2a5c06d8567005a2ad4570850d05d6175c380808f012101c6003807100d1018e00e804d809a008c57d4025800a001c0348089012a018c03e82031772273c4118af90049025607580950146080a045ca9d089a1edc0ff4089800a001c034801d0f0a281457a81fb0046026203fc01d15f501c600e89c080d700740268afa80d3032c36c40498a86029201fc66d1562007a012c02501161e0a016c0db01d6159c324851b182e143433a847b0059004e36587850023010c0208a9c800f032c009800707ca012401f81f5005e2234008809300f60022008c02f01d2049400888df11c217940348071139e28142aa80c30ac626bc1818785008631fc54e869f1975004e06580128093001c1014013800e080c009803f806607d2009c005000e080c011808d0026024c03d803f0092002e446800a80932a4c4e789a100fe01bc04f403f87ca012417c83e5015e01aa009c08d0406001401183e5177e004c4468ab5021a1db444f881b045a183463f4013800a080c011808d177e0be41f280131526275447180b3002e0ad456c876e800f032c36c8007007e01f40228011800a008c3368055009627544e788e315f2049406f88b7002100fe0718006805b03342d840118f061e140218148800f07ec00382f9011200b40088c3d080a22941c2803f19521d9201fc03d012e1052008c02d000e222c00387db00222fa4044802d016200f417c803f068a197c42880970e060ba201fcbe90fb625dc28d8005047a08fc171816d0ee602dc42a88590f561eb434183dd0e021432008c0070fb60224016803d05f2001403e8437113e0e6c02a804b007e1cac3b287810d0a27f4503893b155e238c05680dd048e1044490893712f6004404d86f704e900fe00380890fb60be421b803d012e00fa05bc66f0c0e19c423c858881630be43ed8ab50c921db457087790162206c09b81c6805b022401e802c81631f6c086889f1036047c30388548113001c17c83e30fb602bc21b889f0112072a057c3e30a122fa2044c2f901122fa4210821b04ce0b640bb408987c60be421b889f04ee0ad410e825b17be0222005c3e312ee0be455a810d113e09dc40d86bf0ed22f340f7400780fa00bc54b88e1140a001c00587db00130f8c181865d057a0ae4206817307722f9a003c07d005e002400380ed0fb6192405787790cbd02be181840d081210840b3400183620002012c025000102b60b18000806300c400040ab975e0002054c1a10001029e13c8000814b09ac000400980120002003c0070001028e0a7800081430d54000409d854a000204dc35f000102666108000812f07ac000409598660002048c4bb0001022606a8000810f2654000408396d20002040c4c5000101f6053800080f702a400040798986000203ac5fd000101ce21d800080e317c4000406f89820002036c5ed000101a62f3800080cb127c00040638132000202fc43d00010166056800080af10fc000404f81620002026c5f7000101162fc800080871c5c00040418e16000201ec71f000100e626880008057180c000401f899a000200ec71b0001006e30e8000801f0c0c1f180e4801b000421e843b1315002e5388001801e007c0058001007a028c01c400b80160824065800b0082184c00d82f9001a1da463f82111951003600d800f05f2003455a8001007a0074652802b023a2f92015c01b00820984108401d8016006c3c5801d0082184c55a83e9045e00aa020c00f007a000401c800d049e00b64e081ec801b006c002801d00c201bc006401b80160824000801b00721ce401e8bcb03d9006e00d808d0071006e00d801f8016082200dc001007200f400780eb005a18fc002801b13fa281c4fd89ff150a2d1c4cd8af11102012c110807f00aa0104022803d1712000431f80390e72007c00e8c57020a18045bc886910661fa2020c0010c7e00f41e483c3009a2e2c25e81df152a057c252807b01ad006e01c80010e7201043bd800101d600f4016863f000a010c01c87090e72007c02a804b008a013c3ca813900ae006c3f48ab70385015e000803d003e007401c87b70f72))) (q (q (ReplayFast.packedGroup 5 0x11ac635805d00bd003e001800b07c62234181800f081a1e9410d80848017000c005802a803f004c011803300d6004a00ec06714e5000e025801300660014011812d000500561f18895005e00b4568885510a22fa43d1875b003609dc2ec83ba800700540948002802b00540308005005e00040098023015500664e58a85027200940e140158026009c00280150026005e01180ab005d005600c802f000a00740098023008a19b44e78af9002a2eec04640158006001403380130c6e000c00283810046011433689cd11021fbc3db801f0fe2315c4e78af91342272c542801d00021ce43bd80430022261401a806f0106121c3cc80a1032a003658083cc8007012c00c802f002e1cec00986370062004c31b80170e760014011866b13922bc452889cf134227544618b47003a000c00080f9017614ac353803a80070074006889507c6005c1fd8005002618dc011866b13aa2d1c01b873b13922bc44378a51139e2be44e58a85008a008400a8003032a0ed2001c357008a000c19581bf0386065c0c98059152a28b43bd8041102500de07985a8802b005c1fd86370e7619ac4e48af110de29444e78af913aa2d1c48089cb150a2bd4022801d00ba005401b8195104e07840df80ef01e6057c1b3403780ba201c3bd804300822154428878f0f46006c2df88131452247418e82170275005631b83fb062e05743e38289002a062407780f304be2b5a010c01d001a22541f1801707f6004c31b873b000a008c33589c915e221bc528839f00420ca41ab80028043005c1fd86370e7619ac4e48af110de0e7c4038a51139e2be44ea8b4712022734022801d059e05743bd804300822154428878f0f46006c2df881314520c74213833100e6258a006c0130c6e005c39d8005004619ac4e48af114a2273c4d089d511862d1c00e87b7001a03e405d803b0a5500360098637002e1cec00280230cd627245788a510f761edc1fd828f10de273444089cf117e272c542804500da0034635839f008201c401b4019804e004a00bc04b002600cc01780170026006439c86330061006600e808d0026011400b804f007a0be400e8c81000a008c03689cb139e273401f8a8512762abc57c8881062200e4054806900ea0e5c44a8021086e0ef461e825f03860d4c18580190551008601e80050046011464089cf15f2013c4e58a85155e02a4034803900ae27545a3803f0c6e0fb414480770ef6021c3998021153901d63bd801f01f501a60278120802b062400a81e0802f005c00e802b85f20f8c1cb815701e900360228005004601b40068c6a802f007403a83e305f21ce4034802b17d2005c1c684ca80d3) (ReplayFast.packedGroup 4 0x2be44d0888d00b6003c3958b4d10fa206432c853b00363352007c003002618d401783e3111a01943bd8a950022335442886a70f7a206427580490035002e003801d0026007c0038023005e011400480010c6a19944ea89cf168e230c4d08af9001603e406c809d104e01945b3804300b60144134400d8322004a005c01300060f8c0268ab50eb6206c00a400980ce001e009800300460c0c00f8033111a00bc022800b001e19b44e589cf139a2a1445f8881004201b402e80250012024c031805300aa00a400c8027152a03bc0c9800703820fbc1fa800c804f004c021800f00462834008869f004e1fbc3f887bd0f3e14d4015402780062234007800b07c60c0c1b988ab086e02140d387ab0819001e0098043008a008c33689cf117e01744e6888113aa2d1c4e58a8518860a24315802700560de45c580068057004c3f787f10d4e03dc0398a76804f000c0208043002222c4023401980262734440804500460dfc0a68018804b004c00f800f00660084036802f008a0c32010c0130006007c01780450046003c33689cd11020f8c446830300420fb421b8373113e206c17e4021802600cc00f802f008a003c005873d0c6a008c33689cf134203e42788065004202744ea8b4715f2310c01b81e50ef6010c45486a702fe296a010c01308d2)) (q (ReplayFast.packedGroup 1 0xc0098007005e0024000800b156a034c006400b8006004c0058023000e0e0400f802f008a19b44e688810fe21e3c00480010c6a296c3da8051139e) (ReplayFast.packedGroup 0 0x1402580130066004c00b80130066))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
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
  intro h4 h16 h24 h32 h40 h64 h80 h116 h118
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u96 := (R Z3904 u32 32)
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s688616 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u116 Z3093 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u80 Z817 80) 96),Z3829,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,(R u96 Z1582 96),Z2348⟩,⟨⟨(R u65 Z221 65),Z3261,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1078,Z1809,(R u113 Z2511 113)⟩,⟨⟨Z330,Z3439,Z330,Z330⟩,(R u96 Z1236 96),Z2020,(R u113 Z2724 113)⟩,⟨⟨(R u4 Z574 4),Z3641,(R u4 Z574 4),(R u4 Z574 4)⟩,Z1414,(R u105 Z2208 105),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3141,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,Z3863,Z923,Z923⟩,(R u96 (R u80 Z1638 80) 96),Z2379⟩,⟨⟨Z258,Z3311,Z258,Z258⟩,(R Z1116 u24 24),Z1879,(R u49 Z2586 49)⟩,⟨⟨Z353,Z3495,Z353,Z353⟩,(R u89 Z1273 89),Z2066,Z2751⟩,⟨⟨Z658,Z3684,Z658,Z658⟩,(R u25 Z1459 25),Z2240,Z2983⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3181 u64 64),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z970,Z3881,Z970,Z970⟩,Z1726,Z2410⟩,⟨⟨Z283,Z3337,Z283,Z283⟩,Z1159,Z1934,(R u116 Z2661 116)⟩,⟨⟨Z478,Z3533,Z478,Z478⟩,(R u89 Z1317 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),Z2802⟩,⟨⟨(R Z695 u16 16),Z3733,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1509,(R u41 Z2281 41),Z3009⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3224,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u116 Z1024 116),Z3910,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R Z1762 u97 97),Z2435⟩,⟨⟨Z304,Z3397,Z304,Z304⟩,Z1190,(R Z1973 u118 118),(R u116 Z2677 116)⟩,⟨⟨Z529,Z3569,Z529,Z529⟩,(R u25 Z1357 25),(R u105 Z2151 105),Z2827⟩,⟨⟨(R Z747 u16 16),Z3774,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u96 Z1540 96),(R u105 Z2320 105),(R Z3051 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3107,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z3842,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,(R u96 Z1586 96),Z2363⟩,⟨⟨(R u65 Z232 65),Z3292,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1089 u81 81),Z1818,(R u49 Z2528 49)⟩,⟨⟨Z335,Z3454,Z335,Z335⟩,(R u96 Z1241 96),Z2025,Z2736⟩,⟨⟨(R Z588 u16 16),Z3654,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1427 96),Z2221,(R u116 Z2873 116)⟩⟩,⟨⟨⟨Z88,(R Z3154 u121 121),Z88,Z88⟩,⟨(R Z932 u81 81),Z3869,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u96 Z1645 96),Z2385⟩,⟨⟨Z263,Z3320,Z263,Z263⟩,Z1120,(R Z1894 u33 33),(R u49 Z2590 49)⟩,⟨⟨(R u80 Z387 80),Z3506,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u25 Z1289 25),Z2072,Z2759⟩,⟨⟨Z676,Z3699,Z676,Z676⟩,(R u25 Z1466 25),Z2254,Z2989⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3191,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z984 u81 81),Z3885,(R Z984 u81 81),(R Z984 u81 81)⟩,(R Z1734 u33 33),Z2416⟩,⟨⟨Z289,Z3361,Z289,Z289⟩,Z1166,(R Z1946 u40 40),(R u116 Z2665 116)⟩,⟨⟨Z499,Z3539,Z499,Z499⟩,(R u89 Z1321 89),(R u41 Z2122 41),Z2806⟩,⟨⟨Z722,Z3758,Z722,Z722⟩,Z1519,(R u41 Z2289 41),(R Z3020 u57 57)⟩⟩,⟨⟨⟨(R u4 Z165 4),(R Z3232 u64 64),(R u4 Z165 4),(R u4 Z165 4)⟩,⟨Z1042,Z3916,Z1042,Z1042⟩,Z1771,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z308,Z3418,Z308,Z308⟩,Z1197,Z1977,(R u49 Z2687 49)⟩,⟨⟨Z547,Z3579,Z547,Z547⟩,(R u89 Z1380 89),Z2170,Z2831⟩,⟨⟨(R u80 Z754 80),Z3803,(R u80 Z754 80),(R u80 Z754 80)⟩,Z1545,Z2332,(R (R Z3074 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3128 u57 57),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z895,Z3854,Z895,Z895⟩,Z1593,Z2367⟩,⟨⟨Z244,(R u96 Z3299 96),Z244,Z244⟩,Z1102,(R u116 Z1852 116),(R Z2548 u52 52)⟩,⟨⟨Z342,Z3460,Z342,Z342⟩,Z1246,Z2029,Z2743⟩,⟨⟨Z618,Z3668,Z618,Z618⟩,(R u96 Z1433 96),Z2230,Z2957⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3163,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z941,Z3873,Z941,Z941⟩,(R u96 (R u80 Z1649 80) 96),Z2389⟩,⟨⟨Z267,Z3324,Z267,Z267⟩,Z1138,Z1900,(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨(R u80 Z399 80),Z3514,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u25 Z1294 25),Z2082,Z2791⟩,⟨⟨Z680,Z3706,Z680,Z680⟩,(R u89 Z1480 89),Z2260,(R Z2996 u121 121)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z3206 u118 118),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z989,Z3897,Z989,Z989⟩,Z1749,Z2425⟩,⟨⟨Z293,Z3372,Z293,Z293⟩,(R Z1171 u24 24),(R Z1950 u40 40),(R u116 Z2669 116)⟩,⟨⟨(R Z507 u73 73),Z3553,(R Z507 u73 73),(R Z507 u73 73)⟩,Z1340,(R u41 Z2126 41),Z2816⟩,⟨⟨Z737,Z3762,Z737,Z737⟩,(R u96 Z1529 96),Z2300,Z3031⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3236 u64 64),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1056,Z1784,(R u80 Z2474 80)⟩,⟨⟨Z315,Z3427,Z315,Z315⟩,Z1228,(R Z2002 u40 40),(R u49 Z2694 49)⟩,⟨⟨(R Z561 u73 73),Z3601,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1392,(R u41 Z2174 41),Z2835⟩,⟨⟨Z776,Z3813,Z776,Z776⟩,Z1568,Z2340,(R (R Z3078 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3134,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z907 u17 17),Z3859,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1599,Z2374⟩,⟨⟨Z251,(R u96 Z3306 96),Z251,Z251⟩,Z1112,Z1871,(R u113 Z2556 113)⟩,⟨⟨Z346,Z3465,Z346,Z346⟩,(R u25 Z1257 25),Z2060,Z2747⟩,⟨⟨Z627,Z3677,Z627,Z627⟩,(R u96 Z1439 96),Z2235,Z2962⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3167,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z960 u17 17),Z3877,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1712,Z2398⟩,⟨⟨Z276,Z3328,Z276,Z276⟩,(R Z1145 u118 118),Z1917,(R u113 Z2614 113)⟩,⟨⟨Z471,Z3525,Z471,Z471⟩,(R u25 Z1298 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2795⟩,⟨⟨Z690,Z3715,Z690,Z690⟩,(R u89 Z1491 89),Z2269,Z3005⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3210 u118 118),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3903,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1754,Z2430⟩,⟨⟨Z299,Z3392,Z299,Z299⟩,Z1185,Z1965,(R u116 Z2673 116)⟩,⟨⟨Z512,Z3560,Z512,Z512⟩,(R u25 Z1353 25),(R u105 Z2146 105),Z2820⟩,⟨⟨Z742,Z3767,Z742,Z742⟩,Z1536,(R u105 Z2309 105),Z3044⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3256,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1071,Z1796,(R u49 Z2491 49)⟩,⟨⟨Z320,Z3433,Z320,Z320⟩,(R u96 Z1232 96),Z2016,Z2705⟩,⟨⟨(R u4 Z567 4),Z3620,(R u4 Z567 4),(R u4 Z567 4)⟩,Z1404,(R u105 Z2197 105),Z2840⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z3824,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,Z1572,Z2344,(R u116 Z3083 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u116 Z3095 116),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u96 (R u80 Z819 80) 96),Z3830,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,(R u96 Z1583 96),Z2349⟩,⟨⟨(R u65 Z225 65),Z3262,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1082,Z1810,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z332,Z3445,Z332,Z332⟩,(R u96 Z1238 96),Z2021,(R u113 Z2725 113)⟩,⟨⟨(R u4 Z579 4),Z3644,(R u4 Z579 4),(R u4 Z579 4)⟩,(R Z1416 u32 32),(R u105 Z2209 105),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3145,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z924,Z3864,Z924,Z924⟩,(R u96 (R u80 Z1640 80) 96),Z2381⟩,⟨⟨Z259,Z3317,Z259,Z259⟩,(R Z1117 u24 24),Z1880,(R u49 Z2587 49)⟩,⟨⟨(R u4 Z354 4),Z3496,(R u4 Z354 4),(R u4 Z354 4)⟩,(R u89 Z1277 89),Z2067,Z2752⟩,⟨⟨(R Z666 u73 73),Z3686,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u25 Z1460 25),Z2241,Z2984⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3182 u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,Z3882,Z972,Z972⟩,Z1727,Z2411⟩,⟨⟨Z285,Z3339,Z285,Z285⟩,Z1161,Z1941,(R u116 Z2662 116)⟩,⟨⟨(R Z483 u9 9),Z3534,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1318 89),Z2117,Z2803⟩,⟨⟨(R Z697 u16 16),Z3735,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1510,(R u41 Z2283 41),Z3016⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3225,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u116 Z1028 116),Z3911,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R Z1763 u97 97),Z2436⟩,⟨⟨Z305,Z3399,Z305,Z305⟩,Z1191,(R Z1974 u118 118),Z2681⟩,⟨⟨Z530,Z3570,Z530,Z530⟩,Z1366,(R u105 Z2152 105),Z2828⟩,⟨⟨(R Z748 u16 16),Z3776,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u96 Z1541 96),Z2326,Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3108,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R u80 Z825 80),Z3847,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u96 Z1587 96),Z2364⟩,⟨⟨(R u65 Z233 65),Z3293,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1093 u81 81),(R (R Z1839 u40 40) u52 52),(R u49 Z2530 49)⟩,⟨⟨Z336,Z3455,Z336,Z336⟩,(R u96 Z1242 96),Z2026,Z2737⟩,⟨⟨(R u80 Z598 80),Z3656,(R u80 Z598 80),(R u80 Z598 80)⟩,Z1430,Z2223,(R u116 Z2884 116)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3156 u121 121),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z933 u81 81),Z3870,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u96 (R u80 Z1646 80) 96),Z2386⟩,⟨⟨Z264,Z3321,Z264,Z264⟩,(R Z1121 u24 24),(R Z1896 u33 33),(R u49 Z2591 49)⟩,⟨⟨(R u80 Z388 80),Z3509,(R u80 Z388 80),(R u80 Z388 80)⟩,(R u25 Z1291 25),Z2075,Z2787⟩,⟨⟨Z677,Z3701,Z677,Z677⟩,Z1471,Z2257,Z2990⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3194,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z985 u81 81),Z3886,(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1735 u33 33),Z2422⟩,⟨⟨Z290,Z3365,Z290,Z290⟩,Z1167,(R Z1947 u40 40),(R u116 Z2666 116)⟩,⟨⟨Z500,Z3540,Z500,Z500⟩,(R u89 Z1322 89),(R u41 Z2123 41),Z2807⟩,⟨⟨Z724,Z3759,Z724,Z724⟩,Z1520,(R u41 Z2293 41),(R Z3023 u57 57)⟩⟩,⟨⟨⟨Z194,(R Z3233 u64 64),Z194,Z194⟩,Z1044,Z1772,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z309,Z3420,Z309,Z309⟩,Z1198,(R Z1998 u40 40),(R u49 Z2688 49)⟩,⟨⟨Z548,Z3581,Z548,Z548⟩,(R u89 Z1381 89),(R u41 Z2171 41),Z2832⟩,⟨⟨(R u80 Z755 80),Z3805,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1551,Z2333,(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3130 u57 57),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z896,Z3855,Z896,Z896⟩,Z1594,Z2369⟩,⟨⟨Z247,(R u96 Z3300 96),Z247,Z247⟩,Z1103,Z1855,(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z343,Z3462,Z343,Z343⟩,(R u96 Z1247 96),Z2057,Z2744⟩,⟨⟨Z620,Z3670,Z620,Z620⟩,Z1436,Z2231,Z2958⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3164,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z942,Z3874,Z942,Z942⟩,(R u96 (R u80 Z1651 80) 96),Z2390⟩,⟨⟨Z269,Z3325,Z269,Z269⟩,Z1142,Z1901,(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨(R Z402 u68 68),Z3515,(R Z402 u68 68),(R Z402 u68 68)⟩,(R u25 Z1295 25),(R u41 Z2085 41),Z2792⟩,⟨⟨Z681,Z3708,Z681,Z681⟩,(R u89 Z1484 89),Z2263,(R Z2997 u121 121)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3207,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z992 4),Z3898,(R u4 Z992 4),(R u4 Z992 4)⟩,Z1750,Z2426⟩,⟨⟨Z294,Z3375,Z294,Z294⟩,(R Z1172 u24 24),Z1955,(R u116 Z2670 116)⟩,⟨⟨(R Z508 u73 73),Z3555,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1341,(R u41 Z2127 41),Z2817⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,(R u96 Z1530 96),(R u105 Z2303 105),Z3032⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3249,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1067 u17 17),(R Z1788 u33 33),(R u80 Z2476 80)⟩,⟨⟨Z317,Z3428,Z317,Z317⟩,(R u96 Z1229 96),Z2009,(R u49 Z2698 49)⟩,⟨⟨(R Z562 u73 73),Z3608,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1394,(R u41 Z2185 41),Z2836⟩,⟨⟨(R u80 Z805 80),Z3814,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1569,Z2341,(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3135,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z920,Z3860,Z920,Z920⟩,Z1605,Z2375⟩,⟨⟨Z255,(R u96 Z3308 96),Z255,Z255⟩,Z1113,Z1873,(R u113 Z2557 113)⟩,⟨⟨Z347,Z3467,Z347,Z347⟩,(R u25 Z1261 25),Z2061,Z2748⟩,⟨⟨Z634,Z3680,Z634,Z634⟩,Z1447,Z2236,Z2963⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3175,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z967,Z3878,Z967,Z967⟩,Z1723,Z2400⟩,⟨⟨Z277,Z3331,Z277,Z277⟩,(R Z1146 u118 118),(R Z1922 u97 97),(R u113 Z2616 113)⟩,⟨⟨Z472,Z3528,Z472,Z472⟩,Z1314,(R u105 Z2101 105),Z2796⟩,⟨⟨(R Z692 u16 16),Z3716,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1497,Z2271,Z3006⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3211,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1017,Z3907,Z1017,Z1017⟩,Z1755,Z2431⟩,⟨⟨Z300,Z3393,Z300,Z300⟩,Z1186,Z1968,(R u116 Z2674 116)⟩,⟨⟨Z517,Z3561,Z517,Z517⟩,(R u25 Z1354 25),(R u105 Z2148 105),Z2821⟩,⟨⟨Z743,Z3769,Z743,Z743⟩,(R u96 Z1537 96),(R u105 Z2313 105),(R Z3046 u121 121)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3258,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1072,Z1797,(R u49 Z2495 49)⟩,⟨⟨Z323,Z3434,Z323,Z323⟩,Z1233,Z2017,(R u113 Z2718 113)⟩,⟨⟨Z568,Z3632,Z568,Z568⟩,Z1408,(R u105 Z2199 105),(R (R (R Z2861 u40 40) u52 52) u64 64)⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z3826,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,Z1573,Z2345,(R u116 Z3086 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3101,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 (R u80 Z820 80) 96),Z3831,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,(R u96 Z1584 96),Z2357⟩,⟨⟨(R u65 Z226 65),Z3263,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1083,(R Z1815 u97 97),Z2522⟩,⟨⟨Z333,Z3451,Z333,Z333⟩,Z1239,Z2022,(R u113 Z2726 113)⟩,⟨⟨(R u4 Z580 4),Z3649,(R u4 Z580 4),(R u4 Z580 4)⟩,(R u96 Z1425 96),(R u105 Z2210 105),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3146,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z3866,Z927,Z927⟩,(R u96 (R u80 Z1642 80) 96),Z2382⟩,⟨⟨Z261,Z3318,Z261,Z261⟩,(R Z1118 u24 24),Z1886,(R u49 Z2588 49)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3500,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2068,Z2753⟩,⟨⟨(R Z670 u73 73),Z3688,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u25 Z1464 25),Z2242,Z2985⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3184 u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,Z3883,Z979,Z979⟩,Z1729,Z2413⟩,⟨⟨Z286,Z3341,Z286,Z286⟩,Z1162,Z1943,(R u116 Z2663 116)⟩,⟨⟨(R Z484 u9 9),Z3536,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u89 Z1319 89),(R u41 Z2119 41),Z2804⟩,⟨⟨(R u80 Z701 80),Z3741,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1517,(R u41 Z2287 41),Z3017⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3227,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u116 Z1030 116),Z3914,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1765,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z306,Z3412,Z306,Z306⟩,Z1195,(R Z1975 u118 118),(R u49 Z2682 49)⟩,⟨⟨Z531,Z3572,Z531,Z531⟩,(R u89 Z1378 89),(R u105 Z2153 105),Z2829⟩,⟨⟨(R Z749 u16 16),Z3778,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u96 Z1542 96),Z2329,Z3056⟩⟩⟩,⟨⟨⟨⟨Z35,Z3109,Z35,Z35⟩,⟨Z883,Z3848,Z883,Z883⟩,(R u96 Z1588 96),Z2365⟩,⟨⟨(R u65 Z237 65),(R u96 Z3294 96),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1094 u81 81),(R u116 Z1847 116),(R u49 Z2531 49)⟩,⟨⟨Z340,Z3456,Z340,Z340⟩,(R u96 Z1244 96),Z2027,Z2738⟩,⟨⟨(R u80 Z604 80),Z3665,(R u80 Z604 80),(R u80 Z604 80)⟩,(R u96 Z1431 96),Z2228,(R Z2890 u118 118)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z3157 u121 121),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z934 u81 81),Z3871,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u96 Z1647 96),Z2387⟩,⟨⟨Z265,Z3322,Z265,Z265⟩,Z1122,(R Z1897 u33 33),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨(R u80 Z393 80),Z3510,(R u80 Z393 80),(R u80 Z393 80)⟩,(R u25 Z1292 25),Z2078,Z2789⟩,⟨⟨Z678,Z3703,Z678,Z678⟩,(R u89 Z1474 89),Z2258,Z2991⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3203,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z986 u81 81),Z3893,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1736 u33 33),Z2423⟩,⟨⟨Z291,Z3366,Z291,Z291⟩,(R Z1169 u24 24),(R Z1948 u40 40),(R u116 Z2667 116)⟩,⟨⟨Z501,Z3542,Z501,Z501⟩,(R u89 Z1323 89),(R u41 Z2124 41),Z2813⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,(R Z1522 u32 32),(R u41 Z2294 41),(R Z3025 u57 57)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3234 u64 64),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1045,Z1773,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z310,Z3424,Z310,Z310⟩,Z1199,(R Z1999 u40 40),(R u49 Z2692 49)⟩,⟨⟨(R Z559 u73 73),Z3594,(R Z559 u73 73),(R Z559 u73 73)⟩,(R u89 Z1382 89),(R u41 Z2172 41),Z2833⟩,⟨⟨(R u80 Z757 80),Z3806,(R u80 Z757 80),(R u80 Z757 80)⟩,Z1553,Z2337,(R Z3076 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3131 u57 57),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z902,Z3856,Z902,Z902⟩,Z1596,Z2372⟩,⟨⟨Z249,(R u96 Z3303 96),Z249,Z249⟩,Z1104,(R u116 Z1858 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z344,Z3463,Z344,Z344⟩,Z1250,Z2058,Z2745⟩,⟨⟨Z621,Z3672,Z621,Z621⟩,(R u96 Z1437 96),Z2233,Z2959⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3165,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z943,Z3875,Z943,Z943⟩,(R u96 (R u80 Z1652 80) 96),Z2391⟩,⟨⟨Z270,Z3326,Z270,Z270⟩,(R Z1143 u118 118),Z1905,(R u113 Z2612 113)⟩,⟨⟨Z459,Z3521,Z459,Z459⟩,(R u25 Z1296 25),(R u41 Z2086 41),Z2793⟩,⟨⟨Z688,Z3710,Z688,Z688⟩,(R u89 Z1486 89),Z2264,Z2999⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3208 u118 118),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z997 4),Z3901,(R u4 Z997 4),(R u4 Z997 4)⟩,Z1751,Z2427⟩,⟨⟨Z295,Z3385,Z295,Z295⟩,(R Z1173 u24 24),Z1957,(R u116 Z2671 116)⟩,⟨⟨(R Z509 u73 73),Z3557,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u25 Z1344 25),Z2143,Z2818⟩,⟨⟨Z740,Z3764,Z740,Z740⟩,Z1534,(R u105 Z2307 105),Z3042⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3250,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1068 u17 17),(R Z1789 u33 33),Z2482⟩,⟨⟨Z318,Z3430,Z318,Z318⟩,Z1230,Z2014,(R u49 Z2699 49)⟩,⟨⟨(R Z564 u73 73),Z3612,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1402,(R u41 Z2186 41),Z2837⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z3822,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,Z1570,Z2342,Z3081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3139,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z921,Z3861,Z921,Z921⟩,(R u96 (R u80 Z1635 80) 96),Z2377⟩,⟨⟨Z256,(R u96 Z3309 96),Z256,Z256⟩,Z1114,Z1874,(R u113 Z2558 113)⟩,⟨⟨Z348,Z3491,Z348,Z348⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2062,Z2749⟩,⟨⟨(R Z643 u9 9),Z3682,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1453 25),Z2237,(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3176,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,Z3879,Z968,Z968⟩,Z1724,Z2401⟩,⟨⟨Z281,Z3333,Z281,Z281⟩,(R Z1147 u118 118),(R Z1923 u97 97),(R u116 Z2659 116)⟩,⟨⟨Z476,Z3530,Z476,Z476⟩,(R u89 Z1315 89),(R u105 Z2102 105),Z2797⟩,⟨⟨(R Z693 u16 16),Z3719,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1500,Z2272,Z3007⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3222,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u116 Z1019 116),Z3908,(R u116 Z1019 116),(R u116 Z1019 116)⟩,Z1756,Z2432⟩,⟨⟨Z302,Z3394,Z302,Z302⟩,Z1187,(R Z1971 u118 118),(R u116 Z2675 116)⟩,⟨⟨Z518,Z3564,Z518,Z518⟩,(R u25 Z1355 25),(R u105 Z2149 105),Z2822⟩,⟨⟨(R Z745 u16 16),Z3771,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u96 Z1538 96),(R u105 Z2314 105),(R Z3047 u121 121)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3259,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1076,Z1798,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z326,Z3436,Z326,Z326⟩,Z1234,Z2018,(R u113 Z2719 113)⟩,⟨⟨Z569,Z3637,Z569,Z569⟩,Z1409,(R u105 Z2200 105),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩,⟨⟨(R u96 (R u80 Z815 80) 96),Z3827,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,(R Z1575 u32 32),Z2346,(R u116 Z3087 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3105,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u80 Z822 80) 96),Z3832,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,(R u96 Z1585 96),Z2358⟩,⟨⟨(R u65 Z227 65),Z3291,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1084,(R Z1817 u97 97),(R u49 Z2527 49)⟩,⟨⟨Z334,Z3452,Z334,Z334⟩,Z1240,Z2024,(R Z2731 u118 118)⟩,⟨⟨(R u4 Z585 4),Z3651,(R u4 Z585 4),(R u4 Z585 4)⟩,(R u96 Z1426 96),(R u105 Z2211 105),(R u116 Z2871 116)⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3147,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z928,Z3868,Z928,Z928⟩,(R u96 (R u80 Z1644 80) 96),Z2384⟩,⟨⟨Z262,Z3319,Z262,Z262⟩,(R Z1119 u24 24),(R Z1892 u33 33),(R u49 Z2589 49)⟩,⟨⟨(R u80 Z381 80),Z3505,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1288,Z2069,Z2754⟩,⟨⟨Z671,Z3697,Z671,Z671⟩,(R u25 Z1465 25),Z2243,Z2987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3190,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z981,Z3884,Z981,Z981⟩,Z1730,Z2414⟩,⟨⟨Z288,Z3351,Z288,Z288⟩,Z1164,(R Z1945 u40 40),(R u116 Z2664 116)⟩,⟨⟨Z497,Z3538,Z497,Z497⟩,(R u89 Z1320 89),(R u41 Z2121 41),Z2805⟩,⟨⟨(R u80 Z712 80),Z3756,(R u80 Z712 80),(R u80 Z712 80)⟩,Z1518,(R u41 Z2288 41),Z3018⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3228,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1036 u68 68),Z3915,(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z1770,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z307,Z3417,Z307,Z307⟩,Z1196,(R Z1976 u118 118),(R u49 Z2686 49)⟩,⟨⟨(R Z536 u9 9),Z3575,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u89 Z1379 89),Z2169,Z2830⟩,⟨⟨(R u80 Z752 80),Z3782,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1544,Z2331,(R (R Z3073 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3121,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z894,Z3852,Z894,Z894⟩,(R u96 Z1589 96),Z2366⟩,⟨⟨(R u65 Z239 65),(R u96 Z3297 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1095,(R u116 Z1850 116),(R u49 Z2532 49)⟩,⟨⟨Z341,Z3458,Z341,Z341⟩,(R u96 Z1245 96),Z2028,Z2742⟩,⟨⟨(R Z615 u68 68),Z3666,(R Z615 u68 68),(R Z615 u68 68)⟩,(R u96 Z1432 96),Z2229,Z2946⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3158,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z936,Z3872,Z936,Z936⟩,(R u96 (R u80 Z1648 80) 96),Z2388⟩,⟨⟨Z266,Z3323,Z266,Z266⟩,Z1127,Z1899,(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨(R u80 Z394 80),Z3512,(R u80 Z394 80),(R u80 Z394 80)⟩,(R u25 Z1293 25),Z2081,Z2790⟩,⟨⟨Z679,Z3704,Z679,Z679⟩,(R u89 Z1478 89),Z2259,(R Z2993 u121 121)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z3205 u118 118),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z988 u81 81),Z3896,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1737 u33 33),Z2424⟩,⟨⟨Z292,Z3368,Z292,Z292⟩,(R Z1170 u24 24),Z1949,(R u116 Z2668 116)⟩,⟨⟨Z505,Z3543,Z505,Z505⟩,(R u89 Z1324 89),(R u41 Z2125 41),Z2815⟩,⟨⟨Z736,Z3761,Z736,Z736⟩,(R u96 Z1528 96),(R u41 Z2295 41),Z3030⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z3235 u64 64),(R u1 Z199 1),(R u1 Z199 1)⟩,Z1046,Z1782,(R u80 Z2465 80)⟩,⟨⟨Z314,Z3425,Z314,Z314⟩,Z1200,(R Z2001 u40 40),(R u49 Z2693 49)⟩,⟨⟨(R Z560 u73 73),Z3595,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u89 Z1383 89),(R u41 Z2173 41),Z2834⟩,⟨⟨(R u80 Z759 80),Z3810,(R u80 Z759 80),(R u80 Z759 80)⟩,Z1567,Z2339,(R (R Z3077 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3133,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z906 u17 17),Z3857,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1597,Z2373⟩,⟨⟨Z250,(R u96 Z3305 96),Z250,Z250⟩,Z1105,(R Z1866 u68 68),(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z345,Z3464,Z345,Z345⟩,(R u25 Z1256 25),Z2059,Z2746⟩,⟨⟨Z622,Z3675,Z622,Z622⟩,(R u96 Z1438 96),Z2234,Z2960⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3166,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z955,Z3876,Z955,Z955⟩,(R u96 Z1654 96),Z2392⟩,⟨⟨Z272,Z3327,Z272,Z272⟩,(R Z1144 u118 118),Z1913,(R u113 Z2613 113)⟩,⟨⟨Z470,Z3524,Z470,Z470⟩,(R u25 Z1297 25),(R u41 Z2090 41),Z2794⟩,⟨⟨Z689,Z3713,Z689,Z689⟩,(R u89 Z1490 89),Z2265,Z3004⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3209 u118 118),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z1003 4),Z3902,(R u4 Z1003 4),(R u4 Z1003 4)⟩,Z1752,Z2428⟩,⟨⟨Z297,Z3390,Z297,Z297⟩,Z1174,Z1959,(R u116 Z2672 116)⟩,⟨⟨(R Z510 u73 73),Z3559,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u25 Z1345 25),(R u105 Z2144 105),Z2819⟩,⟨⟨Z741,Z3765,Z741,Z741⟩,Z1535,(R u105 Z2308 105),Z3043⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3253,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1070,(R Z1791 u33 33),(R u49 Z2490 49)⟩,⟨⟨Z319,Z3432,Z319,Z319⟩,Z1231,Z2015,(R u49 Z2700 49)⟩,⟨⟨Z565,Z3613,Z565,Z565⟩,Z1403,Z2195,Z2838⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z3823,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,Z1571,Z2343,Z3082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3140,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z922,Z3862,Z922,Z922⟩,(R u96 Z1636 96),Z2378⟩,⟨⟨Z257,(R u96 Z3310 96),Z257,Z257⟩,Z1115,Z1875,Z2575⟩,⟨⟨Z352,Z3493,Z352,Z352⟩,(R u89 Z1272 89),Z2063,Z2750⟩,⟨⟨(R Z644 u9 9),Z3683,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1454 25),Z2239,(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3179 u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,Z3880,Z969,Z969⟩,Z1725,Z2402⟩,⟨⟨Z282,Z3335,Z282,Z282⟩,Z1148,Z1924,(R u116 Z2660 116)⟩,⟨⟨Z477,Z3531,Z477,Z477⟩,(R u89 Z1316 89),(R u105 Z2106 105),Z2801⟩,⟨⟨(R Z694 u16 16),Z3722,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1508,Z2276,Z3008⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3223,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u116 Z1022 116),Z3909,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1757,Z2433⟩,⟨⟨Z303,Z3395,Z303,Z303⟩,Z1189,Z1972,(R u116 Z2676 116)⟩,⟨⟨Z519,Z3566,Z519,Z519⟩,(R u25 Z1356 25),(R u105 Z2150 105),Z2823⟩,⟨⟨(R Z746 u16 16),Z3773,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u96 Z1539 96),(R u105 Z2319 105),(R Z3049 u121 121)⟩⟩,⟨⟨⟨Z218,Z3260,Z218,Z218⟩,Z1077,Z1808,(R u113 Z2507 113)⟩,⟨⟨Z329,Z3437,Z329,Z329⟩,(R u96 Z1235 96),Z2019,(R u113 Z2720 113)⟩,⟨⟨(R u4 Z573 4),Z3639,(R u4 Z573 4),(R u4 Z573 4)⟩,Z1410,(R u105 Z2207 105),(R (R (R Z2863 u24 24) u40 40) u52 52)⟩,⟨⟨(R u80 Z816 80),Z3828,(R u80 Z816 80),(R u80 Z816 80)⟩,(R u96 Z1581 96),Z2347,(R u116 Z3092 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p688616 ok688616)

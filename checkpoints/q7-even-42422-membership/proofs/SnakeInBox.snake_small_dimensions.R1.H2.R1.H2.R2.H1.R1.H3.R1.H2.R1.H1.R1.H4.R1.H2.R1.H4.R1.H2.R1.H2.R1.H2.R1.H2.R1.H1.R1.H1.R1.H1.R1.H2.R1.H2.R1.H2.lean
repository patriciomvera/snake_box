import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7449960491) (lf 57349) (lf 57349)) (node (lf 48929945346069) (lf 3227925) (lf 48929945346069) (lf 48929945346069)) (lf 1532085) (lf 8781650092566125265038)) (node (node (lf 40133852209157) (lf 140203773452495) (lf 40133852209157) (lf 40133852209157)) (node (lf 10551816850382935736334) (lf 3359031) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 136901614280873) (lf 14564384967)) (node (node (lf 24740957888517) (lf 13872496543863466164280) (lf 24740957888517) (lf 24740957888517)) (node (lf 100616656707719) (lf 3514795) (lf 100616656707719) (lf 100616656707719)) (lf 1613893) (lf 6510305357)) (node (node (lf 6420178585566483398790) (lf 140204310257855) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 164929764360204) (lf 1294366) (lf 164929764360204) (lf 164929764360204)) (lf 972891882211819656) (lf 15101321425))) (node (node (node (lf 2483200005) (lf 16980467917) (lf 2483200005) (lf 2483200005)) (node (lf 14563877001) (lf 3277083) (lf 14563877001) (lf 14563877001)) (lf 16443220149) (lf 123709085556881)) (node (node (lf 110510650499205) (lf 17248952529) (lf 110510650499205) (lf 110510650499205)) (node (lf 10671595665) (lf 3293509) (lf 10671595665) (lf 10671595665)) (lf 12819325099) (lf 53332287332425)) (node (node (lf 112709673787525) (lf 1153058410180837560) (lf 112709673787525) (lf 112709673787525)) (node (lf 10920724715757726105608) (lf 3391851) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1026932878649892996) (lf 12839366270349736509468)) (node (node (lf 14026940559) (lf 141303956250849) (lf 14026940559) (lf 14026940559)) (lf 25841409253391) (lf 120410416439435) (lf 7047258149))) (node (node (node (lf 1543577607) (lf 1135035764260307116) (lf 1543577607) (lf 1543577607)) (node (lf 102814874558603) (lf 3227943) (lf 102814874558603) (lf 102814874558603)) (lf 93696104730989123407757334) (lf 1794263)) (node (node (lf 5033271307) (lf 139104933028053) (lf 5033271307) (lf 5033271307)) (node (lf 29140078370853) (lf 3457357) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 136903762043033)) (node (node (lf 43431850270731) (lf 139105067032763) (lf 43431850270731) (lf 43431850270731)) (node (lf 828755251310133384) (lf 3342709) (lf 828755251310133384) (lf 828755251310133384)) (lf 127007083520135) (lf 69825364418639)) (node (node (lf 10182981059645553156100) (lf 3326211) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 131404458762415) (lf 114912724033677) (lf 7986798663))) (node (node (node (lf 13355835527) (lf 61029808201775) (lf 13355835527) (lf 13355835527)) (node (lf 10537361549) (lf 3457325) (lf 10537361549) (lf 10537361549)) (lf 31339772715033) (lf 16443416725)) (node (node (lf 13624369291) (lf 140204444672215) (lf 13624369291) (lf 13624369291)) (node (lf 1026915284316102788) (lf 3539287) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 105015911243935) (lf 778331)) (node (node (lf 87420906365067) (lf 16980549821) (lf 87420906365067) (lf 87420906365067)) (node (lf 129204361732267) (lf 3244411) (lf 129204361732267) (lf 129204361732267)) (lf 12101532526851584983048) (lf 140202699612367)) (node (node (lf 47830433718279) (lf 3326217) (lf 47830433718279) (lf 47830433718279)) (lf 97318524493969) (lf 100949364644899552838074382) (lf 66528037642341)))) (node (node (node (node (lf 1106053) (lf 13355992209000575352874) (lf 1106053) (lf 1106053)) (node (lf 31337759285257) (lf 3162391) (lf 31337759285257) (lf 31337759285257)) (lf 3825639461) (lf 132505178595533)) (node (node (lf 40134926016521) (lf 9372026984762366017742) (lf 40134926016521) (lf 40134926016521)) (node (lf 10551960982613777367054) (lf 3309887) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1116994424628740248) (lf 16577716439)) (node (node (lf 80999653353768227677749252) (lf 13872496542763149099064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 127005338427527) (lf 3228003) (lf 127005338427527) (lf 127005338427527)) (lf 11953868503918762827780) (lf 6107537437)) (node (node (lf 1187857) (lf 9445881521099197104318) (lf 1187857) (lf 1187857)) (node (lf 103915460059301) (lf 1638472) (lf 103915460059301) (lf 103915460059301)) (lf 58829174317131) (lf 1153045214564909264))) (node (node (node (lf 9463472261) (lf 16175112397) (lf 9463472261) (lf 9463472261)) (node (lf 17044376608779) (lf 3359007) (lf 17044376608779) (lf 17044376608779)) (lf 9002857885867424645268) (lf 132505178546321)) (node (node (lf 92919001391241) (lf 2007157) (lf 92919001391241) (lf 92919001391241)) (node (lf 15100797073) (lf 3293511) (lf 15100797073) (lf 15100797073)) (lf 16845856939) (lf 48933972287513)) (node (node (lf 95118293049477) (lf 69827377979451) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318121824421) (lf 3244399) (lf 97318121824421) (lf 97318121824421)) (lf 47834058006599) (lf 53332690034767)) (node (node (lf 11879456905) (lf 1157564758855909600) (lf 11879456905) (lf 11879456905)) (lf 61027123585063) (lf 1679437) (lf 2007269))) (node (node (node (lf 2617368583) (lf 62129856929839) (lf 2617368583) (lf 2617368583)) (node (lf 120409073901723) (lf 3408169) (lf 120409073901723) (lf 120409073901723)) (lf 16577405111) (lf 5973385237)) (node (node (lf 2885902347) (lf 136905641074869) (lf 2885902347) (lf 2885902347)) (node (lf 55528088969221) (lf 3408207) (lf 55528088969221) (lf 55528088969221)) (lf 8523341883) (lf 136903762026697)) (node (node (lf 25840603766799) (lf 1144052860663447770) (lf 25840603766799) (lf 25840603766799)) (node (lf 32438747504683) (lf 3277175) (lf 32438747504683) (lf 32438747504683)) (lf 963883583378350214) (lf 105785658228184424664186958)) (node (node (lf 117110136316053) (lf 3424517) (lf 117110136316053) (lf 117110136316053)) (lf 131403384971431) (lf 1695823) (lf 16040911047))) (node (node (node (lf 7305658333200028598407) (lf 140203907735787) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 846763051944411276) (lf 3408175) (lf 846763051944411276) (lf 846763051944411276)) (lf 31339638497305) (lf 5973401671)) (node (node (lf 15944059559947) (lf 136905775308983) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239724216359) (lf 3244381) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 6376087627)) (node (node (lf 96216999387271) (lf 69826438225983) (lf 96216999387271) (lf 96216999387271)) (node (lf 129205167055019) (lf 3391869) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614661) (lf 122609976598687)) (node (node (lf 47832447049751) (lf 3326221) (lf 47832447049751) (lf 47832447049751)) (lf 132503030833321) (lf 122609439695047) (lf 66527500738601)))) (node (node (node (node (lf 1089541) (lf 1925291) (lf 1089541) (lf 1089541)) (node (lf 10330428896601853558792) (lf 3326231) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7852171301) (lf 114912858284177)) (node (node (lf 84122371432583) (lf 202317723713640) (lf 84122371432583) (lf 84122371432583)) (node (lf 14966579355) (lf 3408193) (lf 14966579355) (lf 14966579355)) (lf 8254906427) (lf 9076798002144061472918)) (node (node (lf 86321394720907) (lf 136905775325369) (lf 86321394720907) (lf 86321394720907)) (node (lf 22542605918217) (lf 3391845) (lf 22542605918217) (lf 22542605918217)) (lf 125907840344261) (lf 6510256157)) (node (node (lf 1224988445433233416) (lf 141304359002353) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11611234445) (lf 1966192) (lf 11611234445) (lf 11611234445)) (lf 12175328519691929477130) (lf 194620672491620))) (node (node (node (lf 11074117765) (lf 16174915757) (lf 11074117765) (lf 11074117765)) (node (lf 50031738740763) (lf 3490079) (lf 50031738740763) (lf 50031738740763)) (lf 3825655831) (lf 8855446076609906966672)) (node (node (lf 6198790635083801870468) (lf 66528306044981) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15100747921) (lf 3457353) (lf 15100747921) (lf 15100747921)) (lf 139100906021037) (lf 66526963769369)) (node (node (lf 6346382602072256233604) (lf 69827243499579) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318121824393) (lf 3408241) (lf 97318121824393) (lf 97318121824393)) (lf 56629748359175) (lf 69825498701911)) (node (node (lf 15944596496389) (lf 3195139) (lf 15944596496389) (lf 15944596496389)) (lf 11142328850567594852390) (lf 1495237412451287052) (lf 15369543845))) (node (node (node (lf 4765048839) (lf 69826572574799) (lf 4765048839) (lf 4765048839)) (node (lf 981886983952621706) (lf 3522857) (lf 981886983952621706) (lf 981886983952621706)) (lf 12282290327) (lf 7852433477)) (node (node (lf 9597722763) (lf 2023543) (lf 9597722763) (lf 9597722763)) (node (lf 10773348927599102173188) (lf 3162451) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 4228243487) (lf 123709622395033)) (node (node (lf 43432789794827) (lf 2072701) (lf 43432789794827) (lf 43432789794827)) (node (lf 58827831877675) (lf 3424633) (lf 58827831877675) (lf 58827831877675)) (lf 48933166964805) (lf 140202833862875)) (node (node (lf 810733705035423876) (lf 3547567) (lf 810733705035423876) (lf 810733705035423876)) (lf 8781505959783715651750) (lf 61029271330887) (lf 15503777959))) (node (node (node (lf 40133315338247) (lf 132507192058063) (lf 40133315338247) (lf 40133315338247)) (node (lf 52228882915351) (lf 3162419) (lf 52228882915351) (lf 52228882915351)) (lf 8120639529) (lf 6376054855)) (node (node (lf 42333143932939) (lf 1144050661371592886) (lf 42333143932939) (lf 42333143932939)) (node (lf 30239724199943) (lf 3244383) (lf 30239724199943) (lf 30239724199943)) (lf 1144019321196298398) (lf 8255135771)) (node (node (lf 113811198713999) (lf 14093884494345342271550) (lf 113811198713999) (lf 113811198713999)) (node (lf 1053944578930204810) (lf 3359103) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 119310502125705) (lf 9371954918371161194654)) (node (node (lf 100615985488007) (lf 3326223) (lf 100615985488007) (lf 100615985488007)) (lf 1080961229026328744) (lf 131405532717199) (lf 62129453998121)))) (node (node (node (node (lf 4630585349) (lf 15772246187) (lf 4630585349) (lf 4630585349)) (node (lf 10330573028832560971784) (lf 3490073) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12416622757) (lf 123709085556937)) (node (node (lf 110511187370119) (lf 24696987752) (lf 110511187370119) (lf 110511187370119)) (node (lf 14966841503) (lf 3522881) (lf 14966841503) (lf 14966841503)) (lf 11585104751532957843482) (lf 53332287348761)) (node (node (lf 112710479093899) (lf 1153058410315284664) (lf 112710479093899) (lf 112710479093899)) (node (lf 31338833158153) (lf 3211625) (lf 31338833158153) (lf 31338833158153)) (lf 125907571875973) (lf 8389304397)) (node (node (lf 9731956877) (lf 141304358904033) (lf 9731956877) (lf 9731956877)) (lf 12684992677) (lf 113813212455051) (lf 15705358564))) (node (node (node (lf 13221798021) (lf 16980222125) (lf 13221798021) (lf 13221798021)) (node (lf 10404369013426501148682) (lf 3309861) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 7986470967) (lf 745559)) (node (node (lf 1138699) (lf 13724936103172250435636) (lf 1138699) (lf 1138699)) (node (lf 123155906789520) (lf 3260747) (lf 123155906789520) (lf 123155906789520)) (lf 139100905971869) (lf 123709622509769)) (node (node (lf 7527046286980976582788) (lf 140204713140443) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716705222793) (lf 3506545) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (lf 97318524510375) (lf 13758980293) (lf 7047274567))) (node (node (node (lf 11208302727) (lf 69826438324271) (lf 11208302727) (lf 11208302727)) (node (lf 1946378253) (lf 3326251) (lf 1946378253) (lf 1946378253)) (lf 1515577) (lf 16443449557)) (node (node (lf 10403045515) (lf 13798732086666477748278) (lf 10403045515) (lf 10403045515)) (node (lf 125905692598437) (lf 3293523) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 9150593986187843240088)) (node (node (lf 43433863667727) (lf 139105067245757) (lf 43433863667727) (lf 43433863667727)) (node (lf 10994736881380184383498) (lf 3539321) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 57729259986953) (lf 123710025162911)) (node (node (lf 17044108140551) (lf 3457287) (lf 17044108140551) (lf 17044108140551)) (lf 8781505959233624260750) (lf 12322848423038629232654) (lf 62129454243881))) (node (node (node (lf 13745036271621) (lf 132507191861423) (lf 13745036271621) (lf 13745036271621)) (node (lf 34636696838159) (lf 3309875) (lf 34636696838159) (lf 34636696838159)) (lf 101717107875993) (lf 5839052823)) (node (node (lf 42332338626565) (lf 66528440295513) (lf 42332338626565) (lf 42332338626565)) (node (lf 10847144912193109417990) (lf 3408225) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 21475344440) (lf 16846119115)) (node (node (lf 96217938911367) (lf 140204578889967) (lf 96217938911367) (lf 96217938911367)) (node (lf 1351104630041640972) (lf 3539327) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 972891882211819716) (lf 1843297)) (node (node (lf 963870386419851398) (lf 3457297) (lf 963870386419851398) (lf 963870386419851398)) (lf 483381) (lf 8781650092566125297862) (lf 108807751456828358694338600))))) (node (node (node (node (node (lf 90117) (lf 8255266891) (lf 90117) (lf 90117)) (node (lf 31337759301641) (lf 3277077) (lf 31337759301641) (lf 31337759301641)) (lf 1532087) (lf 8781650092016033906830)) (node (node (lf 40134925950981) (lf 140203773452463) (lf 40134925950981) (lf 40134925950981)) (node (lf 10551960965571011592206) (lf 3178809) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 136901614280857) (lf 16577667287)) (node (node (lf 42333143932933) (lf 13872496543863466033208) (lf 42333143932933) (lf 42333143932933)) (node (lf 127005875314855) (lf 3539297) (lf 127005875314855) (lf 127005875314855)) (lf 46734412161093) (lf 8389402715)) (node (node (lf 7600770206283894702214) (lf 9445881521099734106334) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511147) (lf 1376296) (lf 103915728511147) (lf 103915728511147)) (lf 972891882211803272) (lf 17248821471))) (node (node (node (lf 4630683653) (lf 16980467885) (lf 4630683653) (lf 4630683653)) (node (lf 14564139161) (lf 3293467) (lf 14564139161) (lf 14564139161)) (lf 12148056213) (lf 132505178579089)) (node (node (lf 92919001325701) (lf 17248952497) (lf 92919001325701) (lf 92919001325701)) (node (lf 15100797085) (lf 3342661) (lf 15100797085) (lf 15100797085)) (lf 12819325083) (lf 66526963769429)) (node (node (lf 95118293082253) (lf 2056315) (lf 95118293082253) (lf 95118293082253)) (node (lf 10920940896786378440740) (lf 3457387) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 1026937276696404100) (lf 12839492374438240485404)) (node (node (lf 9731940489) (lf 1157564759124410608) (lf 9731940489) (lf 9731940489)) (lf 61026049810471) (lf 1053962173398221003) (lf 7852564517))) (node (node (node (lf 2617319431) (lf 1957999) (lf 2617319431) (lf 2617319431)) (node (lf 120407060603019) (lf 3260711) (lf 120407060603019) (lf 120407060603019)) (lf 12819308727) (lf 14631485652)) (node (node (lf 1812062219) (lf 139104933028021) (lf 1812062219) (lf 1812062219)) (node (lf 24741763391493) (lf 3490125) (lf 24741763391493) (lf 24741763391493)) (lf 1564735) (lf 123709622493385)) (node (node (lf 17043571204103) (lf 140204578791643) (lf 17043571204103) (lf 17043571204103)) (node (lf 828759099802173576) (lf 3211639) (lf 828759099802173576) (lf 828759099802173576)) (lf 127008023109831) (lf 52232641437727)) (node (node (lf 86321931657349) (lf 3350935) (lf 86321931657349) (lf 86321931657349)) (lf 131403519221903) (lf 14027432077) (lf 7986798631))) (node (node (node (lf 11208417415) (lf 69826438094895) (lf 11208417415) (lf 11208417415)) (node (lf 12684861595) (lf 3506477) (lf 12684861595) (lf 12684861595)) (lf 3825639465) (lf 1098997070629994644)) (node (node (lf 13624500363) (lf 140204444672183) (lf 13624500363) (lf 13624500363)) (node (lf 1026919682362613892) (lf 3211609) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 140200551866543) (lf 745547)) (node (node (lf 96216999387275) (lf 1153060609606975676) (lf 96216999387275) (lf 96216999387275)) (node (lf 102815948431499) (lf 3277179) (lf 102815948431499) (lf 102815948431499)) (lf 99135754527523827993837576) (lf 122610245034143)) (node (node (lf 47832447000599) (lf 3391755) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 114912858300615) (lf 62129454227529)))) (node (node (node (node (lf 1138821) (lf 1958123) (lf 1138821) (lf 1138821)) (node (lf 48929945329673) (lf 3211543) (lf 48929945329673) (lf 48929945329673)) (lf 3825639445) (lf 114912858316945)) (node (node (lf 40134926082057) (lf 9372026984762366017710) (lf 40134926082057) (lf 40134926082057)) (node (lf 10671579287) (lf 3326271) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 16577650887)) (node (node (lf 81000833945388945089052676) (lf 136905775554777) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981128999046) (lf 3260771) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 11953940565910847266820) (lf 8389353501)) (node (node (lf 9346855575561) (lf 9445881518900173848766) (lf 9346855575561) (lf 9346855575561)) (node (lf 95119232770189) (lf 1671244) (lf 95119232770189) (lf 95119232770189)) (lf 43435877294091) (lf 843877))) (node (node (node (lf 10000343173) (lf 16175112365) (lf 10000343173) (lf 10000343173)) (node (lf 32437673631771) (lf 3408159) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 132506252353681)) (node (node (lf 110511187435657) (lf 68727597867109) (lf 110511187435657) (lf 110511187435657)) (node (lf 10537345169) (lf 3342663) (lf 10537345169) (lf 10537345169)) (lf 16845856923) (lf 66526426865689)) (node (node (lf 112710479093893) (lf 68727732002875) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716168335525) (lf 3260783) (lf 101716168335525) (lf 101716168335525)) (lf 56630151028807) (lf 69825498701915)) (node (node (lf 14026940553) (lf 1157563659344281824) (lf 14026940553) (lf 14026940553)) (lf 61026049777679) (lf 5167996997) (lf 1876165))) (node (node (node (lf 4764852231) (lf 69826572574823) (lf 4764852231) (lf 4764852231)) (node (lf 837756402579759242) (lf 3424553) (lf 837756402579759242) (lf 837756402579759242)) (lf 12819292327) (lf 696389)) (node (node (lf 5033385995) (lf 139104664330421) (lf 5033385995) (lf 5033385995)) (node (lf 29140078338053) (lf 3457359) (lf 29140078338053) (lf 29140078338053)) (lf 4228309039) (lf 119311307448473)) (node (node (lf 43432789811215) (lf 1144052860663447738) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841543503883) (lf 3309943) (lf 25841543503883) (lf 25841543503883)) (lf 1035945575462789254) (lf 105785658228184424664186910)) (node (node (lf 99516339626117) (lf 3449251) (lf 99516339626117) (lf 99516339626117)) (lf 131404458746023) (lf 61028197556295) (lf 16040911015))) (node (node (node (lf 1122313) (lf 132507192090831) (lf 1122313) (lf 1122313)) (node (lf 1302559) (lf 3457327) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 7986683991)) (node (node (lf 24740152582155) (lf 140204310323415) (lf 24740152582155) (lf 24740152582155)) (node (lf 25841275035655) (lf 3277149) (lf 25841275035655) (lf 25841275035655)) (lf 140200551833759) (lf 6376087579)) (node (node (lf 113809185431687) (lf 14093884496544902529118) (lf 113809185431687) (lf 113809185431687)) (node (lf 129204361715851) (lf 3416479) (lf 129204361715851) (lf 129204361715851)) (lf 119310502125765) (lf 140202699579551)) (node (node (lf 10256777044238889312262) (lf 3211535) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 132503030833297) (lf 131405532717255) (lf 57731139051561)))) (node (node (node (node (lf 872488965) (lf 16040943819) (lf 872488965) (lf 872488965)) (node (lf 10330573011789929414664) (lf 3408153) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7852171285) (lf 132506252353743)) (node (node (lf 92918464454791) (lf 202317723713640) (lf 92918464454791) (lf 92918464454791)) (node (lf 10671546511) (lf 3440961) (lf 10671546511) (lf 10671546511)) (lf 3959775259) (lf 1777753)) (node (node (lf 95117487743115) (lf 136905641107641) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727112241189) (lf 3424613) (lf 57727112241189) (lf 57727112241189)) (lf 112713432342661) (lf 8389402701)) (node (node (lf 149534722342924) (lf 141304359002337) (lf 149534722342924) (lf 149534722342924)) (node (lf 11879686309) (lf 2031736) (lf 11879686309) (lf 11879686309)) (lf 12175328519692063694858) (lf 1892581))) (node (node (node (lf 13221601413) (lf 16980418765) (lf 13221601413) (lf 13221601413)) (node (lf 10404224882845128286218) (lf 3522847) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 7986421815) (lf 8855446076609772716176)) (node (node (lf 7379382255801213173892) (lf 66528305913909) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 86871888822416) (lf 3490121) (lf 86871888822416) (lf 86871888822416)) (lf 139100906021021) (lf 66526426767385)) (node (node (lf 7526974222789667537028) (lf 13946297033705294348346) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101716168335497) (lf 3441009) (lf 101716168335497) (lf 101716168335497)) (lf 12027736550504451858438) (lf 53332690001951)) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (lf 11142328842320922066958) (lf 114912724082885) (lf 1892455))) (node (node (node (lf 79187223900077411688054791) (lf 69826572574767) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1286173) (lf 3244331) (lf 1286173) (lf 1286173)) (lf 16577388711) (lf 5704818709)) (node (node (lf 10403029131) (lf 69827109511271) (lf 10403029131) (lf 10403029131)) (node (lf 10773348927599370608644) (lf 3195219) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 8523341871) (lf 136904298930329)) (node (node (lf 25840603750407) (lf 208915598884980) (lf 25840603750407) (lf 25840603750407)) (node (lf 58826892337163) (lf 3449251) (lf 58826892337163) (lf 58826892337163)) (lf 57729259987013) (lf 123710025195679)) (node (node (lf 954862087519273109) (lf 3358983) (lf 954862087519273109) (lf 954862087519273109)) (lf 8781442908838841073806) (lf 52232104501263) (lf 1108016365720617126))) (node (node (node (lf 22541666164743) (lf 132507192058031) (lf 22541666164743) (lf 22541666164743)) (node (lf 34636696870927) (lf 3195187) (lf 34636696870927) (lf 34636696870927)) (lf 8120639513) (lf 7986733143)) (node (node (lf 42334217674763) (lf 1117028512710705334) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628003266567) (lf 3293535) (lf 56628003266567) (lf 56628003266567)) (lf 1144019320927797406) (lf 14967070923)) (node (node (lf 96217938911371) (lf 141304358953183) (lf 96217938911371) (lf 96217938911371)) (node (lf 1053944579064422538) (lf 3383707) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 114912455598217) (lf 9371954918371161129118)) (node (node (lf 118208171532423) (lf 3375377) (lf 118208171532423) (lf 118208171532423)) (lf 1080961229026328720) (lf 131406606491847) (lf 66527500509225)))) (node (node (node (node (lf 1409392645) (lf 16980517099) (lf 1409392645) (lf 1409392645)) (node (lf 10268893321) (lf 3522841) (lf 10268893321) (lf 10268893321)) (lf 12416622741) (lf 132505178579145)) (node (node (lf 110512261111943) (lf 17248952559) (lf 110512261111943) (lf 110512261111943)) (node (lf 105014032031887) (lf 3547567) (lf 105014032031887) (lf 105014032031887)) (lf 12819341499) (lf 66526426882121)) (node (node (lf 112711552835723) (lf 9445854497302812229816) (lf 112711552835723) (lf 112711552835723)) (node (lf 57728185999397) (lf 3260777) (lf 57728185999397) (lf 57728185999397)) (lf 125908377247941) (lf 5704884253)) (node (node (lf 9731956873) (lf 141304224751857) (lf 9731956873) (lf 9731956873)) (lf 11611185293) (lf 120410282221707) (lf 1876069))) (node (node (node (lf 7231862348606289805445) (lf 1135039063198040268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 87421711769739) (lf 3326245) (lf 87421711769739) (lf 87421711769739)) (lf 3691307031) (lf 185823505596500)) (node (node (lf 1006739467) (lf 13724918087123332661300) (lf 1006739467) (lf 1006739467)) (node (lf 123155906756752) (lf 3293515) (lf 123155906756752) (lf 123155906756752)) (lf 139100905906333) (lf 136904298930391)) (node (node (lf 1171471) (lf 140204713140411) (lf 1171471) (lf 1171471)) (node (lf 6789194545579406164104) (lf 3539313) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 113812943986823) (lf 69825364451407)) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 105015240155303) (lf 112713566560397) (lf 7047274535))) (node (node (node (lf 13355786375) (lf 61030076637231) (lf 13355786375) (lf 13355786375)) (node (lf 1946329101) (lf 3375405) (lf 1946329101) (lf 1946329101)) (lf 3825655849) (lf 14564368533)) (node (node (lf 11476787339) (lf 13798705064517816729654) (lf 11476787339) (lf 11476787339)) (node (lf 99517145063557) (lf 3342675) (lf 99517145063557) (lf 99517145063557)) (lf 69823216672815) (lf 9150562459341049888920)) (node (node (lf 81605370651179753903570950) (lf 16980598973) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 10994736881380318601226) (lf 3187075) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 57730333745161) (lf 140202833862863)) (node (node (lf 30238650343447) (lf 3522823) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 12322920480632667160590) (lf 66527500755017))) (node (node (node (lf 22541129293829) (lf 140203773485263) (lf 22541129293829) (lf 22541129293829)) (node (lf 52228882882575) (lf 3326259) (lf 52228882882575) (lf 52228882882575)) (lf 136901614297257) (lf 7986667543)) (node (node (lf 24740957921293) (lf 66528440164409) (lf 24740957921293) (lf 24740957921293)) (node (lf 100617059377319) (lf 3440993) (lf 100617059377319) (lf 100617059377319)) (lf 2621502) (lf 14698504347)) (node (node (lf 113810124955783) (lf 140204578889951) (lf 113810124955783) (lf 113810124955783)) (node (lf 164929764409380) (lf 1179664) (lf 164929764409380) (lf 164929764409380)) (lf 7969930299079227113608) (lf 6510338137)) (node (node (lf 1253401) (lf 3490065) (lf 1253401) (lf 1253401)) (lf 483383) (lf 8191291231262545068174) (lf 1925227))))) (node (node (node (node (node (lf 90119) (lf 8255266859) (lf 90119) (lf 90119)) (node (lf 48929945346057) (lf 3293461) (lf 48929945346057) (lf 48929945346057)) (lf 12483739828) (lf 114912858317001)) (node (node (lf 22541666230281) (lf 131407143362735) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551960982613777399830) (lf 3359035) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 136901614182553) (lf 14564384919)) (node (node (lf 42334217674757) (lf 113643491687329514818043960) (lf 42334217674757) (lf 42334217674757)) (node (lf 127004935774343) (lf 3162467) (lf 127004935774343) (lf 127004935774343)) (lf 55530505183301) (lf 6510305309)) (node (node (lf 7600842271574581174410) (lf 9445881521099734106302) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 97318390292621) (lf 1409068) (lf 97318390292621) (lf 97318390292621)) (lf 1663051) (lf 15101272273))) (node (node (node (lf 4630814725) (lf 15772262573) (lf 4630814725) (lf 4630814725)) (node (lf 7969822186296669536392) (lf 3326235) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16443154597) (lf 132506252353737)) (node (node (lf 110511187370117) (lf 16174948529) (lf 110511187370117) (lf 110511187370117)) (node (lf 10671562897) (lf 3211591) (lf 10671562897) (lf 10671562897)) (lf 16845889723) (lf 53332287332377)) (node (node (lf 112710479126669) (lf 69827377979499) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940896786378440712) (lf 3162479) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 1026937276964839556) (lf 12839492371139302883356)) (node (node (lf 11879456909) (lf 1157564759124410592) (lf 11879456909) (lf 11879456909)) (lf 61026049810447) (lf 1053962173263995018) (lf 6778560549))) (node (node (node (lf 4764803079) (lf 69826572574827) (lf 4764803079) (lf 4764803079)) (node (lf 120409073885339) (lf 3309863) (lf 120409073885339) (lf 120409073885339)) (lf 12416639143) (lf 1744981)) (node (node (lf 2885804043) (lf 136905641205973) (lf 2885804043) (lf 2885804043)) (node (lf 55528357437477) (lf 3539277) (lf 55528357437477) (lf 55528357437477)) (lf 4228341807) (lf 136904298930389)) (node (node (lf 25839664226311) (lf 140204578791611) (lf 25839664226311) (lf 25839664226311)) (node (lf 828759099802157192) (lf 3228023) (lf 828759099802157192) (lf 828759099802157192)) (lf 118211393151111) (lf 69825364418591)) (node (node (lf 99516339658901) (lf 3391749) (lf 99516339658901) (lf 99516339658901)) (lf 105015105904807) (lf 13758931085) (lf 6912794663))) (node (node (node (lf 13355901063) (lf 110620845065368920025317422) (lf 13355901063) (lf 13355901063)) (node (lf 103914386186389) (lf 3522861) (lf 103914386186389) (lf 103914386186389)) (lf 3825639449) (lf 1761367)) (node (node (lf 7453250302387237781643) (lf 136905775440087) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1026919682631049348) (lf 3277145) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551866527) (lf 1007707)) (node (node (lf 113809185431691) (lf 2089087) (lf 113809185431691) (lf 113809185431691)) (node (lf 129204227498123) (lf 3309947) (lf 129204227498123) (lf 129204227498123)) (lf 12101532535098123534344) (lf 140202699612319)) (node (node (lf 30238650327047) (lf 3178765) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849681) (lf 131405666967755) (lf 62129454227497)))) (node (node (node (node (lf 1138823) (lf 2056427) (lf 1138823) (lf 1138823)) (node (lf 48932092846101) (lf 3277079) (lf 48932092846101) (lf 48932092846101)) (lf 7852204085) (lf 123709085573321)) (node (node (lf 79791760605864921497911300) (lf 1974385) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10671579279) (lf 3350935) (lf 10671579279) (lf 10671579279)) (lf 4228341803) (lf 14430036119)) (node (node (lf 81000834017446539126980612) (lf 136905775554745) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981531652230) (lf 3309923) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11953940565911115702276) (lf 6510256205)) (node (node (lf 1224988445433233416) (lf 9408965512754617893054) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11611234469) (lf 1687630) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 876645))) (node (node (node (lf 11074084997) (lf 16980517069) (lf 11074084997) (lf 11074084997)) (node (lf 50029859676187) (lf 3440927) (lf 50029859676187) (lf 50029859676187)) (lf 4228325431) (lf 8265082710607389065360)) (node (node (lf 110512261177481) (lf 68727597867093) (lf 110512261177481) (lf 110512261177481)) (node (lf 15100780697) (lf 3408201) (lf 15100780697) (lf 15100780697)) (lf 9224227824150619963546) (lf 66526963769417)) (node (node (lf 112711552835717) (lf 69827243630683) (lf 112711552835717) (lf 112711552835717)) (node (lf 92919941079177) (lf 3285391) (lf 92919941079177) (lf 92919941079177)) (lf 43435608825863) (lf 53332690034719)) (node (node (lf 7674638247921714299016) (lf 3162371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 61027123585039) (lf 5167996941) (lf 1876133))) (node (node (node (lf 2617434119) (lf 62129856897103) (lf 2617434119) (lf 2617434119)) (node (lf 981871590655615114) (lf 3457321) (lf 981871590655615114) (lf 981871590655615114)) (lf 12819292311) (lf 958549)) (node (node (lf 5033517067) (lf 1135043461982748852) (lf 5033517067) (lf 5033517067)) (node (lf 55528894341157) (lf 3490127) (lf 55528894341157) (lf 55528894341157)) (lf 4228309023) (lf 136903762026649)) (node (node (lf 43433863553039) (lf 1135045110511911098) (lf 43433863553039) (lf 43433863553039)) (node (lf 58827026571307) (lf 3342711) (lf 58827026571307) (lf 58827026571307)) (lf 1035945575865442438) (lf 105785658223678075989245982)) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (lf 131403384938639) (lf 61029271330891) (lf 16577781959))) (node (node (node (lf 13745036271623) (lf 132507192090799) (lf 13745036271623) (lf 13745036271623)) (node (lf 17044242358287) (lf 3506479) (lf 17044242358287) (lf 17044242358287)) (lf 66524279119897) (lf 5973401623)) (node (node (lf 42332338626571) (lf 140204310323383) (lf 42332338626571) (lf 42332338626571)) (node (lf 56628003282983) (lf 3342685) (lf 56628003282983) (lf 56628003282983)) (lf 140200551768223) (lf 8255135819)) (node (node (lf 96217938927759) (lf 14093884496544902398014) (lf 96217938927759) (lf 96217938927759)) (node (lf 1053944579064430763) (lf 3473789) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 110514274869385) (lf 140202699514015)) (node (node (lf 10256777044239291965446) (lf 3244303) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 132503030800529) (lf 113813078204559) (lf 66528037642313)))) (node (node (node (node (lf 1409359877) (lf 16040943787) (lf 1409359877) (lf 1409359877)) (node (lf 10330573028832560988180) (lf 3424537) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 11363716797751741415444) (lf 123709085573265)) (node (node (lf 110510650499207) (lf 24696987758) (lf 110510650499207) (lf 110510650499207)) (node (lf 14966579351) (lf 3473729) (lf 14966579351) (lf 14966579351)) (lf 8254873643) (lf 53332287348809)) (node (node (lf 112709673787531) (lf 141303956054201) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999399) (lf 3457381) (lf 57728185999399) (lf 57728185999399)) (lf 125908377215173) (lf 6510190621)) (node (node (lf 149534722342920) (lf 141304358969585) (lf 149534722342920) (lf 149534722342920)) (node (lf 12685025453) (lf 2064508) (lf 12685025453) (lf 12685025453)) (lf 120410416455883) (lf 1925349))) (node (node (node (lf 11074183301) (lf 16980418733) (lf 11074183301) (lf 11074183301)) (node (lf 10404368998033204142090) (lf 3178789) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 4228309031) (lf 712789)) (node (node (lf 7379454317793767399558) (lf 68727329300533) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1008893188419813520) (lf 3539273) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 103915996946589) (lf 103972048137830297584173128)) (node (node (lf 7527046286980976582794) (lf 13946306040904549089338) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716705222821) (lf 3457393) (lf 101716705222821) (lf 101716705222821)) (lf 12027736550504854511622) (lf 69825498701903)) (node (node (lf 46731190542357) (lf 3227907) (lf 46731190542357) (lf 46731190542357)) (lf 11142328850567594852366) (lf 14027432139) (lf 7449944167))) (node (node (node (lf 9597689991) (lf 62129856700463) (lf 9597689991) (lf 9597689991)) (node (lf 15944730714125) (lf 3260715) (lf 15944730714125) (lf 15944730714125)) (lf 16577388695) (lf 7852433429)) (node (node (lf 11476770955) (lf 69827109511255) (lf 11476770955) (lf 11476770955)) (node (lf 99517413531813) (lf 3227987) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 136903761928345)) (node (node (lf 43432789794823) (lf 17249050875) (lf 43432789794823) (lf 43432789794823)) (node (lf 32438747488267) (lf 3473785) (lf 32438747488267) (lf 32438747488267)) (lf 57730333745223) (lf 123710025162959)) (node (node (lf 954862087250813060) (lf 3383707) (lf 954862087250813060) (lf 954862087250813060)) (lf 8781505959783715651726) (lf 61029271330831) (lf 66528037642343))) (node (node (node (lf 40133852209159) (lf 140203907735759) (lf 40133852209159) (lf 40133852209159)) (node (lf 52228882915343) (lf 3227955) (lf 52228882915343) (lf 52228882915343)) (lf 66524279021593) (lf 6376054807)) (node (node (lf 15944059559941) (lf 1144050110474928310) (lf 15944059559941) (lf 15944059559941)) (node (lf 10847144912193109426215) (lf 3318163) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 21475344440) (lf 16846151899)) (node (node (lf 113810124955787) (lf 141304358887615) (lf 113810124955787) (lf 113810124955787)) (node (lf 1417261) (lf 3473791) (lf 1417261) (lf 1417261)) (lf 119310502109321) (lf 9371954918370892693662)) (node (node (lf 963870386419859607) (lf 3408145) (lf 963870386419859607) (lf 963870386419859607)) (lf 1080961228892078224) (lf 122609439662223) (lf 108807751488355205487820840)))) (node (node (node (node (lf 2483134469) (lf 16175161549) (lf 2483134469) (lf 2483134469)) (node (lf 12416393365) (lf 3162395) (lf 12416393365) (lf 12416393365)) (lf 16443187381) (lf 114912724066449)) (node (node (lf 84122371432581) (lf 16175194321) (lf 84122371432581) (lf 84122371432581)) (node (lf 8191210140077751713934) (lf 3178821) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 12685107371) (lf 48934106505241)) (node (node (lf 86321394720901) (lf 1121531563521802424) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112224777) (lf 3309929) (lf 57727112224777) (lf 57727112224777)) (lf 117111747289221) (lf 8389304349)) (node (node (lf 97316511015049) (lf 141304224751841) (lf 97316511015049) (lf 97316511015049)) (lf 6936768500368374268044) (lf 129206375243915) (lf 7852597349))) (node (node (node (lf 1105927) (lf 1135039063198040236) (lf 1105927) (lf 1105927)) (node (lf 102815008792731) (lf 3162407) (lf 102815008792731) (lf 102815008792731)) (lf 7986405415) (lf 1761493)) (node (node (lf 1812045835) (lf 13724936101521842143284) (lf 1812045835) (lf 1812045835)) (node (lf 123155772539024) (lf 3342667) (lf 123155772539024) (lf 123155772539024)) (lf 851282596235411612) (lf 136903762043081)) (node (node (lf 17043571204107) (lf 139105067163867) (lf 17043571204107) (lf 17043571204107)) (node (lf 828759099802173604) (lf 3178869) (lf 828759099802173604) (lf 828759099802173604)) (lf 127008023060679) (lf 52232909873183)) (node (node (lf 10182981046451145187332) (lf 3293443) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 97318524477583) (lf 13758980237) (lf 7986864231))) (node (node (node (lf 10134610055) (lf 69826438291535) (lf 10134610055) (lf 10134610055)) (node (lf 1279038238836817932) (lf 3391789) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 3825655833) (lf 16443416773)) (node (node (lf 13624270987) (lf 13798732086115580952630) (lf 13624270987) (lf 13624270987)) (node (lf 125906229469349) (lf 3359063) (lf 125906229469349) (lf 125906229469349)) (lf 69823216607263) (lf 9150593986187843141784)) (node (node (lf 81605370723237347941498886) (lf 17249050869) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 102816082665643) (lf 3195259) (lf 102816082665643) (lf 102816082665643)) (lf 12101532535098123534404) (lf 123710025097375)) (node (node (lf 47830836387863) (lf 3178761) (lf 47830836387863) (lf 47830836387863)) (lf 97318524526737) (lf 12322920488879339945998) (lf 66527500754985))) (node (node (node (lf 40133315338245) (lf 140203773485231) (lf 40133315338245) (lf 40133315338245)) (node (lf 52231030431767) (lf 3391797) (lf 52231030431767) (lf 52231030431767)) (lf 136901614297241) (lf 103367511432038939215052822)) (node (node (lf 42333143965709) (lf 66527500640313) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218610196615) (lf 3473761) (lf 96218610196615) (lf 96218610196615)) (lf 21475344440) (lf 16846119067)) (node (node (lf 113811198697607) (lf 140204578889919) (lf 113811198697607) (lf 113811198697607)) (node (lf 1351104630041640972) (lf 1245208) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 936859236700815496) (lf 193520556818520)) (node (node (lf 13745439023113) (lf 3522833) (lf 13745439023113) (lf 13745439023113)) (lf 168229171806260) (lf 8781587041621250719886) (lf 8255299691))))) (node (node (node (node (node (lf 141837671120900) (lf 7181262891) (lf 141837671120900) (lf 141837671120900)) (node (lf 48932092846103) (lf 3326229) (lf 48932092846103) (lf 48932092846103)) (lf 1482805) (lf 123709085573325)) (node (node (lf 40133852274697) (lf 140203773255855) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960982613777399822) (lf 3211583) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 833265998702641304) (lf 14967038151)) (node (node (lf 42334217805837) (lf 13872496543862660726840) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 3195235) (lf 127005875364007) (lf 127005875364007)) (lf 42336097181701) (lf 8389353549)) (node (node (lf 7600842271574581174406) (lf 9445881521099733975230) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11879686315) (lf 1425454) (lf 11879686315) (lf 11879686315)) (lf 50033081294923) (lf 17248821465))) (node (node (node (lf 78582687194285503361908741) (lf 16980517093) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 1269787) (lf 3391773) (lf 1269787) (lf 1269787)) (lf 16443154581) (lf 123709085524113)) (node (node (lf 110512261111941) (lf 1153054011731607728) (lf 110512261111941) (lf 110512261111941)) (node (lf 15100797081) (lf 3260743) (lf 15100797081) (lf 15100797081)) (lf 12550758555) (lf 66526426865737)) (node (node (lf 112711552868493) (lf 69827377979483) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786378424328) (lf 3211631) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 1630279) (lf 1826911)) (node (node (lf 14026940557) (lf 1157564759124345056) (lf 14026940557) (lf 14026940557)) (lf 34637770711055) (lf 1053962173398212746) (lf 13134604255219358924836))) (node (node (node (lf 1543626759) (lf 62129856929871) (lf 1543626759) (lf 1543626759)) (node (lf 102815008776331) (lf 3326247) (lf 102815008776331) (lf 102815008776331)) (lf 12416639127) (lf 729173)) (node (node (lf 5033287691) (lf 136905641205941) (lf 5033287691) (lf 5033287691)) (node (lf 55528894308389) (lf 3359055) (lf 55528894308389) (lf 55528894308389)) (lf 4228341791) (lf 123709622493337)) (node (node (lf 43431850270727) (lf 140204578660539) (lf 43431850270727) (lf 43431850270727)) (node (lf 1400875) (lf 3252619) (lf 1400875) (lf 1400875)) (lf 127007486173319) (lf 69825364353055)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 96218744414351) (lf 936861435992506508) (lf 16577847527))) (node (node (node (lf 13356032135) (lf 110621361574202983892762670) (lf 13356032135) (lf 13356032135)) (node (lf 10537312397) (lf 3359023) (lf 10537312397) (lf 10537312397)) (lf 8120639541) (lf 6376071255)) (node (node (lf 1155085) (lf 136905775440055) (lf 1155085) (lf 1155085)) (node (lf 1368103) (lf 3178845) (lf 1368103) (lf 1368103)) (lf 105015642808479) (lf 745499)) (node (node (lf 87420906365063) (lf 69827243728991) (lf 87420906365063) (lf 87420906365063)) (node (lf 102816082649227) (lf 3342715) (lf 102816082649227) (lf 102816082649227)) (lf 12101532535098123517960) (lf 140202699579599)) (node (node (lf 47830836371463) (lf 3244301) (lf 47830836371463) (lf 47830836371463)) (lf 97318390276241) (lf 114912858267791) (lf 66527500738633)))) (node (node (node (node (lf 9262121092) (lf 1925323) (lf 9262121092) (lf 9262121092)) (node (lf 48932092846089) (lf 3293463) (lf 48932092846089) (lf 48932092846089)) (lf 3557072917) (lf 132505178595529)) (node (node (lf 79791760605869319544422404) (lf 202317723713640) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819095707) (lf 3375425) (lf 12819095707) (lf 12819095707)) (lf 4228341787) (lf 16577650839)) (node (node (lf 81000834017453136196747268) (lf 141303956299961) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1384489) (lf 3342691) (lf 1384489) (lf 1384489)) (lf 117111747322053) (lf 8389402709)) (node (node (lf 1224988445433233416) (lf 141304359002361) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12684992683) (lf 1835104) (lf 12684992683) (lf 12684992683)) (lf 12175256455500821782538) (lf 876647))) (node (node (node (lf 13221568645) (lf 16980517037) (lf 13221568645) (lf 13221568645)) (node (lf 32437673615371) (lf 3473695) (lf 32437673615371) (lf 32437673615371)) (lf 3825655847) (lf 8855378520966094717072)) (node (node (lf 110512261243017) (lf 68727597867061) (lf 110512261243017) (lf 110512261243017)) (node (lf 15100780689) (lf 3424585) (lf 15100780689) (lf 15100780689)) (lf 103916399599773) (lf 53332287234073)) (node (node (lf 112711552966797) (lf 69827243630651) (lf 112711552966797) (lf 112711552966797)) (node (lf 101716705222823) (lf 3375473) (lf 101716705222823) (lf 101716705222823)) (lf 47833655336967) (lf 53332690001999)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (lf 11142112669538808283150) (lf 5167947789) (lf 16443547813))) (node (node (node (lf 4764917767) (lf 62129856897071) (lf 4764917767) (lf 4764917767)) (node (lf 981886983818403978) (lf 3506473) (lf 981886983818403978) (lf 981886983818403978)) (lf 16577454263) (lf 696341)) (node (node (lf 80396297311661228071944203) (lf 1135041811574325428) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 55528357404677) (lf 3539279) (lf 55528357404677) (lf 55528357404677)) (lf 8523341879) (lf 136904298930377)) (node (node (lf 25840603750411) (lf 1144052309766652090) (lf 25840603750411) (lf 25840603750411)) (node (lf 32438613270539) (lf 3408249) (lf 32438613270539) (lf 32438613270539)) (lf 1646665) (lf 123710025195727)) (node (node (lf 117110136348821) (lf 3514795) (lf 117110136348821) (lf 117110136348821)) (lf 7010555477762724118670) (lf 61028197556239) (lf 16577781927))) (node (node (node (lf 22541129293831) (lf 140203907735783) (lf 22541129293831) (lf 22541129293831)) (node (lf 34636696870935) (lf 3522863) (lf 34636696870935) (lf 34636696870935)) (lf 3825541145) (lf 52232775720983)) (node (node (lf 24740957888523) (lf 135805189939383) (lf 24740957888523) (lf 24740957888523)) (node (lf 56627600613383) (lf 3211615) (lf 56627600613383) (lf 56627600613383)) (lf 860289795624386718) (lf 6107521051)) (node (node (lf 113810124972175) (lf 14093884496544365527102) (lf 113810124972175) (lf 113810124972175)) (node (lf 1053937981860438154) (lf 3539325) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 114912455614601) (lf 8265145767599913156766)) (node (node (lf 118209782161559) (lf 3293455) (lf 118209782161559) (lf 118209782161559)) (lf 797232803100295312) (lf 122609439694991) (lf 66528037642281)))) (node (node (node (node (lf 2483101701) (lf 16846250155) (lf 2483101701) (lf 2483101701)) (node (lf 10330573028832560988168) (lf 3473689) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 12685090997) (lf 132505178595473)) (node (node (lf 92919001325703) (lf 202317723713640) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819095695) (lf 3506497) (lf 12819095695) (lf 12819095695)) (lf 8254873627) (lf 66526963769431)) (node (node (lf 95118293049483) (lf 1153058410315284696) (lf 95118293049483) (lf 95118293049483)) (node (lf 57727112241161) (lf 3539301) (lf 57727112241161) (lf 57727112241161)) (lf 117111478853765) (lf 8389402653)) (node (node (lf 149534722326536) (lf 141304358969569) (lf 149534722326536) (lf 149534722326536)) (node (lf 11879686285) (lf 2080894) (lf 11879686285) (lf 11879686285)) (lf 129206509478091) (lf 1925351))) (node (node (node (lf 13221666949) (lf 15369609389) (lf 13221666949) (lf 13221666949)) (node (lf 10404369013426366930954) (lf 3260709) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 4228309015) (lf 745557)) (node (node (lf 7379454317793767399556) (lf 64328208916533) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 123155906789528) (lf 3244363) (lf 123155906789528) (lf 123155906789528)) (lf 139100905971885) (lf 103972048106303450790821912)) (node (node (lf 7527046286980775231620) (lf 140204713140459) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716168319113) (lf 3482023) (lf 101716168319113) (lf 101716168319113)) (lf 118211393167559) (lf 53332689936415)) (node (node (lf 46730922074117) (lf 3252619) (lf 46730922074117) (lf 46730922074117)) (lf 11142328850567594819598) (lf 114912724082829) (lf 7986815079))) (node (node (node (lf 10134560903) (lf 69826438324303) (lf 10134560903) (lf 10134560903)) (node (lf 1946378261) (lf 3309867) (lf 1946378261) (lf 1946378261)) (lf 9076653869361651826838) (lf 14564368581)) (node (node (lf 13624254603) (lf 69827109511223) (lf 13624254603) (lf 13624254603)) (node (lf 95119098552453) (lf 3277139) (lf 95119098552453) (lf 95119098552453)) (lf 34638576082975) (lf 8265118743802991411352)) (node (node (lf 43433863536647) (lf 16980599029) (lf 43433863536647) (lf 43433863536647)) (node (lf 58827831894059) (lf 3506553) (lf 58827831894059) (lf 58827831894059)) (lf 48933166964745) (lf 140202833862871)) (node (node (lf 1237015) (lf 3424519) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 12322920488879339946054) (lf 62129454243913))) (node (node (node (lf 40134925950983) (lf 140203907735727) (lf 40134925950983) (lf 40134925950983)) (node (lf 52231030431771) (lf 3277107) (lf 52231030431771) (lf 52231030431771)) (lf 94300641405253634983526424) (lf 7986667591)) (node (node (lf 24740152582149) (lf 2039929) (lf 24740152582149) (lf 24740152582149)) (node (lf 10847144912192706764806) (lf 3375457) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 21475344440) (lf 14967070875)) (node (node (lf 113811198697611) (lf 141304358756543) (lf 113811198697611) (lf 113811198697611)) (node (lf 24741897609229) (lf 3506559) (lf 24741897609229) (lf 24741897609229)) (lf 119311039013001) (lf 9371950412022486253726)) (node (node (lf 963870386017198214) (lf 3440913) (lf 963870386017198214) (lf 963870386017198214)) (lf 450613) (lf 131405532684431) (lf 108807456308923179341512744)))) (node (node (node (node (lf 4630618117) (lf 16175161517) (lf 4630618117) (lf 4630618117)) (node (lf 12416393353) (lf 3244315) (lf 12416393353) (lf 12416393353)) (lf 12685058213) (lf 132506252353741)) (node (node (lf 92918464454789) (lf 16175194289) (lf 92918464454789) (lf 92918464454789)) (node (lf 10671595673) (lf 3260741) (lf 10671595673) (lf 10671595673)) (lf 16845873339) (lf 66526426882073)) (node (node (lf 95117487743109) (lf 1153058410315055288) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999369) (lf 3342697) (lf 57728185999369) (lf 57728185999369)) (lf 125907840311429) (lf 8389238813)) (node (node (lf 11879456911) (lf 141304224686305) (lf 11879456911) (lf 11879456911)) (lf 1433647) (lf 129207314800843) (lf 7047258181))) (node (node (node (lf 1006706695) (lf 1080992568731861164) (lf 1006706695) (lf 1006706695)) (node (lf 120407194837147) (lf 3211559) (lf 120407194837147) (lf 120407194837147)) (lf 7986405399) (lf 1794261)) (node (node (lf 2885787659) (lf 139104933028069) (lf 2885787659) (lf 2885787659)) (node (lf 1351717) (lf 3391821) (lf 1351717) (lf 1351717)) (lf 1135011022429847708) (lf 119311441666201)) (node (node (lf 25839664226315) (lf 139105067163835) (lf 25839664226315) (lf 25839664226315)) (node (lf 792726454291169416) (lf 3309941) (lf 792726454291169416) (lf 792726454291169416)) (lf 118210990497927) (lf 69825364451359)) (node (node (lf 10182981059645284720644) (lf 3318163) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 105015240155279) (lf 14027432133) (lf 7449927751))) (node (node (node (lf 11208351879) (lf 69826438291503) (lf 11208351879) (lf 11208351879)) (node (lf 10537361557) (lf 3440941) (lf 10537361557) (lf 10537361557)) (lf 8120639543) (lf 14295802005)) (node (node (lf 11476885643) (lf 140204444672231) (lf 11476885643) (lf 11476885643)) (node (lf 125905424130181) (lf 3424599) (lf 125905424130181) (lf 125905424130181)) (lf 96114251522628260181950494) (lf 1794139)) (node (node (lf 81605370723245044522893318) (lf 17249050813) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 96218878664843) (lf 3219847) (lf 96218878664843) (lf 96218878664843)) (lf 12101460469257547055112) (lf 140202833862815)) (node (node (lf 30238247673863) (lf 3211529) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849709) (lf 12322920488879339913230) (lf 57731273269289))) (node (node (node (lf 22541666164741) (lf 131407411798191) (lf 22541666164741) (lf 22541666164741)) (node (lf 52231030431759) (lf 3424565) (lf 52231030431759) (lf 52231030431759)) (lf 101716973658265) (lf 14967054551)) (node (node (lf 42334217707533) (lf 13872496543863466164312) (lf 42334217707533) (lf 42334217707533)) (node (lf 127005338443943) (lf 3490145) (lf 127005338443943) (lf 127005338443943)) (lf 2621496) (lf 1126021967331803290)) (node (node (lf 113811198828687) (lf 140204578824415) (lf 113811198828687) (lf 113811198828687)) (node (lf 164929764409356) (lf 1277980) (lf 164929764409356) (lf 164929764409356)) (lf 972888033719779464) (lf 15101321433)) (node (node (lf 31337759301653) (lf 3178773) (lf 31337759301653) (lf 31337759301653)) (lf 1499317) (lf 8781650092566125297806) (lf 7449960523))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27fc67a41bd81ce06bc113825516fe33a431b8b950036193c3738269037a12ec5008b85136e03fc67ccae90e4933de5a38ad499e711cc27c463799d2062431b81fb057609ac5c78255017a006c38786e719d6339c31d8235197e001c0f08a1d00da08cc4d78a9313fe272c0e08a1519e533d631a8675038233ce205821699e321dc61183d099df0e2419e463784aa2dfc5be829f1702006c05e8ce9171e18dc54789d514521c3c3738ceb19ce06f431d800713fe1ccc0a181e7135e0a2450e848f046d339e373864f135a339c4da4ced91c63092674c25516fe06bc073822704d22e3c5bd82ab16fa0a845c08ce9172a30b421580bd0036193c3738ceb197e18ec399877d15fe273c54b8ccb89fe13ec232848f19960702675c6e70c9e2b4456a8ce7935e26dc4ff8a1f19cd18a635786b117122e4c31480ad13362f045f2482990521e62674c255017a006c38787130dce042c4f289e7135e26dc50e8a0119cf08dc1fc81c099cb1a1c3e9486990de21a2671ccbf046e338656a8cdf968e287a43ac875114d337622c847308de2e4c5c1899b015a0fb45f24cdb8c522e2266cc82f1709335e35e891e99ab29c41fe4c5f87fa29c453a89af136e27fc50f8c5f0381334e5ec80069463273c5184cd18ece21d42fc486d85f62f0448e833d089e239c16c83890f3221b41e841e5899a07941444ccf8c7627fc5ad8ad0999b21cc4368c5590561e6231bcc5509fe13ec31b8231081610b40de8ccb87fa33264ff8cc796b629c2662c3990679330e439886d0f31315627f84fb0816123c62a4cc1815e2e0a643cb5f15dd08ce27f84fb08ba11942478c87046532fe34c86a50c7532f663984fa997713fc65ccc75113132de57f89cf196b2a5c27f4cb389f632c66398194995f2c0c656cc9d09f132ae48c8683124132a60ca8ca795fa329659b89f899470654650c4ff18e731cc4fc4c9f89f632764e88a98993701cc175821719330c9464bca17149b2cdc5264c55846e31540dd4c95923e2e4a649c9af15a218ea434c8690f31324648b8b92991f24845c94c818e4e32045c84c8d96e6299a645c09f001d322611b8c8787fa287c5a38a74990b317444c4c83966e2cd2640c7390e6e2e5c5c68875131131fe5c68875172131f625a84af080926564ca8b9298f72bfc4e78a9709f531e65808afe98ef226427d8c75966a31ce59b8a9498e3085c637ca9318db2d4c50a4c6b96760c94528c9d114a131a65b98b7098cf24a43788237143e26dc53a8ad507fa06e431d4c65966a2252631c9cd166a314a630cb3116d32dac5b44c5f8c6e08da050c0a11711317659a8b3715f9316e4c38b96813b02740074c5992da25bc3de88da98af110c20240a981522e0a62aca1d16b627fa629c7f1113131462898582989f24e460b891e989b112422189869897100420184869893002c16b82db06e2101461188e3184d311e3ad888702e218543004c45873a2e1260dc84310a2306c1ea4c439182230c45f8643080a302c3ab88e109d2262a620c963118630cc611c4e3184530fe5ce85a701c60f62410c98511be20844198798986324e46184c3d91c2261a619c8bf1866302c47089849877189c367858098731d6c4438988986f20d45c24c3589c624ec4c34c33918222fc3218c0b18631d444c44c2f8eb618543c44c2d897212cc2024c2b985622fc614891717821dfc24f89869857302c4c589850efe256448b4c29917e2462613c87d126e261260bc6bb182d30964c1898b1276308e27484049843258c490893b1781307e0d881b517b53076283850317b7001c5ed863a983705c45c64c198b2a1e243408c178d8a190a60ac16902c6003a609c13b02e20a1c3a38b8c86ab26c4539800707fa0d540a783b4982301ac042808717062e241f488a7103e20ac4188bfb0f321f243e5857d067e195c01c8524979f0fb45e74c0f904e206c3cc4c0d921a0d12605c87d11061e62604c0170701301e4558908980b2cdc5304c038b06160428885130f3215040074c018c321b0c2c185810f12143c343864297ff2ce444b4bfd8c8215343a7878897f7202c2c185810f562fe63e4879897ef2dac55f4bf582e206b25f9c2c506f92fc648489030faa23725f7cb95105a2e2a5f6cb9110ee229a5f5c34706fd2fa6586879097770d241da4bb18e2e2eec5d88ad116b62cf25f3c75b0f112f965e888a697c71e8c1c04be194722f7e00389bf13792f765dd800717b72b5c5eccb2d13712f5e4c18b9697ab1c5438b8bd3971620845ca4bd190160d141a187ad0f961e625e7c81b104e1e645e6c86f114d2f2e4368b86944f2dac5134bc98efa28a45b98af6978f21dc5cb4bc586920dea5e1c921123e230c47384049783120423d8404977f1fb44844bbd8fde24222cec5810b06143c28886430a7a144c29f8799001e167407246c38d721b0c3214bbb8e0a1c4431d42a985522dea5dcc82917152ede3be8711174d2ed60b2816b0332003c28985c697671b3c3698b8916fa022c10c4bb18c9a22f25d7c7d50fc21e425d6c4c70e5a08c41428287008e07aa5d2c473174a02bc5be4bab97060bfc5c34ba98c0a144c2fc8599001d2e9e394872f0c752e9622c847117470d045c14ba18fda1ab42ae4b9f8a6e14543214b9d81ba169a5cdc5f90c0203742d24433921223fc21988dc9733159c2ae80450a69) (q (ReplayFast.packedGroup 6 0x27fc50089af136e29c456889e71ade18ec5e48d529b2f2dfc1508b7a9a7b34f45334bc98e662f226cac50d0acd364e4f389b71402364632781c0956327345584b2b93762caa6c7c253056d36365c7871317292f660038bd914ed362e1ea8b869b1311540fb4c65939a31926c3c855112d26164c28b96937b26f457a8b0c9b0b096c5bf4d8394022d1c4f34d8193962abc2b34c6398c62bf2696cd2d172d35fe6a48a8e9afb1b344608920978f13542688bc69af728bc6bccb37159535de329855e9a7734ec5bf4bb582ca05ac5da800f0bda144c2be4d7584b60aaa6b9cbad07f934ae695898a9ae32d4c5574d538416006c38787130e06042c6a9863a9adf10b426383fc987b130c26884d3187a2e026b6c3db07ae0f5417d835d080935ae42188949ad31fb444c4d6780e235960a381949ac713142648bc7978e2e1a6b0c6091719331e4708b9695071cd44b8447788ee0ff46638a829abf01c42b2804b032920e641c8b849abb31a45474d3f971634fc5c24d5b9a8a27fa6accd0713e530f65cb876b1879355e1fe89c314f5355642188969aa71ccc05d82869aa3350c1404d4f89aa2e5a6a6c6490d2a333c0df4d4b95ee35265b98ac69a8f001c4f28d4596b626b26a1cd0909f534f65b98a8e975b131c69e8bad0c75350633a81ea9a7f20c45c8466f85020a1c33781ea9a7b1ccc0f382849a77041c66c42a596fa0a945bd4d3998ba225269bc7fb0f2134d64e68b35113113064288896897f130420084be9a670d845c34d3185aa231c1ce8d1390221e62688c4c309f5343e2fd8b8c99d702ec14042ab96f62dfc1558b7c813b024404e4ce796f62dfc1508b8099970b9c1db4c8b90a622520b3c167001d317e0498c8a97e30d1c072495f892a0dea139ca6716e62cba137c8530fde224212ac95f1729082e12a8b7f037a0a8c5c08d131a1e082c5c98bf1017a006c27f8a9313962854139826f19ce30ac003869f18bd09ce12a8b7f037a343c1058b9317e209cc1518b811a2602f400d8ceb1a4e30aa139c25516fe06f41518b8104e6343a5f8c4731a2126d663e8b848417082c68781bd04aa2dfc47b8997172e0ab41518b7d1702135427d8a8f152633ac4ea89cb16e228545f889b519652fc6105825516fe06f44cb8b9705462e0426a84fb055a2df405e801b17e2332a697c7c505ed34b624f849b130934ae46f8829903a20a2694c195076a349664689f2841709545bf8227035e039c10582689a2f2e1c666cccd114d33ee40f879898bf01b410b4be78f521e62105cd0f1a26345c5c08c5f172611cc1058b9709aa2f9c67d4c5f9a1e344c68b8b8104162e5c26a88f718be13e454789d516e22a4c4e58a15136a33ee67a8ceb84aa02f400d806d19f530ae32786e7185526d612a80bd0036050c136818b04ea001c10b89ad136226d432489af136626dc4ff8b43143e07041fb83f9046e18e43788c5898bf23dc68b8b8104162e5c26a82551a26343c05e801b08ba119410484fb151e2a544ea89cd16e227e40ca8c5f092e050c13a800712da25bc4d689b10f7a26bc4d989ff1686070431a88da999711742328c5f046207fc26a8a8f13aa28a414487450c9e30ae675863a97e3343c5f3c25504e702f400d814319f5082e12a8b7f1a2e2e046898d0f037a02f400d8ccb172a12ec6168b85085603fc5c5820b091e09cc62f840b09fe2a544e689f9032a01ac0368087000e2e244da89b71802287c36f82368417343c12a8b7f19962e5425d8b8501fe2e2c616842b12ca345c5c08d13037a02f400d84fb151e2a4c4ea89cb145228545a8882d172230ac5c9847317ce313c03681fd0416001c14489ad136226d437589af136626dc4ff8b43143e08dc1fc81c10c6a19545f84c4f88e633d2615c01b017a09540de8d0f1a26345c5c08b7f19962e5461684bb170a03fc5c584fb1526272c50a8a8f13aa299c51484b311c630ac5f38cf5010a021c5c18b8917821b3c48f4be78296062c5c6860717cd30ae5bf8c2d11c610ac25c845908ca07fc2378c5f1706124c6158b8702920ed414488430e4e313c4c14c2b984630aa665cd171702344c6878255017a006c3278ce7000e01b40a18d25099a332a5abcb5714332c0450c4ccb832a31cc6654d259a2e2e0468780bd0036095467380070286344c036864f0dce33ac31d89511a4e11cc6928b929a4f077427c8a8f152627544e58a29142a0a2433382169a4b1b9c3278d131a1e06f43bc825516fe006c23281c1140226dc574872101fe2e1425a8c7d11c634625f3c26d0296085c5c6869317cd348e11b8b651a432bd45114d1f90622e1268ec0870329346e0a581949a33116448f89190d8a1ea44674d17837a09541518b7e9a2b18945c44d13837a09545bf8d11855a2df2687c1bd04aa34365bf82af16f5342e26a84fa98af105c24d8c569a132a3c683cb73145134164ea89f29a072d0c46d4ce1846e338431d4d0197060bec5c34ced985a12e46764cff85d60eba67ec9b5000d33ee673800699eb0654674cc7309e9337e4e689f9032932a62b3855f0f7214d2512c007046e287666f89b490d721ac43887988c6f32a43be423593862892119c1db051210b410b41bd99d206245c78255017a006c0de81fb057609ac1198a93152e272c4e78a1515fe193c3738ceb19ce08d465f863b000e28743be806d135e) (ReplayFast.packedGroup 6 0x2bfc44c88950efa1ed4370863b0e62219c3fe8351093133ae53b83fc99af143417dc1c105f62a7a5d6cb8b175a03ac68f4bad97162eb45ecc0fb1a3d2eb62378b83041a11740358b8b0816006c32781c113fe26bc4d68a7115a2001c1fe8649171a18244148871114e19be1f18b87028a13146594649974e051c31b434180d62df417f8b8106822e0c04b80a3001e02e43374355881619241aa434180d6102c105801b08b60d045d6800501d202ec0dd81950c6e27fc4f98733135e27545048a71145207ac6b78280975b01ac337c40b0c92096c1aa46498816006c07d81bb13fe26bc4d68a71000e35bc0a18cb286ab006c0878d8303750d0622d840b0416006c32481bf13fe26bc4d68a0914e22b446b783fd06aa001c0a1834117590d5600280bb0cde0d066ac819485ff2df414f8d8485f726ec501428f828e14b40ca855f047b35c44fb404f971e04240c4840b08b2082c00d81af01ce03f407680ff16fe2e1402782ff03f611cc237820917262e0c41a8b910e262e5425d8c4904d20aec1aa8291051e08f411d82fb07b62e1c6a780ff170a00f40a2800f032a0b5c4fd89cf16720d0422988951086214c4d9c98b172d0bee17d82d7001e0c041a142fb86760e7417d881106e520d61f48343068a0b5416c883506aa0aea41ac30319f50d5663e8405047a09a217fcb7f08162df40dd89ff135e26b45388007053e2e046b7814306aa0a2e0208d50809f042407e80ed03122e3c105801b05fe013c0fd82bb01fa2dfc0d780e701fe2e1400d80ed00d6082c0278473041a1c4c5ca84bb04d22e4c41a845908de2e0c624828b051a0a3c11e823b047e10145ec8afd136627342e489f9032a05345c383db05f635b41e7845718160d843e3888897b3102c22c877d0c9e1c040e089ff135e2b4431d86650e62190c5cb88c111c624624d9c06b01fe2e1407680fd08b2006c57d8afd1396273455789f9032a26cc01e8145001e2e1c01683db05f60cf24d9c40b08b2001c4d689b1135e26cc4ff8aa5038218d432286530c8632a44748cd717110d5620581bb13fe26bc5388d6f028606544f989f913aa27345148afd050e1dec6d742ff821203fc5c2882f1b19042e17f833d071a0f4a057cbd907f9013e0358b7f08162df40dd89ff135e26b45388ad1000e042c5c180af17120a7c5c08d6f0286013c6d787011a99013e57b8afb13aa272c5148aaf050e0a04399872d009e18ec6a68d768217102c0dd89ff135e2b445388a0916fa2dfc22d829f1702050c0ca89f313f227544e68a2915fa35cc3248dae82130d546ba846f170607fc5bd8b8f01ce04245c58dad1702366c5c6860b17ea2e1c12d810a97eb0f845fa4c4991860b5425b84289793182c0b781ac905b36642cc85970d7a300a1eac4fb0543319454a4109971e2dec6ba8bc906aa20b45c8846f170611cc5c98209041a07fc0fd82a11702366c5c683d51b1e2dec5c283e70816116400d81af01ce2dfc25d82691ab62e1c0b88daf15ee2754514810909aa2e5c1a18345110e0bf46244109841633ac0844daf8efa193c38087331b4b333c0e04d5b96f62e141f3840b08b2082c2688109017602fc1408a2f139a29ac1d782e70685042600d8d9302110f565c0840b0416006c08380f307aa0f845c384d109f62a3c4ea8a290502054c6a7c64f0bcb001c6ad81c087ab2e0422c820b01ce36bc5c38171035a18445c48b8104160f542f288871a9e36921eac10716fe2e042d4820b035e039c1a1834505fa0bec61682691892369407086fb0b4a094440c84a307a9312626184d507aa2e5c06f84a71892003a6d7c45909a213ec5478a91152a0d144ea89c7139a0afc5148a5d166a0dec14083a51129059e0b081669b5721fc5c34cc999920702416c46f170611645c783ed17ca185c5c6882d1702366e39b820d03fe102c105801b1b561df405d8b03050628ce4e88a329383001c4e189c086ab2dec6ba846f1706317c05c809f015a2f242398b93041a07fc2058459171e082c00d80e706aa2e2c6d68b811b56366c5c64dad85422dea6d3c55f0aca1e7c2864d9b8c1616642e388330a46195c32e892086ab2e3c5bd8d751792366c5c8846f1706317c05c8209041a07fc22e81fb0816082c00d82a1170236ac5c68d8f16f606ac1aa4da589f62a3c5498a9513aa272c4e68a29155e2cd414288950e4e210c2d78da50c050d565bd8c5f02ca02b45c48da707c20d545c34dab8e6e1df457b89d514520a141418d6f02aa2f626d3cb7b18be02b45c481651b4d22064408b969b4f082c1aa8b871b4e210c4438895172e2cbc39c84d513aa28a41424da796fe06bc0738da709860f541eb80df05f630b413443558b92082c00d84d11b4e210c44a8b2f166627544e58a2914ce2abc14282810e66054c2d78355195236a64d98aa49b4f082c27d8a8f152627544e58a29155e0a1439385af0c023696293855e85430a846c24da389ce10126d0c8551129367e1fe879114ee36765968b0a9b3711bc5c1809f08e62e4c22c83ed035634ee453882f104e303c3e587c7067a246446182e4905b20b45c582a11a7536662cc85970b2a300c6cbc6c90c85354e2e385ff0bf615ac5fd410b96f6082c00d8b7f05422e0426884fb151e275451482810176054c6a3810a97932e3c6ba825b172a0834205801b1b2e2e0438787030382))) (q (ReplayFast.packedGroup 6 0x20ac3cc8d9d0a7226844cc8b8d17262e5c6c884d508e613e45478a9513aa273456389f90bb216b40c74265801a002c05980b104ca0d9462a81170016003405980b104ca038c1af8b8704c618fc361862519f62dec4f2806b060634643e488710f8e21bc2bc8b8d122e2e5c32f8b9304d20e245d28d8c9a330fa45bd806b114e0e344cc833d172e0a8c3c18459170217fc4db8b8c84cb0fa4312863f0d86098c08b80e504ca143c28a856d103e168c3cc8871114e1e0c5cd4265906209942bc4cfb822e18fc63e8269039e197c20288310af20d8c0728265903e20ac2d185390f31098e08b800d0016037c12082af04c631f420282ad01620fa416a839c84c7038441880d9055e2dec11d8b8100d634641318625103e20ac3cc87cd11ce23b43e38b93172e17f45c682ad16fa11cc4db4263822e036415780e101be003400589e50c7e3464361862504c60ab405883e91a86198c2bc82650a720e7416c8cfa9a8714542b6886b0bf93466006800b055a02ca131c0df022e003400589e51a32097c33182af055a098c05980b10a2a15b41f4839d065a207c44d87d30f3134664f28d1904be198a68cc23b001a002c31f863d1a321e2415782ad0eee02cc058851507d22f3467d4d1980161894662c82b0a41291e4d08c171235279615689e48c9326ec32449e5948e198432c865d0c7e350c4d088c5118223244f28c7d095e33141578d19016e15e41ca8d9d914e207c5fc4d1987d22f044538dad123d33164d086250c5602dc1f48bc1123e114c66249e596fa09a415782a313ca0944005800d0166189468c49e585462e041578b7b04d2089c4d08b7d00d6128c25584a71a32189430980b7171a0fa40a5839d065a22741e889e5170e134468d8d8f9ab20a1a68cc9a10f1236745c38d8f08de34645c183e9114e36b640f87c70f3136761ef8ccc9b1f1c9c1518b81055e2dec134822709a205241438a2913aa2a3c6c24d4396fa2e4c6a183eb07be2dec5c384731b1d366e02d85789b1f01ac6c784d1029233d26c2c4fd09a2363a05bc0b7001202d26a1ca470cc218fc6c284211a8536660f68d938c76282c5af8ad2937b1e444de80069b0b09a46c280df073a10946a14d5d89f235746c14d918e8e363e1518b809b1b05342698cf49b0b09a415182510802350a6a9c999172e11cc2698d5a9a9f1acc3f38566948f0ab40148117001e016c09186590cba353c5238029022e003c02c839b07d20cf2523c2ad0052045c007805b00aa016409186590cba01ac6a98d4e9387270c5234d8392de25c449289271aef23544698ad09aeb063c4f989d5158e177c2ee852b1ae714a45844d5387d2354c0918b7b083a039c1518b811ae62f046a14d7388b235bc5c384d11ab535be1ae83ce9ab733a40cb4d53883a110c24488c5121a0a8c40f87990fa621cc43784f29a9f02dc31285789a9b13441434d43905e20ac4664d4195622d52682c1911a0a2b1a68fc3df1721332654a84fe97b300a40074ba7812e028c0074b098b0e1624568c63b0f2228266ce8ad6922f268448b49e78ebe26224f2c7270e8e26fe4c48b96936f346c4d7c4d519d123863e287bb0ac922964528b9089b70ba426d83b6906b0d2426c83b48cdf0d2c1da464996161e42304cb090f210d563ae8b8c868314a42ef428b85ce1f4a104c73909aa0a1a0ddc0a70136003c41481750b3221c429c85fc82130264052800e809f0424205820b0036013c0dd81ff04120a2c5c089e5032a27cc4ea8a29050235bc327825b19910bfe4df8a04851706ec1a0804f171e04241458b9104b611cc5c98209041a11745c5840b0036039c17f81950c6e27dc39389cb155e193c37081c113fe280c4d789bb14e22b4454f83fd174e18ec5c686711b4e32cc5c484c50c0a20b45c3817f1aa50bfe2398b930412083422e81fb1716102c105801b0176193c0e08a01136e279c470810e8517013c5c5810917b206ec2378b8303f60d040278b8f0212062422c81af01ce2dfc41a8b8501d611bc5c18209041a11745c5840b08b2006c32781c113fe26bc4d68a7115a2001c1fe8649171a18243378be48377013c084818905fe06ec12982b883772e04205820b003606ec4ff89af141229c46b78d41051600146a18d1e85173504205801b037627fc4d78a711ade26b410583550516001a6a0c0bb03160d5268fc281050e10c46a04b25811206521a0c04f171e0424205820b00d60d040ff820d164a2e044f281950c6e27cc399872d13aa28a41408d6f0c9e29ee53d8bad8c76270c56d49e58816006c05d8143000e26b44d789e513fe2eb412d810e975b006c07d8d90964b2e3c084804f0682096c5c78bad172211cc5c9820d00d62e2c205801b164a2e1441288370f32364c08780bb032a18dc4fd8727139e2ce444a864f0dc2210c0e089ff135e2b4431d873119662e5c26188df13152c965c78bad172211cc5c9820d08de07fc22e81fb00d62e2c205820b003603ac47081950c6e27cc4fd89d5139e274c59c8899112a193c37087b5038227fc4d789ad147a29c4568800707fa18ec3388cb300a6131417a48e196fe04ec32781c113fe26bc4d68a7115a22c9400383fd0c9200f40a2848b171a2e1c68f84c309922e5c3b688871316262446f88e11b1220343cc829d106608fc4a64d1f89f62a3c54a8a9713aa27344e78a85166a) (q (ReplayFast.packedGroup 6 0x202c44d883e8a431eac290412396f6048c5c24921931e230c4904df992520ff24c4cb5316a1260e4c4844f1305261e39c877c92c7261c4c4896311be22fc6fbc80b0f31365e49b89391b2e22fc46087990c861af45e14d979956365c6104df5811202145c486d18da22df26f9c989186224ec5e08c43124137c604381969bdf24dc43d89889317262c3b087670c85262e30085ff13161a2c2ca86429bdb1b3c3698b89010e2df26f5c14b032537a60a688349bcf1bd44a74d059a0a177a4fdc8ad115635da4e7c9fb064a273c5274b57915a06d4355821916ae24226f2c2ed05d626f22fdc5990bf527464e88a6e904b20945c24de389aa052c3a382889bc3165c2fd4ddf8a6e17ea6eec8971bb7064c5eccb3914f72c044fd4a29915a22bc4ea4a1581a22f624eaca7b07f920c6358877c905f20bc4188b950e262e2a4e5c7390c6d06f657b8afb13aa272c5148a15050606f41094dd980aa036c0074dd780d60d0a016c343067a00b41724dd5810a1dd635886368ee71dcc320877487af1e5c18383d107ae036c1b84dd386fe0e041a4834d05820b146cf4dd188e213f2099c0290265373e2618dac9b9b0b542144d6f9ade2e1a50dc9d11435372e4d089209b9308ac11480ae9b8f077460e4dc595ae18ea158c2b116f5370e4158869114d37062688149196533066608b7c9b7f2b5c385863a9b7b077434f82169b7703740074db981fa36de65081969b6703f46d6ccbd032d368e05b8196856709ac1594cc5801633126c6c925124e2b42559c9cf15653616269814d039902d641880b49aa7184c67d475d89a625ba05acb8b016a1d745bf49c7938e27d40cb4c8797262e5c46f87d2918b23145c9474b8c761d2c6438ad29a8714ac3ed85649a3311cc6ad4cc5801a02ca63ec1dd045a08a460ec63b15ae2cb40ec89b9000d28761168229183927962948bda939b258c5ca491f898613f23aec82f0e3e2e52273c4e7172d1b1e02a81828c4b11c427f44e79726237c48f43df81fa065a1e9c7c90af10e5e06b800e86cb0f5c5c34361935a001a157c5051a9d099e69e83b4839b13ec085cc73031902d615780b5039a042c3098cfb06c9042e151810a84cb2e1c2708da28217042c5c08267055e2dec5c6814b06c2042c4f280b501ce18fc03586630d8e09945be8a1d031e27e44e68a950f0a36cc5e384fc86c30734085812f00523312131c47d090610120e6c0b50216279431f863d0d8618943c482a304ce198c28a81cd0eee21a41cb88a6839b0e5c62a40b584c6042c014800f025e279405a86c7038e02646628662816f27444fe40b593322e5c131810b0052003c02d8059025e039c05a82af16f618fc0358b7d1b3602dc31281cd171a34643ae8b8109aa13f454a89cd13f206340a48b8707be21e41e985fd06c216920e6c2af16f6366c4cc8d42816f02d41578b7d04c6042c014800f00b201ac05b82af16f6039c4d08b931aa62e1c1c883e911360f4a085c1cd1142042a1cec4e7170d042e0e6861f0c4a27940858b7d0d8e071c331802f1989042e31f89e5016a0abc0e6862503f602dc50e83e90c7a184c2a4826300d6042c19983371b0a31f41ce881f105622741ae87991b6e0f5c5e087d3080a23c40e784ed04a209a263ec06b016a073431281fb055e02dc6c28c7d096a110c44e8d6c9b0b184c5c682af16f633345c34d4385462e5c4db8b80999b0534651410b839a189431f89e5016a0abc0fd80b716f628743098b8d00d60a8c5c0889d07d2207c4158799148e042c5c34a4789a233a468d4a1d9b5a11cc60b8b92839b0abc5bd826313ca18fc03581cd143a2e9c5be8d8d1b66333440f882b08b21e643e38a471a8533365c683e9199a2e1c0a6819518e636126d9c3e9114d363613181cd174e2df46d88b891b3636326d8c0a70136003a6c6c0b5055e2dec44d8999172e268450e8b8d039a098c4f2863d0a9e36cc6c685491b720164007802f005636c26dcc3e9067a207c4158db70f3223c43e9454980b615226dbc3ff0806110c6b683729b1b0fa4035881f10561e641ce8c7d1b1a0c0c6dac3d3170d36ce0e6889b10622e2c1f480b513ca01ac016832d13422e4c359854f13322e5c2d48cc51b6206bc6d78219170e28541eb89cb09862a4c27c4db18f0e198a6d7c4d3174928760e680b504c618fc67d8783113617fc4188a1c9b5b11642398c8e9b3726846a1c473172534662fd86011026169267dc3e918ab229c415886a974b1acc10c838998de13f20e6c2af04c609941c481c7039a197c05b8d9b001d0e26157826517062dec13189e500d6198c017800f071202645be8ba5171a0a8c5c0846f1942346a1ecc3d9170d2e962878263016a18fc6a18a1d903e16921c4c2af06cb0ab405b42658c7e1b0c36380b6816b0a8c4f2826300aa003c017802b0cc61b1c31f86c3055e1e1c05a818107d21e146664263855e045c13182ad16fa02e4006800b13ca191431f806b16f602cc05882650d8618941f4813b01ba20c45c582a306ca09a433185150ada0e2443588a70f0617e24ddc289050e0764512486d943a001a1c4c4bb172a12bc63e8b8102760fa45bd8b8d030e21b46668b93133211cc5cb84d51b2213e46938a8f152a27544e68a2913f20a240c781d901f2001c4dc89bb15ae1c1c31d436585462e04312863f0d86197c2bc8527103e) (ReplayFast.packedGroup 6 0x23dc46646db91ee153c0fd86da935723dc4a8888d0ef226aa172c37505c904e61ba8253031216a409c48f5970e30545bd43f586ea0c3c0c4888d07e904d612983750b52062409a42b984a61de4135818905710aee0fd8779031209ac15d42b584a61de40fd826b03120ad215ec2530ef206240fd82bc9113172444689651111222e4b288f48a97153c2a5454d8b9215321cfc39f111a25944454c0f9722303c5ca4c0b972e302c5c3483b92a222342d4883a908325441ba85a9108120f64a88375111a20f2467c951119d17f62fe8b8c98632e545cb8c31171d0f461e88b8698072e246018b8a973716a45cd8b8c907f0dd42d4888d107d25364a8894c929325444b28948973b17245ce494b92a225944a5494f92ca253a4c6c98d172d30e65cb8b87171a30e45c7424f84a6093a126c26b04a609320e8c25303f6074215bc77904a607ec13582b6984b2e545cb8c25170d309e5c38b95184e2e5a134c26916fd0da61b48b8686e30dd41b8436d873e0dd41b64d339a662e121c3c38717090d7e5c2835f170d0d9e1b38b8686d70dac5c3436386c62e121b7c39f06ea0dba1b9c39f06e520865c58b93172e20845ca43cd879a2e1a1e5c3cb170d0f1e1e38b8687930f245c343c5878a2e1a195c32b17050cb61968b8286670ccc5c143b987722e1a17ecb8705fa2e0a185c30f06150ca61948b82877b0ef45c3430986122e1a182c30517050eee1dd8b86861b0e7c1864307860e2e1a181c30317050c061808b8286630cc45c1432f865e2e0a479c8f711e507e613581f883eb07ec13581f483ef07ec0fb41d383f6094c0e94c23972e308c5c344bf92a2094c1ba84be890f07ec1878486891323dc0fd848889632e542588b8486bb2e1c1ae8b84986b2e5c5ca8c35170d251e4a38b96928325045ca4245848a2dfa124c2491701138e5cb84e3170d13c64b2826b09e10efe1df8b86852f0a5c5c0497592ea2e5a14dc29b170113ce1cf826b12ca13ca277c39f04d613ba276cb97170213b45c3439d873a2e02272cb9709ca2e02270cb8109c22e1a159c25303f6062415945f98bf22e32300c6011719180e3018b8c988f2e3c5cb8b7b170e311c5c6451f8a3e2e2a288cb8b0a222e222e2c5c517152ea65c58b8d17522e2228dc51b171515a62b48b888a1f2e2c2878b888a3b14745c545c18b822e2a28bc5171711144e5c585131711145628a8b888a3314645c445738ae62e224d4c8f7111a1de44b289a898272dec6098b8698372dec60d8b86868b0d145c1491b92362e4a112c22516f90ac65be82b1171d2f965c18be51721247648e8b92923324645c9457f8afe2e225e1cb9317862e522bec57d1711160e2c18b888b0316045c44c3b97262e245bd8c3b171d15e62bc8b8898432e4c5c18b9518422e5a453c8a7172131065c98b97170e2e546208b8e986f30dc5ca462f8b9222342a785a9031218ba316c779031216a42a785c90c5918ce3bc888d0a9e16a40c486328adb15b45c4409b9712026c5c140ad97122dec0568b82866f0cdc5c140a5971202945be422184422df2055cb8916f602ac5be40a181422dea053cb89014e2e0a051cb8301462df20cdc19b16f533066608b88813f2e0c04f8b7a81272dec0498b82835306a45bd40b1861e07ec0c480b0816706240fd854f01650fc6187839f06ea22341f842e3861e0b8a170c30f06ea0b825d9cb8f17662e4a2ddc5bb171516de2db8b8a8bc7178c5c645a58b52169260ccb8f17262e2c60c8b8c987f172461f8b868b4f17242d3459b8b362e2a2dcc5b9171516862d08b8c8b7b16f45c545a38b9216a42d14599971616645c645b38b662e2a2dac5b5171504de1ba82530b5204da098c25306ea062409841838b920624135818283030e7c1358189030106161cf826b031217240c2429d853a2e022ffc5ff171914962d4852483ab07ec0ea45238a9e148a35ecb890d7a2e4a35dcb8f0d762e4a0f9c1f3170120e65c5883917290e161c28b84871f0e3c5c244b596fe12d45c244bb96fe2e1425d8b9487070e0c5c24129970a04a45bf412382462dfa093cb8b16f6049c5c243e7970a2e0c1f38b7a87b72e1c5c283db170504b65c2812d1715047e5bd811f17090f765c28b7b07ba2e1a3bbc5c912ca09ac3bb4187873e09ac2e48189030d0fce1cf888d03120dd41f943ef873e0c3c0c4837507dd06b60d68b7a82572e2c0958b7e8c172e2c5bd860b1719181e5c58b8f0c0e2e322dfc5bf1715170e2e18b8a82372e2c08d8b84822b2e2c08a8b7a82432e2c0908b7a97732ee45c8461d97122dec30e8b8a8c432e2c5c7862116f52fbe5f78b908c372e445c4861b1715187e5c58b910c3e2e3a311cb9116f6188c5c54c179726305c5c74767972e1d9c5c64755971a1d545c74757972e1d5c5c7476b972e1dac5c04751972e1d445c747818f022e3a3bfc77f171d1dbe3bc826b0b921dba3b9c5c90ef2259413587728ee31de44b2826b0ee11d8e5c0876317191da65c0876917191db65c68b970eda2e023b2cb970eca2e024bbc977172d0a461488b8085330a645c047838f062e3a3afcb8f172e1d7c5c04355971e0d545c0475997021d645c7475397021d4c5c747898f122e3a4d3c9510ef222344b289a69347254447b8965111a268a4d2c95112ca1de447b89a49bfb17f43c0860290ff21fc44287989bf7)))) (q (q (ReplayFast.packedGroup 6 0x312e6268b96861f0c3c0fd8c4a99e32e445c38cf1172d30465c88c11170922064408b8c910b2e344428b8691072e5c4418b8690df2e444378b9690e72e444398b86998f36ac5c6487b971a21ec5cb487d970e21f45cb4bcb97962e424a2c945172d250e4a18b96927b24f45ca493f927e2e524bfc97f172d24de5ca8937172d072e0e58b7e839f073c5bf497992f22e5a472c8e5172523ae4758b9692f725ec5cb497d92fa2e5a476c8ed172d239e4738b9291bf2e5c46f8b92847f2dfc11f8b8084bf097c5bf490b92162e4a606cb93181a2e0a486c90d1725231e4638b92917f2e4c45f8b9492b325645ca43cf879e2e1a474c8e91725238e5c988e3172d07c60f88b8089732dfc25c8b9491872e4c4618b949197232c5ca48c991922e4a125c25304d6092a128c26b04a1070e5be81c316fd071e5be81c716fd07165bf81c516f907260e48b7c83df07bc5be421b84362df223ccb8308f22df22fbc5f7171917ce2f98b8c8a7b14f45c44539971214e45c645438a862e32621ccc7172530ce5cb8b9517262e3c6198b8692732e5c49c8b94910f2e345c38887172d30b65c98b97170e2e3c6218b94930326045cb493b972e24ec5ca44eb972e13ac5c044e9972e13a45c3491392262e4a488c911172511ee5c9847b170511f65c9847d16f912065c98481170511fe5be847f1705120e5c9848316f912165c98b83090a2df225bcb95096e2e12614cb7f185a2e52257cb7f095e2e12259cb9509662dfa2cecb890b3a2e2a36acb8917261b545be42d9970a0b645c142df85be2e0a16ec2dd17050cd619a8b828af715ec5c44bcf972a30a45c9433d867a2e0a19fc33f17050cee19d8b8285ab2e0c16a8b8485af2e1416b8b8286870d0c5c142db85b62e0a5e0cb9317822e0a054cb7d01522dea5e6cb91179a2e5a47bcb91172e2dec5c18bcf172914fe29f8b888a8315045c445478a8e2e3204acb89012a2dea04ccb8901322df204bcb7d012e2e0a048cb7d01222dea120c24116fd091e1238b8084772dfc11d8b8087870f0c5c345ed8bda2e322fac5f51719058e5c3816316f505a65c3816916f505ae5c6816b16f505965c6816516f505f65c6817d170d05de5c38177171905865bd8161170105ce5c38173170105e65c38179170105ee5c6817b17010a361468b8082eb2e040ba8b8c85270a4c5c0416d97022e1c0b68b7a852b0a545c048c1972623045ca46cb97121b2c5be46cd97261b345be48f191ee259447844bd84a60dd425e475b971e2e5c3ad8b8c8a6f2e3429b8b888b3f167c5c64597971a165c5c545eb8bd62e322f4c5e9171917be2f78b8c8be317c45c64b9f971a2e7c5c4453b971214ec5c645458a8a2e320b8cb8d170e05c45bd4871971a21c45c84c7f98fe2e5a43ccb8d172221e45c3417f971a2e1c0bf8b8082df2e345bd816f170121de5cb8b8710ee2e421e0c3c1170d0ce619c8b82833f067c5bd419d833a2dea1f0cb8717060f845bd43eb970a2dec1f58b909a1b2e1468f8b8687c72e1c5c883e317050fb65c88b8307da2dea1f2cb8717220f945bd43e9970a2e441f48b828b2b2e2c2ca8b8c97fb2ff45c74761972e1d845c6474f971a1d3c5c7424384862dfa2e3c5c7171530065c58b8f18022e22617cb8f172e2dec6178b8c8da32e243688b8e8447088c5be46bf96fa1afc5c446c196fa1b045c946b9971e1ae45c446c397121b0c5c745778aee2e222bac575171115c62b88b888da72e4c5c786d316f91b265c986c917111b165c786c5172515ae2b58b888d9f2e245c786cf17251b5e3bc81fb0a9e1b5a36ec7790a9e23dc0fd86dc8db307ec3bc88f70db1245648a8b9290672e2c4198b94906f2e1441b8b8a904b20945c54bfb97f62e221cac395170925864b08b9492b7256c5ca495792ae2e52411cb8510462e525e8cbd117050e361c68b8487330e645c2439387262e1240ecb91103a2e2a40dcb9110362e52413cb91104e2e5244fc89f1721227644e8b9090572e444158b84903f2e4440f8b84825f2dfc5c5812f170904965bf8b8b024a2dea1c8c39117090e2e1c58b8487370e6c5c24117970a045c5bf4113970a044c5bd411d96fe04745bd41a5834a2dea088cb7f02222dea08ccb8b02322dfa66ccb9119b22e522f3c5e7171918465c48b7b0c222e32306cb8f171a18345c4456f8ade2e22302cb8b171218145c6461997162e3c30c8b888c4f2e3c5c4862716f5336e5c78d151721183e5c88b890c1e2e3260acb911ac22e2a309cb91171e184c5c6462b97222e3c3158b7a8c2b2e3c5c6861516f522365c88cdb16f5185e5c88b7b0c2e2e32318c779031216a42e4888d0c610a9e5c08b7d054e2e3a152c2a517010a8e5c08b7f05462e3a14fcb7f17020a7c5be42a9971e0aa45c047858f0a2e3a10ec21d16f9068e0d18b7a833306645bd426184c22dfa10fc21f16f90ab65bf8b7d055a2e3a4d0cd0d171d06860d08b7a834f069c5bd41ab83562dea4b9c973172d25564aa8b949137226c5c848a191422e424cacb91132a2e5a4cbcb93171e265c5cb499d97262e544ce8b8e92bb25745ca4993972e2e3c4c98b94933f2e445c989a1171d266e5c88b9313362e524c7cb971726263c5ca499197222e5c4c88b94921f243c5c9499997222e5c4cc8b8e92a32e445c7899f17291e1e3c38b8e9147228c5c848cd92a2) (q (ReplayFast.packedGroup 6 0x18c3c086130c3e336c1ba84070392303c66c889d010e11cc35980ff032e27d44fc89f716d62cdc5a98a5d152a285c55782170432154c0d884f507020dfc21b848d07fa29c45ad8a35055e0b422a9c08708e61acc07f819713f22cdc50b821901fe065c4fb8b53155e27cc5b98ac714ce27e459b8b5513ea2dac55f8a5d0f66101c32785530ace141428381c1140a1c8c57a88d1167e22f448247238aca149c6f084c30fa626cc5d584d10ebd154e32787e70aa6157c6b985b08aa7193c28385ab0aa607044ff8a01140a2d6c5a38af5160a2ba451c87910e460b44370837d1002175a6f0c7b30aca159c29385050a0e1f4c0e082e7175627fc0a68b5b075e2c141a687908f032f3460741c988fe0dd41ff8401055a0a9c5f78c0f19b203f44378bcd19b6184c3c08deb13ea2dac52e8de107020afc19e8bab0f0a072432184ef186137861ff8401181e336444e88eb13660e0427782bf170d072623f88cb039210a433182db0a41018e1ba80631bc2134c66c8e1309f631cc7084e1381fe2fba708c197032605340a48be51c1f021c1534e0d829a064a705c4b706ea0ffc61480fb083e105c1a28e0180d636b26fecbab1c11378666c806306ea100440d8c0f10e62eac4538db117de336c03580ff1bc211fc19e82bf138f0e044e38a5c9bc301ac0fd847306e2356c26183d080c7018c5f28a618d5a0dd42038bef19b203fc68b8b3714c227e40cb806b010e377e23f83451b870afc1c04d17952a2bf43be87310e561c3431d8ad915ea29e427d84c9099e0ff25f2c60f044b229c0fcc871181d018e1ff84010e6a345c6e189f9166e2bf43be88310d26330423f8db117ca0d1430d841f084a108c38a89cd044a20344a7829f00c619040fc4dc386ea2fbc6078cd901fe064c0cb814d00d62eac6d84d1799b20dd439a86ad0efa2c0c54d89fd17de03fc316819700d6021c23f8be48c5304ec6c543759c0202a46ef809f1b86345c1ba8dfd11ee303c453884310e218a47038e0909fa2a3c5b98b711c0a3782704c417083e0cf2703c41d084a0cf2702c747055137864b78923139918a67008c0f1b86377c453887110e6027c0548d1711ee10043148de09a2f11642398d169bfb23dc2698dfd1c07209c5be4dc3913638040548951015a266c359847313222dec035837507fe37f427e8ba5152e06bc5808aff17de1df438a87390476370a700c3751b6137f626184d309aa05b41b243759bbe0dd445387cb181d0dd61ba806b015a02a41968333133611cc4c88c0f12ba09545d5842909a606bc5d24375932225444cd8ddf17de303c66c882706ea1f445d584d31bfe31ec6fe4dff8e6a1ce40b7811c9bfb37d43be4dfb8c8219fc5cd4df58d261ab42c0411d8e4e1cd43004111822204740074df38b2e17fa3aec8630eb937be5d58c0e9bdb134427d4ddf8c56377c38a86229bcf2a6c54c84fe9bc31cd42698caf995e1df26efc1ab1b6222343158dd70d5a185c6078bab19ce1cdc268877d16062a6c54c84fd08e60aaa6ebc4011186266c5e089191b621f3c6074dcd91be303a6e5c71512a1370e614811104d136c619f8419068536ae20d8423067936763b386429b371c9c4d94d9786be044c6224d9190d60d126c4c53b0c0135164698970998b22f40038d451679330e2938564994f31b410a4b97994e063a5cac11f16f62e4e00782fd067d29ce5af8a7307f92e3e54b8c790ef92e362788d8a97130b545c3cbab067921fe35e86c90c8516a65c78dfd1719153e5c6887f170d0dd61ba85a91bf514862d4854f0a4124865c98b9512422e5a4c1c983172d258e5c98b9712c62e525c1cb9317122e0c5ca8d97172d2e466fa8b8e97172e5c5c38b83172a2e3c6f98b92970b2e345ca8def172d262e5c58b9713162e324b2cb931bda2e3a3bcc9651bcd17ee5c585fb171902d65c88b85016a2e3a0dec77903792e065c88d9b171d2df65c88cc3170d098e5be826317252dfe5c88b931b962e3a435cb891b622e0a2e4cb7f1b222e3a129cb8d1bbe2e220c4cb8d10d62e42099c253031216a409945498b92153c2a441fb83f606242a78cc490d32e5c4348b90922f2e3c5c88917172509961328b809afb2e0c6e68b849adf35bc5c24d6d972236745c24d639bae2e0a67dcb9117062e1467d8b8c98ab2e445c28c551719354e5c88b8517062e346a98b8e905f2e444178b849ac32e5c5c88dc31709279e5c08b8f13ce2e5a1ebcb8706ea0f5a084cb8902122df2016c375005a2e0a5d3cb7d174e2e0a363cb8b1bc22e321e9c3d3171109ae0c4826b0b921b1a698cb93170a34c45c14c5f970a2e1c6b68b8298932e0c5c98b9518922e125e3cbc717212dee5bd8c5f170502765bd809d16f934ee6b18b90809f1de40274c3d987a2e4a5e4cb8d17022e2c5e48b7a9a572e4c5ca8d7d16f92ed65c68b8b16f62ed45c4482d97262e2c5c4882d1719347e0fd8d8897eb2e345c18b7b17ea2e1a0ddcb8117122e0c5c58b9103762e3268bcb9117262e5469d8b8282cf2dec0b38b809a2b2e4c5cb8b8b1a562e42668cb91172e33445c64829972220a45c54cdd97222dec5ca8cdd171133be5c28cef170531465c58c51171133b65bf8b95172e2e1c6768b9297db2e5c5f68b8699572e4468b8b848c532e445c18b950c522dea43acb91172e21d45c649b5936a2dfa626ccab1725) (ReplayFast.packedGroup 6 0x194c2f24e4d8f4a39326fcc553160529de1fc89ba944727fc0e049b983b607640ee8007136226e45af8b2d168629dc6fc8c58847308e41ad8a2315ea295a749c82910e2229a748c6af010e3a2a747c8290c463a3643988a69d171cdc0a586369d13184c43c88a69d0f2b14532ca9b14c93a161bf8e8385c227d2740c2c50fd6297652e838094e329c41da47598eb2190a73fc5870b16338273ec6cf0b0539ee0358965010e336c2c14e798ca6008c0e04e7785860c82377c6ef0dd20a0a73ac34906fd29e653c83fc9ce715e42c1805b0a9939c64e08abc9cdf1ea44674e6d81fe065a735c6410cfe39a65eb89b3094a2532733c57d142a171a52ec32714ba2dac5244cd596b633521b0cb5b06c1399643f86431cc7143c2bc4e618b72165472fc87f0af133de31d8cf7156d39766d18b029cb705240c94a71876e0d345384e598daa39243e68c949caf05d42ff4e558e9e190a729c74303ba0a22728c7270e72237c5eb46d79232325446086d69c9315e472485809c9f21a446f893b130939363cf83269c97077410b4e49805e1492723c53d0af1391639c84dd02920a1a721c219042e193c0ee81db0e0218ec56c8af514f20ff4720c2c1070138fe042818e86db205c254836c9c7b11641a14aff9526292e5a98a4a958f16042c187c90f621e62535c087199927e659b8a6a8aaf053426988630e6a13ec5478a95152e2dcc59b8b01158e27e457f85df032a155c3be4e3b82760eac2ff872712dd38e6035808708f20d0a71bc4d3108606240a68735032627e459b8b75152a2bf44b884fd11f61df271ac9f9166e2dd2719c6f30bf916ae2d5855e9c6310943d782e49c5f18042fe86f30b4938b6435833e9c5736d41b284a106e10dce40b84a906e538a637e8250822f045c094800e961b2bfc586888e942b015450a4e27805a1ebc19e4a8b951a2a2a712cd330f31364e6c981ea9bb30f446ec83649c4701540074e218f8e0d0c02b84569c3f052c2ee4e1d80d60224042860f1c2b1b542c04cbf89da0f6260dc2d508fe2e8a5dbc0850fde2cd60cb8bd9112d2c365808b38826f0aa438a813695af11bc65d413785520a9409b846f1c2a059c0d181a701ce049c08a84ff001e2a4454a8a9716d62cdc5808a5d166a2bfc3828b0d15ae2262585c85318352b5e3f287ef0fe21f6465f879116162cb456b8bb71a6f14ec41685811a1e1d8c43f4cbf86fe200444a4b0d8d261abc65f8ad915ea2c3444c87e50fb234dc6014e1b8a76160270ac2a90e2e385270cc9951c2f2ee443488a69c2b2fbc38a82a89c2314ec2fe4e0993221e0254cc82710d104de09b8b0315362a647044b5188b20d12504c57d0b02195c292413783460aa415281a5026e069c7048a9115262dac5a98a5d16a2059c6d88a090e2e018a5d8cc7f0c012826203840114122ebe5e0834494131ac4708800f060a019c5d787ed141215f42c0867f0cae1b625d7c6b108e6241c5d8890894131c543f6857d0a2216ec3cc8d0f0ff62ebc5048bb69c2716ec2be4e118e2a04525d8c0e70e2a049c5f18bb10ce61df2704c137034a068c7044e0b8eda1802704c3451bfb116427f413785521c5c09b4dc396d629746e14de188e613fa5aac76d0bfd298626984fa826f0a94530813716aa377e23788431baf313444a4d7388de210c68bc897189b379c59d4b55826e10640d281a317a12ba62cb8aaf8a8e1e62170cb6b14b904de0d182a502ce0694170842508320ffc55784ff09f611cc2618db1026e003406a8d8b061a134c46f8ac1931e246209bcdb105ba0b540078137060a2afe5e98798955f0b541cdc2bf01ce2802170c7ad05c20e6a538c34b1bc929860d2806319b2209c17049fd9336229a4e5c6930d5a160a450c6b305610dd63698c8e80c7018c44d8375181d1b76095800e86eb2fbc36e8bab1b6201ac1ba806312a226444cd840719b2298407f8cc1032e1ac44fc8b371a2d1b761ba806312a22fbc4c8899b09a61b7466c8a6101fe22844adc06b1a323302450c0ff080e36c43e88df50afa345c2808b3713f22b040c985b1027605342c285fc8dbb22840314553953627f40c942218a921f4a0e4c9d116f1018e1ba83ff0802018c4618bc1191e375c62689190392222c3cb87c70f9e1f344538e0917de27343bc894f0df218fc3c2857700d61a4c31686d70c062e9c09d89cb02e9072646184011782373448c406380c61e04607889d039238244ad8e0b0f9e130c4c241c980c61e0444e8c0f03920882199c6ad0d623302110c3ff080227347038bab0f9e2f5c4c284ef053107261ba8cd917de03fc0318781113a303c0e489571272154c31686dd0442106c2118dab068a2eac03585731b59088607f86dd0c5a08845d583330ae636b4043847f068a299e15f8a0589f62806548872396d629741c04573898613443b689b286670cb4199842884431b743168db10fa615cc2a182210c851b7647587cf0c8636ac6d885730443198c36e82208ae700bc29045538c1e154c47587cf0c8636ac6d885770ae6198a2a9c553175605340c989f513f22dac59b8a5d152a285c57e87231bbe11cc41884fd0e4e241626189b28e4701ac660832d066611cc3588429035e08622a9cdb10ade1f4a21bccbd03250abe239829e8393018c0e4878107fe1004607895b113a37f470487cf17ae2614277875e8393))) (q (ReplayFast.packedGroup 6 0x306278cc84f10922fa278bc7110e0a18ea5a9c17d0132181429d8b529d873b0c0cb4f15801200340984f13961a20c2788c121022a003a787c17d05fa0d92786cbcf1e1626144ac89189e17220443d87989e132b645a588da9e0f0a1c14482290456076c0574ecf82d605940074b2997be27045f4892d0c75219e36187888c13219c3048b289433286453d8c79042e065413d88309623021458846518ca21432761c7ed1d7b29ec59c88988d0718142fc86010b3221ac3414e4f98861d9c5eb4e3b8fc61f5c3244e21909222526d7c197032a03ac07b814319a534de7038c8e99fb1d3c2ca8d0e983300bc0074bb58142003a5cac89717072f640ca4b73801e1e6434287cb00d12dae53c870b15b12d7e34f8b5d91aa241a164cad91b8a2fa41648cd296b716542dd86bf0b052d4e2fe8b478b2a16ec5a2c6bf0af504b608d812d001d1a0e2f685ef0d062ea42be46bf8d961afc321468380be14ec3418b378a2215f2341c5950b2e1e642c0857d0fa6143c3418642965b143c365857a964715b42fe4b2196f6003c3f880a0963705f41b280670c012c5e16e88c708512c563648e6296231ac43f7847511322cec59c8a1b016e31e410b819504f61df2587cbab1bb20d0a583c98f17052c163e48d36960318145da4af5833606822f1c5e318312bce2398dae95c31e5c7274adf8f263882546c113172927c654689f093d32a344f449e1951a2782503ca8d140d28ee5468a3a94b32a3452c4a11951a284256ccaf515b12b7657a8af295772bd455d4aa995ea2aa2550caf5154127be57a89ee941f2bd45074adb965a2c6a55ccb2d15712a9e5968aa6946f2cb451b4a55965a2952521cb2d148518265a3860893b32d1c4ec43fd968e0ff256acb4719f92b4e5a38b4494832d1c5204a7d96be29f24ebcb5f13ad001e5af800695372d7c5ae4a7596b629d251ecb5b1479014e54d805295872c045614acd96022b32542cb3715092a0659b8a8093932cdc4e449e396a6278a4e9cb5313a527165a989c4830f2d4c0c3480996d620223d3cb6b0f4d10565b58414819f2dac067402796d6009a4edcb7313b512665b9849888832dcc22049b196e626c2404cb2110112a1659188088f4f2c443d34a81962a1e9a53fcb170f4d1e46587879094fb2c1c3c84a75960a1e4233ecae10cf9278e56f867c93b72b7433e463b95b618ea4eccad50c75275e569863a89332a1424c44419502110220aca7d0829274e53f841487fb29d41fe40cf93c6033a029c9db00a527264ec8052938b275c02949b193a6014a013c9c5004d061e4e48026800f26c40034185830e00340c24d9590c236521d3c3a71c7539663c98e5897072f045c14b8b931e2e2a5d2c47317493aee3c98ebc9a6f3aec29c4c21931e3082410c98f10412ed60bd8d36834306845da4c198bd230626d7c0871b5d06ee30781ba851f01c41474e4f8c823b3a710c9911c9d30b64c78c2c99db263c6764963931e258a6f4c3031c4134c62108d3099df218c6f44383870633ba619c98f186531064c78c40972b0f845ca4c13982605b25d9c69317653a3e2bb8ec29ce3031c7384b8987b62e22735c3e51d1d38e63418e6a9c4f022471c482d8c0a20b22b9c4d30ae521d64ca887499bb223466e48a18d5a2282703ce071c4d2e1e1f08b869a9b05246a645c98e6a17221ebc40307ad2ef62388bbc9e0b26546b04f038c1e3152780c61b114d30c64c98c309957343465548f7932223da6cbc3dd1b2d31262408c489857095c6154d1f8d1e347a0f1c1e3042d3be629e8ef89dff0b041bd4efd8212300a77dc179001d3be635f85789ddb1714776857c8dbb046436e4ef78a8e17f2758c5391d6217f477ac5c702ea05ec779c513001d3bc60ba800e9ddf01346cc4eed8b7a28542fe4eeb8b3217f2774c8af12a53b9e45789029dcb0e8c1914ecf8eae23ac7344eb18b723ac2668c5b919a23b3a771c93b13993b86161837c9dbf01540c04c1d9b7a307410b4edd86ca036c1b84edb83ba1ccc1444ed9868e33c276bc2e5067d3b5635889869da701ac0c74ed18d0215f2767c5f91d9b1d843214ecb80fe0b0c52e4ec98f5a0b92763c2170432076c0ec81b3036202ba5b8cb7311a22dc44b84d9590b61e445828b5b153a3652762c5c50af93b0e04a80a10aea003c08a85c69d8302b47554ebf904e2df44534bad975a28ea75ecbab067a0d0c01682db1bb13ade0a587371d6d29be4318a6e9d771f442a0836507a2036c0c14eb9893a0dc275bc6ad0c6d3ad60bb800e9627025c17e834294bf22ac16287e907021e9c52f8b5316253ace468897083930d34492885912de07241da4eb18afa16640844eaf8a2615f26d4c7910a6636a45834a9f965a2a7a756c4db1ba53aae2be833f1b62144c1724e718296050c73885929d531e5c3c988409d4f241c1928527051723441454ccb8a7215f42c085b90a1e17e4565c67f0db11d662fe86010b7216542bc867f0ee11d4e3a9875894df2c0c57e8af715362cdc5b98a6f15962dc42ef89710a4e234466587d29d4b047c0074ad995b218ea751c75b0c013a860ed82169d3f0b546224e9d8a8215f274dc35502f6180274cc7e9180d3a5e3ad85f8982330440438cda9d2b02140cb49ad842e36f410c81db03b2001c4d689b116b62d7c4ff8b4311ba240c45788ad0381358e0428d628bcb) (q (ReplayFast.packedGroup 6 0x1c747c4806b012a02b40508f831b7a003c3a38ad91b8a02e47c5815519a604047a34f8b85120a1c0ed81d9045628a453c8cd304ae0b2c4e94f89835a3e1e62888f496d719f45b58f858c463d3a5b5cec1056219f476089a117de2dac03584730fee135427c8a9318da36f40508095001e02e45478d491a7e20a4385871d13b22adc7c1874702b2218c0e485910bb93e0e0508095001e3b3c43885390b3216a25b5c623035a11cc33e87f709aa13e45478d4916d61a4c09d862310523dfc2c0874710c63e0629385de96d71fdc311867d1d8226840d6847309aa13e45498c6d151e31a46468d0715220b8409d86231a7e20a4385871d1ece3dfc3a38863051207244b888351b0619ec0ed89fb1d8e2dac16681fd13a53dfe76785391d5d3df6494896e9d8319f47608f790fee26945f74f7b9aee20141bf4f799e022ee45be4f57869a24ca760cec11ead3dae431815909ba1ce46f68a8f1a0e3234634820905120ed41db88350eba25c4378867b009a0d3421d893303d628445b34f61846e14cc5538a209d831fdc43181590c46137439c867d17de34fc4148bb9134a1ecc78084fb0f921f2c5488a8f15263b041708d07191a31a423884db04120a241da88350eba25c46e986f10cf628a4105837713a61c3c4ea4f578cfa39ac3fb4ef78a263b3a735cbef105226944388f008cfb3d5c33e8ef7133e39aa77bcf570fee3dac09282b11ec23bdc7b54f7386a212627b5cf5705621fdc7b989a11ec32fbc3a384d508e61acc27c8a8f1526341c6368f610e3a1c2c31d8f6b1eef05447bac229050d3dce69f86230cfa05c40d6806b1eae0ac4359847313421fdc26a84f9152631b47b4847309aa13e45498c6d043206d410b81db08da36f45478bef0e162b6460e825714f224a41a784988cfb3d5c33e82b09ee307ac46d8a11169919f67ab867d13421fdc311899f1d26218c0ac87471edb13745f788291a161ecc5478d0718d21c2c14489710cf6076c38e8f088cfb3d5c15886b30cfa34fa7b2c47309f22a4c6368d7113123da4484890716be22b445588d31aba21647b6467d97de1fdc7ab82b11eca3dc433e4f6d97d22a84554850d173119f626e847309fa2a4c6368f6913122a441708c9d0e3a3d9c3858f6d183a077446a8b5f0ab219f27b8cf711a7d259e39f874509ba13e45478a931312242448388d712ce27ec514822b06ae126277bc82910e23bda7b8cbef1eca1fdc7ab82b10e7e1d147b64f6f921227ec4834f6d9bda2a4c6368a9105c21c747b3863b1ed711cc7b489c100ea30727b4c1b1010208627b3c34b01de0dfa7b2cf5713413d8e45e850d15422cfa7b0c1dd0a5223544f14ef78c463bdc414446d88da3d7e0d982188467082426a87390e2e1c3c38182ab04663b6c784863b12da08d47aec497046d3d6e23784fc9eaf1fdc39c8bef09aa3d5a7acc46f195d3d5e27d8a9718f21df47aac6af1e893d4e669870f0e06371279fc34b017a0dfa6c4cc7f0eda36223fbcf3f1ea226643fb8f4313213d46780886f10511fde79f86230fee3d3e78880951d3b20a42e28e9c8fef34fc3118e191e7e1fdc0d6806b012a02b405580a1001e1ac415b80b91e9b11c45f788290c4a1ecc5488a9305c231b44c48219135a006c7a3c2c307011fde79f882917de20747a387370c4638643fb8f4d0d623d127a6c625152626245478c8d1a0e11c40cd87b302763a6438b870f0e060aac7a5816311ea300c28985c70afa2e7429e863f0db13d2e2688edb1b8a19241a6885b07691fde0cd8f3f10522ee43118e190fee1a4c6fa8c510fa23b5e6d88ed68fef066c79f882917de04ec3118e190fee3d127a4c22306851fde43787b30fee2eac1a18db10912308c1eb47f788e613446f68a8f1526341c4c48edb050e0a2437381db0e1e275c58c8b4311ba241c481879d0fed3d1e57a8f3f9e7e0aa479f8bef1e871c5c6734f3f905221bc3118f431e7e20a44378d3f17de188c70c881d0d5a1cdc3be8b03193a18946f68bab1e8e048408a88f51c553d1e35687370efa2c0c64e8ded0c4a2eac7a381ad06ca02a42618cf29e8f1ab439b877d160632746f686251756066c1a18db118460f5c2448f458e2e0aaa79fc82910de188c77b8f3f1e8726644534ef78b7a04847888ecf1ded3cfe414886f1a7e2fbc3118e191e7e1ecc356813b02e213446f68a91151e3234381870f0e2e2a4c4c48a4b18da341c1708ecf00223d0c15584731db6275c6498dc5168627fc7a28f470fce19241a683af06f60b9c15f833e9e8f241c48488dd115e076c0e082149e8b1fcc79c89069e8705940358c1916f6171c3f984710bda3d06192828b120d3cfe311882910de1ecc69f8bef1c3206b479f80b90b32171c2ff85fd0a02149c3e88f41114e25dc1b24f4180d61ab46f68a9115260b846368d711312158c3f98717015211cc10c89ad003600841c04f3f80d61ab45bd809d0fe611c431282b7152631b452589891b7a085c10c8327120e24240ed82c30582237445681c1140e2d3279ec4d11ba13cee0b78b549e73022c10b832508760bb446e4f3785860c9a79ac7891e671d5c798c7510c853cbe0448b349e5b2aec52b4f2b93823ca655e85909e4f238c64a4f258a1e1b0c3218f238eae1e2278ec0870d663c72790c05f00ba115a78fcbab067d3c763f685669e37021c2c04c1980aa) (ReplayFast.packedGroup 6 0x21e44148bab177238642428ebb005a10041ff84f1053d3f7e6338fdf0d5e08cc7ee814d0c6e1cbc3948fe317dd3f965e089189fc705340ca8ca5152a1c3c27d8ccd15b2132c2628fe188ca29e27efc2331fba05340ca8ca5152a37b414f4421932a2fbc41488df1232325421086598cb239ba7eec23306e2305470c8e9309a6266c5308dad152a2a5c07580f7194a31e40ca81451fb727047cd8fd98d2a3e727cdcf9b0ef9113e225844f1c0e246267bccf70b210dc61b88d3e9faf0e2c19f4fd586be2e9a7e9ca9f1b4d3f466b784049f9f283c0f54fcd800e2f7c5058a7903d624a446a896c847b13fc5498a95152e31b46528c79043206543be801b028208f27e5c45f1f93132c27e4fc789ca13ac2024fc585aa0cea6a3cd47021d338e17b8ce303d53f0e7c582f89f830c9c52589f69f7f003c5d38fb185ae0d121b8c371182a1ab41198fb10e6e37e4745877d01d603dc0388b0319a632747dc4fbd88be3eee26684fc9f7313fc27d846708be3ede2638cea9f6308cc1b88c151f6e2fbc23980870d5a3ec427f80eb01ee2a5c63c823d0ef93ede7d98bee9f6b23444834fb38e2e0a7a7d5c70f1f56369a11ec7290e5e1c3c7d58f9d1b8a270454f81471b4e08f40ca4fb18d5a065c6d689f5194a0b8454a8afd09fe1df4233845f0e5e3e746ab8faf891a0dfa7c9c6ad1f6201c403e8b8f9f2603ac4e08bdf1f3a3e3c3978b8e9f271c0c0a681931f2632945818a950efa1cbc7d74fb1829a18dc0ca86e10e5e329454a8fae9f4f03ec7d34faf8e1e2b647c74fad81d603dc4e04fab8a5214b47a94fa9884e09a27d3c14d0326329454a8afd09fe13ec3be846708be3e96262872f1c9b355c78b4df98e6e052c6fc877c99af1c9c3be402398da292c6b887f308ea159c10c83271c9a194c01182c119ad3e8e28f800e9f431d8c3b486429f3f24a44928d9e9f3b1c3c381863a9f371c3c3818f978e6218ea7cacad5156e1cd443185dd0e0616421b8cd3f06e211c411980890fe61ab47ca8f9701ee379c55a8b0316b22fbc2b285670efa3a6438787030ce214347ccca9f1b893e5e23880890fe61ab40cb8d5b13ee329426584c5149635c457e83270aca159c3be82c10ce2192c37089d49f2b0dc4238823301121fcc35688290f6618945498a95149635c44c48ca5064e0c9448381971abe0b0c21e82f901d63e2a7c9cc9d016e3e3c0c9813f17bd21be17e817906c90dc61198371105221bc439855710e13e4627d84ff0992133c2338cea86e30dc469f4aef9a9617624bbcceb146e0b421b8c23312ee2fbc414881d17721ecc45389a515de2eac7bd84ed06ca0f441eb8ebb1bb205cc1b880a308021222577cf9115de03dc0cb8dad13ea132c26282e106fe0e041a682cb059e367a577cf91169e1ab45778145032a27dc65287030e1e35c454a8f8f15422b642978da69f232d3c038807d15dd2d3e09f8b4e95df1ab45ef8cd31f1e2a5c63c877d0e061c3c5778e858e5e37125a7c0eb06963a140c94aef8d5a001c56a836117be2bbc5b08a35153a3e3c5488a9305c235c44c487030e1e1d343398671169e1f9c5f4834d06f60b442048ee6969f2d3c2ae4f8f89f613fc21684c51f1b119c53c4b4f8a1a1e3445587a511fe2d3c1708b6906f6254c1a489349f17001c51f4f859d3224245f48aa10ca13dfe2948ad09d6f0b640c44cb58276064a4bbc2330d5a2f344bb808708e6286465a4bcd930e135463d4977977208cc5f78d3f10521ecc73b8b7d0d5a3dfc5e68bab1ef601ac5d380a31bb225dc75b81771f0716642ff4f7f8fe60224238862515262a5c53d8a4b1ae226246d783250aca241c5a4843d0cee23727bdcbab1b620cfc0168cf1057e11641a384ff06f63d3e6028a949cef1ab40a48ded152a2a5c6528c791cb606543be87030e1e03ac07b80710e662f6a3fbc96f1ef625c2119c2330fee0aa2671ca4314192dae39a877c95a7030c2ef47f797de08cc7a1467d894e0dc2311c70515b108ce311867d1e9e08ca136cae30d6d08ce33e8b6b0fee188c119899f0d9e3c047498f7910862fec3a3815913423db4055423395a63e0c33e80a1012a003c05c80ab056e02b4237806b16d63de44cd87f709aa34fc4148f7f0f66342c5478a93152e341c6348c6d149631e4381823304da077434c821684db055439c826d050a076c3be86a515b237145228cd305f239da136c73904da085c67183fb1f0908ce15b84d50e72349c10482890466076c7c2c6a519c63c24494896c9f072dac311867d15a63de44cd87f709aa1ce40d68f89027623d40b4817110fe1b5435e89150022144c36f857d1a7e171c293854d0b0a1ecc27d87d115222a3c1a182e11a0e35241048edb051217840ec88570e1e2b646e28be919a60b1406480bd06f12b4e56982ab18cf1c5c5f74ad3856e188c3fb84d50e7219f45b58bef1a7e20a45308a8f1526341c6468c6918da2b4c0358095015a0284007846f01723dfc0ac88630eba082476d84db106a249c6338ce304313dfe41486231d9e14e4438875895a729845478c691a0e2a4417087b309aa1ce40d6813b1efe082476d828910c61d7424b8f3f03b625c4493823711b62b4c50f4b6b8cfa3e145b54ec190ba35125b5cec10c4619f45b58f7912a21fdc26a82b108e626843c384f91a7e20a45488a8f15260b846838c6d0e16))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc03d89c08cef03ac0a0819286e319dc1b8861b1ea22644119900d13963864414881d17721ecc7bd84710c4a2a445498a95152e0b844c48ca518f2407434986970d46407c80a806b00de01ec60180b91381407e3b487290c75407674c877d0e1e1c0c3978ad91b8a18ec5f4901500de01ec669901781d60d4c1bf5015832e065407580f7028e27027bdc87717563dec053806b0666376474584eca01b19dc4e5887706e2186c11988291f4f334429c90170576382e0bf8e0a9e9305fc5aa4a19827605245aa49cb846619dc1b8861b1ea2264470c90151a7e20a45dc8a19201a2d3c7a489cb0b8a144c6608fa708fe0b9419f87d1044616027d3ccc106860d143e8830505ca16046fa800f083e108c35f8fa7048609a27a4c4710c4a333454b806f00f631e44e08b8f9fd61da24e5c9cb198215f42c187d11e91272e2388ccd00d601bc03d89cb171d2866414861b0a7233442be8579202e01ac349847309fe2a5454b8ca5143206543b6813b1761078664981e106c10a361468268a0371d34578c9d915e1334641485390c36143c66850178afa15e408486bf0b321d842fc50158cee0dc444d8f50a01b11cc3588ccd00f201b45c746778cee2fba805cb5302593e56225830a8cef19dc69f405f9b16017c1e84eb580160034058477382fa3ad233bc3710c3619dc7bc82332016403439a8f95105220745dc8773202e4054289901917563b5a80cc0852031405e39a806b20322eac43580a71bb202e426184fb1b5a2a5454b80f7194a31e438181950efa051c80b50198e6a11bc80784ff01d603dc54b894b18f2051c381877d202f334c38786991b8940562be85830fa21a4c48a877d06863fbe5818f2988de379a3b9c6d50e2e40542dc90170ee601ac08480b91982252e0ca8ca5152a27cc6a487350e061c3c31b8fef0cd2177c2ec8ff310ae3ca23b9c6d5202a143c6018e150a7a190c121829f0ee62c1437f84a51295405e0a5829ea02b15e42c185410fa2042436e85c72027038c06e8db4a0232f7c7d5500f88de02146db500d8c36399e43c88290a7239842fe817d02ee003c2898e66a0170dc433b89a51ef13e561b8867711363de233bc6771a7d39ae55585329c6f13744b84e1d9aae3e726f2c327064a0b146f24b7794622dda0dfccd513fe06fa67fc2c3058202ba33bc23306e238dc5f788290f66134c27d8a8f152e32346a48c6918f21c0c38b81e50e6a053443185df0efa0edc4b886770c8e10f478441e597de134c27d8a95194a2a4c5258a8f191a341c54882e110521ecc30d88710a722c547358e610bf21c9c7d081c91a9a0a2479f886d01ee33fc70e81e499ff2f140ec8cc11c292f166698bdf1442291411b83fb06920bdc1d741e59e7e2f141758cff03ca0d241bb82370642287c23183fc978b3cfc4e08cd30f2228841628bc5046d21b679f818d1cea0e040208237002e21b2145c3b7051625c2735c13b02923e843004e3786e22fbc71b89a51e0138de1198bef1cd6053439a88631772134c71b8b4f0392298407b8a8f152a3e546468ca5076e010c0ca4e6b86e239aa804c3b7200f27e45174f958e6a27043b48afd1af23e523b4c77d0d2e3e72129c76904a540162cc886a86e30dc469f5003898a13ea800c26518bd3ffe26784fc9fe304ec0a5826506c93f7e1ae8bc0847b1abc237823d1b6d3f6607a8bde86e30dc45f74fab89fe13ec231845b164f132453c466181f636da254c45912310dc61198fd91fbe02241b88fab1c3221dc4ca84a90d261abc2e1882911be325464884590906098c73786611b6e308c69680fb130a12ac1344629994a3e7454a84fb09fe131c2668ff089530dc47d589951fb221dc59382331fbe022474584ed1052207446f898513661bd4393894d0c6e12a43144fab964e08cc7ef80891f563ff634a86a11fdf1c0c7ce8dc51fea3fcc07580f7152a334c6528d64964f0dc460a8e191fb221e41198fdf011220a440e87b31fde012c34a86a10e063e745938dc51fe605fc7fdcc731b5d2c9e04487031f3a324c59e8ff501d603dc7f98a91151e2a4c54a82e116d231a45258ca5164e27040ca80491ff12c9e4eb8b43164e21e47848865098613246c58d57068e3bfa432cc59124a21944b84ff987ee116c19287eb1b1a3fde45d89529fe713ec7f984fe9feb36b46db8ff3899e13247f8c4631aad012e044877d0c6e2c0c57e8c9d016e2ac427d84ff032e133c264846301d603dc53c8ceb19a61c3c550804b1b4d3fbe393873902fe04742ff87d11fdb16647154f5f88d23d7a7eec237046a2af27ecc2331fbe02247ee8bef011205340ca8ca5152a333427d846308b613146ab8feb1fb218da7f5c72f1f393f7e7ef806b06e208cc043848506863fac5d588289fd72fbc1b88feb132a3f7c0358233010e12141a2882911be246464a84250cb13fae5f782331fbe01f40388a61152e31e45a78fda9fcf27047cd86950d4218ea7efcc671fbe0dc47f38feb10ee26545f78829103a2ee45d588df1ef61f4c2a486870c8239a27f5cfdf1fce3fac3578fab17dd3f862648fe09f573eac1194feb9fbe3f9c119829f029613546594fe98a5a26c27d5c7350efa18dc5818afd028e050405b8ab1032e03dc1b08a9d1f553f9e1198371182a21e470c8829103a2eac7f386af179a05fc715836503f636c41324fe7982a) (q (ReplayFast.packedGroup 6 0x116466b8c43118e323c349877d0e4e1cbc4df8f9d1aae101c23290471dd31b3432148c791be231c7748799128625148264cd7992a26cc3498cd6a09b310c471864320972324202504980b61f4a774c4c3137e1c9c3be86af053d231e2618795118a231c77490470c86310c3b58e68a08f251c37a840511c626ca774c4c3187a26fc3b28642943340d460a903d19f6411463f8c15208640d40738bef105216f450c8ee9086e237c2b95045a086039c7cf8beea087061430d8c67025e1b741f7904181363a72783c28903b23c1a81fc61b18fe3bb67768828a07b06141f78d3ea0771dac4d95039992614bc1b04b7196e2325281bc76b0c853bb629c8eeca06b228c0c25033805202c2818cc731ba1042e0858624a05f1c2c09e8bda96bb1a6c5ae46a7915a1a9c484502b811236b25d2cba514f1409e6398192a04b134c23984fb151e2a4c54a8c8d131232941db83b5031a0d2c03c8bdf19a629146e288ad1206234c46b82f6a0430bdc51f871d13ad3d960c283ed0fe6134c3598f64846706d40d88cd30465404e3f48fed858a1e9a7edc07d19a53e7e2698a611b5a2a5454b807100fa329463c8193027e3f6a7bcca3505a13ba673b80e70e2e3ba4780c087053d3ba61578db69da70d341bf480990b22022746c79b0f31385e72e877c9b7f0b141c04d279f42395a5d2c34b17bd06160c28d3e95e71b44660858092032bfc27e43d39b9209721bbc471011236da1b8c443091108ce33a8dbe830b0dc40c289990c3e385a0c2c3710c3e0f4c0c28e8d105106161e98377030a0dc430f82331202021c41488a710e22bcc812490187a60dc430f82331052229c2c6887087a70ddc119818506e2267c4a8882911360f4c035808712022eac813833f15220afc1708af30701240603e8071010e01ac3d98a6115222a4c170898912022bce07d82ac920339d41c0837f057e0d2c1a6834517be334c5f484590fce22ac166890111ae33aa1e9c89b103a20a41b88951133e0ddc11981850c3e0f4c769858d01f6409c54a8ca5205606521e9caf31756409c1e98a9115262a5426a82e116d231b46528d2701f603ac07b82ad08e61acc6de8ba5042e0764669864f140637140e089271dd1349e0c6837f02760d1c6da4af389a629845478a931a0e31b478080fb01d603dc1518149055a11cc3598af31a4e085c10581d91a9a334c39f8f518c9e37120efc9c103be355a780ca61152a3294549898915220b843d98aed031a0e041bf8599027605240a2813f057e0d341aa86010a8e1f44007833f067a00445d3845917be1acc5f48c078fce301a755c14b1d4f135421b4e93801e2e9c70cc2df06892bb65308a95194a0634439c13b02920d542ff4809869a249440445c9867e0d14222830c86ef2fbc0c2823301120dc430f83771d2620a445388730b1b05346588a608743171c2fc851d1ca90dde0c2823301120dc430f899f0fe611c43128a9115262a545b48a4b194a0c9c1628829103a226c3d983a1139636dc576879101f60ddc492885712a62024456858d0e410e863d987f3011211c43128a9314960c94173832705862a5465289891ae22a3c6348c8d15220e841e985c9031a039c07d8a811e821f1c28085c70b3217b47154a818d660ab23e3c7f31d4e158a2e4c2e7027604f40248e2b1b6a0d945ef8367148a13c421582f887a70d540bf83a687430c9c16282c1064a0bb41748f9f07410e9e7f685fe87430c9c16282c309a60e840c68a7101d621646f243a1864e0b0c192813f07420eac1d38de50b0a20220c2ce1904660dc430f8bef10522ee48098f011ea23de442187c70f921f2c2698a61029a2a3c6838c8d076a0d1c8108a81204a3aac07380fb10d640b41e982a30b9216e40c28287044e0392816c6c3205315d42cd85c6a0431b3c64a8c91162a407e20e8e6ea0272fbc5dc881d1052386411983710c3e267c4cc889b20423b4c8148bab204e40b4809806b1dae1e1c6285013952631b45478d0701f603dc07580e70f0e172481590130a260a8c26a8289050e082c3738ed7203e3302816c459170233041a150138b8e160c809886aa057052c151502981f603dc07584d314c205344318a8f1a0e32346a48c69076a0d34145c14d10c6134c1db85c905161d7429389270bc23cac0268de305453b4e8128bab204e2a4454a82e1194a0dfc1c08347057e36d419f813b1da5409e27d84ff0986116475d502589a629840a6886315222a3c54a82e1191a32941c083b7031a0afc173902380d60cfa810c7b30c4a2a4454782e11a922a04810806b172201bc03d85811806160c293853d0fa202e4280850f0c862f7c36f902301f6062c2e485df0bb2215c795502386fe297c1a38be91b6a215c403813b02e61d1c2f050218c4a2a546528a9318da2a3c6838471032e03ec07580f70b920a8c0a584d505120a1c10586e7055a407e6de81d904322704323863aa03b0b041904a8190c62a027c5cf8b05ed2a063128a95194a2a4c5258a8f191a11c4269814d19de0edc1da84db05d60d2c67f901d00d62e4403d83170b0629c428088ab150140760c6832701ee1fa45384e199c320dc430f8829113614e477690159ef6403628785b90bf239563aa8e549ef715e42e385950d853866780887110510dc61b88d3e939f273c0ca4b8f8c4a2a5454b8ca518f22e3c4e5c677202a) (ReplayFast.packedGroup 6 0x6140f2850907da20a43d9873514c22a3c634875d124e218c2698971191a341c38b870f0aae136c784867b0512339a2abc15919cd14260c281e509a60fb40dd88630e6a14243568bef0fe611c427b8a9313123a643538d5c8a1306140f283ed07d606ec5f7847109a6218c39a84f715222a3c5498c69149626243ae8971124e24944fd855712e2235448486a31b8a360c54f82c50f4e0c9c00c85088aaf11c43f4870f1ab907960dd855709a606ec0a688630e6a061430d8829113e29bc2c68a610efa01ac54786930b0235247c041bb918e061460a8bef03760fac1f68829113e07942c78f5514c22a4c6368a8f1a0e2a4417087b30e2e0aac045846f042e086467381d903b607746e98f9d0416006c4e0814f0411163e29c8e610b8e3bdc2fe41e5830a2fbc0dd83eb09a60fb423884f715222a4c17089890e0607943f986ad16ba1a9c7b78dc510123b4c55c80c10b1d07964148bef0376305429c906f182a061444f8bef037620a429c8dff09a60fb42388cae837706ec69f8a61152a2a5c6528c790e2e1c0c0f28f9f169e03dc6658fe6837734fc0dd86ad1f3e2d3c53080f7152a2a5c6528c791f362704665c071028a06520ddc8290f66061444f8d3f0a72134c1f7868314c21c9c5488a8f152a0b846838c8d194a1c0c38b870f0376052472282891e7e21b407b8bc503ce013431d83af046a124c11b41bb830a227c4148c15118e06ec6658eb0a1070ccc6fa4bb5812a2ed27d1c1ed1b32282c0db8006955f2aec5f4451b9f46190c28e851b155e003a840cfa10bfd41fe0be800ea0fb2c0c64e8a609fdb1fac7f6507b8d6204246fa50798e7205fc08e4eeb82ee3baa477c08b05490c0e18188ef0fa541de07d84369f47150c2a28fa30f3141d664f8acea0e714dc76780950c0219fc2c0507198a2059a837c6b1015637d2836c5390f31404e494892713a93df6455901289b313647be506b864e0c941758cfea0d31afc77e505b9182190a7dac6931f69415e294869d0ac93bb611584d7050d361662189b294473b4c3858ad0943326e41b08a230421231e463861f206a039c0c28a1920b63bb469f88290f66361446f81a520ae1e941f18089032e27d44f98ca505c2352454a837f07020b0416290670f123254393875f08b2052c27a84c7099a355c3c88801100e1772833c6d30efe11bc48f89b28f4b05340c989f513ee32941708d71152a39d41c08ed30f4a1e2464a875f08b2418626884f48f4b1a4c36989650efe26cc26184f508ca11746ab87910f421e942b34d85830a0694463905b01ce06146c2818501ce40d4463861f1432416c7768bef1a7e20a43d985bd15da0f8c04490610f120d543aa874f09aa190c27d864515222a541708b69194a0e04832c18d05860b041628143027a2f7c59f8be91176418e4928952a0c31b4c3bf85ff02fe05f415986dc95db2bb41f78a6100d625940438a91090a0b8464a83810f9e0afc5d1505f988632526c2ceab054e021c8078d8507c541762ca8c16a0b7061450c81a5118e1b3c30f90351052171473e85790a821f340148c95001e0ce475a821e943328645f7503f80fa2f7a50cc185034a40fc50c88c701ce061482b837707c641660a69027a04e414a82bc8c70c3e40d40c28c7f0eb620a42de85ff0bf2034403087cd13660efc0c08296a0ab11cc6db50539bda13fc820c473054d40fe0c281a5206a231c30f8a191dda34fc2e28829207e039c0c2904107c618945488a9505c232941bf8347208a1e243688e3f0276052c65f82a30612414a822c75f0ea2052c8228c00a0a71e2436882b3206613b42be87cd13654106463861f206a286441487b30b8a34fc81f80e7030a0fbc0a6905320821b72829d0510b061e2466082b30ebd414636886c308e61b7c27f8a91152a0b845b48ca51da639d47b38381031a005c036904f97be2d945f48935205722ac4a950218eae1d443618e7294332fbc0c281a5118e187c77688290b7a34fc0738185143240ac81083e308e202243f9862502162974549813b0586292c4c485a90bfe0c943538b5d0a8e0d54024902f0db9408607384d310e610da74eca4b13123d0250cc8c70c3e3bb42e28d3f01ce061450c90210dba0a8c74e814b00d6042c04d502181ce1d041f190210da20a9c2c1814b208b01ac085502181ce403a3a0c8630e824082815c0e7030a0ddc1f19025829a134c21b446b858211ac19347418e8e1cec3a082a708e613fc5478a95191a3294812900f07c540960a684d307de0ed41db818d0696010c03c902513821aac31d5021829a134c1f78a61151e2a546468c69194a0edc4b789711a8a063449388d711aa010c8104f93828a04fc6694ce587fe12f2633c3ff09dd07ce0f98068918f06140d28bef118e3e4c43b818519ca319c36e83e3206a039c414830911be1f4c2a080892056065c6db84c3194a116457e8cd6a0871a5470e4f93830a231c6868c670dba0f8c0738eed10520c247c980892056065c26184d513ea05e41708beb07b13e4e2e188c71dda061463386dd1a1a0f8c50c8e9d20320262776c89f030933965f78185118e34341f180e7171e0ddc43c8a18860f230446188bf209a190c2028799184a0c1c6724a19982a3bb2463cbef208a410c0c280e7143205340c98ca515fa2a54633812f206a3e4c27f8ded09f6227c26284cb0986))) (q (ReplayFast.packedGroup 6 0x20a43e386d11df21e2415386f30eed1f1e07d900e8d372f7c2678b268a1b012c30f81850d360f8c1f486a7206a2fbc286814909a237b45478a93152a341c6368989194a1f1c41487b3055a11cc35980870e43063407b80eb0432085c10581d9050e334c57589ad0e7e193c39047c78d3640d45f7818507d2012c30f83e30d4e319c28646db8fa22e8a286c3550f120a9c151869301f6021c23984ff15222a4c54a82e118da35c44c48ca51da608647b48c07031a06d409f814517be0d845f48a9d0fb614342b187c1120d1a9e0c2889f19a11a6e025861f030a11c481e8d0d10f2330c81a8cd10fe6022434d8bef105220743128a91151e2a4c5b48a4b1ae22624353875b15c21e2415686930db63d0431f85728d4f1fcc238832705820b0c16286a70f6613545ae8d8d1502254c3e389071f0a194446b8a9d192633543738f728d3740f443c8cd101121fcc66181851a1a11c4025861f01f62fbc52e8e810c4a042c66b82c3152604f40a1852719a60d846b88a9d0e161c742868dc50d36158a66bc0fb01121fcc238862502162a4c09d81431496262475183270d4e2d74161902e99a3012c30f88c7105214e480a4cc3a07a21e40c284710096187c1aa817f054e18042ff80850b2e16545f788a3105218943c485390f9a2a4c15186930fe639a46368a4b1312085c5ab8b5d0e160c94026843b1b31319e0a484d120ed1a3e347829c971f05ec77848e9975215e2452c4ed20751b36192832705da0b145f4404b80962fba2abc8df0f3108f626582e9076d012e2ab804b030a34fc45188a51052207444f823d07ca0fb4366871719ce1cdc6f68a9718f21df435782aa8d9b1ecc3668ded15222a4c1708c6d0e2e1c3c38182ab0d5e022c2378219042e076c0ec81dd1ba618ec00d8a07138207041a58efe8d9b3cec0b7876d0b2a18042b9c7cd1cd108f64148185113e207445288a31a7e155c025823d171e0f8c66188df0ae613ec54a8a97194a31e438b86cd0d5e021c3be81950e4e052447446cd890a325448c8cd70d9a39bc14f840118cd330e2ab8d3f030a0f8c5a786ad1cee1c5c14f808710ca11cc6db84ff01ee2a4c54a8c6d194a085c66586751ea52e3e1f78b8f11be1d6471c8c151cd2190c3b682bb0d9930563b0859513660efc2ff4b8f81121ab43f984710c4a379c5498ab519863a72314cfc7136508f62ab81850c521abc043823d07c62cae0a686370e061cbc7f146298aae061431483e30e2e053414f84d10e6e37b421b8a95152e03dc0758ca518f2332c3be8cd315731c3c38186951b8918a62ab80890e2e0a7c0a58e8b032a1a54314461b8d82417a219c8ad0865155e5f781850aae0f9402588771a1a0f8c45188290c362e3c46f87590d261b5443f80851d1613b43b289b28eb3324464a88a908b2107427f8c23152226145b4892312a5186e41481850aae012c43b83e50c363e9a2abc55717dd1636343868b17ad155e0c2875907d60fb42c6861b0096231c4518829103a227c3d9871716563d1423784ff15222a3c54982e11a0e31b42ab88df19ce0564268828705123b6c79f81db03b2374c1058c150a1e33443498ab899a308647ce807f1381305646f85c70b1e39a443f8e470edd163e379858e8aaf11bc27f8a9313122a3c6468d070f661ac467385571d321c3c3818f4a96571cdc6734ab99922407c64a4a6f81561b542c149fb9da2160a3acc75917dd252e43f8c908eb316340a6804b030a34fc41483ef0f662d3c38b87591296134439b8ded086e2a3c54a80f71a0e32346528d4d0512065437380411789252e41488df0c36061445188e90ed61d94321887f0a1e325419c858291d320a446f8185113e207445188c713662f5c73484a51f8e1bf45e084211f5224623acc717029a1d64432829f09a237b421b8a8f152a2a5c07b8d07194a31e414481950ed201044f0808e90cb11cc65b88308f4f143c2c147598e2e2d3c39b829f0e521cbc3878fe31b8a01b403c8cd28b1f1be45eb458d8096163463f861b118e20a466885390b8e15f42cc8bb48b1b012c63f861b118e061469f882919a20fbc29c85c7200a15f226dc9bf0d122612025c04b17dd07864748642837703ec72e404b830a06ec1f28d0d07c6136c044804b1ffa0782284c0f717bd078639a877d0c6e385c5818147028203dc64e9010809706140dd8d0d07c60f9426d87170112305443c804b0e561cc439c9079053e149c357846f201e13fc38780f7152637146b88fd2809707840dd88290f6606141f183e509b60224686804b0d2a1a843818f9d1b8a2b647f98ff516562cfc5a58a91151e2a4c54a80eb01ee2da46348a4b194a27040ca80491ff23c2443284c914f2118c80e44db83c206140dd83e51a1a0f8c30d84db103a406436a8efd01723ecc0a584d5179a3aac4a584fb01ee01bc54789c11a0e3e743368de289b7186c0f081bb1ccd07860c281bb1a1a0f941f1862515262a5454b8d71194a31e40f086ad0fe60ddc6af8fad1f3507860c281bb07c60f946868625152626245258c6d15220b845c78879182a11c446388290e061ecc29c8eeb20f61c5c74c870f09b6021410b821903c20c841c0804d087603ac07b8fc283c30b0c16081c113fe29d480b81e089b714e47758eb10eb204240be8ef30af906ee0dd8bee83cb02ac70a415782ae0bac1db41bb8376) (q (ReplayFast.packedGroup 6 0x8c4cf8185113e07240cf87210eaa1d3c321877f1052231c2e385a90cba1f3448b41c98096008c4cf861f118e06140e4828b0a1a052c21083e31a1a21dc2138089032a27cc4fb8ca51a92292c54a8bef1052207446f9067122e32543c48459083a1c9c3a88cf5184639bc26684c70cba171c2c285a7187e176405c82e70a5a33fc1904427839210840c283e30516012c30f8023133e231c3678789105220743a888df18023c9464a85c70eee087a210c28b0a1a052c025861f004607244cf88c7030a148c2688bef1a7e20a45dc889f0f66237c3d280fb055a021c67a84590842325448c86c5182e1dfc467842717ae1bf41344523851607240258023133e187c0c286cf1a7e1e241f7875118023c9419c84e7204114360e4804b0046267c3af850d10ee13b468a450d8096008c4cf861f03921d7c3c486cf05460a2c0c28d3f1052227c07d87b311be1e92145c04b0c3e008c0e4899f118e06143538c7f0eb620a45dc878911be305c4d9858f182a17fc28682968393061429181c907c60a2c0a584d50ae611bc0428cf48ae70a2c26a8523029606140e48d0d009641dc156428b830a072468683e300960a8c3e382a683931bcc2b9804b0a4606141598d3f1052227c5f7874709a605340e48ded15222a3c54a82e11a0e32346a48c69194a378c6a68f3f0dce21b407b828a8de7148c2b980230e8e134c431814d09f62a3c6838c8d18d2378c1db89710cf610ec02687c31ee115ce2698523029a32f4025861f0046267c15385731a3a1b3c28787530f1115ce0258023054e0a8c69f8e7b01f60632291c04b0046267c30f88c7030a1a9c5f785731a7e20a45dc889f0f661bcc1f1846f09fe2a445478a93152a0b846838c6918da292c652874109aa0acc29187270eaa1d3c3218645114238fc144828701ee03ac4dc86e714ed22860438143027a2284193838106f61fac07b89c10f222494400896e91430b0c1608a188a47021c3c486930d8a305c5d982170dbe16540ec81dd0b8e17fc291813b002238fc0758cd31ea11d061aa817f0e431e2482e85fe8de71ecc04384d307de29845478a951a0e323465286f30292063407d80f701d614343938289135a3532286c7890d8a305c2ca850d0b8d1bce151835501f61e2482e8aec8ae7012c011899f17de1a9c30f81850da60ab415387891a161d543a78a91152a190c1708b69194a191469f882901f61ecc1c082bf0ae60f8c04490648ae705241f78485031a325403587cf1745143629185ff0012002c0c0402397de14340c2802307da012c158808b0ae622843f9847107ca0fac15489a120a613440ac8b57151e2a4c6468c6d1ae226247b48e991b2a29c22b9d0350046012c30f81850de631fc3ad819f1d4617fc2cb859517de15cc41446f38046012c4d08bef0096008c158850d114206141f687f308e20f947b2896705511436011804b134240d4353818500460f9402582a902b2134415883ed07d62fbc41486250f662a4454782e11a0e323438e850d035230043a086df0a023df4379885b0c92394c6e246f3847a29c40808dd28a1b061401183e507d60fb40258bef0c4a2a441708f67151e352464688290f661a9c154815909a2218c286870b0e8e3ab40ab81c902023caa286c6a7030a008c1f2815910c61d1c2ee42318a4e1782011c18500460f8c379850d0462012c156847314d5008e69f823101121bcc02582ad0c4a1acc0118a928de7143402581850de60f8c1f4814d01f6409a379cd3f04620224238866084632fbc0c2850d0096187c81a823107c60fa437982a3055a1f6c23984d1029a414c5488a8f15262a541708b691a0e32346368989194a297c79286df0ea21e2441486930f661c840368079150203ac4e08bc5169a0a1c140874303b618ec46e88ad12052a067698e7506fe0d2c8274a5f830a40d4025861f04620fa428683e30de60a8c15687db20a62a546528a8f191a341c268814d118e1d04414806b10d61ecc0c680b9205a03dc3c48727050e0a244d6c1d90dce2f123edc47309a20534431874709fa2a3c6838c8d18d2378c1438835076e0ed43ae8ec103b2076c1a586f105ee08dc6908a448de72fbc379818504620fa407d850d07c60534025861f206a414c54a8ca5031a01ac60087510f1220a43d990508e83012c600861f118e06142e3857d1052227c3e6858e8de708c45f7818507c614341f480fb00961d02118d03d030a1434025861f206a343437982a3055a08c4042814b021603ac3ed8f250ea21e243498f4c8fb7061481e8d0d0096187c81a86f3055a021428682a30296042c0758231118e171c40e8f4d0d261e242c187510eef3ad42d34231810a052c23884d50e8e37445478a93152a341c6348c6d149632946f182871d8236f471f81d903b603dc075820b1382001c10c8a3f0d560be431d8321046233fa379d0350096187c379903d10ee061468680fb08e218945498c6d0eee3c943a887890d262e44368821702160acc0eb813b09da26fc37e829c8eef40d4025861f0de640f443b81851a1a03ec28688c70b8e41143c486c30da21be415984ed137d1bce5f78185207a3434238804b09fe2a546528a8f18d2341c07d850d0de6140452f87c7054e052c26a8747031a0a1c760806f00f608a44e087910e3a215c6ae46f3830a40f4686804b0c3e40d428688c70b8e) (ReplayFast.packedGroup 6 0xa8c07e89af07d23aa414b8c3114c22a4454982e113120e041bf8f67069a334c5ef871b1b8a2fa43d08b5e935f183c01188a70e3e25421dfc473001600244d783bf030240661f18f1e877f04ec80c8022852321c4307802f0016008c03580a510d60284015802905221b3c36184750e9e180409d83bf20330a8c07e8ca103190efe005800903021e1c09d83bf004526be09d847510e2002c0048023203206043c383bf914e32ac1df8ea901fe06344d78c30a033008c0bf82a30e3e254445383ef19b10a46438802305761c4c38a901709760a3413482910c01405e07f900e9ff311bc27f402f8b0200bc2bc4ff580461df458180b71fea13447f183ed01fe396a7fac60f00460f8c1f280ff032e064c74a806b0276160430087610d7d1c8e29c860086333f8c399872d0022008c41780ff063213f454a8ca5032637fc3868dc48633008c41780ff09f636b454883190e453f8e63d8fa701863fe454a8ca500463f8c3be86af1fea02147b98e6d202b346c7fec60f19553fd67f18fa701863fe43be86af0d26008c3868a8f1a92223405085830b0214642938869114e0f941f587130e021c54607853902b217642d68a8f1a0e2a441708ff5050d3f8e7d380c31ff22a3c68380230efa1c4c38687010e2a0aac0088fe300463ff41444ff9804613f46e884590efa1a4c38984e789ce303a061c0c31a0e2a3c7ad80c31a0e2bdc7338a2f194a008c1558ff90326032e07f882e8187008c0088739018608241448ffd202a13ec39c801100462a4454b8bf718f21df43498715055607643578cd3111a028406580bd0b0614042d8501589f62a5c63c877d0cda1c343808dc49ffb31ec3be866d0e1a1c046e28cbd03260654076806f19a5030e0618c7b1ff31ce401187130efa1c34380871505563f8e3498011001637fc0a58dc50d2a0424615c60f2021030e011871308de3fe427e8a9718f23ff423784fd152631b454b8c790e720044011828501861df435286990e0230ac31d8fe304213ff60088ffca0231604804c539181d3ff60ee80470e72008c418877d0d4a1c046e28cd31bfe209c0a7888d16fa0f944fe4ff988de1ce43578cae9a07076c0ee8a731a053fd676d8ff49f4f399c7d34ff599c20dfa7d3cfa705563f047cf899109aa374454b8c791da93f9e40f882b0f313f8e03989c09f872d9449a4fc19f52008a7d6c46f05553e9e0118fa71f531c4c4cd4fa7804611c47cf899109aa1ce427e8a8f152a2a5c6838ca518f23e044c3870d0e021a5c6e2863b1bfe0a240c98195008203b44e04f9f8e26008a7c2c0ed17bd3e0603d80f9032d3df668083429ee7021479f4ea188c23a826cfc32506421e841608d9e99c303242498ce09bff050c6ff426d93ae09b27b8c6350a0632a27b6ca5506b53d9635684989eab141c2b34f4d8fa2019c2a64f4b9a92177a542c791124a162442b8a849e8304f4076818e9e7f05240ca4eff974a0dea77dc8331e153be6804828884e7224c13983b69def1a54397877c9d4b044c7524ef1933634aa5d2c34917493b464ab89189d63124c06480ae9d3b0b841bd4e8789a205641434e7b8e4e1cdc30b8bb09cef3a1c1be4e678e2a008a72ecc850ef9394e39986950ef9391e05d8bda9c731b84325863a9c0b02dc64e819703263ee4038807d1bff04f46694df39676365664e8dec9b0724e462d4d3f89aa36b268ec3b705da374a27bc4f715220b846e94d15904a20dc3cc4cff9bb6226266bc85310a205fa668c7f11125330e53d8b3917dd319e75e8196982b193c10c4bef8fca22625e2c84511292ee653d8b3918a52d5e42288928d1f19d46cc46898d121a3a593c6c91182323a576c765206d2bae53d8b39129129de64887d3117e1e62535c64314bf1b24527c8c1192128660c98197007e057c03c89ad95aa27b24b3c73510a234e4418494990a22252463ca3b05a122a653d8b391129228657e883090db20cc2a7482980da01e45ef481d8d62385a404c77d108634e233ec0df0cf91f1e59988988d8b11d404286c506491e963f68d908eef02140ca4741910e1d6c1d3cdf3074d1bce75e8e948d8b293c53d81968d4f13546e8461f94f639b22b9c4d509f9148e35581c08a1b329454a8f3c89331fcc0448566884f1cac3988ad88843130c6c5428b82e63bea100c07b05863f040c841c980de2f7a0c2c53b0097026c2c04023830a012c30f8023133e07241f583e507da0aa4268828b056206a44d0846f09ea2a445478a9305c2341c6368bef1052227c7b388df15c210840ac836f01160eac39387510efe0a1c77682890c86245c1168ec703b2076c0ee86451152080467f863b13a6355a1d5c78917ae1a4c4918ec7069208ac24c436f8d9e30043a887888517012c01181c9055206141f2828b1c0a218c0ac89a11eda0ac2145c18503920f94025861f0046267c15484d107da0fac4d086a705622fbc25f8d0b011611bc414881d113e067c0d48a91151e2a4c3d982e11a0e31a46368a4b1ece1c2c39087270eaa1d3c32189490c8a0a2c2c285990bd220241b7824d0842234447387cf12da25c40fa84f3125201a42568ec7001e101434e83ab0022101c4dc82888757054c1d582c906411086025861f0046267c0c2889f0392067c390828b0bd21d543a786430efe20a415883ed122e32543e988c9088a121a145c04b0c3e)))) (q (q (ReplayFast.packedGroup 6 0xf6c1b290659756345282fc5950b32165c834505d97123452828c7ef1131413e4718984a08b118c27f503d8efa1a5478b503b8bfa3bac83f503789621012535c98f127229aa81ac14b0292221a817c4d1110d40b645f8c908f171e2c299502791023452810cebd0329407e78c8894886b10d417b501d81fa03ec7fa45b58c0616d43004ff58e2e20e2588c7370e4e18147bf85950b32165c588906897531814300857b02fa2ea2588c7370e4e3dfc2cc85950c0a008c7fa86830c022c444168c191cbd3fd639b8dc29eff18142fc8dc38a7234525a2c605104a20dc3cc85390bf216542dc8b4499cb21443a385de961b100c67248a38a563dfa44dcb0d0ef9195e29b864285230a444518879006e3e9c5c7860f1136370c6da8d8b08963d3c29d86569e9f1804700c3bf1f41370e43c860f004600dc7d38b8f102238bc6e1489b90f2183c01b8fa7171e008c44d88111c0238be006853b1c5d3806011860f006e3e9c43c889b171e370e00780e3018617f244dcb8f1b6a362c02c844b113536ee1bf8f4f09fd226e6da8d8b06160a6439146578a720c2a1dfc5810cae15f2148cfa7006e183c011889b0522003c29d817b077d0a467d381750c1e226c6dd82910bf936ee7d38dc30ec636ec6c4860f004617a42698ff50d7e0a942c080ff1c013fd623784fd152a329438a8ce701fe3a526e1cfa702ea226c3078023018618026ddcdc30045362601b860f1fc6315480e8c7f1fea3e9c7f3876d1b1214e45d88dbb0bf1407680e860f1fc6315444d89a49c47003c0848e1a934b183c62a8cd9134a388a80ec60f1fc631547e0899ea02f36cc14f4ff598fe388a6c4c17b1b113d467a880229fc7227c4178e23806e183c0118fe7105614e471186c31ea3160405a8e489c4718fc3a789150a4a17e406e8e230af93b9e46f8fe69d530b5c2e44e7b810a356a719c593019a0df2061c5390185370e3898990806f077c01b82918a720a42692c4d1175b052421b45198b92370c5484319a01e21aa0efc1df10f22eb418c81490c1e002c0c485191c6631fc26e879b006e210c29c8011004639ec4358fe701fe29c46928e3e9cf7077c43c8bad06320524307800b031214647198c7f09ba00dc29c8e7d08e613f45478c8d1fce210c1db82e70f36004453882df113e0cfa5d6cbad054538ce08486d10b052f86224888a975b00dc29c8bad181d234e4a8878883bf00dc29b800b0c1e077c18c88d30c86145c2c180a510d6183c2c189af0169234e01b853911a6303c1568bad8e3e008a469c0370a723f9c18c800b11a621ac4d7d0170045234e18c80230c1e00dc29c8c0f03be160c28c80390f32154c3a7859f0bfe0044005800903021e243a7859f0bfe04ec3fd802301fe1b7c4cc899f1702135427e8a91151e2a4c54a82e11a0e262465283811c7e06341f18345067e34044068489080e1bfc113828705021d141028f6f0f421c645d682d0863300dc29c8c0f00461c7c4d041df8c1e00dc29c8c0f0a6e004401186930d9e1b4436186df0e9e3f9c3c388a706320f941f68473033e268427f85ff020e2a44549831d05c231b44c481de8633183c3c388a7006e14e47f3856b0ae2303c29b802301fe1b0c3a786df0da21b3c00580090c1e11cc27f8a95194a0c6418e85ff027638fc1f181810aa71c7c151431d8df2163c4c188f28633008c07f847309fe2a441708381057e0dfc54a8ca51526262463686930022002c08581af081e00ec09a82a306320f8c5c88e3f1b7a37fc7a8431988e613fc54a8ca51526262454882e107de3b4c1a581491ede06343d0806d04672f84168410b804603fc10a8219008202141f18ed306963dbc5ef87a10215077e74c8e411da60dfc73a83811ede0d2c3ee831d0f22077c10b410b94722fa416888d31dcd00de005860f005e00dc18c86cf0d861d3c11989150bf2167c3cc85190afa01ac43580a10276008c41580ff021508ce18c860f005e1b4436780370016210c63f8879031214642be806b10d60284607879b0d26008c23a84d31ba22a4c54a8c6d194a086410b82331ee60a8a119c4d301fa06d40c68d5d028a04fc11943bf8bfa245440785a4863300dc148c02301871c4c60740378c1e00bc005800900461e5c43882910afa140401c8517006e00cc1df8dfb0c86030c48a89af0aa617e47d087610302135418c90188aa704ec01188710b0a1bec73382691f52008c453839501fe16c42a98ac4935f183c148857d0a2e008c017879710e237ec1df86d9135e2d7e38a829e935f183c43882910afa145c011802f0f2e37ec3218915077e030c01c8693001600240c090191f4e3e7c18c88a71956130c26a8ff51272320248ace330c01030e011860f005e1e5c4388dfb077e0a442be85170072245436c82a50186229c1118fa70689030e1df89150c1e0a442be802f0a2e008c3cb88711bf61b6415283e507da13440618fe3033e39ea48ac60f052215f428b8023005e1e5c4388dfb0c860efc01c800b135e3e843b0891509aa030c1f649af8c1e0a442be8517004600bc3cb88711bf6190c1df8039001618042fc817102de134448a83ed1f82030c46f858e922b229c7d389151b210efe30782910afa00e4438802f0d861d3c30083bf033e1e1c45343bf8da21b3c307887108e61b0c36f87b30022002c0048023077e01b404290190302) (q (ReplayFast.packedGroup 6 0xed2085c53b0a7213746798a93131231b45478d0715220b84139802302923adc07f81cd1cea0dfc1c0807900da0afc56a85c9143e2f0c0fe82050e0e042a75bc53b0a720fa44d28eb70b9133ee1398cdb004613740a482ad203a33ec07f8436a03b3dcc2378ce8a02303fc66c4fe399b640420e6c0ff03993c0e7f18f0291af235c21789069fbf2f4c793c8330f312f0e1408bc3051124f654a8c83191509ce26e827319162cec05b8c9d127a3cfc722c20309e924f6429814909ba322c59d89d1076a28cc05b8273127a0a04144849301921cfc0a481931e7e062c0368a249b1f1eec0ec81db17be3e2c6acc7e517d12f863c487550e9e39542878e5f164e297c29c8be09a7b29f458c87f89963143c28985110b7232c472a883d0b022fec406853b0a6e17fc007864301b21bfa658c50f0a2216e42b68e55107a202c2fc42738292214c139818b17fd09ce13982ac97ff22a40c94bc38e7e08da505cbd3106641b24a0ccc10b0524fe116873f050d235646a90ae927b214c4548b7684e7214c26e81490e7209cc49e893f141625045bb89f3194a29ec6838c6915fa2ce4722828912e2261c44b86e70cda191c47c8f0896ef05240c980131e7d282e39c885309ba05244fc83b514da29ec5188193017a39124fcc0bf0192363c0c9494182921374429873904e624fc4a082eb000e282c4fc889711362cec05b8a331ee60a2433681ea93f30c5c4548f3e84e71ce442984dd029209cc1db8a6d13f228c463c8b751c8a0a244c389710dce19b432388f90f6e10fc78449418e72214c26e8149127a24fc7c58043009a3cfc6ac8288927f10f421d8b76927b1eec3e1889712e231a459741e183c23252253c99d208e30b206fc4a701be0942472c6fb04a107864728799127e24f40f0840491cb23944a08bc292ff25fc3484965927224ec60b8bc10a933c9c202418b996203f4011901d01f6062c4b290bb107243540a58023217220942a48b251a7a29ec4238bfe8a9341fc1ed814b132e3f7c68a88df17562b843e98549067d3f7e82e8c2307b60b6485b8799010e3f7a86ec35d07a14176240905c9a7b052c5928ca514f62a5459c8897109a34f286ac607132e1d6c15986d30f1134f627d8bef09fe131c266864908c633aa4b2ccb1203a03f40c5802301f6259469e900d09a2435486dc85321b313ec86bca951906224286ac6cf0c32433e4cb909d8eb61e2269ec0231d7a346a0c5ccb101fa008c80e80fb031634f4367909d201a346c6528a7b152a2ce441c8d15112a342c46f8843132e1d62861c851218540363678619106e34542a78539201a15e284ec4d10292062c6594d3d81fa03ec69e8d14a093119427f4d3d9a7a03f401187f1196203ec84e813b0296052444283db175636d41ae8bc117120d0c19e840505ae239c82480b2a13b03f401187f1031632c407d8cb309861354268888307b63f7e5d5909d1fbe0f4284ec3db17560cf416b8cb3098613544418b0e9a7b03f401187f1031632c407d84851a7a3f5465984d107b63f545d5833d1966135485b4fd58276052c0a4888507b62eac6da8fd5068534f607e80fb1a29062e65880fd004603d407d80e900d6062c4b287f10fc6021c0388bdf090a34f24a0c9410c8534f60118d1507260b9c5d584d11e3234d61db8d3d09f50e4e1a183931745259680e8cb112ca062c03580fd004603ec30c85810a4e370c69a899706dd34d626a907519c932c607e8023203a03d407d80e91a6a186465886d1219e2a5484e8c8300d6345474b88951132215442887ef07b62eac2c08b051836308a557caaf0b21434e61189b2a1a30d844ee808ea19b308c1e8509d81fa03a407d80f5203a32c48678a95194a34d48668b3b1a363a5e36886190046209468a8539212e43440078599213633043f7909d1122214c4218e96a1a31b4430c800d1df9433e69a84ff0c3211c427d84c309a20f6c68a8b0515e543363688619016e327468d84ff08e233046b5cdc30b0132c62398c4d01fa407407480fb01ea34d40118cb100d601b44e08d6b218e211c42690cb8f2243263f08898a18f22540114d6b8046370c6b58619201a15f2658c0fd01d203ec07a901d196143163f08890a163131c2668cea996334d401190c10fde1f543f08cb121622252861c7471c3d42c60118843108a211c85850c19132008a658cbe90c922f7c7dc8143196142fe59d88989a6b008c3f68d3500e2334c65c8fb89a6b008c3f68d35152a42f67dc8dff204134d601187ed1a6942ee65c8d0aa16f0b5c16a82d91e4242dc0074f219846302c62f83db00be34cc1ae8799080a23b423c8f20a173134463b50b785aa0b6461183db18160d7c83283d0a16b1c2c38e8ad89f332da44a948ad83b20a22328c8ad1f321942859ca590c7542c63ad8dc30d0542be3a281dd16ef25c45bb8288a15b31945ba50ab80da334a854cdc70501429e0ec8f8aa14b35a401150a391520652850c1b30421427e28985c691bb2d2c46e509d82ee4274084908b212542763038dc3213633f4361509b8c32160284cc84b1121425e28980a50af542561698a3b0f21424e3038dc31dd542466de8ad8a11f050c8104e8d8046210c42588450bfe18045f485970a863a32846c8511152346a845c8370a9d42265978894a10f0ebc1db880106b142163dc8045137941fe41b8c0aa0cf) (ReplayFast.packedGroup 6 0x153c7858bfb227620f43cc83f1135215ac1118d0f21fa1bd488282e4a2b302ac3058f110a763b1275bc0ab0c161afc8ac850f1d6e190a8acc0ab0c16160a0d0c0ab034110ce5f4864915b22d242195157a0be17f26cec0230c1602ac15283dd09a20f9c68a882509f614e489d8a95165a1fbc64188911086214c2da89151b39455649d8262a2a7098c48d5151981626128a7c7d717d1450e8a182aaa29b21441ea5143a28a450c38a860aa2970d141a182d9175645264118798a28745048a281710e72450c8a4913d1086453438a914aa29b1fc444c8b3b1672327463c8ff32079452e36a80ab227620b42fe85ff0a6e1dc42e386f71022144c0728e22a293450c8a0914509aa44f442187151e222d4c8a3c7f118ed450e8a2914109aa12140548bf50e2a450a8a2c8512279450e1f080e71e22049c17e8a6706754506429913ca27f0f9c0d6513d89aa0f5221fc43f03d544ee0f28a6f0a7214443cc513985da0ba446d4aff88b60ba427e8aff064544de3fd8798a26b32747f9513390a64422410c97d104144c6403834b0b2144be3878dc4a25b1fc444d512b917a2b6459f51298ed6449e3219125931e297a4bbc47312391526490854886370c6c2048976a24732745624adf90ee0f8c0318c23181e2b7c5e08eba90b7162442d85dc9f93116c7e44c578f8a36a2410c8df0f32238c261879b0952263c4e68827186e126c62b8c29080a323c08384070d261c543678c170dbe2082890ca7506a2335288fce3b19d544762a5805b00ce2e8a88ccc470c2a13bc0b786009fcb1174675482189f62a445498a9505c22fdc6b88c8307020dfc44c889518a61f5c400879117d228ec55d82d10006005c28385b10abe172c2c944a997a612a446f8f26895320842618023131e446449c893b222221fc2548fe52237442c27e51199042263c887c91918ae2732410c98f1042443c6484edd9dba0f4288ac6af1cb9208688786930046263c41089cd127224ec88c48218d26008c4c78821127644546964821931e1a4c01188211272446660b887f0952445c27f8a95152e320c63c88970efa210c6cd51178fe23f92410c98f0d26008c410911598b6210c393910922271d4460b4f5f9566298a64cc8550a521cbc2ef4469858211a2230c2e908c232647504c9781d60df2234c4691ebe325c1934c5d98ba1df2888c98f1921443e46f8fdea21b13fc885c7f11971442669c877ca20f31446478c950b0238c447188df1746019c18646298ebe18a225ec41f09794416212841f1399440e6418fcca203202c1cf50ff8c0e171a87ec7cb174543ee16f8ba2a1f3225c63acc7509f943de6c5832f07b10d3e1b0834f19a943d622f8ffe9fb73f6c07b8cd29fb7064c0cb803f1fb53e46356884b108a3e443be8711084e25a45f484fb18ea43227c8c84b108a2c0c57e8c9d19063e448648648a1e7212c80848f9946602dc0a1819500820a220fec4d518f6135439c89871ee21a8c0fe8c83178a43cc27e8a8f18d243d456c88f912e2212c8648be8a1eb1ce4372896d11f323e444c50f383fa320c47e8898a1e31a0c2ff853b0dba43aa5ffc14b10a22ffa877c80b107543b60a1806d031d43ae30281770bda43a684f800ea1cf1fb40438c66a09b30dc411904ca1cb1c5441c50e38e221c1483a50e186b6437e52c8790a1ab1df435190b98e0a3712689c939137e261437b88df11c6273420288bf1a2612b285bc0310b8d42be6fb8984a09b2e243cc4ee9991e413464a46c18d823ba283acad91f99411e32490118faa225a7e6c89511321f8478c4f718d2e1ccc3be4e1790860f42199c06b0666385a7b0ccc106893bc64228be89d6f14dc2c04eb391322f145f787d917d1192e2d8864b0a153a9e3f78cb91ba1381e3c48ef11ca9061e1618507030d362607f8eaa99f7403c1564bf18c2607e44fe4bc387f60ba484342c788d20b1c19347db831603e44dd410b84e613740a487db02152eb660787cf1c0d1f6e01180cb086d042e3ed810b134a021c1564aa987f60fe47e647db8292062c3ed819293f32aa44fc4b8190b22fa25bac5050b612dc615f833c9633119427a49f995b21aa47b849a5829206543edcca5152a137427d46f18de225ba2fbca7d16321fd226cc99f1e05081660f801521a1042e0a4810b03163a9a0feca951a1507368088022821709cc0858023019613745d6410b84e6336c08581cd133e1b3c431874709ba05240fe806b0b02149c83a85de83fb218c3a384dd029206544db89f308b22dc20efceb3192907361398cdb039a042c4318747004613740a481df1c3e177c2c585870a4e2bcc67987db151e2a546838c69194a07f4608819483fb218c3a3827309ba05244a88b81136e01e426c89ba83bf218c3a38273004613740a48acf1af202dc51989d1193a2dd40ca819305120edc7de8ec101f203b40208f8a839b042c431874704e6008c26e81cd010a0ab20e6c1491e7e34a44f989f91a0e32346a482870512055c1db8e1f0bbe124c17685870cf23d82085c27309ba33ec4cf810b1ba22a5465280230292362407f8e3f0559042e1398cfb09ba0524085878719b6008c2c0806b039a20ac7a8410b89ba09cc67d899f055a33cc54a8ca5151e32345c081df12a2008c0a4853b0a6e003c05c810b00d606340e680e707d202d44d28643108617dc2f5824317e2))) (q (q (ReplayFast.packedGroup 6 0x1e4c3f6865d107a12a258dc3e10122182c79d876d09da166458d8b7b1e222fd2054c0230122068430580a9054a0aac5a88e5317ea05c41f08f11022a0bf471588111b69394e6f68a95152e320c63c8e5320df388438887051d1f37146efce3b11312d4615280a900460684305812719360f9c75784d11d9e0b5c1a28459090a13f42f9c7ed19710a665a88cae852b008c0d08295054a1ce4155906b1f221fb42f94295812206843058023052a0a642ff86010b322dec7578ddf17ea0f841d380671e21377e4298ddf0e721cac3988ce714c22a546418bc5112e1c448374299834205bc0b887391bbd0a560d086af00461c9c14a913302e10a5639381a10d5e024430582951bbe2fd41f08f1105fa0d9409282b70531377e357907d0ef90a560d087270efa2bf455880910c1601ac0d18b7b0b3217f4293855f0a02171a048cddf0342008c0488881052a1fb4442906b0d5e134c63d877d0e721cac3988ce71d1e1c44710906f9c763712835d14305493be62138be89d8b109c3be44f388f62f0427984ac9d5f049c89f4d738b8e00e419f45f38d5a226a211c9a310710a560488881110a210c09bc02321ae2982048c8430342182c01180911ae605bc6738ddf054a1abc14a8ec502423c4409381a5026e108c38b8eaf112e2cec7478c9d0a9e13fc23985f29d5f008c3f68b730be6153c3cc8ed705ca134c2cb8067068a343c22c8727195d17ce3ca8eaf05fa099403483cf0be619f414e4ec59bbe06846b982a50122339c01188430c163b14211c7f112610a566ef81a11ae60a9435780231086075c14a87f108de022c2114295812235cc14a8ddf054a339c01188430c163b165fa8e8f11293abe0118795073e249a747cb3b193a298427f8f0b08e61c5c49342959ae60a540b7860b1e2201942de8d0e9bbf35cc1544d8d8e72226a6b9c02310860a846f684fb09aa221a3fbc96f0dca1fda64dc17107ba06b2637c75b0342182c011889100461fb460b8b21932e1e22578c2f9013b270c3c84091813a024c04881a100461fc46b94acb864a0c9c176840f004242523a4caf10e9102760118acb0b322c845bd8d73013931ae7948b3a96f3435c79e4b73924e3c2a57ac8bf1e152b2e3058f11070d2ace59d84731bcd24c686b8ff880ab015402d8d0e924f22fc254490187c20cfa2aec8970aba1f2e5598b388be337cc44a43878b8e202c3d587988343182c56585f1070e14ec78881a10f951146186844b08a20a7240ac5130a22003c3cc881501c91f2e2e3856b17f51bde2378ff918de08620d0c1a1015a008c6ef8aca8cab0a847fc44239122085c50d8b3a87e31fbc23a8c6b11210e564028934870f17c430583951d9e0e1c1df8e8f1cc50e560508eae870f17c456581a10c16008c6878e551f42249c32186f70ec20e1c056857d0b02144c28886d90a9e0adc09281ad10160f9c1cf883d072a30a413481d50846120487e439587fe11ec17290fc870f182c1c38f11012a3b121c3c901004617c43058d0f1caa249c32187610dee06847d08acb0b8e144c288880b0a9e0e7c3e586551d1e06b41c3846f07290e1e0eb8069001e03941f88386872b008c26e8389042a06bc15b83f1072a09a232ac5f10c16343c49386430ec23e8448081a10b0201ac32a81dd159617c430585c70a22153c26e81a108de06841c482168cab182c2c08bb5017201ac56585f11a1e249c32185c70a22153c011876110160e7c3d98fa109ba195472a49018be2182c68789270c861d8437b8fa11caa1c9c0d0869320de1a9434c85790b0214440358095176a3c4407288111201249e565880b124d24b64488022924f2b2c30585f11a1e19fc2bc85110a9e008c3b3839f0f663e8426e8581176a02e4056806b1caa199432ac1a10e4e210c32a890108de13f43528a9318da3052480cacb0a9e02e40d0890108de2b2c2a784dd108625bc6568b789203008c1cf87b309ba210c237890109ba008c49681db05d20c8419287e51b1a20e4161892702a63be2496c023126224b46c687e5058d24b649883f9004620e483587e516e624b43c88a7d1686236c57a4b739e1218ec57ace37226a2de2498c023202620e457a892f1262371456c86490fca1b3257ad06b14f233ac3f28ad9125a1922493c02316522f7c4e0878d0fca18ec36689271071195626e906f0fde11d44488c9b16762cbc5998a1b14a231a44c48219064e25bc48480210caa1e8c59445f19596182c2ca85970be216642f58bb50afa300c1df85130a222dcc3214acb8342182c84f8af522c6165c2cc915d22be2ed43008c03077e2b2a8b1caf50c1617f429d85371e22171c289851122c3143c4d48642a2bf14ec78885390a6e182c2ca85970b32190c3cc851b176a003c3d685830cb600ea8aec599176a20b28adc4bf0851456678c8890a2771eb43cc4d959b2a2c0a84fc60b2276456c8ac8ecf0242427a8acc60b2276456c2fe853b1e2245628adc5950b721b0c2c151598bfe171c2878e54a277182c0508095176a3b3c78885990bfa3b962b685c69d9708a412e4c9b83b2326a75bca9115262a541708a4b19060dec77288909b3b040476546f595b23c620d0c60b03423adc2ca91590b8e144c28886f5135324542ff853b0a721bdc00787991022039237aceb70b2a182c8ac85c70a22144c0d080ab035a367415880231016) (ReplayFast.packedGroup 6 0x69404583a087572f4c71543a188de3fe45488a93152a0b845258c8306fe0c94448834705ce0e8c6da43358cea0a1a197c44b08a626ca172ce5d00450a663939114852b32e4679424d9476074e168837a83a30b441c0419f9156254c372893482d73e2c1d740a983b2085a049c16f09a205c2006c0910342182c01180a90552074c26a809308b2003409d8ecf02e205ac0cc819b033e0cd442984fd151e2a546468c83076e0b9c0e885ed1ae507460e887990b2e0e820e8c2e70046214c1d085b903a107d63598f6e83a3008c87f85950bde22443f687d3182e243c3c4400d8126116405482a903a6135404881a10c1600342d486010b2e16643938e550f061dfc5bd84fd151e2a546348c8303ea008c1f0832f10a638dc46888910fa61fb43cc88c519210036049845901520aa40e984d5004600341f08137927a13f2006c00d0152182c09b85471e2206b44c590fe826f003430580910152068409b879903a20a642ff81f58b7a06b20e8c7550a96016c03387ad067d04de04881a10c161e542cb85ff0eaa152c87f800900b6019c76b8126801b024c0e980a9012206843058023001a2dec0fa8eaf0f2a1e5c2cb81d10bfe17f44298e550eaa0f8428e854b00ce3b5a006c5010126116405482a903a6135401182b101220684305800d0b32045421985fd1caa1d543c1877f0a4e19742a587cd19221fb43598137035a01ac172413780461fb41f08853026d07d6305809103be0ac41548b7b0a3616a430085bb1caa1d540d6851d065e003c034844703e9077e2ca874f0bfd0746049845901520aa40e984d50046268404881a10c161e543cb85970bfe17f472a874f0eaa14742a5800d00b6019c1268eaf1dae0f8427e8a9517a620344088c83112212fc3f684f28127008c0e980a9055213543058295012613ec54a8c8303be07446458bf483a3268415880910c16048478881a506860d1403387af0f620b7430081d11caa1dfc3314093852a02a415481d309aa008c15880910342182c03581a316f6024c14c85991caa1d543c1877f0bfa43fc293854b0a0219743e68c8f12ee1fb435982e58ac632b455a41df852a02a415481d309aa008c0d0860b09f62a3c63483ab0d0e0b945fa88530bc61fb40ef46878122182c21985ff0c022ba400741df8e4e1e0c3bf81de85cb182c75782b10552024478881a505ca0d0c3cc80670b2e16a22f1c02303a602a415484d521b10b962a38345060a180403482e50eaa0ffc0fa43ab8c1604841d58bf4894b1f8c8a743ab83a6008c42980a9227a0aa214ac0a90552074c26a8023027605c40cd819f10a637b45478c8d076e0b9c1a141d381520ac415480910342182c3ad8299052a074c7678171033e0eac2f185f90b2e129470c80230d0e30ba252c59500461d6c3498787182e1fb423990531526262448388d113662f5c25284ef08960d0a2f1c1d30bda0eac0e9819f03323b3c054875b0532182c2e3803906890eae05482a903a605c4268819f033205ac767875b05320a540d0860b08b213d45498989066a0eac2f685c70072178c2a185c88bc7152c2a2c7d1067d0eae22c875b0122068430580230bf216542cb883d132630bc3498c170fda241c46889b317ae110c49d9118866b1e4c16f85c883a702a43ad80910c1617fc2de80a90eb610cc30580910bfe165c75185950a36268414c829500460ac415481a117ea13442a2800f00220cd40e982bf05be0b6c3cc87b30f9a20f44c985e317ae1acc239905312762a445478a93080a0b84636898908563d9c1bd83ab177e0d3403a89c11dfe22c43c841d393420ac401d86db0f321e4c2a58ba30c7a0c341ff81d2866b1d6c219800f0c1606b404885ff0b2e3a8c2ca851b0342008c19a803b0836074c31e865b0a9630bc3c98687907a264a2a2c60b01521d6c14c8bf5012217fc2cb8ea30b2a268414a802305620aa40d0803d0a8e15143cc86430f3619146f688330f5a2a445498a95223a0b846368c8308b23d9c637884f1e322f7c0808f690d3a288a219c0910c1605947c142998122182c0cd8f8316f50a561f381270152268415882a901220684305802317ea3abc268813b1d9e004416b834508b20a643598cf3052a2a3c5498d0713123c1c1438289177e22cc63e42998eb6265c41c8bc11a2a209446f8e69128e2f5a14ac45900461fb43598cf315262a544c48c83120e19cc4488849109e20e460386e1086502a604881a10c16008c14a80a90d5e1a1c09383e717920adc83e8bf51d5e1344767816505ae0a64393834508b213f454a8c831ad211ec5e089b5188a34541b984a111be263283ec1a10122182c035819b16f616642ff85fd0e4e149c3be8afd0b8e2ac4280855e979302443058f3b1792262e2cc8b7a8d0f068405486af052a008c048860b0d0e0adc0b7907d0fda262a83ed07d13171c5c4c5507d88e6219427f87110e0a2a4c80d898916a319cc483498b8952263c46188c11f8e262a343c687004602a414a81a10122339c2688c7709a2008c35787ed18f61df4399872d16a21c3c6f68dc5152a38ec6418e2096a3249c254898f11862304181864312722f4c72887988607263c727893712761e64202854306052c6e46084a88d0f008c054829501220684305817116360adc0928bf516f6024c2cc8eeb0bfe1a1c39387610c86152c88a85c70f2e)) (q (ReplayFast.packedGroup 6 0x22624a5cf4521ca0aaa496c8b318b504de2698136921f0a8427e48ef8fb2213444b48b5992a22ce46f860a91630fac30b8c5487230e446da47c789a2056414446f589a2056442a8d348d7b210c42887731b69182e61b9148889b2734406883e88971ce442990ad1c6d0cbe197844b131e003422686f50f8e40b430586bd108629ac44a8c5b1676130c64f47c7865e1bd43ca800d08961134308898f1886238c3e38979127224ec5cd887f0c8610147748b9f1157106c33147c7801a112c197844d11c6263c34346f5801a112c197844d131e3c2c2f6860b11c625f4343c71503dd182e4c78bd71272252a226c98f118622fc4608f0b0bda3f1c38a8245089a2f5c49c887e8bdb3c2c4c789b3170a155a197c32f0e2a0032298c5050a061bd2029cd5719aa1e4451a884f05a2224c5988b3b05c23bfc0a9807503b214c417980528a8724ec62d432f8896263c30588c3117e2304785824513662f5c6128fc7126e24e449d84ef0f32190c19785ec848b230445f88c31886237c47186430f32203c4ab8405048a1bfa226cf0b13662f5c6128937127224ec27787990c8611342a1460b8896263c00686870eaa182c259911711322cec64e8dfd1581182e006844b0d0e1d544c78783127224ec32186650e1a1c0448c8c9108b22f0413186932236182c261901b205e26ca3c1c98f13991d564c78c4311c6190c390cc2912722732343c98f07461a1c46f88e3185210144e681cf126e1e643d587ad0cc624442144687931e0e8c32291171232324422c8bc104c61a4c045911b1132130c3808b3b166626cc50d8a511ae2221c10b83250aca134426586791ddd19464c7910f18b5182e4c79109222a210c88b893b17ad112e4c7800d0e4e1d9c3b0864311821c5414c91110d2621fc72e9117074712cc7714299931e25ec47181ef985227320d0c07302a6076417589b082df1d9c76640918e4e180203bd10b1ff100360d0802300ee0034048860b03de05bc47782a50d5e1fc414c83359fde1df214cc7270c02149c2b28f29156907be14c81ef00ee1c5c7d6800c83df008c0d0800d00ee17bc04881ef053211c44c7844a85330684011910d001907be30581a1012201dc14c8009004600342f783350d261ab4357898f1636249c2f183a30c861d9c6218e4f1366309449b893b09de1e640f785438a861a422f7c4d50e7217bc65786ad0d5e450a2f7c47108de450a2f6c5430fa5178e46184a88ac71d9c6c2444b90662f4c3cc87390952255c72843a38ec219042ca89390bf22f5c3e6854a85330a6476783a30d0e20cc38b80768747008c03b829903421c9c1d1877d0e2e1ab4357906b08671d9c3b0905b09510e8e006802318c6068214cc60b05560684011800d0fe201dc35780911d9e022c14c86010a4e0e8c2b242998532008a1d1cd710f8d0cd63f88e5c80ef01dc4d041f58056003a03bc2b107461c2c1d18023001a3fe454a8c8303421fc42b18b57055211bc0458a9318da16a44c48a4b151e31a45488b69066a182c048807703be112c0fa8c17086516a635481b5043110ce01181a1001a1fc45ab84d5011611bc19282e7064e024456c84330e4e16a44b8843d0f863c222d4c46f064a0b9c193885310962fa416382c50f460f744a983651b6a404c1ae842b09e110ce0d08023001a1fc45ab808b0122182c21985ff0c02165c28d889110a6212c7468be90c861e6c16382c50f461a1c1ee8c9b12a600ac6da90130cc60d74215904a8ac700340d0808b08de008c3f883a31ff22a4c4c48d7118da0cd4305809100ee3a8c293870b0a5e1acc74c89090ac63da4328452f8eb6265c3904335855200340d082b103cf11bc0458ff90d3a077463840938d3a392a03bc3a30046068400687f1027605bc7678171012637b40088a91151e2a541708b691a0e323464184f3125a214c42785a90c7201dc0f383351aa1079e115822904b227045ef87911b7e178a03bc07705d6079c29789c88bc72d9452b89351786254c45a8a788b53008c0b8800d03421fc41d1813b02de3b3c0498ded151e2a54641892d10a6341c008870b0e3a1d2414482870452371c15844f3909222421d1c00d03420ac4045846f0746008c3f8883901de04046f384ff16b22a4c6368a4b064e0c9416082c509e61acc10c8217177a06d40268cc489e720e400681a10562022c01187f108de182c04884f309fe2a4c5258327058a0b041928a8f1a0e0e8c6f38b3b11222f4c41987990f66040407781df133a305c1548721185e1c9c42984d5108a3c1c5f4804913de0572279c00d03420ac4045846f0746008c3f8813b1d9e05c40498011107203bc27a8a8f1526323452583271bca0b144248a70874720e4006802303421fc4279813b1d9e05c40498011056211bc04584f515222a3c54982e1191a292c740837f064a0e8c53844f38562182c04881df001a008c0d085a909e60aa22d4c00d0342022c23780230fe2182c60b899d055230bc3c48bd3106613543938d9d1d0229743cc8ff905821ecc5488a8f15262a541708d071496320c1bf8f07064a224440080c5009226f2279c08b08de1fc43598ff908d21bdc5488a93036a06c41708c6d149626246df8dbd042e3a841928bbd120e07646e4912b117a1f0c59e86e3147a0d8489080cf029e0be2225c023012200340d087f101ce049c0908ecf0562) (ReplayFast.packedGroup 6 0x1a64036807901fe13fc5488a9505c232940c987010c763d844e0416f8d5e1a643588693001a18140b791790a7602c42fa824301f60834035806d00f2314400780b917b917d635791790a7605bc00686050d26039c36e820d00d617d2106c6990cc2065c6d6846508ba08344fa8a2704ba3c5c2478d568beb17142c142438a7214dc29d8605070e171c288850f0a261e64321800f101a090c4d485f50dfd02c641685950b32165c058886aa2f31abc302869322f215e42dc86050af214448bd917d801a008c78582730a9d45ee302858100d600342fe813b18323bac2688cb2a2f31abc3588693162945d626990f8962b18142bc802f162a2e3c7d085b91a1d05be3578605001a1a4c8ba850f0a2634542dc853918fa05bc8bbcb8f134b3e84687416f8c0a14e42c0800d1d1a17e42fe8c1902ee26940b751758d5e18143498dc30af145ce2dd8e5ea25317042bf47658eca44a2896c7ff225945c661b8c0aa2df26fc68984db0edd45b630286dd0a7605f42fe85bb0af145ae48681eea2d322fc0f751678bae177c0638590a2cb03042c840b1801a14dc29c853b0ada190c3cc80b10f52458e0158662a2bf18147d0850f162a17a42e3515d909a211c5f44d598fb235628abc453203d453e30e88f50336314260cc26b183218142bc4f4d86863d342bf4d6b8c0a35aa8a4c30d123944fe08c902ea1bb42ac07580f71f273e4c669806d032942ae0cb819300f23e4a5bbce5b1b5e2ddc07590aaa07f383453d8b391b413b9e68986429cc3099486e84049bcf01c481f462980461c7c0118713054501660a6802307d239846f380fd0326329454a8a611ac218b402c84811dce2274314405980460fa46b0862d0cb20cf41a28059061a44d63c28c94a26706bc108465985aa1962896cbe908a71a9434c8ad8861b114c3e7830ca233172429c857ca22f2044622511185b20d12887c7d90fca1e42885c3b7091a0eca87ec8550ca922a64548f72a1e31abc8964f13959a2ce25ddc7ef1e25135e26b8bbaa1d724d484cd09906b50d063a183408ddb200c3768ad0a1cb1ee44474359819a0d620aec285051208a40ae509f86b2426652c8b66a03b40740965095869a21241da507d8326065c03d8dfea0f71a5c72e507984560972839c143027a2f7a835cafd20a7320c828504b8fb24262817c5990b8d408e3028eeb001e05f48ab501d813214ec302858099f3276467c50179d1a345206dc36501b60f427f8c50f0b8d3f667318e549f5b03fc6334bb981122ee40cb49eb800e27045ef89eb0f223c64426815e9f0703ec6334f7b8ce237127b7c17306be0f3a7b3c0e91fb13d86062837e9e93009407b83808cdf031c3374f45900624ca7a0cb3b11293cde471876518b50db62d080e506da1bfa792c36113b91b2e28786cb0b053c6e3e68b9a9e1b1a5c3518ad89dff14e43e94eef8b0e162c5ed4ee3964a2f6466845e78b06179c2bf4ecd9086214c4df4da3912a368c59d49cd8fde3cda4a7c9cd101a253a70bc2e71c2d3a8672a8e998c1a1e22746c88102162212740cbd70f0639be3b0905a9cd3085410c804103d9399e1a484c5076935b645f8c8e85db0bb43ee83248e43324448c86c108fa1c82500c46309fe0b0450047db9c0627f226cce67105e0aa4733882f1ada1f6c45883eb0c563c1426c89a108ca13743a3815910c60fdc27c8a8f1526341c6a48c6918da1f1c143893f12e207640ee82291cd135b631583eb0d9e20ac6b68f509cd3177c29588db1e122d0c3548f69000d399e41784d91cce008c07e8c1108ca36da733ce6109b220bc60887db08ca291c6e58d529cc320bc1514c5588ca333226cc82f055a20bc3ed8c5508c6297401180fd09fe2a546528e0d09b20a9c0448f3e9c97042c1514c5594ba1f6c203802307d2121462a810b09a63f9c7258c950f9e0d0c03590169c9720bc3694c55890a19667f38cd911be325432c89188fb7101c686882f18aa354c6558cdb0c5639847258fe719b22eac71487db0da612146478343016a39ba3edc08708ca052c1fc840700460f4467884c30e8e13e45478a951a0e32941438f41031e1b9c3ed4e6198aa101c7258d909ca334042024d9184ca3434800886f1fce05cc5d5800f07a20b5c1ae8d909c9722746554c5598aa20bc6558cdb01123434744802308c636e41518d1b18e64112715c4851ec138a61ae838d1b232f0419e41399a1a0d741af838d1782364209ac135001604e2658ccb10045382e30290f0894f230c2534307931e0c1a1c8cd0d07210dbe30c836e8e83181c3a04dfb8c0e3dea6f5c98f1e19379e733899e830f018487540838106061a689c98f1a25372e268901c863b190418e4965933a25926cec00920e5113e221844e9b0b18147304b5b8c323c922dbc5b716b52c1e49d8b069ae7372c0114d518fda445a2a4c98f0a9133960a58ce48d031a046fd4d358e6a41e267ec08520453316356907a8f4b1fbc3d24873829a21ca656c14d1fe131f60358f1a98eb062c6f5431b8f420c6a0efc60703bd31c64438f4898df221c7054b1789022c5a631c60719f9239607088e4895712ac7144c55995620bc3154bc98a0a1fac2b34b9f908621545abc35f1b151af642986bc95d3265c36988b4958316242d84a6b9f4e267a52ec94b05610b8e62287ad05c5288e25183d09317214487c497798ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12340ca837b1ac91e2e35886a500661c0c2298b3f12561fe4389877b0d3222543c58b2f000a352467b85dc92570fe43c6884712551fe61fc870308a62cfc35286b10ff245fc3c6892b925622ec44a8c6112a545fe01987f9045e1c5c67381470f170fe435286990e06276455b89d7154a114c59f87130ef600cc35786b1112a2cc4597849116d235244a991670f1622ea3fcc13b045e1a6435287031b8a114c38b8f9d0e2600cc3588843109a2154423864920e2339c0a08147138201e43fc912da0ba40023fcc0f7059e271a117c70308a61c5c389877b00661abc35286990ff2131c27d8a95190608bc09d814b02b218740928895108e41c405683e1035908be5478d491a0e275c5528287051208bc0ec82a1109a211c2998cf70bb12c7642a83b48ff31c0c22986991f3a00cc8248a951906225444c87f9108e35623fcc0330d323e748248a9519062254426889915222da48a2870308a62c7435786b1225a197c4a9879d0ff141267d49048a25b1e3c3c688470ff2225486c8b3b099a3274824d0491aad41c67fc8a9519062fbc4778be89fff34044da4fbb8a6617627d4c45d1f75124635286991676327427f84fb0e06119422e849113a93c7e16b8f1e9f2713fc27d846508ba12448098a8794e62a1c26f4f8781ca003a546cc2318bd0e2e7528a8d05fa0e2c1e74eb3815a18747c38eae9acb187405690711d5d322e1068197032601e40a08bde990f1e44426889482cf004400981950c3a02b40b38eae821b27a408689c1041b01b46b2416f912a030e42688470c9100ce0b787130065012e7f08b3a80671a4c35886af01863acc2298f93041a012c7d48fe11676322c1ed8c871ffe44b4258835d22fe003c43582d70afe00cc622517f87b6002c8bcc6bd22af2eac305512d87b62f0482684051a020d0c855c86b014e0d7c35e4fff81863acc2298f931e823f8664e8fc38ef213ec7f084fe9f533e4c0618fa9108a19527d4cf930d321a947598dc5018631ac8258f9597de19227c9c20d0d261ac4643860b131e1e5c3c9888111be32546488a77088a230c2438405060612c449d8e809dc330dc2a74deb91c611ec6f54eb38e0205ba754cf0b131e393a643c20d0d5e14e48bf860a971b42ac07c80ed1f25115629c860a8603388444c8895109e34f2171c715022d012e10686af0d2614ec171860f171a012a171c6af0a76002410686930d6205bc643809b0afe38cc1808e211676327438982e308aa134c27e4e3387b605f417e8343067e2f0416c835d1c37153c6da4d1f9782152232fc4531f85115670d84b11bfa1522180c6930d5e1ac4643853b013615fc004820d02de1a9434c87130e2a1c0425d8dc51c360b8c68f8b3b193a13f426184d307b605f417e83431ade2f02171c6930d6205bc1068009190e1abc29d809b0afe1c4c38a84bb1c361c0422982e308b2119422e8a7909160c0461b85248603002432e865f123a3124202830108aa0d0c03483db04e62e3a70dcc21186e23042924d1f8012347c324879b0a4a225432f884310a631241ed817d05fa3c3c80083431b6a128422184f09a3f212c44a4c8782de1ac43578c6b0a76083468f8e1b0ff622544218845190e1e643898c36990f0c246434e1b82de31ac5f7820d0e261c042298be90f66182a68fc16f18d62fbc3809156872f1f644278896867338843c842e38d261abc3088339041a1abc349839705c62e361488f0290e3347c0fb844712391066237890e8643362c6da86010fa23e52171c6af041a3a9434986b1072e05bc38987150e0212ec70d806b01422ed4767832107ba0d7c6cb8ce705c6182c20083ff083222145c689208643114c23788711676294464e865509fa0ea478c83250f420c8270dc20d02de1c4c38086af1d4a1a4c358839708de184464d88711676327427e90610986134c3b6832e90e322643f291568beb230c45f8fc70bd90e5e752861107ce02b45fa8581035a14e47548ece865f30dc2f6420d82de0cbc10683970e2a04421cbc6af041a18443498339812a386a106c20d02de0e5c19780e70d4a1a647368fad0bea0ce21cbc6af0d2605bc197917f006e183c8048581142a183c607881b10e238bc1cb85fc865f45e40b786af0d4a1a64358869301860cbc28085f50c2231342378eb2989b02b42c1477988ba3ffa2fac6af0d4a1a643588e6d01fe3eb44fa8a7b0f3e0b8459c8701112a114c6498dc50f6a2c7454e86490ff2142c4008ee0865f05bc06191790d4a1a641978e6d01fe3eb419cc9f514f60b845fb8b390e0216c444a845313b21ed43ff8be9156e1e84719432fa2f2030c19c816f0d5e1ac430880ad17ea17d459d8c9d0e26298419745f5912a214c2fa433982de1a9434c86b108de1c4c6268e6d01fe3eb44fa8a7b0fb21f945fb8b390e0216c48968894818705bc35786b10d26030c7d4833902de1c4c41386af0c1e1ac4349857902de39240c4863f0cba297c5938c0f10362e6c47388df061e1de434343398c1e16047d48713181e209c4388e4913fa0ce4593517f8e2605ba061c6af018605ba7a3c1051e8d45ee5488a9517ee32942d881930e02031c5ed517980d605bc3578693041a18448bc80c30b0145e6357820f00d605bc35286990d6245e4759c713189b0cbc6268eb30e022b628bcc61117ea04dc2fac713065d0836107816f0d4a) (q (ReplayFast.packedGroup 6 0x5c2025c0811ea900ce019858d041e21440258dd68a2b3524844445398ca285a107c04b0a2a083c01986af0d621a4c31184530d311a960a68b831b0d1a664c7902d1922230c34c8ca2860f230c4c78c2718162614689893b060d1a664c7814b029a1d946058c2488a71a4c358820f0d5e188c352869908a618ec02585150066021403c806d1a3e27043928ca10ced1c960a0893b0e4a13f454a8ca5032603b441c4725931e40b4261892d130a1d942688c0a8c471a64352845319262b9c358820f0a2a163401986af0d26237c311806b010a347c3928715124e2f543cc47258802238c621898f0e4a30a41d18631118209145fd86431302344a311c6b111be1a64352845319262b9c0258515041e188c392860b01fe36da311c6b111be083c02585150cc2182a229c20f0d621b7c3118c4308a5188e36f86b1041e1abc89386b1041e263c349902d0a2a1634311808500661f040ca89f31a921ca436f87010dc6178c25485dd108621544c78c95061e121c2218c27060d1f060a5814d18162292311c0330d62083c4c7804b0b1a1abc3498d1f1276188c621902d0f6e13f454a8701190640b45e988950f32210c42a8bab0a7a29da3dbcc43098630f48a84623841e1ac436f84538c861c0458d404b841e1abc35286990d621a4c22c804b131e15245938c950916310c24886430dbe18ea025c58d0066214485680330b1a214439a86a50d32012c541896b09921244372863a809700cc2c68851112a012c019858d10a21cd422e86990d622cbc6a486e30dca175c4b787c10992236c2488b4c809700cc2c6885108ba1a9434c86b108a63c243db804b112d163628a820f00661ac4349899b0b1a1cd44558c8f192a2344311846f12f2218c269814d039a25c471a819292f30f8c5d68cd88c47163401185150066188c06586868c471ac4107899b0d2622ac64a8cd9181e188c3e783e31a6d22ae2c680230a2a083c01986b108b23364607882701fe188c343848116fa0f8c5d58cad0326329454a870108a63f0a343c4d319d23832311c9af0a29163610786b113361abc349858d205a449464a8c9110d2230c3118939127624dc32184050f3214f42228a768c47083c358899b0d26163464888c3205a21a428a898505763f1a2c6c20f0d62373228ac20f0d62188c2c688df181e188c358858d11c6310c28a88ab041e00cc352869910aa1a1c46188c1080a190c24586df0c7612446eb459b815a1874883458d8d261ac41078623131e1abc8168515115600cc3528699224a325464884591186163432186df13ae2a945fc885512fe337462d87650b361344830897921f22a3c2c087b9191a02b40ab853299bb116445580330d5e1a4c261844312f2121c056858097f3223443488f7130a110c243497f8a4e11644c7859b17ae202c5fc459b90aa1c9c3b2815920c235fc2ef458d841e1ac4311898f0d261abc81685150b36163429e8df68b371abc349803311561ac41078623131e325422c8515187a25e464888c3205a1604056830f090e166c22190ae92f3223442a890e8b371abc29e86b1041e188c4c788ab0d2632444618c95205a347c20284450fa6166c43445158d62083c311898f0d5e1a4c49c893b126e152428a9125205a32443218799118614f42028445088e25fc3e945158d261ac4107862312761abc49b8d1f127222ac01988df18861e6432185150b36223473948ab8d62083c311898f0d5e1a4c66e8939127624dc2a48979060e324446f8c4311c61e6432184050a2a22aa4bcc98f181625e48164cdd8d62083c311898f0d26337460588bf205a238c3434cdd8d261ac4107862319ba263c61184e91186178c490871522d6324266ec6b1041e188c4c7898509b6238c34388c3118231863218c4d92c2344a343c6b1041e188c4c7868709512dbe4c78c3718162dbc611904f08092dbe4c788c3116722cc648492b916644923fcc00905ae15142e4459d9f8e263c49c89631e6e40da2cdd0fd0065038607180e10b361672311c20f0ff220e401987f90046451449587f9004600cc42886af0d4a1a64349816d156e339c7fc8a9519062f1444b86231ab12ade30e80ad07c2313462881ad0a223c4417e8ed69257134c3fc8033229a008a41ac40517823df23fcc71519ce1fe4269803310c61cd438a820f0d5e1a9434c8159228a337466c84fd151e341c6468d491d0e20d473f85dc8ff300cc38a820f0d5e1ac43d1914519cd1e8e4cd888d07ca3afa107c20f1f3d1dee07c8f84883b265443b881f10563f9c46f8c91192a0c3c20e8c23119e261431f894c8cbf0bf404d8342827326547f3813911be2eac64a848119e108be2408b88841f1a647ce820f09221a9438189d9156e114c389877b006613fc5488a9516d2320c3c5822f113222543ce88510cbe254a3c5c847112908be1178be88923119422e8d56845f21345478a951a92320c8729166841f1abc35880330e06114c3528b3f125641c43fc822f0d32276455b89d7154a3714389877b0d261e2c42688550c92124444c87a10f3a083c5678b6f12a612547c98a91152a0b84652837b1d66064c10691651f75083e34980b714ca327427f820f09f5124634c86a50e063714358803308a62cfc495878b109a192483887f9045e1c4c357869316622cec24882e116d202dc64e895309fe13ec3d1820f841e) (ReplayFast.packedGroup 6 0xab40118cdd1b1a32b459d8b39016e327463c8b25208a13ec13f84c720861df26c6cc53004535968398be8995b1fc4266845b12ed273e42991748ccf022c23787f10066199c65683ad0752273a66eccdd00ee008a66eccdd054934de58d84a909da34a6576895712c2258a693c5e31f8e193266eccdd0112008c3f88f83053d3376667883899af03342ee8cd1818a02ec1bf40cd818203341bf4ccf9f660a9a662ceed200e135a2a1c90d0a8532b604587f121e233447718f2f1666051409f8d710ace159400f8671192f270471c4c65927645ba616cc31186624ec6164c3d92ae45ba613c0f720e51ebe075814103210a6e381829a884b10943d788ce984b1fb470290be982b210c4288cd70bfd2fe63f7893097ab18948298a94977b45140114bbb8092221a46bcbb50a2623d40d6480b88e61fb465d43f1a1660d6a024c80b1086181400683870b2a17ac2cc85b91cbe15f46fd906910d6331423a87ef00d62edc5dd88911b1a0fc4395873116762ccc05b8a1b1312065410c821711ae02ec0248fa2870f181400685c7070e143c28987c91d1a45da1cfc6d50f2a2ef48be854f10160e7c3e48b148f2b1b5430287950a2240bc77e4bbd8daa18140068bbd02122f0c2cc82730b8e15b458a4bbd8daa1814006882d177a160c62882730a1e349c7114bc38c0a029408490230b323b925dec605105a16042c18c510a6e061c8b04bb3978a43cc8654bb180661e345e28b311676442417080b714361ce421387350e6243743278e6908de2eb4036807917be0b441a98c96975b00cc0cb8195042603ac023815e96172114425864895eb2eac3e949738c0a45cc2fe491d91be310c2a548c9890610043b387610c861b044648ee912e62472171ca5d110e0f6c585806b012e2e9c1af8d8b098613b41718bad05590b8e44383db06be362c27684c31b6a2eac0358a8d05aa0ffc57a8799106e0b8c6228db313692bd616a83db15ea2eb60c58dac9617221c54682d508020f6c5d74af5822e2b0e25a911694b737344c248b79276098e13185488dc337b438b82a68ca73304601464d8866249c2f64323881e00846d243119cf2194c667405389a2014c11686e1050d014e268898918da274c029828705021c9c0ee8dc7183e13d454a8ca512361c74388871b0c9a191c0068621177a1d1c4c78bb30f11014e26889d317be13d454a8c8322b2134427a8a95194a246c5478c8d0456274c5ef8a57116e0c8c17483111b9206cc75b805286470c8c162908693a70bac0398324923702140c5818c916f0c9416382e919d5014e23784d109ea2a4c115822900e62f7c4e08a571786421c6e4831113a622dc31d8dc700a60a2235dc993126e3a645eb898311e61b3a333c46f2235194642988550ec224e476646358ce215921cbcf19109241cc09f814513d50ce65f78397067112f62388459097a11c44c784591c9e18d446f88e30ca222fc46088c30f32190c20287610b3e26fc25186fe8ca311c422c898f191d18d64c78e4f123639bc5eb44bd931e24e449d8ee889372a4c54a8a971ae2320c63c8565112e17443be429b98ce226472e80eb16762ccc38780b71ae2357c2b28fdb1ef509de51382e104ba0e040d882d084eb1e54410424b8d761d6c60b893904ea09dc46f890b181e238c3c1898f0c1612a40f781070da61b3c78585ed107e130c24d859f097a1bfc113824b1be227d44f98ca5144e341c54a825d09ea07fc237911d0c0604ec140829a84971d6c30a8f3b0bfe13bc0b1824a84ef263c48c8af517ad09d648889130ca1014e17386350cce19d413b8b0904561d0c00682750e661d1439382270e3e014c1c48b0a80a733ac006845908de11cc4cb8c2f182e24e437f85a10b0a2dec5d18343057e0f9c083838114b6298c6468ac3212a2dd42d88e3b0a0e014a31ac6670cea09dc584822b04521d0c399861504ea1d1433987270c6a13ec5498c6d05e22c2c2398b838d9e2c82585c217042a00540218dc885e30ba422e82f1042e085400a8f25011918d6584863508ba110454784f4961306cc2328389042918d6006863519d6355c52a8b410e3e2c244c986cf185d2c262398cf315222a3c54982e1191a26248438903020e2f8c45e4ae7a0122ec2375c6eb0c7519661f4865915ce325419e809706192b9e1f4865906892b06665877b14ef064c0cb813f1bcd2606389898094cb0f6c5898fbe949f3ec400749b18e6e1ce430b8874935f214c1f08b0a9303119438f82ac92ff119438982a6925b0b5c00748ab81fe1f061c08e8303251eee87a84fb09fe13243a5c4671aad0bce01180ff032e27dc6b88c6d13e6352464689f517ee05347338d750f82141c45582f30b0e1bac2ed852d0a561e444e0834b019d0bce6a48c8d0046228c2ed858b05e6415c34e8675042e11cc232846f08ba33ac2fb8cd30f7626c2179c74b16123bbc26982f3076d22ae0a680ff032e27cc6a48589069a1b842ed8d290a52134c3a547c18dc22b04451855f0bb6158434e8b090f761d2c26983b68f7b14b42b0472591be1c943ab87512226293c321472591be2f5c49c8957182e3242390c6a918291ac66c480228d5f237c39088c3118225846118ee681070414041469b92de1ef44b6469988b613f2311c60f006e388a2c6c03f14ca32741c0837f09fe13ec2048017018a1a6a107c13b0326))) (q (ReplayFast.packedGroup 6 0x1c14388901b0ce619c48528b3116762ccc1708c9d1ae2262427f8ba111fe119c5f18f6293ab3e4435687ed112e226c59d8731193a13ec27f90f50992119c72640c98f5e02ec69b80c913aa03ec4d649d58066021c6f88db7138f36b4652845d08ca132457e8a790e223b124d6c7af107103263d78d37004602ec231883901f625a433081971b5a10b44fa8a7b0992289c1708b3908ee2f14204840b06f2097437380c9047125a607d8969135a271c25289a71789271e03e80fb1bce1c44213877d15f22c0c17080b7193a064c27f84fb018a10b4264831b06f126b607d8899134f193c59d496980fa01c434a855b113203ec5988b3b05c202dc64e819309fe13ec21684c908ee10241bc80c517b91ebe38b80ba89372eac24d439d88c60e72327c0b7086316340c9439d82fe20dc2a7912c85f71e2c3c8424d8dd2459205dc2a301760bec011829f12d2093425c8c29127a3f1c4718b1b131e12a4576895918b5093614f8033010e02ec0118431073a093205dc0bb0545126e1ed833c85270f6c1a140bb80460a7c04380bb05261fb4239849a852702ec14f8033010e008c17d8293073a27c469b439d8c9e1f8c3d787031dee1c3c56c8dc5094a275471a429388c6008c4da84b51bee34041ce847b11c641fc22b8293151902ee14f802310160a7c17d8463134e271c05d8d36934f12d4771464f91323974381870f16761cbc05b8e351b890bee15182fb0046193c14f8969127a3a0a4b4c0230fda11cc27f8a950e43320c860468f829a21546ee464f80460bec14f80331072202c69b89f1017700cc043802301762a445498a95152e0b846368ca5190631e40ca819711322f143be8cd101ee1294213864f0d1d02ee019808709f613fc7e187790992119450789ef19d628dc39080bb176238ea390c84512d238ec88a468f8066084c5d6804713590bee1518721004627ac14f80871d6e0936011893d169e093417d84cb098a1a3c0a283ad134e375a49ec93d14c127ae3908023053e021c019829b0fc61f5c4e387af0e063bdc3878dc51c6a19244eaca7b16721e2a3d7cb0315fa02dc6418d67032a065c3d7878b112a03dc4f549c7804600cc043829b13aa1f5c3f1824d153a34e43be87030e1e406c33a8671042e11742328d8101ee00844e34d8188c607044ff8a03224228dc54f82d11b4e3d7c1bd4d398066021c57c8b0315fa0b8405b8c9d156206540cb84ff19a203dc23287030e1e07044ff8a0320723f4a54ec03304262a743be87030e1e19d480d4a9d8066084c57c8b0305c202dc0ca8197175a011c66880f713590bee12680230066021c14d89d509f636b45498a9701ee35c463c877d0e061c3c80d86750ce2084c10b8da708ca0bea126c0230066021c14d89d50fae1f8c2318a13142e31b41708ca515622a4c57d819709fe1df438180f708ba1194387901b0ce2369c54e8aa3224209324eac7d70fc600cc4ea8ee7152a2a5c6418c79178a1df4252870f084d275669c87908e430a8c7748431053d114e26990da8863008c04380330e4210c426584c508a618dc34787290e5e1c3c62a89d488a713142658033010e008c0a2813f075a114c4d38db71c8e08624d3c033010e11942488a7917be442444a8b3b016e36940cb401f912e2cd4599801f1b011a3e0198087032a18dc4fb8ca50e061c3c6368d71152a406c27f86750ce21194109855f19aa27fc73c44319966051409f803309f636b45498a971a8e31b463c801b0efa084c10c87030e1e10c434747218066021c4d3872109a6117427d8cb31b5a2a4c54b8145009e31b463c82130efa3e6c33a8a1103d93ba60118ee910160a7a774c46307b604bc011829f20ba09947718df720fe2a344378173001e345416b8bab1c523112773c4fb09fe13242484ee382fe422c8004e7f95da39fa766c853112a442459d872b0e6202dc86e912e9d6f053442a90a29adf09946b74eb388f211fc2024e8d8c3616743214e83963612a42f18aed1f8e39fe4ab89629ca727c40114e478036351a390ce470066021c26984fd195e2a4c54a872b0e6231b465282170e42332c6cc4e478066021c26787791ab632bc5498a950e561cc46368ca5042e08643908195008e006c72341e38066132c27e8caf15261c0c3878c6d03c6406a71acd670cee3f6a711c3db16253876424884f0f2137de01989f190a2057e39a91088177225c59a889b16762ccc39880b71ae2357c0ca8567017638e44f8815e9b67025c7194da59f3a006c6c6c675042534e67cd88451a71337640582b088c7118c238910d0045330e4198c0a89371ab424d84fe964b2f540114ad78d5a1cdc72e49618296211c426819519861e42231cb25001a337401187f108c6134442a90f908de0ac472982aa88c72b5c2318b25001a337401187f1195a25842544ad788c62c9466e8d8d1676327456b82b11eb6135449384a90bc630b256bcd8d167231e42318b25001a337401185ef0e6e263c49385e30efa302c6118693006622dc8b74463964a003466e80230fe2118c56b82b0995b135442890d888c71fc439b88991cba2cec34a8c9d09fe13ec34c8463098e3872616cc23181630b2592cb2516763632592ccad19ba02dc64e8b2509f6052c26184d50c99129e461893b1846129a34cc4cd0d3132b666e808900461fc4656818b18cd32b601187f115ae) (q (ReplayFast.packedGroup 6 0x10ec6714097812e070c183cb1b124e12a42f1898f1846302c62686431886136c4ac8306881f01ac84643bba0e606520e1c1c300460bec00f4329806637e20e1c839012f008c00f83bb010e0b7c1dd8087012e008c00f81c305f6265c303875b110e0ca460b852f0b2a04ec0be85f91966247448243bb812e008c00f81c30da60ca41dd89f5194a29ec1708a95167213ec27f839d03160ab21ddc01f18ea0ab2194c0970046007c0e182fb132e181c84e42fb89aa13ec54a8c83178a226425281d31a7e309c65941d380fa379c83980eb086d070e011801f0386021c0e982df829606546528a7b152a2ce43c588990fc61f5c16ec79105374124120c4c709f5074e04b846303a61d6c4cb88871a2a417446f90d283a7070c043846307b6007c26a8d15110a2eac7148db5027632ca0e1c46307b6121441b8a65001641744d381c31816308c5878d148387007c23180230a6a423204bc023003e118c24d89d5012e021c0198e8b05361f8c0e182dd100229dc07b81d307f2119412084ff04322a442078e9c83a7074c26684c719aa33ac51a8daf05a23a744fa42dda212225459d80b7193a065413f84fa8483284c63682e115260dec7d4831b09fd086e2408db1068a2eac16e879883871f5c3f18e3b0c1244243968733225d025e011801f0936275423189eb113222543f180970f16457471d81c30ab6379c0758df883872ae474540978046126c231801f13aa27ac44c87d70fc6225424288870c121fec4008a7701ee070c0358097174e05dc2cc82410662086c20381d3099a131c23b8ceb1ff613fa10dcc2307b20d9c20288e30436115a120c177110e12140e28401080e2324301891d03a6130c75d898d0a9619044a641d389f632cc548907305c228e40e941c59846362c1b283671ca1070e24d8023003e118c4ea89eb113222543f187d70c12200453b80eb01ee039c3fd84850e2e298417d8329038605dc1de800f17460b7c41e41c388c629844438485048223240e283bb0c0616640e143bb880224744c6894d0dfa19042a58269083e1b6a194c4c3077613ec5d18a91057e3a72120ca61110e121461182410387070c00742fb912a1ff4400803d05fa2f7c5d18b3f057e0dec1708c0515222db427f89530e1e103445d41c383860bec1ec867d1d7209a217dcbab06520bea120c00b0b3209044b44a7786fe298c1708a7b18f22a440cb819309f6156c1dcc27f0ef9090668083b9080a09040724a61910e12145898343068a2eac3cc82dd1d2605dc242834317562c4c61188351b160d9c1b48e930f3127ae5988b3b05c22da464e84ff09f61c0c26684c708ee1024206837b0702254c1ca80eb100a42624eac4d5179a13ec34a86a1152a320c3818bc51d1d126e38b801f13aa021c0198e8b08c60f6c09789eb110e283c0a2905d18463c3c0598d1505ae126a507c88707b612045e08a8d095e0d740be8177125a31124f5c033179a007a4eac023003e27ac4d3c463106e0f6c00f917d134e27524f5c14b13aa01ac74581950d2a1a8453d87031b8a2ce43c58dde93ab118c1d649a7974e05dc1af8d150a3f2eac6da4453890a0b8c0bb8a64803f007c154802308a6202c229851f003e00340118df7163612a42f189a68a87263c2a18bc0935b178c7e38b1b15da263c254824518b6256473f49a79f8e34a24b4cec917451efe4578467177d147e00f82a9003e3d0a229c01f054902ee43685fe803f008c05d880b003d0bee01d851f0f31007e00f82a681770bec05d8023003e1b84153808708a61efc07d8661032e36b4216846514f613146758b3911ff388471d47bf81760bec370883888a7008c22986a51a4d1b8601187bf152a400c27d84ff0dc2132c232849114f2173453d8b3911321f8c70e88948f7f329464185cd0f5f226471084a48b9b332c7b38a7685f702ec01185cd05f603ec33081970c6b36b44fa8a7b05c22ce41cec42d112a22641bf838110021234204911e85f70e742e680bb0046007c31a82fb0ebe265c83f84ed1366237c68a42fb90a20bec07480f50f5e3d0217dc8511be236dc6d68b3514f6117423284c90fc61f5c59c8d5705f51ebe05b8c9d1ace2f7c7e1463588c612141ed8a650ba741740b9835f04ca41941e745cd803e383a2aec9a7112914d603583ad890a05168328292819304fc4e0401f8176008c064855d0fda1ab422985cd0d4a174c0a2813f0a6a03d400f83ad1b5914d635687ed17be27047c78aab15262a5454b8d71190631e42b288970efa1efc33885348ba7065431b89f70e0a1c4480d8d710c6917363f685cd01d204fc67f45cd8fda379c65c8f8e8abb03243d780bb0aba021c01985cd1a4e053462a8ccd196618dc22e8fa48abb03243d780230176157407d88ff0b9a065c69389f314f605342e948ff8176157407d80c90f5e008c23189691a4e053470689f314f6174e6a48b39193241ba2e6c4d309f632cc6d68a97028a04fc07a8c79138240f43988f168abb118c24280c90f5e033c58d898f0bc62bb474640cf927a008a064c0c900461fb405d89ad01f6319c05d80fb0d5a008c3f6807100fa23fc067889b1bba1cbc2e98141192e1572067c7ed1976119c22f80fb0d5a32143be87051dee1c442e685d51b8a18ec83b819319a6355c4fa848f091a033a47fc07d004602ec4ea80fb0d5a1fb43d78c850efa) (ReplayFast.packedGroup 6 0x35600d884300520354019815e81ab06ec06a829e84b306ec28d825882bf057c01141bb803606ec83f431996062bf405b8c8313960f0200dc01b00520c64019851b0a3a14d454b8c790e2e2dac69b453582da007c30e8ff909f602b41f084c310de3c440d6451d99ce146e01980230052102c69b846313ea329453d8b69152a2bf459c87030efa1e2c44a88990e5e1c3c4268ad91f262fa43ce895288c700cc33b820d0a12334c5ef89c108c62d8c3818f9d0e5e442472e877d108e457457c89350f420b844af450980f203dc0cb446397be27047ce872f221239743be915d15f21e747cc440b80662dac58180b7193a19dc1068fc30a12322a18cc01b04b30a7c06a8318847319dc0c9814721a103560148239054a008c38b80d501f6118c6528a7b152a2ce45e282588473007c36a823902da2ada11cc0290e6a008c428801f01f6146c4fa89f3194a29ec5138d49152a2bf459c84ff09f62dac5e284c9099e1c14388847704da102c204866904ba2b4c11c451b81f6008c014846390a215740cb4239944e0b8412e83790e0a124c11c43c197de1e2c643439f810a1e2c4778bef041a065c7b38be8803706ec00d813b02f205cc0b6800f073e0f04210c085032a31cc7fc43c1803e0f6c68a886b1e3d0e7e18c829e803706ec00d83198e2e34da00dc02300520a7c673912d006611bc0428ff915262a546368ca5190608641068195032e2fbc3c58c87003605044e041bb837600cc729802883773ecc41c40d580461cd4428801f112e226c3828711165e3524634826d0cd619a4541896b0bbe175c2648f4502822d9455d88030b2100a600f800d0c0a05fc06a86cf06aa0c640dd854f0a222c5473e82a70a6e14ec2f58833054643fc01490330f5a1ea4098887101a60a7413283cb078212046d5915a8377007c367860503be17fc3008597105a166429b85390a76146c3218799001e23148b140d5804605fc31080d5063206ec1cf886d001a00cc21080e708c6007c30286dd0b7a3842210c023073e1082231c535032e271c3304421803e457c5e9883320da16d21cfc033112a2cec59c8c9d18f23b9c7cd41bb863203540198621001a05fc2ad839f0e4e1df40dd801f02fe188406a839f0ec621fc421916d22bd0e7e421801f0c0a008c60a86070c010c6684580d5001a007c1cf80e7025a046c18c8b00873f05fc00f915f1a2a14e42da40d58c42008c006846301aa152c6d142599fe6443a0e9c01f0c0a33042db851d0b05035600f86210daa118c0e98023001a05fc421839f04b201ac66081091b5a0fd406a842084b3007c302825900451b6e2878fa08c43007c3028c6f18e21654416859910fe02c408446078b2a21fc058455b803e1814011806b105a30543b18fa110fe1e9a2a5c46303a614d6006855d00451476287908088c7074c00682f581f60a7a12cc82d182a1e9c7d041d3a116007c011900b073d03be5ef915c813f17741a086ec812f04ec810401f8046027c04b800d003e074c66e409f812e00340118535013e152c183409f88c6025c1f08023013e03bc0738f110332068c17e81c51c7a13fa0e2ca91152a0b84641837f112a0d1c4218db481df156c04b8023013e152c31082b1003e2684006846304b21334263860715222a545138c830f16225444c84a51086213428e87e319d61e4420381b313860bd40e2813b11ea004436d8bdf01de3b2a36dc1d900ea14b44e441c587c206b40e28b7a8c0f007c0118463012e003404f854b0ab618844d082b104b2131c26683e109fe0a6c2328b4d19d629e428e8895165e2ccc6a48d710db6181c0d6813b068242d2303c06b0c0d1b6e3c788d9216a07743a185290d3a276a303ce3b20ae42d228ec02308c6007c04b800d013e152c2ad862113420ac412c84c3132e210c423884d0c921e6c30388f5107a203c40685c70f6e26fc28e8f308c0f0f840118d8b102220f212cc4fb15222a3c54a8d0719061e2c44a8899094a210c42687e30f22296451d82590e8642d212cc259027623d41438289002208a40ec8bde84b30b841f081ad16f602e40e284070c0e08ac1ad825906fd181e13b82870202180e0aa8bde8ab7008c04b800d003e1cdc2ad911500660c0c2f9c7e30fae44245818847193a0b722adc717012e0aaa2a5c097001a2ef400f409f812e0034011809f0a6b21542f8801e883f00cc884409f803e025c23183e7013e2cec64e84fb09fe130c26a845920fe05145bd819b16ad027e04b8463083e41fc82e8a8d11ea027c16b90651201107e011809712920032181c73700661df204bc303012e007c29a8b3b016e32747028fb901ee03ac20f4535804635a404b452f810e4152181c3031071126e23f8fc488af0bf41ed817d1c463acc1ae8c371c350c0e0118097003e09e4181441f99a601c46d742798fda021c35990bf08e602dc50d8c9d032a085c13c8cf28607008c04b801f06060ab40c58c248607008c04b87ed003e1ab42f98fbd09f613fc26384671aae39743998f9c83a71fb456b40bd9b8a33ac0da9078812f007c04b84d10292008c05e84fb19662a3c54a81d3191a320c44c9095094902f605e883883870c0c36b40bd803e025c2688149017a021c65940bd803e025c26881490046118c3708d2509f632cc1568a8f00e201f46838c8d1a8e02fc05e83b5075e3534140884f0e66)))) (q (q (ReplayFast.packedGroup 6 0x113c59d8b2f13a232746a483b309fe176c2ee84910ce21f14735444f80363684011426784ce13ea219c03316550eb66c38f130bb50ce60198d47021e01b44f48feb0c6d078e00f86d506320a7c38b898f1636178c5768fc70b3a190c62188b718b500a618c801b003e008c0f184d1029214741d6907707e600a46e58339131e12a42198b730c9a09142278bd718522c1a19cc14909a237b46928cb3169e2a3c07b806d1a0e270476d8f9c805314741d680230036078c0a484d11bda34946598b4f152a039c07b8c8300520ce403789c08a3b007c30283190d9e433a014c1e3057200a21d6c01f0c0a0c6428e8d150ec21d9c29c8e6483c7007c302831903c607a6367851a83c707a418c8d270036169c1d6803308de02147fc81e315262a5454b8c6d194a31e410b90dd032a1df40238675141a07b21d6c3191a4e169c00f8605075a16dc303c7170db916de00f8605075a0c643b68d2700461e54785883d0b2e395c87445a786321db428ec319003e345429c88811b0a3dfa183c76d08ee34520f4c3190eda11dc00f81e90046349c302801b1a2a0fcc1838f0b0a221eb42e4886b0e2e44fa183c01f0c0a07a418c876d08ee3454183801b0d0614745aa8e57171e144c43590b72231147600f860688ef007c29c88810d05103e0568c3a878314e455f43ad803e05ec04c853b105a2cb44d24319804624f400d4307803e006c36a8cc1090a38ac62883431c6245220f4c01f01362c020a2c185025902c60198f58803702c418381e90036007c0a281a30a390516011814501620c1c00d800d03d2265c00f86cf0c321e243ab875116b6171c407883d0f2639ca0a2c0b1060e07a400f89970d9e345444180e191be1d6200dc02303d2007c30c80b10d9e006c07081450632062c50089970f121d6c0a58c7520ee29ec26684c71672355c1e04319828a07a400f86190162265c367801b055a1e240428ff90eb62a540a58cde828b03840f4801f0162265c00d8145056633041b74145803e07a430c89970d9e006c0a2878906de052c393875100d621ac5ad81950232171c2bc89f30b0a149c6a485d881c3008c0f480b100360c641d680e118ea329453d8a951672174c3c588ef1f2903864cb801f0d9e186409782ad0f121d445ad85c7104a169c06e8eb501c10eb600f80b10036103c15983ac881f007c0f489970d9e1864097905d0f120dbc83f8a8d0ea221ac06e8b5b0b8d02c60588023001a214489e801a8163008c00d84d5229a007c0f486cf0c3202c44ce8be08487294c1ad4145803e186436781850dba007c3678619196239f480290fe8163008c00d84d5028a13ec54a8c83194a225444c8bc51086212c05884d509f62a44170818b20ee34fc1c0813d0286005c3d089bc816307a400f82430162039c36e820f0a76077c4b940b1803e1b3c30c8cb11bf602c487f414580460c64428801b003e07a430c8145211a01ac042851519ca149c70a4319803e07a4806414583d2006c00f8023201a103c0f4801f201a008c00d84d50d9e18640a2858108b2149c27e8d7f19c907a600d8477056e008c23b81e9001a006c00f86d522861c5c4c789270952178c18c4477803607a4006873705560c0c5818afd193a35e47fc84768a9705bc6754477824a007c30e800d015a0f840d6813b02c6235c2be85270b8e16142ec41e983d20aec00d432b86560f4222dc0331799103626a8739195d102629c8eeb10d507a600d801f0a962ef40f4818b1bf21c5c58d89270952178c38287111816308c136866518c107a600d854b177a07a41834319981622dc61189bf09b631343b741e988b6006c2a5814b0e6e008c00f8409063207a4381877d112a156c7a58b2e8813116c00d854b177a052c39b8023003e27ac3c5870308122a3c54a8a971a0e35246528c790cee064c0ca877d01ee43442ad80410bb20a241419165098e3f72204c0230036152c22d8703177a27ac3c5814b09fe13ec26684c708ee103420487c101d618842db8ac88c43008c22d801b09fe13ec26684c708ee1024206854b0e6e1c0c5de89eb0f16052c00f80f701d616dc4fa8a2b15f206543be90d10ab601042ec82831fba45922dbc2e116d20dec875895288b7006c2a585b71072052c39b8023003e07a444a9109165e35242ef87030ab507a60a587370046007c0f48a8f152a2a5c6a48ca5190631e40c9819517de1c0c3be801300de45742ad8bdf018217620f4c023108e007c39b814b03d213ec82285d3098e355c0618a7912c2443c5f7807b00de18820f4c4cd08b61a646578a8f0e061c3c683826d03d20a22310ce5d17be2cec59780b71a92064c38180c10bd7156c2ec45d38d3213ec8228fb68b6f007c1d6ccc10759156e334864704d9152e00d82b90487007c30286d50046090c4438cc71dfa04640244243803e090c29acb530db9090e00f86d50376090c5e1882c8377007c3029097204500a600f8605198220b41218e148037006c1548029003e006c3678619004606ec15180fb073e146e3af8b20873f214412cc55d1b4506ee0118029037609641cf815f9ff22a54652815e873f146c1cf801f003614764cb836e8a370f6c00f85d310d50e7e014802310a2051422c8dd684b3006c15141bb80360a9a0afcc83073d03567b7886a8037006c00f81bb04b2187406a8d371816144453787170a39) (q (ReplayFast.packedGroup 6 0x362a1d6c01b004601843f780970b0a149c02e8339075a20e44128d150f9a1f4427543ad8046018400d87ef012e1614293805d003e2c440a585d91a922cbc44c433990aa05341d6407f8986262c2764061812e007c03f861d015a0f9c757806101ba003c16b85451a2901fe03f80970b0a149c02e80230a8634543e687d10672209441c805d09d7161400d8023135613ac28a4543812e1614293805d003e2c440a58aef060501fe4a580970b0a149c02e801b0046106c03f8839104a34544d584eb0f9a1f4428ac4ed0b1e30fa275c02300361cd442885d7159e352464e8af70f761da203fc0970b0a149c02e801b003e2c440a585d9159e352405b8af718ea06540c98f71002620e47ce89e113d2023c002807e8837008c02e833990aa053428a85da8633119c27f421d98d641420f1c02317aa006a04bc01b164a025a0b0c01b20d6008a04bc01f03c634542a090e91a2a1f4400f81e3012e149c02e8023043a02b475783630276058442a87370a2a177a10ecd150fa2007c41c81e3012e08747728338843b007c02e80231982306c1c9845906323aca0f1c09700ba008c00d801f0c3a15bc2b4821d006620e468a87cd0fa215041c98339001e0b5c01d833f08360f6c244885503c626ac2758d9b22110ce602e802301720d8c42a814d112a2cec05b8e0d032a1c5c009833886c70f6c1af8db10235087600f85690ade025c02e80231a2a1f442a08c1b072611647598319001e0b5c10e803a86330d8c08d811d90aa375a08dc3db2199043e42a814d0bbd025e04b80331ca60172084d0651b61025e011805d012320e48a28fb280bb008c00d801f001a181408787ef00ba039c096811b0a76042404c811d0122210c2c088970d262cec44d80b70e4e064c09d8d0e8123007c29d8091012d047600f8605168d042602e80e70036008c08787ef0de6003204bc00d003e181400d85f90bfa1c9c3b08767027628543218dd51659024600f853b01ce003430283d50bfa04742dd857d0036007c035881d0211017602e8249204d017600d8023021e1fbc006801f0a860c642ca851d00ba1afc04280910eda025c2da4091821e006c00f805d001a1a4c01187ef1622397202ec3190a3a16642ca85970a86006c011810f0fde003400f860500ba15ec03581090066408472e813b0121017600f86050a1e144c2888643001e1e643b388eb0c02017434843198632150e00d8023021e1fbc006801f0c0a150c2ca85990a3a16e42cd857b0d261afc72e8085012e04722cdc0230036226459c8c79003e01ac0849021106204ec08e4549803e181428785131f422e3c30045438046003400f86051efe171c28785131f4209cc81d851d803e370a254cb371e15113e00f853b01360034302801b0d0617f4393876d0ec21d9c0be8e5b0c8632944508b2c8867007c3028e1287ab05f4085817a860b1a140078799060a01a2124c023003e0122087cff5001a043c80b8249003e0f542cc805303c221ac6e18409803e181400d8683077e1d9c36c43d5825e0c6600f86051efe0c1e3b087671fe2190a124c12f0046007c0248249001a008c0878273003e181400d83071a2a14e43418eeb0cfe21ac1df86d8860f007c3028d150812080a124c00d0046043c139812f0036007c6608d1500922d141018539175619fc3e98393089223c2101c01f1ad5043e087830683c3007c3028202821f0784087802310a6006c23984d3121d080e2cb859910d6300a0f0c12f003e008c5dd83db02fe04bc00f8605200212d416a8c4506be345443585391e9d043e00f805303c21afc08741e1825e007c3b183871efd043e029801f198204bc30281850b0631442c0800f0a1e2e3c29c823b1f4220547bf407f8026043a029c01f0c0a417a01ace31006a00c41344029912a442459d872d0e6602dc5bb912e8037006c01481e10632265c15484d1001a056400f82b113421b3c01188551bda2a3c5498d07191a31b452583b7040611bc0ab83d51eee3bb41248ec700fe0c5c669805287ab007c30e836f8e4e1e22124c319005207844d082a9003637b45478d07003e0ac40068e870f8e08b40ee82490eae1d44321864513ae2b8c35a424983c200a418c801f0c3a2e0a101c02903c20c644cb801f015a0dba0f0c01b004600a4006885503c200cc10187372211080e0f080330046006c014800d0632080c12487171636178c5768fc707aa3fe454a8a97190631e471088ef17de1df438887050c923a121eac01f063212a417a898f0036150c2cd42f5931e21fc4858d8284933fd4101c02919cd0786011801b0052003442a85f1054a00a6011801b005207840f4c4d110aa0f520f1c4d10e6e00cc1818e8b195e2c0c1018a330f8d078600d8029029a07a40f181e10066092483b80fb098a38346528a9515fa1c4427f877d0e0a1244227424986320bd44d641e186320bd42f18fc716362bb4493898f03d2078c00d8029003e1b5421980fb1c1a329454a84ff08b2152464a861b03c2237c32189bf0f32092440986fe88670c644d642f583d2078c011801b0052215418c8895167602dc706846305e907a618c801f0c3207a20f1c1e3057a20e40f18033003600a40a684331c1a10dc65284c5152a2bf427f87030efa1244387844f8e5e18ea219c023003600a4219806d00f2053442a801f067202fc0608267098a) (ReplayFast.packedGroup 6 0x225459d80b70a12437433b820d138237147ce86450c8608fc12fc9390dfd088e17e8bab0a9900ee011807f00c200cc00f89f109da029c111876b0d1a14f434583050f3220cc3d6803b04be0c241e183cd067d0c2600d80231356229212fc25f05390c1643e880d1319088e0048222814f008c03f8061006627c4276801f014e1dac346853f001e05cc11d829c814f008c03f8061006627c405382230046017401989f1003e0bf42a0879910661eb45d1845905cb3284231422380fe008c00d8061006627c405384ed00ba15343c988830f9a20f40b0872710c905864c689551365029e276879710fa20442a682fd02f20f6203fc01f0c0a01fc04c886b0aea44fa04cc061012a007c30280610036143c28985110ad63e8436c8b8f0d8e17ec1824095803e18142e385970b32025203fc07f003e181402e81e10132029c4358b8f227e0e1c5914099803e18140c28c510b0616040078b8f0a1e14dc11d8fa106da190a03fc061003e01fc2cb859903c2026443580948133007c28785110ad63e842a78682812b007c302801b13f615f436c85390a76196c3cc800f0f5a00ea03fc01f0c0a31c412480950db6171a030c2a500c2008c00d809901ce0a7c0b0805300ba026403f829f1e2a008c03083f3003e33041118f0b04731c5c41942238eda11dc00f860516aa2e3c0e9c0310b910266030802300ba006c04c829f01f605860b08e0d194a29ec57e8b390efa1cbc87141618046006c0b08e0d0d1e329447e8cc882c3008c42a801b02c223f46eb416180ba03ac07b801b0d461a5c0a6802310aa007c3528d8721a22cec5978045193a35247c785df0e522b6204cc07f0131049e56381850b9104763b6801f0c0a0e1c2e3844f1cae3bca04cc76d00a6007c1c38095803e181477a85fe811f007c30285c70a220f042a4407f804624f4030c2a500c20174011801b003e01fc04787e1053e03ec04c877d0e0a1cbc3888dc5018622545988b3b05c202dc04a409980ba0a9407d811d00c2006c00f8af91606289c05b8c9d032e08e427f84fb002a117c2338099150d0476030802313e2023e00d807f00c2017400f88fd053e03ec33084ff15222a541708ca5011d0266247825c80ff008c02e807f112e2cec05b8b3105c2018400f829f01f60256047819680ff0184011805d003601fc39787290baa0a7c07d819314f62ce486487110186371203fc2e500361a8c34b806100462134423805d003e0a7c07d807f21922cc459d8c6705c202dc047cc090471018600f8cc10c0a014c0bf8061011e153c288857d0a76181c419408f80a6007c30285ff03a61d8c35f407f8c9242e2030c01f0c0a31c40bf82490bfe1b2c7d0405d803601740308127025e023c03f8c75012332942388cc880ff008c00d805d00c2039c093808f0fde1a3c379801b011e11c401187ef1a2e006c047802300c2049c3f780e700ba01fc2ea8cfe80ff017401188511086006c030808f0fde11c403f812d02f2007c04c80910f3602541c28cbf00ce0b9400d801f0d2615fc2e08df4812b0d946c583091c490246011801b011e1fbc83d802300ba030c0478061025e006c0b090d4811f0184096803d024e04bc073805d0036023c39b8329029637e463a86970d4627cc6528d07152a3ef43828f171b260a2427f84c70e95023e0118061024e039c02e903f025a007c04d82fd07b605e46d883db04ca3f5c1e740618046006c03088430122023c030805d0036025408e873709a2088c0198473195d088e08e802300c2023c04a801f0c3a0f9c056805d0dea0b9c1a1822317f50476047841a812b007c30e80ad1d5e0f3447a82d71201023e03088430046006c04780918fde11c468b408f80460184421805d011e1cdc1d68f40811f018402e80230122210c08e808e8123008c030805d106e302c39a80910066008c404806180ba107c39b809500c2008c00d8475006611cc65784d109d61fbc72e44eb87ba007c30e80ad1d5e058c46b857c88eb02547fa82aa883f025420dcff519cd0256011801b003e0254588841b0fde0eb485f441b803e0254588841b0066107a20dc095003e2c4420d841f8efa0eb4581441b803e3304030801b0d26420c2df857e875b008c02e801b193a20e4120876915fa320c39083598f161f543f0879084833ef418c80978482355a04ac1e3012a047404b430b90aa107a08ec01b08e6017408e802282cf043c6a5877c812f0254019805d004627c41ed801f09da34545d583d101b60e34716409580ba008c04a8855011f025c0478f40812f008c02e885508363d0400d8023012e1f843ea805d029a215400f80b713a238340ca81670182434402183b32216201c86f8358811f008c42a801b003e32747e5814d016e2744706808f0329025e02e814d0046215400d801f0d4a361c59d8b2f016e274464e8d491c1a3f2c009808f0836177c37480c121a2010c1d9910b100e0d647969164811f004c02290d1011e02fc4ee83b3147a34ba04ac01f19820f6c68a8bab0686306c23c8e6080c30174011801b003e149c04b858500c20eb430e84750e6e252c4188afd1af2175c2ec885510a204ec1ee81ad176a02540718b9f1b6a13a43e8830a88eb0eb400d802300c21fbc02e82a508ea2154498447580c2006c04b83ad054a11d400f861d00461fbc02e83dd02da06b45da807f01c6))) (q (q (ReplayFast.packedGroup 6 0x7c30e85c680ff006c006805d8e6e2192020c0290076003439b8023003601043be8b0315fa32746418fb92192030c884404180520f8400f803b00ba00340b780ad0d262ef402083e1003e187408a8f1103320bf41d5887d0ca5010600f861d1f1100a601d805d0046006c03f814900521cdc42a816709a205bc83b80411ee21df43518cf90dce1b8c74380539af61772014c07f0076008c00d80530052062c72d8ca514f62bf459c8f7121c500a600f86050076042c01481f30b32078443580f7012a15f207bc01f0b3221ac0f085110ad63c2c2044029806600ec085805d003e008c0148843038e00ec085805d01ee032600f86050216008c06486830bfe14dc29d81810b8e036428785110c8620f440686fe80a700ec03f81490216017402984d120ee075c0f9c1c501ce1b7477d844e83af008c00d8ded152a2a5c6418c791ee21c0c3879074838b03244198477157d01fe01d807f038a1cdc0b341c5804600ec00d807f03fa0ad4443801f038a071e2cc81e110d610242b58095812a14ec36e41c5910e007c70580c901ef039c22786dc80ff017401d801b00fe052c07b818b18ea41dc6fc8ca5099a131c34b86a3152a1c1427f8ad91f1903de01d807f02de2ef439b801b00823dc43be86a319f21b7c4198c0b0d2600ec0e2876f01ee190a0e2c693003e330400d81c50a2216fc5e987990a7a420a0e2c01f10662f4c3cc853d0afd03de00f850f038e198c4ae89571196308c4df40418076052c39b802300ba006c00f8b0315fa02dc5198d79190619dc0c98195219203dc8688045008223e42ef85d90506131c8ae86ef1a4208da0b7c7370046006c0e28f710efa3e7438186a30482371454a8c8302dd0716011801b16062bf464e8c8302f33ee40b7d0c902dd01fe01d82b900fd05b65e290c921e62fa203fc053003e01fc4438e0b0a6a032600f8605060d01fe01d802303fa006a030c01f0c0a09242e3850f0a2614443b985fd1352195a01dc0610046006c01d800d00fe11cc064886509fe1cbc3948a9519061c4483a40c98076339a03fc01f007602b430e806100ba008c00d83e102da06b423980e71e2213fc17e81c48077018401d807f02f2018401d807f01921db423b87171fbd032602e80fb0046006c0eb8b0315fa02dc64185090326065c5d9803f0191075e00d88310e221c14398823a823b007c30280230bfe343c29c910080ff017401d80610036075c03f85bd00ba00ec07d806100360474393883115f22c0c17080b714323d840c9411d82fe007c30285ff0472153a03fc03b00c201fc08e817982ce1cbc39487110475047602e803b01f605e408e817900fe008c02e806100663b340f94179803e05e20f9c249011d01fe02e803b00c2006c03f81d782ce1cbc39484730cc213fc03c806d152a3294388867717b50266320824f0d1101fe02e803b01f6006c00f807f0e4e3e84199850f0132007c302858280ff007c03f81798b320784435809880ff05fc00f860500fe31c208cc01f0c0a01fe12485fe80cb007c3028597198e17fa01dc02300ba018400d801f0076039c36e803d00ca01fc0b38855029a3834347872f0e5227cc53d87d50fc2323459c8e2117d236a453e8abb061228fc2c89131047e19ba03fc01f0136181429d817b00fd019600f803b0dba026c08c80610036008c17e817903ae059c4b3872709da07cc130806503e20a3417286d90b860efa172c01f2252300a146c4ed0f2e21f44798cbf102e2632130c261053907ce04d853f03e5075e0bc801f0136181429d807f88663804687403b80c201fc0eb803a8477008c02e801b1b8a41d45ec90dc83af008c42a8339029a059c394872f00ba007c5e98833112a1e6459d87b3016e27442848677041a27045ef8aab157a291429983091e5644c41824167804601740198167003500ee011805d00fe0184019801b00761c9c0b3c8311cba442458187d50fc2211c0b3403b8046006c02e806100fe37dc27681d7007608ec172883318161e640b08bab11d623b436c8c290cb609a4146867d197d0b96011806100fe37dc011805d05ca006a11dc01b004621f45e9880d135626fa0ebc02300fe01ac0eb8855029a065453d8b39218d075e03f801f10d605cc011801b00ba01846fb84ed047602e4035803303ae1c9c1998e5d0eea442407b87d50fc2051c42389bc83af008c019801b053a075c2398217142e31b46528c8315f6065444a85d51061059e05b8be90a1219dc1068bde814f203c2e3403b80c201fc00f803b014e059c2df85808673008c02e8033112a442459d872f016e142433b820d1ea5059e0a6802310aa0174019852702ce0c243948895167602dc4e885090cee08345ef8f2b148a1e3c1a68305a12a08fe21a83b2814f007c01d85110a26143c011807f00c237dc2768c0b15da029c2c085b3047e190c0f9800f02e608ec182868915ea1e620f9c2fd02f207ca182c17304760dac072423f8046006c02e80611bee08fc37f893905cb11cc17240a7803e00ec28980a68077007c01d857e81df03bc44a403b8a4e008c02e807f00c200cc00f803b10aa059c393872f0e520c242c283050a7a225459d80b70a1219dc10689c11e563e743fd8f2686130534011885500ba006c19c85db0faa1f845678d49016e2cbc2848677041a38844de430580462154019805d1ca6) (ReplayFast.packedGroup 6 0x34009801b0052007c1aa801d0d261b4436184730dbe026c07384ff15262a546368a4b1312329401887ef17221bdc0c68907042e0c940da843d008e19ec6cc4031803a00a41aa801f0d86026c2ca808f025a003430c8023006211dc63883f3008a2e3c50a81d2808b00a400f86c30b2a18642ff8d0f1e1615ac2b887ad223100c6011800d0036007c014801d0da211cc1aa86c301361654047812d09fe2a546528a8f191a039c36f86930c3230540248045023a134c1f9813b171e0edc0c6803105ce33f2024c0230036004c23984ff152a320c8628ca5152626246368a9116d20b841bf83810e3a22443ea8055115e012410c8217031a06c40238cd10465012603c806d05a2012451a40559206254c4928d7680930d841a98a74803b006c01180490fde00740738029001a0a9c0428625152a3294641818d027601541fa8d5507410156024800d00520a9c042801d01ce008c009801f0c320d543c480550036189454a8ca5031a04ec6418a9314962a4451384710fde080c096805b00ae3a6c6378f0b12ea13cc3cd829d1596089c12e40558092003401482a7010a007c30c83550f12006c2388023003a039c00989a310723c5427f9033152a426c652818d027601542de811c80ab007c29c80651e4d012600e81e1011e04b4073802906aa008c006801b003e1864153878908e6015463884ff15220b841f98381057e01240f0801f00521864638835508ee023c5aa825310f625d4093886b01a60a7422881f7088e0cf2047c02906aa007c30c80c080ab007c014861906aa1e240f0801d0036008c4d18045023a01265c78a1518a101160148355003e18640bf80ba803b006c011801d0fde00a40068013054e02147fc8a95194a320c02280fb07ea0634448813b10860e82022c029003e1864022851d1a2a22042a48578808b00740068029054e021400f861906aa1e2401180130036268c419883901f63fe454a8ca5031a04ec08c85970f3214e40248600803b00a41aa801d08ee078400f8619070e171c0478cb11a2900760f0802906aa007c30c811902ea2e3c4358c50802700a4151801b002611c400e8125008a039c0b34045803e007436e853b0256049407380130052006c02286d10d86318c09d8b8f02fa143471f4045803a007c36e853b005218647ec8029003e007436e853b213618642de8054803b00a44d080f7008a0074014801f019318641aa875b0e9e395406e80610d86143c2f48578802b00540e040bf8046006c3f784d510a2435c6e8401d803a00a44d080f7008b052c009802300361fbc01482ad010a2e540ca8961194a2a54120401d8026003401482ad010a0a8c011801b0fde11c40228f3d02922a4c54a8a4b194a320c193818d09e6007405f80eb1bc902fe014801f0c32026c0068045054605240118013055a021400d8f3d152a32940c687ef08e22a4c5258327003a274c5478c8d09a2080c6a38eb5017e0ed4421851d1dbe180204dc01f005218643618595070e171c2b585f8808b006c0098471004600343f78029003e186402283f50136221c09786c3055a02143128a9314960c94173874102fa061c474409b8046004c006804507ea03dc00d84710fde00a400f861909aa01846e885970b2a166454986c314961e2415689a3010a20cc192854f0f320b9c1d3853902fa2ea40078255005609a406f8a2304a1011607b8029003e18640228887212604bc36187890406264c064809a825f007c01486190b2a077c0c385f88137026c32140c98406007c01490930036143c87f851d106e16d40be800f0056198c4668401096a2394134409b8052007c30c8887001a14dc60c8600808b00a400f86190036008c03085950d86108c3c44013808a007c0648013024a04bc36e809b01de007c01486190e9e395429d86c30a1e15ea009c0c9008a03dc00d8023002613446798a951906368406ec029001a042c3ad40138192011401489a1021203bc01480c90212268400f861907b6004c3ab87510d86190c0bd850f10d6171c1af80dd1a2a220c28f41098052007c3a7875b0d86078403040c981ee0114014801f0c32032407381250dba026c0b7853b02121a0c08584a882df006c2398167829632840c94109803e026c01486190a7605f42198d0e8193011407b801b004604242688cf3152a320c6d080f70052007c006810b08ee34540b780f7001a042c00f838701920712084c04500522684084816701df008c00d847309fe2a546528c830a12083433b90c901dd059e014801f02ce05be2ca86c303c1059e00f83871c15042601489a1003e059c0b786c3002606040e38109106e075e6118c0b136626fc4a189470f3223b4202410987b604220e3c0290f0d060600f80290d861864814886a802703dc0a58023008a006c00f874709aa21440098cf311aa1f543f08a8f152a35246348ca519ca430c4b7820d100636a20b7c0291342059c07b814b008a006c239801f0c321e240b7817b00d6328a0bdc01f005218644128d1511062eac1b18c0282df008c211801a82cf007c68a8539110a1a0a07bc0290545030629d817b1a1d011601482ac8027008c44b8b9516762cbc05b8d49032617742ef8013018201146a3407f80520a9a020d07d1b8900a600d8b25005100ee2618ea6805300ec0148041001a07a40114041807600a403f8040812b)) (q (ReplayFast.packedGroup 6 0xd2c862871d0faa192402d85810a4e2abc6e287430bc1023e0098055001a08b439e8e8680b7007c02480550046004c03284d1001a215402690d900b637b454a8c83003643143ea8a8f191a056484a87911386192438e82670696135c02b83b7152631b401486930d863b1c36f80431b8a0bdc0ee82f080b7012402d404d80ae0154011800d00ca056442a84d1002637b45478c8d076e0b9c54a8c8315222da400d8267003e0124056806700520f9c158804d0e4e1cf43a190c10faa1f841a18db1091210ac04a878718961c740474095803e012405683e700aa008c006806502b2215426880131bda2a3c64683b705ce2a4400d8267152a320c01482b100ae013439e874321820d0c6d884890892110c21587e10faa1c9c30c8b6900ce2fec38e898d011f3714491864912a60d5c514404d8052012415883e700aa008c006806502b2215426880131bda2a3c64683b705ce2a546418d071522006c00f80ad050e3bb41448f77045a077421d804d1452307c86087d5067e0bdc15f8a3f082a29ca046d09f1265019e067805480cb00a402482a880c3015400687c71a1237b202bc0490052006c23982b080930124009800d00aa0534011801b10aa13fc6668a8f152a35246528c831c1a361c862878b01ea03a43ea908517d2043c2ed8abb04990126014804900c2410400d405580ae019c661801b004602343f7801f00ae00a4033899300aa01940d182b108e613fc5498989012a3002046c05700ce01540328199034a3c4408a883905fa330c1d54065803600a4033805500ae0ac4239802309fe2a546418a93131220cc605808d0fde025404781a91122066c03240958052264c00f861900361d4449c87891f6a2f5a047c0291326007c30c86c316b6160a032c01b0046019c04687ef00ae00a44198c0b003e01544c982b108e6186441c84ff1526292c5478d07055200340d6806b01422ed4192832705ce0b146da8dd922ba2044071867d0986171c0328b5b0e4e097a046c057005220cc605899300aa003400f8619015a0f840d688f50a2602540538b9d0b1e1e643e6857c80cf078c00d805500ae003400f80290c3202b41f0808d011e220c60585110b0627ec2be86d10a9a019c2398169067e13fc1cd81ac811f023402a83e1003600a404780e71e2205a417e82b11b6a11cc1a38dba811f008c046805507c2007c056801b00ae00340148619035a23d428980a70b8e20f45ce8793229e1d443c3831c811b01541f0801f015a015c014817b1a2a20dc361877f0f0e2eac6d881d680ab015c030805480ff1fbc37940618026003400f80290c32006c63a89f5194a29ec5b48a95167201844c982b309fe1b44238878919821d4460040618036008c00680130e16090427d878b1f722d9c26389352056030c808879080ab003403f80ef003601fc23980230026003427f8a95194a320c106878b00c2431444b87d500a90186011800d002601fc0af805709da210c42690670046003400d801300fe11cc27f8a9519061e2c652813b0516064c00880e9021a432a02bc057001a02fc03040658036008c3f78013001a3ddc23589cd0c063c1a030c08f009200a4032801f0c3202b41f08061035a3c4409082fd10663b5a030c013001a015c3a3806109aa006c27d8a8f1a0e3ddc5498c6d08e6012400f813b11ea304c49f8289002208ac6e381d9000e1aac4ef808d1d8d023e41c806580ae0184009800d0e8e008c428801b09aa11cc86c87e10e3a3572030c04900b700a41584057809200a41544049809201fc009800d0046214400d847309fe2a546528c83041a1e2c87990c500ab2fa47b38c8a8093004c0c58eab001901163ea89bc80630b845b4837f12a622bc5d2401d92a622bc168400d801a004c018804900aa3c5402b90330062006c2388023001a1fbc009801d005201143ad84d51ba22a4c525805700d60c94173805507ea2a546418a9105c2007c0c580a517d61af444840578052011400f8e550a1e1d3c36186190b05015602480450052007c72a874f0d861864096853b1cc5012600f80290192011600d803108e2007400680130052007c02286930da21b0c5c886df1ff21bdc5498a95036a06c46368ca5183a04f448d40458036008c01887ef003a003400982b30c4a2a54641804500aa224442185bd0091015600f901c808b0074009800d008a00a400f86190f12264c0c58023003600c43128a910e162a546418ca516d20b8415987ef00aa0fd41bf838111220d1c161884300ae0524427818d00de2a0202bc01f005218640dd853b030e0c8202ac01b003e00a474b4045803a00340858013003e00a430c801b00461e2415989a3107201142de886d00930034009801f005218642ff8a1501a231440984045803e018441985970a9e1e6429c81ba806300a400f8031001a004c00e82b30da100c600e800d00260acc0188029003e186472a850f128100c6018800d0026011478a801d0316008c00f80290c321e241598cc1009211dc02a8ded07e6146202ac01f198207840148619110e17fc2e285e680930074006801b003e008c08589a310da282c3414045803e00a430c814480630074022803103c2003400f80290c32008c1c385c70d0617fc28885370a72061c3cc8cb104e61aea022c0dd021100c60f0801f005218641c385c7040615b4341401d8046) (ReplayFast.packedGroup 6 0x1ecc5a7837f1cea0d346ab8ceb0c922af42c98b74819f184c46940c1817e004c00d82a30182130c26980dd08b2033c24240dd81a6254427340d381a6305a067c00d01fa016a060c01b054602fc00980c1054e003407e8e0d194a2a5427a845913ee35c44f98c8d12a2021c58c845d01be22fc46188c10e361d4c06788691f8e37344d940cf801a38346528a951632021c4fb8d7113e632344fa8bf710c633bc06782f301ba29e206fc95116fe246434980cf1b99037634e8b750b0e2b62067c00d029a218c67783b5076e29cc675834d147e238432482f70a0a0a3a05fc00d0026254400d80bf06aa184c6a982a7019e130c2698b8518fe30c44d98f1b181d033e026847319d102fe006801b018203fc1518e0d019e132c26280bf054d034e54c8c30817f11cc05f40cf829a41da064c0871a3103060098cd8817f00344fb8c6d029a021c359846d0b52085c6ab80bf0e1218ea05fc00d0d6627dc6b88d4313e6352482b86750fce216c3c840bb801a14142818ad0814f16b4006409b85aa2b0a024c4ed0ebe302c047401b801a006c5af82a70037006c024806107c5012602480a10135029638a800c81432d7c006409b80920a9a04acd0116e1023e6188c17171501a6006875f09da12045e08965186a30e4488862f0a35012600d804d14f62ce40248ca5152a27d4170808700a9019e006896302c224ec49b895711c61d5468f883f080a196c58b4065884e3f0a02ac00d01fe36b41ce84fe80930154024806304ca006c70180579d76303a02ac0491c06003422c804900c6099400d80870cc2303c5d583d706ca12240bf89fd0c5a0a8a024c01b0092015402b8b1300ca2df443c8bcb17a21e6c3d68e9300d60cf405c81731a020f241e58069080a101c0474065801a03fc03284c314ce0cf41a283c5012901960068065057e1eb442088110142362a032c00d01fe0d140358095068e0dfc30f8a6280af003400d80ff1d6613846fe8a91152a0b84652837f068e015c6c5887716fa21e43cd806480af003400d80ff19690156006801b01fe01344fa82e107020afc02a833d068a0bf400680ff009a27d4170837f17ee021c02d8dad12fe10b424683fd00ce294c3c68b75019a0d6a02ac00d003603fc22c805a8093003400d80ff0092210c44a8b3116760b8405b8c9d07020afc6fe809a8093003400d806101fe015402b8095068a0afc1c082e11522012400682bf014304ec455409580d62e9c0b98dcf1b15018600680ff010e013431a805a80af003400d80ff08b2018402d84e1090a362c6b4813b1bb50156006801b01fe0d1c1bf8a6305c229ec5488b31009a35a42428b13014202546808bab065a015420282db00ae086a04ac00d012a0d0a050c00d090a026e1a2809580d639b2047c00d16fa1e6c43c80ff1b6e39b46d6842d13ea34ec67582e117ee295451b837f07020d6c16885890a0e16c2034c00d0916019c5d3824701ca168c37c829f097e12b2033c00d00d603fc059804d00b636b400889f512fe10b41708cd51ef20e02032c01b001a03fc22c805b090a018424584ff1b6e2a4454a807d05c22da4652837f070219dc6f38a3914ae0b441ad88af20c5018622c8eb300b7021c6db405786d6003a02ac36906ce1e646fe8e92809b00340438e6c8037006c026860b175600a41ed805700a900a61ed82d505ae00a4132828b1fa10156622833d096201545e04057809a182c5d5801b07b60d741c68e29067a01564058eb28053340413283db05b20b5c1459001079e302c2a7835f1a6600a4444404d801a006c1ed804d108643bc44a82d916762ccc05b8a1b193a35c44c48055188a0d741e4833d067e38a422c8eb300d61fb487386b31e3a03b407c80fd0f7e015a02ac00d07b637f45e8833d00d634041ef89b4809b003400d83db009a015402d900105aa12046229117068a0cf41af883b05fa07d458b405b87b60a2c16b8c45078e38a202ac00d003601341ed87ed00aa0b54622911706be20ec3d4805b068a0cf421482fd03e9016e00684070fda22645998d711676286c05b845908fe021c87386b31e3a03b407c80fd00af08646af85e480ab006c1ed900102760a2c16b8c4506ba0f1c2028e2720410136006838f009a1c7c25a404d801a0f6c13283d11a021c7c4da40499a22362a014c00f0f9207c46f4833700d1006e00d8cd88047267c655401f801a1acc2828c071a82353a00dc00d0e26004e2a9800d80aa008c00d80130fde003442a802900922de4154401380920154011801b001a2154009801f0052015c15482b102b213446798a91151e2a4c54a8a271a0e32346368c83011e0edc58e805b09ae42541a580650d263b1c021804d0e86081410a827104ba04046c78890809b0154011800d003e0124014804d00ce0aa40ac885509a20ac400d801319e62a3c64683b700b6135c58e834b00ae2a4c63680650d263b1c02186c312721dfc54a8c83218a42546a48d0700c20a1c0ee82270dfe161462b85e080cb0154011801f009200a4026806713260aa4268800d02b20ac400d861919e62a3c6468b1d00b60d2c84a8d07011e352405688550f121c9c3ab875100c2190c5ad81dd0c8a15ec67b823080b720e4026c0650046004c02a8ded151e341c0478a9519063524646800d10aa056400d84d104ce007c02480ad0052186402690d9212a))))) (q (q (q (ReplayFast.packedGroup 6 0xb8407e88791ffa336c01b8c0f0f661e4c29c81e307020dfc118806b058a063409d907304a22fa43938801100a25ba13bc69b17d109c6022826500ff0a9c07e807e84cb13547534045814a011212cc60f006e303c413853903c509263af895119b630c44334045808a092407e825920b2336c63f875b006e303c40d88270a72078c2fc81090b4221aa12cc04512a2336c12480fd02160a9c2398687006e0d545c78225113e094666d8723181d092602280a5041f0f8c66d81f792a23afa0bcc3e310f2183c01b814712a2303c4138cd9175614e476b8d350665051e43c860f114d038e3ea87e117d10116052804480530f6c8ab8029067d02661298c22808b03f40bc809903ee051c42180e31e160a9c3cd8473041e092454a8ca51906065c0c98e21112e01e4036813f008909267e5831909fa1314675420f847629ec59c8e21208d07de07e903e828f18341aa80e31326035415384c319e62a546528193027621cc124860081c7214c26982a119e60a9a06ac99304bd02660bc80fd01320f6c07191570052035419f40e387b6130c14782648133038c07e8099108622545988b3b05c202dc64e8381032e064c33b84ff002e051c23990d0813303f4128817901c60e7c27689930ebe26cc61889e70d8624ec49b81f70132083a128c06b20aa33020fbc9370d86089c128879311e61a2c0fb4251926e05ea113c44911da44ec5d1409981fa0ef46808bab080a23cc3cc8407054e1a2404c879b08e6089c05c866109fe01b403c8a9117be28e413b420f9dba34045d588f30f321a2c15384730cc201ac0fbc7ab0afd038e0bc860d06aa038c770817f08aa1802071c0e3110e09c2071c0fd01c6210c12c40e382f20d540bf860d01fa17fc2c280e30986099483b84fb1b5a101c2c68a91158a2cec170810f21922ecc1c08f49118d038e306835502fe180429d85390a6e17fc128820f03ee0f64071881910d6003c87d879883ef16141aa817f0c1a0cc468081f7054e160c239850109fe448c08741f78da21b0c0fb86fb0539083e6c580e3103221ac0078e190f3105e607e8d25041e31d46528a7b152a2ce40bc4253a2ae126a107c2531dc2083a149c4b7206d083e1ed80fd041e264c12f84c318460a3e4ad828b85aa455c19f420f81fa13544ad84d5051603f4107828da2ae0a4a107c4d507b6116422184fd09e22a541ae8ca5041e455c6da428b87b603f4787828b22ae036c496833a85170f6c22c84fd152a32941078273a2ae0d9212acb0b1129094e07e825304aa09c64c9875b0c1a097c26190770276098675185ff049314e418e824884bf1d6c618824884ab03f426a8d3f0c9e41dc27d8b3b028604f45488bb305c230244e042539086221c2ae8d3e84a3116427f8a91152a0b84652837f041e0d1c87b424f900e0d6a126c0db1c5909263618e98848f0fa46c8881f043504ce0fd813282530f8c094811705160bf41c88b7d05b20cf42408d6f178100368bd800c847f2604006423b971a003211cc77b0019020e041800c8097012c00642339f5a0032118cf47001908b65e4800c840b14c400642039dde00320fec44d001904d609a800c83eb27e400641f396ea00320f8c85b0019078e504800c83c3192c00641df9b1200320ebce2f0019074e340800c83a32a1400641c79f0200320e2ce6d001906ee721800c834b392400641a39cb200320cdc5a5001904ce099800c8333148400641918c6600320c5c62d0019061e318800c830320ec006417b907e00320bac841001905ce50e800c82df36e400641699aea003207ec0fd001903fe07f800c82cf16bc00641618e3600320afc71900190516281800c82631c34006412f8b0e0032096c709001904ae383800c824f1c0400640f381e60032078c0f1001904962c5800c81db03b400641218a0a003208ec58900190416082800c8207040c00640f981f2003208cc5070019041e083800c822b1c4c006410f8b620032086c71f001904265cd800c8203149400640eb8e761bc206fc01b01ce14bc15340bf801a06444f989f71a9235c42d585d88037003405f87150035013e00680cf142e1c04386808715fa00cc3be80eb13ee35c42d7804f01be157c10986791b8903ae0068033171a065c6e2804f1b19039604380330431006e00d80eb019e2a5427f84fb098a039414f40eb801a02fc38a80ea81f7086410b8e790cf2157a075c01b01d602fc07d84c5019620bc14f80f7810e013402d89f513ee11941708d7101ed032e065800c81f7003426284cb0d5a030455a8b030efa1c04386882f01f6003403e807101fe03045ac8b4f1bce27047c78a790c762a44233867305c2240c208838081f7003407f81971b6e27d423382e114f233ac56c8a370ce215942af87e70a0e0742075c29f017e021c07540f788ba00cc07ac00d19d628dc1c0837f069a03d42b3804b0a0a0b4207ac00d0f420c6c2fb85070f72157a075c00d019636b205fc01b017e0a8c07580ef854e003426280fd00b6039623280e481d702fc06e801a81d330dc12540e581be3f92067c0cf0019037e0068b8d14f62ce447f889881bb003427d8a95019f32946418ac10f5d03060068c9d016e2b047c740bf8036004c05f80c106aa0a9c06784c309a6209c2f640cf92a2354c0268ca5152a27d45fb82e1163213d422e80cf182e1b7c00680ff181e) (q (ReplayFast.packedGroup 6 0x15e1f18056849f0c6407f84c9099e29e41398b03016e10c40e2405182da130c00a8879049e26443b68b85137e24e4028424f82da085607f8015008a05e414f81f981fe403a0b6c099002a336426384cd002a03fc0fc8a95194a05b20fcc0ff002a0c6453c81ed160602dc0b6c1c5032601ac0a5825881330054107804512a20ab404282a308e202646798d5b152a03fc652901481330054107804512a20ab404282a308e2135412f8ca2802b026459d8c9d09f6005404c8b3b193a0114268824e813300540fc80451f9a02640b68215152e31e40f6829e842b026427d41ed9ee2070435182da83831df439681ec82db0bfc239803319e632bc5498127026231b44c48ad90cea19cc10a8217120601e420981c08133026400a81f9008a134414f84c5099613447e68add08e600cc43284ff15262a5454b8c6d1312329463c823b04a633ac093874d0cea19cc10a8413120502660228015021607e4269829f02da33ca00ac0450132005414f4273824e3c34129c77d0e521cbc0f6c13115b1005613f8253013207e42398033156600546798caf1526049c098898903da09cc80d87ef16a107b6397828e802b41440fc803308e609fc14b825301320114139820d056a28445038a8b10ca13fc3978729152631b44c4813115b22cfc16081ed09be39a410b83f900290b061fb8439120e240c3f088bc856b0264129827f051a09ca13fc045013207e414f847309fe05b654a8a97190631e413f816c852f011404c8ca5152a093a146c359113109ce1ed84ed02fe221c139427f906204c421342538132011414f8253152a320c44a80ff03f232940c98a9718f22a441708099106217546688a1884c333cc14f425381320114127cde1053d031606280c717e6078204cc1f9049e03e404c8dff05ca09fc27d409984fe093c07f826103f20a5c0ca828d05da3a9c03583db0132094a146c06b04fe093c07f84fd1ba211641464297997a09fe12780f903f209fc54b8c791ee20a5c6ff82c0852f09fc54a8c8303f2098412780ff052e1354261819500d64144129427f849e03e413f8dff1f7109fe0fc8261049e03fc14b84d509860654035862504a70f6c13f825305690a5e26a84c3194a29ec57e8b391ee20a5c0988127051f2b64137c899112a1f848ae424f849e13ec0fc826104de064c0cb824f051e01ac09d8a9718f23dc4176903505de41f416042ef87b6094c54642ed952e31e47b88a95190605b409882db824e2b62147c13d02863a9c86880171409093e0fc826f0326065c13084c309aa40d4127828f0fde41f444c82db1671093e263824f1f720b9654b82db98f20b0e7b882c18262049c6e2424f827a37fc00c801714aa0b0459882e117ee0df4127810e8583432444c88950faa19243ff88011cee043a137cca5152a09bc27d427f910e0a3a137c1f9194a2bf47b88a951f7a29ec59c826109861354263827f052e37e4351812715b229e420382b50fde2fbc13742b5986e0a861ed8c0b1e42317c0c1860b1756036a14bc88720a20a3e66083db0c162eac1c983d106ba3aca13fcca5152a29ec59c89f505c2432444c88950faa09fc3248fb884ff20041bf4261857607e2006c251032604f40cb807921da2704019847304c232bc67981310e6638e4006426184fe21920fcc045054607e402282ad044f13446798a95194a320c72d8f3f01da20a47e641f9808a07e411389930546097c15687ef010a4082113c04503f2099415141f9808a0ab40fc80450546098407f83db186e302c4c9825f04a2065403582710c16208c5d58b050fa6358c6d88227091109c61ed8c2305aa455c67e426183f2264c022825f03260944156425f8276052c81a875b0c1a0982128c473194107e602281f90546011407c80ed055a092626a8cf3152a3294641816d040320a41dd41f9808a0a8c02282ad037f13542398cf31ab62a5403c8ca51906064c8799073113222543f08ef0836b3714398910881ab0d2c1bf4045814a0112048c0fd0122065a028c60f20120422022c0fd008a07e402880d5036a06fc70689f505c2329454a82a7010a11c44fb8a4b05da336407e8fc91ba506fe3af899318fe097c14b8250836b11c43f782a7010a1b145db83a91ab50356022805101fa0352004c0090201035626890311cb501fe0da86ab043101460fc8993008a03f4238807f01aa336412482a718ea27d46528a2705c22a5427a84cd098e014403d806f02c20e0416081bf07a5014663a89f7149627cc6a489f517ee0b84513814b0da2336c07e81610f121c9c138846b064a0c9c1008ceb037e0b1412e8dc905de01443248d050ffe1762138c0fd0fba1fa43e08e4104620c4c53c8d9f154204740f0424983f201fc022847110ee03f40428197194a2a5427a84c30566092206ac87719b6264c3ad829d01aa130c27a8a95194a09c4368878884e3246c09d825080ff0114138807f0fde31d46528a7b152a2ce46e883191f7a2fbc44b84c7018633aa138c04508e207e44c980fd0eb603542618d5b17223a62137d15d1125035644380d483f302940228271021603f4238868709a6374454a8c8304de32941538085031a04ec1aa81f904a109c6052804504e211c414782a7010a198466c429d90f205fc1aa8250851f011426a8dd1152a329463a8271008a254426a8dd1152a32945478c691522) (ReplayFast.packedGroup 6 0xab42378e7a828f00345ff809b056604e6367860d133a04e470a821f164e35b40d241398c1a1b3c4ce85370a7214ec5fe864314be2c9c23e888a81b72ffc06d809b001a1354367899d0c1a0ab4750863d14be2c9c22c847b1ab6222c29c8c7c81b7026c755800d0d9e26743068185056612145798d2b034614dc5fe86428137045404d810d19f5026e08a809a81870f8c4ca8877114e04e42bb80448137030c006809b021a336c4cf82a301b634941f18bec81b7043475582a28187043404d8115001a183c367899f028e0a8c085909c81370454120810d01360a8c0a581bf03262cec652889517de2a5406185d281370434151800d0d9e0904086814b207e064c4fa8ca514f60b8454a8b39112a1e2c44c884310a2213469e89970f361e841c083db1bfa323c64a865f11c6310c46f8117136a00c43cc809b10d6445c611832d01b500c660680311e99090608a810d001a1b3c156860d219e0434151860d09aa003427d8dad086e2a4454a806b00f22fdc6418e7d112a1404422810f025639c2070c877132a03847f3414787c6051a011ccdb0045089e1f18e88837f02dc64e907d0ba5067e44a8899109621140c6c79f1a7900c632e8424803b05dc5ab401582ee0f54007401395422aec5ef81e103b21bbc2c9400d833e00c4009800d037e03b407c8248801b003407e8015002600c40cf800d022a089c00e80ff07b6039c0c68251003204ec0bb817d032a003c16b8cfd03970f6c68083c7136a311200cc75b0c1a0f6c44385ff0c022a3429d840105aa12d44728c4504d20d7c0e5800e801b06340188013033e089c4438015001a18343ad824f0276050c09e85ff0b0a00640cb807913822a8c6f08a91152a2fdc64190c903c1006623989f513ee329453d8bf718da2a5459c810f04822264095815f15461f8431d80190a15093e0188013033e089c239818d002a064c4fa89f7194a29ec5fb8c6d152a2ce41208899112a2a8c3ea87e10c121ffc095815f03c2043c31d8019803236f2023c04704fd067e00a810d033d090e08a82a2841b214444a8b3b016e327404c8fc2831b00c42398013031a09bc6508098831b2acc0184099841a08e4645403180620052037c5850bfd00c608a81788043211c08e85da803b2f54009c031002a026403780ff049e004c01b825f07c621e412184d509f62a441708381057e008400e8179821a0ab200ec473003900864358b92803b03fc26a84fb15220b841bf834707020afc54a8ca5152631b45478c6916d202e40bb8d8b1b6a34042788401091612241a2806b031a36f400e82cb00420b3c10c82110d5609ec0ed8d5d202633ac400869b0c9100768398a3914ae0d6c3c689250039004e00a810d0062005404c806f01fe11c43128a91152631b4170837f002613541c082c50462390454a8ca5151e31a413080ff010a38fc6ff9073140605e413d81db19d624a41a8827684c30264156425f802a0264018810b0025093e03780ff013200c475582438026005210ac2e117ee39041bf810f07fa033408e824280df0054086806e838b18f4080406f80de00c40cf810b1ffa02643c3824e80df02640188015033e13543a3814b00de0ab423984f9151e2a546838d4918d232946f18ec103b207740e2806b10d6063c05c80f9014e270473585d8838b042c156814b0e8e336c10a85810b06149c2ec80a7031e01e40e28645040501be0a5874709aa11c43128eab136e2a3c07680f9010a01bc6838c6915aa378c1438a1f0dce2aa411b424f99b63f9c3c985391ea1085666d8787195504be0a5874709aa341c6a48de3050e17640ed812f024a32220e3c23914f107164158fe702020b5c80c419f81320a8a0bcc2110a46085a036ccdb13320fa46b040318062043400a4031802a02644cc8cdb05460ab4239817909fe2a4454a8ca5006221dc03683e3114d01b607f8e95055900c607f82e107020dfc5b481491da639d41a5818d1c7e20a4036807916ca28e40cf82d107ee00c4372839482f3336c4cc8cab133230442398a471e05026608a8014808b3f9c5d58d0d10ee36c480c838d0235010635c8f22802b05e402080ff1a4a03fc04c8041002a011415181c51c1a329454a8afd04e63e3a0e2c60f0eda00dc5c78ae6813302640bcc01519b1026602280150082042c151817901320fbc1488be482f303fc81240998082134c07f801512b60962028c12702623e5a020c01519b2014400a804501fe010404c84ed04be13f46ad8a95194a064c09d8179010a0a7a0bcc87707c637bc1b24099802a01044c880ff00a202640bc83e300c605b4611814b04be33a40c941799ba22a5454b8ca518f241f4161416d8c1e0f8c1124041813205b439a804100a201141308a9718f220c414f416d842a010607f8051013200540208eab02f101062388dd1081a2a5434b86a3024e32940204051802a014466c40c5948a0be2028c16d0986026400a804500a22a4454a8a9705c2329463c81c500d6031443b825904e62a240e384df08560a5a0e3c0ff1f5d031604c8051152a32940e280ff032600fc54b8c7915222fdc17080150992133c06281790cee1cd44188c0921a103160e280ff032600fc0e38e4119d62a7c0628cd280a3130c04c801500a2093c12f84fe852f0a7c07f80151d2a0f8c031828f8912015a13fc033042d097e43b845908e2))) (q (ReplayFast.packedGroup 6 0xc662283c50679006600480fd0546002407380ff01fa031c00686cf132e00641ed814b02362a546528c83032a225403588430062067e1ed847b09022f044da8c2306ba0cac622411b8012039c07f80fd018e0034367899700320f6c0cf806b10d6346c1af8a7b167222544218dfd191e325447188df136a34c4622832d0235067e00480e701fe03f4063800d0d9e265c00c83db1bfa00c66478c95188600c200cc2a3013605dc00c40c7801203f4063810b0485031e00680c7001203fc08a8022818f031c085800901fa090a063c115018e064e004818181fa0ab2063c0c702db002407e82a3010a03e426a80291eb62cec54a889511323294422819520e63562063c00901fa0ab4004800d0d9e03f4106860d030a0a8c106800901fe0f6c00680fd01ce00a459d88951132210c422884b1a7a1e6c063813f09e20ffc68090ab106904fe07f83db01fa039c257835d094631140c082d7101e00547c340c787b60074435800f04820b5c240824d0396317a04dc60d030a21ac00785830a2e3a82014c0f901da02dc64e82011f850026006809b0052263c00480c70daa08ec1318403027e05b40c98e0d194a2a540cf916910d2303c46f8c95130a116483084e4833f029401041939e060fbc5f2416d801a026c01480c700121b544c7848509cd04fe006809b0052031c00486d504c608ec4c7887709c6296a063d00f001a026c01480090042031c09f8e0d0652329454a80a51a22067a09fc98f18fe2f9412c8c0f0662237c77f402195320082063c09b001200340148cd9201e2b7a010c98f0e4a303a004c1bf027e0a7c0df816d0012031c006814b1bf2064c4f98ca514f6352454a8b39024e2fbc477855b004219242e9424989da072211dc6d5116d072636a898f22e2098c200893b0962344c3c184db20b506fe807800882db00240638029013600340b686d5027e061c0df829f1cb631cc83041bf931e116425e8d6d1e15061e36a898f110e06fc0c3820f19da072461188c3090635b40fe420f931e1d8432188c107460a648a941c98daa263c2f689bf22aa35b20c3c887037e1b540c341bf8daa263c45b8e4e830f061c2588262830f221c4c7860b116e237c740416d806611bc04281971ab604c409389f7194a31b457e82170efa19d413e901a8013031c04d800d0052263c0b686d5090a330430d8b271ada323c64a88df037e061c70a8583001215320dfc6430ec217d415c824482db031c014809b001a04fc0b68329207e06d6276819f831a30a4259847b11c6347c0a1876505e90636583878312c62304576416d827e003404d8029131e0504692876d0bea050c1d18bc08287263c5938755123105064438141184612e44618b070f0505064c78563028237ac6144141960e1e0c7378962827f0294063413d8efa1ccc0e0901e818f003404d8029027a0ab40638079054e31d40a58ca514f62a5459c869917de411421b84c70a9504f680780c681b70a0c144848f04520d6c1bf40c7813600a400686cf1a3e24ec201840100f240fc4c78c231866323c0f7845909fe2a546528c8318ea225442189e680f31b3c4c7803f8eb63a62014c03f013600a40068079018e27d44f98ca5201e2fdc6838afd01b61cd4093877d02620294136866d1bc60a7a03dc07b039104e60a081250bb1036e00686d51336183c7818be50c4640241f781770af221e428085fd0b0a043a063c03f00f2026c014800d032e064c03580850daa30ac0a580a080f300fc04d8029001a01e46528a95018e036c153810b0d62008a06dcff9007d031e006899b17e23c0c09c83ef08de15cc14e407980f2064c0cb814b010a0a9a03cc00d1d2a04e201fc03f194a2bf454a89f31a92026c014800d00f2031c06d814d0e6a049c431877d0bbe00cc2ad40db8c1e019466090091c29031e4cd816d0e6a1df43498033090a323c04cc979192901e604d8029001a266c367820f02160a8c09e84d3029a014683b8cd8807f026c014800d1336065c035803f0daa12146478c9512f2383412c403f813600a40cb806b018e064c01f80790066026409f882913823f0c54b8c7900a21df204cc09b0052065c03580c7006600344cd816d01321cd43be8fe11605031e0068cdb0d9e083c2c08e0d201100a6014814301b6403c0504029818e2bac0a180c7037e036c04d8e0d032e01ac014840b053d031e0df814301b6031c6528a9515fa0a7c032c0330efa04c403240c7837e036c14f81430066031c0938853047604c40da40c7828600cc0c9800d01b62864063819f1f8604c4213877d1cba442457c884510962fdc0c6810e848338cc1ed8a4e833f2a4454a8bf71906067c08741bf814a050a0a3c94f061e2c9a0a1c14301b6403c1534143801a1b3c04d899d01b6050c53d8b39129204f20a1c00d0d9e026c4ce80db0326065c035813d029a0e7c014413d86aa3a6206dc4d5197a036c0a1821f028e00340c9819720fa04f45108ae504820c7c44c81bf1675090626a8739081a13f40988127151e1adc6838c690cda19ac1428f5d12d9087e019846f0819050e0a384d501b61ce4006809b08b6050c4f98ca51a0e31a457e89870262049c136866d0cd60a24142896d12e204f424b87fd1a4624ca0a1c00d01b6116c24284d50136064c0cb8143027a434400b8a0503473f543054147814a036e26a80db028e) (q (ReplayFast.packedGroup 6 0x146003805101fe3492028c007021602144cc8d5300ae336403880fd01f203b400384d10292002406084fb159e2a3c54a8d07191a32946658d1b19a627045068051014635343e381eb068201f4430849302d5028e39e874302be18ea028c3f707f60142038c00709a205240048087189d015e692800680a3001c26880fd01fe03e40768149001201c40708de719a62a3c52b8a791442341c646908708761f1c140873d046d001e0048051000e11c402b84ff152635c40b38f64800f021402880ff1a1a03f400380c9014626d425a84791a020e0c67840a390ee03fc68680e71fce2eac02280a3174e37641af8e9f18450326004816d00af001c0c080518012014404487f308e2065c4fb8ca5149635c44c48a9515fa0c9435380c90d5a07b47b8890711c23ef446e405180a2001c042800907c6051c031814d132221dc611817f0d5a33647028b030efa320449d8eb300ad05fe00382ac829b00240a6816d8d5a2f320a6c147010a3aac00f4147822a032209cc0b914c901f6004807d00e218e429481391449032600382ad00a3029402883770011014604283e3021a018c00f805119b231d44fa82e1181e0dfc5d58ed880a30214086801f02961354028401f92a2089a003c085029a03fc4178085029a03fc66c814d010a03fc6868009010e001c12889991a363a22003c4d508e603e407680090d66021c00f80c918da35c40038219042e052c6a18747041607641438239138228bc5f48d7903a2201c42b8e1e819313545498cf2800f11cc07c80ed00121acc0438c6d1ae236f410b81d9000e2a940b38ca8818f0f8c0318c0f07ae0a3a061c12d15b1021606380fd028e0a8c04280c700121ab46298b3302ce35c424c4085818e039c004801b018603e407687ed03021ab40648e8b010a2a9484780068193002406380e70036030c0c086ad01f203b40388de713822aac042873718ba09ba042c009010a031c073801b0186060435680ff0fda182c44c8e5d0f662ccc0b387331ae22e62063c0c70012022476140c7818e05b4064814d053d05b600487ed019e2a5475e80090b9a3e3a064c0c700121fb475e8e5a818f05fc0b68009018e006c04287ed032e2cd41198a7b10860f6c08b8b3910de130c27680c90982115a0bfc16d018e3c04004416d80121fb463380a50012021c06382a6829b14bc0044085822a021407e8147054502160428ccf028f00243f688991676327406380ed01f242f4070c00900e2334c7dc40c7984a0022061c2790011021687380088063039c018407b89aa25da01fc78312c623047994019882e121a006cf33125623043678c4103fa25ec8164009801203fc00c8cd9001203f407f80190976003403d80850daa08ec61b803f018607a414f40c3931e3aa4785820f1d0209143c1403f801a006403d800901fa0214156803f01fe061c124814b0e6e030c0638c9f159e049c05385ea818f1cdc7458caf063e3972061c4c30391021603d803f001203fc00c800d010a030c0638421028e05343b680e0828f11bc07c8f5b121e2a541cb8c8317dd0386261832e818f00cc7b98ca514f62bf459c8bef0279030e042807b007e006400480fd001a01e415188551151021600c800d00f600fc00480fd01fe030c019808509da10847948b031e821df439385d5065d0216019808501f203b42378131024e371c13f8a1718da32945498afb0eee0ee47ad40c3931e12ec3678c4122e2026e25388b280f7002407e809b053e064c01f800901f203b400684d501862f3489e88451096327c59d8bef0262049c2ad8be904da226411c807b20e619b418a8195138a27da061c4d503261ce401f800901f2003420684fd0262049c5478a9504da341c641866d20962fbc44a8289108a359204dc03f013602be0198f2916062cec7a0877d20962fbc42281311df1026e0b6803e80db18fc4608146807f006400480ff19b2003400480fd01fe006425d806d131e026c01f86d5090a22d204dc98f0136050c59388c315da3f1c12282f51929026e2408fc7031900fe15d803e80db24f400480ff0032336401f809b0066002407f80e7003203f425d8c37001a01b44c78c0b028206d40cf8e8b209a050c1388c3c80db00fc04d8033001203fc006801900da27c4770817f0c1608bc800409b801203fc1ed800d00321214660914a80db116c01fc019001203fc66c800d001203fc07e801909762674367803f1c9601e45838c2110aa182c460889511be3ccc59d8c9518b6327422c891e807f006400480fd01fe12ec006803f160e310201fc06d007e002407e8043054501b600480ff07b600343678019133a12146608c9506861f3c305404390a23d0426a80b71466327468d8e451bc500fe00480ff07b600343678019133a3b8404d860b02ee008e1af851e8033045400c803f0045006600c800901fe031c08a806c8047006400480ff001a031c01186d501c1008e00680c7001203fc00c899510ee3f9c46f80c300463c0c0428033083a3a2c36484ed15da26ca01fc00901fa0a8c6e582ac803304540068019018e002407e80f901da00fc42a8895167602dc4e88c9d054605342688d1b20060edc27e8043047e10bc0574019822a080400c800901fa0a8c156814b08410806063800d022a00fa0dfcdff0ba5046e6478c9511be2f9a01fc6cf132e00fa00cc1150031) (ReplayFast.packedGroup 6 0x154410185d8802b003c07f8009009a27d41708e41194a2a5423784f5099a131c66a89ff14f20184043801513ee35c463680070c2604348678693182e085c07d86df03b207d2005c009001e0184043801510ee03fc02689f505c20dfc1a38381057e27cc6838007133e0f8c744814b0016116422e8465067a0d1417382fd008602cc6c58011098600a41408fe91d6100a600780ff001201344fa82e106fe0e045fb81d903ba0d3c0af8a35040607cc168400b801e001c0048061010e00544cf83e31d1221dc07f804d13ea0b841bf834707020afc6528a9513ee31b427a84c3098e13346c5805f021a010c0c18345175e002c05c80d101b212040cc8029093e34b44df890d12223ccc3228663035e08440ee812b0c76371c1658d5680530024007804d194a2a5427a84c70986052c043801501fe27d4170837f068e27dc63684ad04d225140d781d502ea0844322879b03ba09f40b4880102560fc200ac00f01fe34fa007c00f19b204540078cd902f2003c66c80151b9600a400780071a1a3c1400a8785083900a600a8009011213540148cbd1a3500a6003800f002a29ac085882f00ad0056007800700120fa400a802903163c140858fc1195500a60038029090a0054007899f0da600ac32c80308057003c003899f005212143698375021602641f48fe710562eac5c48343016a233a014c0150296003c1f480070012021c0158737031600cc782877d00522e5a015c007001e267c00a8009010e00ac01883e91fce237c7828a4708b244d2018c007133e002466c88771fce011446f8ae117560882015c007001e267c00a83e9021632ac01584d9113a3f9c5d58e2907a236d4021901907260e640184043801207ec135403181fa039c0048087000e11645e0848b094600c46f18a2d04d231b4899403183b607640e3402b801e336426a80150e8e052c0048087031e27cc683828903ba076c634800f000e1364015885d02be04ac8098f0912d900ae26a87470296341c1448c691a92001c004896f0bbe25c4494852b1a0500a607c8033001e261c66c8b03193a00a48398fc2805300cc004898715ee31a45818a3314361ce426a80f901da021c0038209037a082c4dc823f01c90056003800f105e267c6a9400f805203e400780090fe2022403e9021167632740df400f80520054004802b001e013c018804301fa001c4c78485186e182c605861b0d5d013e7488008801f00a407e80e7002a001c027800f00860022007c48507b60b8c0be8177001e2e9c16b81cb0675013e004802b032200a400a80070062263c05180cf152a013c83040a381fa001c4c780e70012221c5078823186e046c3cc81d311be1b5a018c115005700a407e82ad006200aa04bc1db214d00c6004808705bd00ae01480fd055a00240438dc10012021c01480f9002a221c0158b3b016e32740ca813b1bfe2a3427d8407216100ae01480fd002a039c0038a0f110e0f6c3ad89970012226444a87e30fae18243fd803118463c3c61c89b3003a238c120800f095626d4015826880630f6c07e80e7000e002425a82d51712086c6988d7d006207ec0158f0f001d00a6038802880fb314c0044051821e172c2b040299a4a00540518097005201f46fc8693186e001c242892100a20a82051c1150051025e0148009010e00cc0cb8ca5152a2bf43be8131024e1ccc042c29b0c7500a600a8007005212140428ae8811f1b4c4cb8375124235b46164085805205e203ec00708a501ee3ad8887011d01461ed8c2300a23122014c009010e005463380090052010e26880dc80530024043819714f62ce444a88430fae02440148ca5152a001c16e88470eb6344404740298012021c0cb8a7b1672329454a8899112a02443eb82dd0012021c0cb8ca5152a3ea44fa8b69000e1ff40af802908ca025c5a08ff68053016c0044015801213548a3810b000e0f6c00a8029090a010c61b88230f32068c5328bab032a002c1af80b70d7a3d02021c115008500a6014807a802b01ec07e8043021600240358087022a005203dc043001201ec044808480f700240cb8091194a29ec57e8b39130e04c4093869504aa371200ad1450976001c24283db1b66045c00a860b171220d2021c04300e203f415680090fe211bc03d407197720022021c07d00e203f4156810b07b6039c07e84bb186e208c3cc8bab000e002404380430a9e028c00a904d106a101419e88e705ae1f4c2a380b2802b0f6c61b854f06ba311430582d7175600546da40a382160f6c26a800708b22f0427e860b06ba2a545d58ca51b6a04ec0ca407180e201f40858085032e29ec59c8007090a0f6c44a8a6500160d7c8bc4085821601c485d8007090a04e4042409180121f8c633407d89aa01f463b80070052121407680e7021a042c1ed8b1314ca0d7c042908d02ee024416c82d50a9e00746da813f1ca102461ed833d1ffe3112042c3db001201ac6f383450686129416c8bab226d00a607c84d50012021c85d80291676225442284a520e632ca03ec10d055a01c600480871a7d01468ab8daa800f001c02882af00e203fc03e8db680a30294028407d800e00240438089003601c409a829e80e3021466c811500a3001c02882a280af3434744405180a20024044809080a3001c06f8008800f001c00480510112143479f4051800e021402880cb1a49)))) (q (q (ReplayFast.packedGroup 6 0x3ddc0a88052825f156401885d7023a1292085c0f9008a14fc2a081011116297a024c0ad00fa042c038804905ae1e9407684450911042e056807d008603e408583710cbd04ae17e807d0255008e027807d1dc203bc61b88230102008c3cc412b8a760022094c4d501a500e6056807d016e116406c8473000e39f41a183450f62088c01c81c481ab03cc06a404b82a21772023c23119a2012c039804680972b544f6804a8247076c220411f843e018208cc11917bd046e4b883b70f86340a08bc1a104522f7a089c7f901f203740214007800e103a088c0070f45042e003838a81ff001c4d740fd800e057207dc007136103e60038ea481ef001c52e40f5800e17ba077c007193503b6003890081cf001c8a140e5800e2ed2070c00703c9037e0038d9c81bb001c76740d9800e0ac2069c007055103460038122819f001c1f340cb800e0f72055c007015502b600380ac8193001c0d440c1800e067205fc007022102e60038614816f001c31340b5800e1842059c0070c55028e003888c8133001c30b4095800e069a048c007035502260038c46810f001c5fa4081800e2dea03ec00707c101d600383ec80e3001c47a4069800e0592032c007185d018600382aa80bf001c1f2405b800e0faa02cc00711ed015e0038d9680ab001c5c3404f800e05c2026c00719cd012e003815a8093001c0b14045800e047a021c007035900f60a286a90acd00c6040807517bd00ae0038ea502262dec7194027800e0a9200fc0071161006e08a800f821a002e00389a08013001c056833f05b2078a003c00700160a7c052800e800f002400d804d194a2a547fc8009003601346528a9501fe009c0078007003e13ec26280f6803f0024030801b8056006c013800f0012199c66c401b804e003c0198009010e002c00d80e7032e329453d8afd167200ac66c8e2100621df425d8131024e30dc00f8253094a1a9200fc727003e001c0078009001600ac4c785f50bda406c1d187830cca2f044be86d6804f009c0fc8009004e013453d8b39194a2a544fa82e1003e003c0438007022a015456f4027803e002c276800f0066001c01e80310056263c25d8fef0efa1c9c61b8963181624dc013403d803e002c276800f0012006c1ed8031022a045c8b8886e803f007c0078009009a329454a8afd00c9007e015801f201e073400f80af001d007e007803100660024043800b0036007c08b89f7194a00f46368d71152a2bf43bc877d0262049c39a87311b8a3664553827f042632a4232831080630af4007402b822a003a00fc00b0012006c0738196801f002c153800b0546003c004804d194a2a5400581351ff2006a007c00b054e007c007846f001202240b740278aae26ca00fc00b0545003e00582a70016001c004800f133e354c00f8059004d007e003800f133e354c004800b003604cc02c80070016091c5be8629186d003e00582a30012002c00d80e7001e04cc086801f01de0372007c009010e065c53d8b39194a2a546d6805b01221324232800e804f0024005801b000e04a200fc007133a0f6c0058009009201a4888400f8ef20954675400b801e03fc692800a802b2f3c48c8c950dae21a433f895717ad002e0058007002a00ac7d38031003e010c01380a50015010e007802b01fe00240448197194a2a544fb8c6d13ea0b84005803308de13d426381ba804f37340218c2309d2120c013404390ee261449d89390d82098a018c00f01fe00240448d3e8057002c08a80070056121400a83e3001e018c6078827175600b2015c00f00160054003845b0053045456f4015801e002400a80890fe208ca00ac0150016029400384850056007c4c7861b1a56009c32184e911c624e45e79150804f001c4c7861b1a56190c49c81ef117e230c6058c231899007e08a800b801e03fc692801f055a001c0058029004e00c4007801f00861164047404380120224330403183be003a013c027000e007c369800b133a184c84e80270c26003c01480ff001202240cb8ca5152a001c00f86d30016267426a84f508b2381a013c00f004e00a6003801f0da6002c2428029011e00ae00782fb001100a64ce809916fd007e003800b133a003c0048087009a27d44fb8ca514f60b845258a951672007c23784f5098613540148bc701a637344c284a7122d00a607f80090fe20fd41bf832511260d1c70b402781fe01c200fc009001e01346528a9513e6341c4fa82e1001603fc0038027002a2b7c1f18063003e13543a3814b09ea0a1c22c80290916124c202809506f100a626a8009001e01344f98d0702961d1c1438de3040e07740ed8ca5152a2c644fb8d7113ea2fdc04380ff000e124409783fd163e14ac50f86e7046e18ec092814503e61fd42b340278012003c0268ca5152a27dc6b889f31a0e27d45138087001603fc003801515be007c26a8de30e8e052c27a8b1903b607640ee820703fe0a1c783893f017a05cc05f804b004e0b3c56d852b0fe900560048061001d002e0bc800f01fe001c004808700c201344fa89f313ee32941708d071ae22a54005814909a239d467a8b190922117423780f5040e1aa434e82890dd60a02005c00b001e03fc004804d13ea0b846528a9513ee31b44f98d49010e11bc720823109ea131c26690b119aa37fc4ff8015042a05140868e79042208640ec81dd04fa) (q (ReplayFast.packedGroup 6 0xdc0264047806611bc02382e905d60c5c189827f043236640db8fa303722e940798378808f011c1db40378006000404b84d308de13f45478c690142012401b80dd003602d439c80af1086303c4138539122a180443f87710c7a0692057c0a1009200dc06e801b1336025c26980b512e2234452f8827031204046078539122a397a050c097000201b405e8026812f0004024801b022201b407380a080db0004057800280570294000c0490006006c06984d50056000406c846f1eb6022c5488a8f15262a541708d0718d231b45258c8318a6002c03685a9020e079c769809701861b3204bc1071da6000c3f587df012e2fa439f8ad8812f000c3ef87eb013a00c404b896f10b22fa41188bde812f1f7c3f586e51652307c041406d80be2fc2000c02b0036012406984d5133a000c00f80f70fe211bc7ad808b21f2273c5498a9510862114425804f0016032c6368a4b19060c9c1928bef05ce1e441b28db514761284278842b15e200040ec90a105a500ae015801b0092034c4ce800309aa03647ad8a8f18d21b3c05c809711a201b41b7897080db02e442188531fc60324453402b80360124005806d020e034c4ce800309aa03647ad8a9519062a4c6368a8f18d2341c54882e108de1b3c05c81111b7e00ac448884510962c2c5f4812d02c227bc3c48dc50e4e077407e866b01f100ae00d804901a6000c26a80d91eb62a44170800b00da041c088838106fe39046df8a8f18d2341c513846f0fb20c4c04b88d101fa1d1439f8123005503f6083837f000639041188dbf12e23c1c4b6884519a21254870406d803601244ce80d90006025c07e8e55164e01b422484b7090d03f64ce86cf1d3103e610b807301f9025e367899d14be3a82024c049012e029402640978006012408f80a50091023605180968093002c069808d009203e406c80030fe6041c79e8a9105c2327408c8471152626240b08b5d0036022c3598469121204b4895404989aa000c04687f30036012423880f9020e1a9c5488a8f152632741708c6913122d7407f87471d82058408c811b10ae030c5f4411b80061a9c5478c6915220b8408384d50fed04661628be3024229fa07fc05f12a23a2207cc04901f10236069801b009202cc4a88097000613543538a91151e0b846838c8d18d2023408380ff10c61d1c0ac8d451d5903fe024801b12a2027e5f280c90036096204bc05f1d7d023600d805b1e063afc431874702b23ddc4b783b5127e3bb4402808c8093034c1328002805b0fe449940038006013400180a501a5000e001801b013e03fc024899b0096025c001801b013e01244cd804b02b21d1c43180ff09ba00b40058033081a1df42328b0315ee28cc4e88c690f8e399c08d402d8006006c04f80491336012c0ac874710c603fc26e8ded198a099c547834d1a0e323463480310f8e24fc1db875d1c6e076c49987c30059012e03a81188093000c07f8049012e012c04f80750006006c04c822512a21ab46ca89868097012400180ff0096025e00d8f6b01b1012e04f801b00950126001809f09ba006c6798a9718f201243598097130e002a04bc6b309ba33cc5498c6d08e601d47b48d73012e046604c8224812f13746798a8f18d2323468388630e8e05643e38ec1006202741db81db1f15012600184dd19e62a5c63c80491daa002a024c09f003635cc07f8107013e000c26e8cf3151e31a46468d0715220b8403a801b17ca218c3a381590f8e1d747608031013a0edc0ed838100920b3c04b40ff813e03e600d8cd8817b214c39c80e72212112c47d8136813f4504001409d829e3dd2004c0ad019e0cfc16b80dd0012014e021853b01f101261db83b505ee201404e40459562285a018c153115900b617b8a4116c1000e00180310099000e01880610092006c001803300a601f40318c0f104e2eac022802c80a7006c0248cd8809702b412c40498062013400187390062135402480e7006631ec3be404989aa0bb46798060808b11642064031814a000e03e801b000602cc0fb402b820e02f40b0864915b20d4453c40038006252459d8c9d025213ea011c1250095000e011812900fa013c005810709f62a4454a8a2705c2320c1c0837f178a226444a87a1068e210c42580ff1b6a340406987911476002c083837f070213c424590e1000608a4168825d03660362011c01b19b2034c022801b00462144015899d01ee04a43a384fb195a2a3c634804912e225bc00588d1013e116422e8465192a1a4c018402b8036008c0698747009200aa018c7d70fc600c446d8b4314e624bc53e40318fae1f8c428874700a601f429481dd0062122c115892f106a0a14252806b145e35e455883410abe055408c403183ba14a40298ceb14f21924018811d0bae2b3c50d8a330426095c142410b8a521a740ee89e2813f1d1c42884f9151e2a4c54a8d4918d231b4641897112de1d1c4288053111e1d1c42887e30fae04bc2d4809f02aa042c7b4821703ba2ca2085c66b0aaa1bb42eb402b8036008c4ce812900fa02dc0568039000e39f427c8527106a2a3c2018d49186e177c085813b0085008e05c802b0045011600d8045009312dc16a8057010201f41454045808a04a402480d90fda214423990f8809301144288129016e00e406c84f90092435a022c0b901b2202c05680ef01f201140954053824a) (ReplayFast.packedGroup 6 0xb3c4848f070d3e1aac0968748804b00040028017001204344c984d119e62a441708107070239d406a8a9318da11cc00380031c3a3c6451d80490d260192009c8430fc2038c0098011004a0374037810e8013001c00b800d000a043400080ad019e009c06e80b90eb6000c42180090ff224dc49c8108804f000405c80031086014c75140098002033c05680b90eb6000c4218009004e1e1c0c281130b01009e0008bd713061f3c18680df11e5003600284d10019005e0008005000e02e43ad80031086013c04485ff101602b429b8539021a021c35d8993004d001e0028003000e041c423885508e613fc405812d15222a3c5498a9505c22fdc6838c6d19060e04864826f051a2a8452c816115b207743a18dbd01b6005c2e781e0800f000c42a801f021a001c056860b00332eac076400d8fda0a52003c80b000b002c0008003021a001c002807908de1fc4045800d109e134400c869300aa118408384f6803300044cb8064801b0004086800501721d6c4cb80031086013c2ff8065182e30c42cf858f12162082002c001000e04344cb800310aa00b4083812d000a1b3c05b8789001a2c3400c8046805b000c42a8007021a00b400086cf132e000c4218047061e026c5b7402d800e000c237884d108e1fc4096802d000b11bc3f8808b007a21344238855000a2fdc237808b007a00fc01c8a93156a13d450d8a51098e1334020809315b101065f482c714f100b6096808b007a040c078825b1b8e084450b8a4d15620c9c82b802c807f022c5258d71064e415c01c80f100590016045846f14922a445568325064e13d482b802d099a2b6400280c4807b16a4022803c805b02ec3de82c8800f000408689970006210c003875b005a019460b865112722f5c125890b04e900b6000810d000e02e43ad89970006210c027807d00f617fc2718c231782019460b89390b4244140408344800f04340018855108e213401f802d000d00e682b80bb00a1001e000800310aa01f44cb88430d9e02dc00380411a3e1e2411184e3001a12741e8402d805a0b845fb806d11322cec64e84fb053600e43c8406d8002041c01682e106fe058409687e31c761e444518b491b8a296414d869d03ba1d0c5478d0713b6036c46c815107f64382016ca9116620a6c44c87e30f21000e0008003005a0086005810d004100b601680d880ab0004074402d8caa034c000802d0166003c02c4047800202dc3678997164e3cd2016c5f1001600b46eb4039820e0dfc24683810f1a0b340f990b1019a3db2016c0010006003c22c8039005a023a01cc001000600e403c402d88ca11740008003001e00fc083889516622cec5978b3305c232746a4837f09f60a6c24684c321622d3403d8a55025a058431d802d0e86236466b878f06b500fe000804708f62f0414984e3127600fa023c01f00aa182a016c7430215007e00082d705b20b540388c0b1519000e069806d008e1fcc238801f005a016c02f80d90d66002c04584d1000501b60698001003e003c4c980c900160364239806d0106023402d84d1020e13d45488a8f05c2323412c8159047a3472041c06d17f20362036c01f00ea17c403e40499d8e005c5ef82d103b22c2200fc00b0002012408689928007041c00184f515222a3c5498c9d05c23234636801f0232085c13d8a7080930004007802d01661e02023c001001e00b40598058805b03642398dd6804f0c7406b819a804700046b0400388de041c27a8a91151e2a4c1708d071496007c769808b013a00c40018de4803f06c404140038fd61f7c4de40018002007c01340018002008c39a8003005700cc19a402381a6007e00080490006006c26a8747003e00ac07b80e70046218c42b885d0222025c6858a91151e2a5c6348c79024e261c05d86a115b22d9459f8b4b17d23fb445c83f70059008e023801f00021d1c26a806d0142342c5478a971a9231a463c802312de049c4c386a10c7608d47ae806d0002007c6858a9718f2049c05089870d4218ec50884d5151e31a45418d0700561d1c104828502aa10fa050c06d0056007c00080490006039c3a384d500360444051815901c2149c2ef8acf1466274464e87c7047a055c7e78faa80db00ac00f80010092039c3a384d5003601b404bcc7b1ded01b608880a302b2038429385df159e35245198af70f8e19b43be4047814a007a015c45b003f036400d804900021d1c26a8003003e02cc01581591eb62a3c6838c8d18d23a1c43187c7076a0edc4b8896f01d6125c0ee8805227224cc54d8b428057017c3ed401f8006000426a88510831000600f8027008e134c024801f01ee0004015800300361ce4036885910be025c5488a8f152e31a463c89870d2a1a840938dc513b2324c4eb80bb0c922d8459e8b430fd60b147f68aff117200b60168c58812f37b4023406d80021ce402384d30006012400f80f70056006c6f68a8f152e04c40938c8d18d231e44b8896f130e1a5456c8b65169644e41d883491ead011e0018049003e00ac000801b006e03d4013401f800200ac0248003003611bc045803300da134c10f911b09fa32bc00f8a91151e2a4c398872b05c232346368a4b1ae208641168131014a109c19183270fbe2e04023406d8092006c03680378132017c43c89fc803f266c00f402b8092006c050802b0daa02ac615402b8056))) (q (q (ReplayFast.packedGroup 5 0x121a009c02b0005003e0098002800f000400180170e661cb40058033000e006c052800f028237cc18087a1112a13440988ded15222a3c1708d07000a03541c0837b020a0e9467090a8802f000c000800b0066001c00d80a5001e05046ca877c801f000c000898f0e6e44244218855108e1ed469e879b001e11ec5e084811852138c632400f8006000403e898f015a0d0c0a18d011756230c6148799184624dc8b7400b800600cc44c8e5d167604c40938733193a0212003c00f160632746f68001000600140078afd190622543eb87e3000e006c05286090ff600044c7800b0ece1d8432188c107460a646a8400f80061f5c3f180070036001405280330efa04c409387270e66371452186490ff6002c2688e21001e0d3459d89d1193a42541d88fa902a60bda005c001131e221c676806702f6138c45f88211aa1001e00180330e6e0c0c2f98e5c800b006c66c8007001600140688019002e007c065801c803f1344753401d800202d444380ef01ca00ec00e401980ee001a005c01b19b20004003846f000a03440058017016a00645818c9d09fa418426180cb110e03bc00e80e480330004001800b002e02d400d800700661df43938c371e1617b42618f5b152a320c5f7813d1046013c3918798802f000c00380139fde0c0a005c0030002006c003846f0066446c7f784c306061df4393832e8013000c01980730151001e001801b0066001c268800908e633646798caf0262049c54a873315b2440a004c001000e006c067898f0012001406884bb001602b405a804301ba01a416b87f9068a3114017847b06e6244c0f7400b8002000c004801b000e263c0258c370066002c6ca800f80062124427877d0262049c3998ad91b8a08142528aa711321f2c5cc400b8002000c785898f009613440199109112a1c9c3998b3b167217b464e8c7909fa3ea40e0845908ca29e424584ef07fe238c0e140098036001c66c80030e6e0c2a003c01b003e001425d8823186e015c3cc80810031001615b800381a603640058001000a02cc0078059002600244cc8003002e027c083846f09a213d454882e11da62a4c5258c6d0fe6022c366812d000d005e00080050041000e0008009020e004c00280b3001e016423784d109ea2a441708ed3151e341c001886102b208c472083811ba63c1c16281db0ba22fa408b82808027000400280b31332000c421800d80be229a004c001000a02cc4cc805b0045001606c80d3000a002a003c07f21210016002821d0002001c05c875b000a000c2398017109213446798a91151e2a4c1708bf71a0e26240068009020e03541bf8381074a004c0128be3059a) (ReplayFast.packedGroup 4 0x7400181dd002211bc00784d1071209fa00ac003024e04c400a8dc4803b01ac0458258802b00442378005001e134400a40198006004439b800f002f1344058401589ea00545478d070061005627a8a9105c203541188cd28023000400380750022026443a40118022000400180070146004e08a805880230004001800f02b2001c03a80fb000a13444ca8115026202940938e0900c6373400b801508b211ec5e08c2909160e8c44e8c0f002623043d984a3006a024404a833f04d20b9c0d781d5002200641a58125075e29a45368bf7159a28c408781f11db602ea00cc003006626ec6e38ca7145900560018001132a005200bc003024e04c40ac800501e604140538dc70f8e28bc6bc85d90a5a2792007c0030002001c4ca800f003600dc39b8dcd10ee004c26180b0802700040018985136624e44ab876f0cfe3242007c0010006001c01480048017241c5a58f38800f001c2398cb70006002c00387ef0fda029418181ed01c61fec0078df31f99003e00080b5015a013c443808703ae02fa003c0071fde000c003800b0fca00cc0078df30279003e00180010016001c0098733006607046ac87fb0e4e1fc400780b5000a006c4c780a5009e221c67686010bfe075c29b80bf02f622fc0a183a30f06239449c826910fe190c0e7902d11c6)) (q (ReplayFast.packedGroup 3 0x184000804d00070294001400180060014003800f08e600447d38013001a3cf45488a9305c231b400480150e66002c00080031f3a08c406a89c0800300043938c7f01322f9412c8c0f01821c8a005c00300020054399800f0022003479e8a9718f22a4c4c48a4b18da11cc01987f303da002a00ac0030022005c006c0030002001c0098c7f013200447d3800c8027000c02e800e8023000400180070022026400940118006003c23983031606327400d90610002001c43b8075001e00140318c23018d003e00080110e4e001c00c8c7f001e265400d8dcd17ae26cc49d84ef08863b42008c003003200440038115002a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700175 : (runProg 6 (evenMask 217) (s700175,get4 s700175 0) p700175).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2314 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  intro h16 h24 h30 h32 h40 h46 h64 h80 h116 h118
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u96 := (R u32 Z1606 32)
  have u41 := Z2083
  have u105 := Z2084
  have u110 := (R u46 Z2329 46)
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
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u49 Z2694 49),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z569,Z3415,Z569,Z569⟩,(R u89 Z1273 89),Z2028⟩,⟨⟨Z156,Z2830,Z156,Z156⟩,⟨(R Z745 u16 16),Z3572,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1435,(R u105 Z2198 105)⟩,⟨⟨Z264,(R Z3074 u64 64),Z264,Z264⟩,⟨Z970,Z3763,Z970,Z970⟩,Z1712,(R u46 Z2331 46)⟩,⟨⟨Z347,Z3256,Z347,Z347⟩,⟨(R (R (R Z1121 u24 24) u30 30) u54 54),Z3898,(R (R (R Z1121 u24 24) u30 30) u54 54),(R (R (R Z1121 u24 24) u30 30) u54 54)⟩,(R Z1869 u116 116),(R u80 Z2470 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u118 Z2768 118),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u80 Z609 80),Z3446,(R u80 Z609 80),(R u80 Z609 80)⟩,(R u89 Z1321 89),Z2071⟩,⟨⟨Z180,(R u118 Z2880 118),Z180,Z180⟩,⟨(R u80 Z805 80),Z3639,(R u80 Z805 80),(R u80 Z805 80)⟩,(R u89 Z1484 89),Z2234⟩,⟨⟨Z286,(R Z3104 u116 116),Z286,Z286⟩,⟨(R Z1010 u24 24),Z3803,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R Z1761 u97 97),(R u46 Z2351 46)⟩,⟨⟨(R u80 Z388 80),Z3307,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1160,Z1912,(R u49 Z2526 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u118 Z2785 118),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z652,Z3501,Z652,Z652⟩,Z1366,(R u105 Z2106 105)⟩,⟨⟨(R u1 Z201 1),Z2984,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z894,Z3675,Z894,Z894⟩,(R Z1552 u96 96),Z2259⟩,⟨⟨Z304,Z3141,Z304,Z304⟩,⟨(R Z1039 u116 116),Z3849,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1801,Z2399⟩,⟨⟨(R Z484 u9 9),Z3327,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1183,Z1963,(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2806,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u80 Z699 80),Z3531,(R u80 Z699 80),(R u80 Z699 80)⟩,Z1402,(R u105 Z2153 105)⟩,⟨⟨(R u65 Z238 65),Z3031,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z932 u81 81),Z3724,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1593,(R u46 (R u41 Z2277 41) 46)⟩,⟨⟨Z328,(R u118 Z3202 118),Z328,Z328⟩,⟨Z1072,Z3869,Z1072,Z1072⟩,(R Z1841 u40 40),Z2422⟩,⟨⟨Z521,Z3359,Z521,Z521⟩,Z1233,Z2003,Z2639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z2705 u54 54),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z579,Z3422,Z579,Z579⟩,(R u25 Z1290 25),Z2059⟩,⟨⟨Z160,Z2834,Z160,Z160⟩,⟨(R Z749 u16 16),Z3611,(R Z749 u16 16),(R Z749 u16 16)⟩,(R Z1443 u96 96),(R u105 Z2208 105)⟩,⟨⟨Z268,(R Z3078 u64 64),Z268,Z268⟩,⟨Z981,Z3769,Z981,Z981⟩,(R Z1734 u33 33),(R u46 Z2338 46)⟩,⟨⟨Z353,Z3261,Z353,Z353⟩,⟨Z1126,Z3907,Z1126,Z1126⟩,Z1874,(R Z2482 u110 110)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u118 Z2772 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z620,Z3460,Z620,Z620⟩,Z1340,Z2075⟩,⟨⟨Z184,Z2946,Z184,Z184⟩,⟨(R u80 Z812 80),Z3649,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u89 Z1491 89),Z2238⟩,⟨⟨Z290,Z3109,Z290,Z290⟩,⟨Z1016,Z3821,Z1016,Z1016⟩,Z1770,Z2384⟩,⟨⟨(R u80 Z396 80),(R Z3315 u96 96),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1166,Z1924,(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2791,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z660,Z3509,Z660,Z660⟩,(R u89 Z1371 89),(R u41 Z2121 41)⟩,⟨⟨(R u1 Z211 1),Z2988,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z899,Z3682,Z899,Z899⟩,(R u32 Z1557 32),Z2263⟩,⟨⟨Z308,(R Z3152 u121 121),Z308,Z308⟩,⟨Z1044,Z3855,Z1044,Z1044⟩,(R Z1813 u97 97),Z2403⟩,⟨⟨Z501,Z3332,Z501,Z501⟩,Z1187,Z1977,(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z139,Z2815,Z139,Z139⟩,⟨(R Z722 u110 110),Z3538,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1408,(R u41 Z2172 41)⟩,⟨⟨Z249,Z3035,Z249,Z249⟩,⟨Z941,Z3745,Z941,Z941⟩,Z1597,(R u41 Z2287 41)⟩,⟨⟨Z332,Z3231,Z332,Z332⟩,⟨Z1083,Z3874,Z1083,Z1083⟩,Z1845,Z2426⟩,⟨⟨Z531,Z3380,Z531,Z531⟩,Z1240,Z2014,Z2643⟩⟩⟩,⟨⟨⟨⟨Z35,(R u118 (R u113 Z2714 113) 118),Z35,Z35⟩,⟨(R Z586 u16 16),Z3430,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1297 25),Z2063⟩,⟨⟨Z172,(R (R (R Z2862 u24 24) u54 54) u64 64),Z172,Z172⟩,⟨(R u80 Z754 80),Z3615,(R u80 Z754 80),(R u80 Z754 80)⟩,(R u25 Z1460 25),Z2221⟩,⟨⟨Z275,Z3088,Z275,Z275⟩,⟨Z992,Z3776,Z992,Z992⟩,Z1750,(R u46 Z2342 46)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3292,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u118 Z1131 118),Z3911,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R Z1896 u33 33),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u118 Z2776 118),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z634,Z3465,Z634,Z634⟩,(R u25 Z1344 25),Z2080⟩,⟨⟨Z188,Z2961,Z188,Z188⟩,⟨(R u80 Z821 80),Z3656,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1535,Z2242⟩,⟨⟨Z294,Z3121,Z294,Z294⟩,⟨Z1021,Z3827,Z1021,Z1021⟩,Z1775,Z2388⟩,⟨⟨Z470,Z3319,Z470,Z470⟩,(R Z1170 u24 24),(R (R Z1947 u40 40) u54 54),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2795,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z670 u73 73),Z3515,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1381 89),(R u41 Z2125 41)⟩,⟨⟨(R u65 Z221 65),Z2999,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z907 u17 17),Z3697,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u32 Z1561 32),Z2267⟩,⟨⟨Z315,Z3158,Z315,Z315⟩,⟨Z1051,Z3860,Z1051,Z1051⟩,Z1820,Z2411⟩,⟨⟨(R Z506 u73 73),Z3339,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1196,Z1994,(R u113 Z2617 113)⟩⟩,⟨⟨⟨Z148,Z2819,Z148,Z148⟩,⟨Z737,Z3553,Z737,Z737⟩,(R u32 Z1412 32),(R u41 Z2181 41)⟩,⟨⟨Z256,(R Z3048 u121 121),Z256,Z256⟩,⟨Z953,Z3753,Z953,Z953⟩,(R Z1602 u96 96),(R u41 Z2295 41)⟩,⟨⟨Z336,(R Z3236 u64 64),Z336,Z336⟩,⟨(R Z1093 u81 81),Z3880,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1853,Z2431⟩,⟨⟨Z555,Z3390,Z555,Z555⟩,(R Z1249 u96 96),Z2019,Z2647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u113 Z2726 113),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z591 u16 16),Z3437,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1316 89),Z2067⟩,⟨⟨Z176,(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),Z176,Z176⟩,⟨(R u80 Z760 80),Z3619,(R u80 Z760 80),(R u80 Z760 80)⟩,(R Z1471 u30 30),Z2230⟩,⟨⟨Z282,(R Z3100 u116 116),Z282,Z282⟩,⟨Z1003,Z3794,Z1003,Z1003⟩,Z1754,(R u46 Z2346 46)⟩,⟨⟨(R u80 Z381 80),Z3298,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u118 Z1139 118),Z1901,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u118 Z2780 118),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z644 u9 9),Z3495,(R Z644 u9 9),(R Z644 u9 9)⟩,(R u25 Z1354 25),(R u41 Z2090 41)⟩,⟨⟨Z194,(R Z2969 u57 57),Z194,Z194⟩,⟨(R (R u80 Z827 80) u96 96),Z3666,(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,Z1545,Z2254⟩,⟨⟨Z299,Z3134,Z299,Z299⟩,⟨Z1032,Z3831,Z1032,Z1032⟩,Z1797,Z2392⟩,⟨⟨Z475,Z3323,Z475,Z475⟩,Z1175,(R u118 Z1956 118),(R u49 Z2578 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2802,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u46 Z680 46),Z3525,(R u46 Z680 46),(R u46 Z680 46)⟩,Z1394,(R u105 Z2146 105)⟩,⟨⟨(R u65 Z231 65),(R Z3021 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z922,Z3704,Z922,Z922⟩,Z1568,Z2272⟩,⟨⟨Z320,Z3191,Z320,Z320⟩,⟨(R Z1067 u17 17),Z3864,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1828,Z2415⟩,⟨⟨Z517,Z3345,Z517,Z517⟩,Z1200,(R Z1999 u40 40),Z2635⟩⟩,⟨⟨⟨Z152,Z2823,Z152,Z152⟩,⟨Z741,Z3560,Z741,Z741⟩,Z1428,(R u41 Z2185 41)⟩,⟨⟨Z260,Z3060,Z260,Z260⟩,⟨(R Z962 u17 17),Z3759,(R Z962 u17 17),(R Z962 u17 17)⟩,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R u105 Z2319 105)⟩,⟨⟨Z343,Z3248,Z343,Z343⟩,⟨(R (R Z1116 u24 24) u30 30),Z3886,(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R Z1865 u116 116),Z2435⟩,⟨⟨(R Z564 u73 73),Z3395,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u25 Z1257 25),Z2024,Z2652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2698 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z573,Z3417,Z573,Z573⟩,(R u89 Z1277 89),Z2029⟩,⟨⟨Z157,Z2831,Z157,Z157⟩,⟨(R Z746 u16 16),Z3581,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1436,(R u105 Z2199 105)⟩,⟨⟨Z265,(R Z3075 u64 64),Z265,Z265⟩,⟨Z971,Z3764,Z971,Z971⟩,Z1723,(R u46 Z2332 46)⟩,⟨⟨Z348,Z3258,Z348,Z348⟩,⟨Z1123,Z3901,Z1123,Z1123⟩,(R Z1870 u116 116),(R u80 Z2471 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u118 Z2769 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u80 Z610 80),Z3447,(R u80 Z610 80),(R u80 Z610 80)⟩,(R u89 Z1322 89),Z2072⟩,⟨⟨Z181,(R u118 Z2881 118),Z181,Z181⟩,⟨(R u80 Z807 80),Z3641,(R u80 Z807 80),(R u80 Z807 80)⟩,(R u89 Z1485 89),Z2235⟩,⟨⟨Z287,Z3105,Z287,Z287⟩,⟨(R Z1011 u24 24),Z3806,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R Z1762 u97 97),(R u46 Z2352 46)⟩,⟨⟨(R u80 Z390 80),(R Z3312 u96 96),(R u80 Z390 80),(R u80 Z390 80)⟩,Z1161,(R Z1918 u97 97),(R u49 Z2531 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2787,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z653,Z3503,Z653,Z653⟩,(R u89 Z1368 89),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u1 Z205 1),Z2985,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z895,Z3677,Z895,Z895⟩,Z1553,Z2260⟩,⟨⟨Z305,Z3145,Z305,Z305⟩,⟨(R Z1040 u116 116),Z3852,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1808,Z2400⟩,⟨⟨Z496,Z3328,Z496,Z496⟩,Z1184,(R u118 Z1966 118),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2807,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z700 80),Z3533,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u32 Z1405 32),(R Z2169 u110 110)⟩,⟨⟨(R u65 Z239 65),Z3032,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z933 u81 81),Z3726,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1594,(R u46 (R u41 Z2281 41) 46)⟩,⟨⟨Z329,(R Z3207 u110 110),Z329,Z329⟩,⟨Z1076,Z3870,Z1076,Z1076⟩,Z1842,Z2423⟩,⟨⟨Z522,Z3363,Z522,Z522⟩,Z1234,Z2004,Z2640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u118 (R u113 Z2708 113) 118),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z580,Z3424,Z580,Z580⟩,(R u25 Z1291 25),Z2060⟩,⟨⟨Z161,Z2835,Z161,Z161⟩,⟨(R u80 Z751 80),Z3612,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1447,(R u105 Z2210 105)⟩,⟨⟨Z269,Z3081,Z269,Z269⟩,⟨(R Z986 u81 81),Z3771,(R Z986 u81 81),(R Z986 u81 81)⟩,(R Z1736 u33 33),(R u46 Z2339 46)⟩,⟨⟨Z354,Z3262,Z354,Z354⟩,⟨Z1127,Z3908,Z1127,Z1127⟩,Z1875,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u118 Z2773 118),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z621,Z3462,Z621,Z621⟩,Z1341,Z2076⟩,⟨⟨Z185,Z2957,Z185,Z185⟩,⟨(R u80 Z814 80),Z3651,(R u80 Z814 80),(R u80 Z814 80)⟩,(R u89 Z1492 89),Z2239⟩,⟨⟨Z291,Z3114,Z291,Z291⟩,⟨Z1017,Z3822,Z1017,Z1017⟩,Z1771,Z2385⟩,⟨⟨(R u80 Z397 80),(R Z3316 u96 96),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1167,(R u46 Z1929 46),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2792,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z665 u73 73),Z3510,(R Z665 u73 73),(R Z665 u73 73)⟩,(R u89 Z1378 89),(R u46 (R u41 Z2122 41) 46)⟩,⟨⟨(R u1 Z212 1),Z2991,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z900,Z3684,Z900,Z900⟩,(R u32 Z1558 32),Z2264⟩,⟨⟨Z309,(R Z3153 u121 121),Z309,Z309⟩,⟨Z1045,Z3856,Z1045,Z1045⟩,(R Z1815 u97 97),Z2405⟩,⟨⟨Z502,Z3333,Z502,Z502⟩,Z1192,Z1989,(R u113 Z2614 113)⟩⟩,⟨⟨⟨Z141,Z2816,Z141,Z141⟩,⟨Z724,Z3540,Z724,Z724⟩,Z1409,(R u41 Z2173 41)⟩,⟨⟨Z250,Z3042,Z250,Z250⟩,⟨Z942,Z3746,Z942,Z942⟩,Z1598,(R u41 Z2289 41)⟩,⟨⟨Z333,(R Z3232 u64 64),Z333,Z333⟩,⟨Z1084,Z3875,Z1084,Z1084⟩,Z1846,Z2427⟩,⟨⟨(R Z536 u9 9),Z3384,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1243,Z2015,Z2644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u113 Z2719 113),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z587 u16 16),Z3433,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1298 25),Z2064⟩,⟨⟨Z173,(R (R (R Z2863 u24 24) u40 40) u54 54),Z173,Z173⟩,⟨(R u80 Z755 80),Z3616,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u25 Z1464 25),Z2223⟩,⟨⟨Z276,Z3094,Z276,Z276⟩,⟨Z993,Z3778,Z993,Z993⟩,Z1751,(R u46 Z2343 46)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3293,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u118 Z1134 118),Z3914,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R Z1897 u33 33),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u118 Z2777 118),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z639 u9 9),Z3467,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u25 Z1345 25),Z2082⟩,⟨⟨Z189,Z2962,Z189,Z189⟩,⟨(R (R u80 Z824 80) u96 96),Z3658,(R (R u80 Z824 80) u96 96),(R (R u80 Z824 80) u96 96)⟩,Z1536,Z2243⟩,⟨⟨Z295,(R Z3130 u57 57),Z295,Z295⟩,⟨Z1023,Z3828,Z1023,Z1023⟩,(R Z1789 u33 33),Z2389⟩,⟨⟨Z471,Z3320,Z471,Z471⟩,(R Z1171 u24 24),Z1951,Z2575⟩⟩,⟨⟨⟨Z113,Z2796,Z113,Z113⟩,⟨Z671,Z3521,Z671,Z671⟩,(R u89 Z1382 89),(R u41 Z2126 41)⟩,⟨⟨(R u65 Z225 65),Z3004,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z908 u17 17),Z3699,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u32 Z1562 32),Z2268⟩,⟨⟨Z317,(R (R (R Z3180 u30 30) u54 54) u64 64),Z317,Z317⟩,⟨Z1052,Z3861,Z1052,Z1052⟩,Z1821,Z2412⟩,⟨⟨(R Z508 u73 73),Z3340,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1197,Z1995,(R Z2626 u116 116)⟩⟩,⟨⟨⟨Z149,Z2820,Z149,Z149⟩,⟨Z738,Z3555,Z738,Z738⟩,(R u32 Z1413 32),(R u41 Z2182 41)⟩,⟨⟨Z257,(R Z3049 u121 121),Z257,Z257⟩,⟨Z955,Z3755,Z955,Z955⟩,(R Z1604 u96 96),(R u105 Z2313 105)⟩,⟨⟨Z340,Z3243,Z340,Z340⟩,⟨(R Z1094 u81 81),Z3881,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1857,Z2432⟩,⟨⟨Z556,Z3392,Z556,Z556⟩,(R Z1251 u96 96),Z2020,Z2648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u118 Z2762 118),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u80 Z596 80),Z3439,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u89 Z1317 89),Z2068⟩,⟨⟨Z177,(R u118 Z2868 118),Z177,Z177⟩,⟨Z764,Z3620,Z764,Z764⟩,(R u89 Z1474 89),Z2231⟩,⟨⟨Z283,Z3101,Z283,Z283⟩,⟨Z1004,Z3797,Z1004,Z1004⟩,Z1755,(R u46 Z2347 46)⟩,⟨⟨(R u80 Z384 80),Z3301,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u118 Z1140 118),Z1906,Z2522⟩⟩,⟨⟨⟨Z87,(R u118 Z2781 118),Z87,Z87⟩,⟨Z646,Z3496,Z646,Z646⟩,(R u25 Z1355 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨(R u1 Z195 1),(R Z2970 u57 57),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u80 Z828 80) u96 96),Z3668,(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,Z1546,Z2255⟩,⟨⟨Z300,Z3135,Z300,Z300⟩,⟨Z1036,Z3832,Z1036,Z1036⟩,Z1798,Z2396⟩,⟨⟨(R Z480 u9 9),Z3324,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1179,Z1957,(R u49 Z2579 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2803,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u46 Z689 46),Z3527,(R u46 Z689 46),(R u46 Z689 46)⟩,(R u32 Z1399 32),(R u105 Z2147 105)⟩,⟨⟨(R u65 Z232 65),(R Z3023 u57 57),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z923,Z3706,Z923,Z923⟩,Z1571,Z2273⟩,⟨⟨Z322,(R u118 Z3193 118),Z322,Z322⟩,⟨(R Z1068 u17 17),Z3866,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1838,Z2416⟩,⟨⟨Z518,Z3349,Z518,Z518⟩,Z1228,(R Z2000 u40 40),Z2636⟩⟩,⟨⟨⟨Z153,Z2827,Z153,Z153⟩,⟨Z742,Z3561,Z742,Z742⟩,Z1429,(R u41 Z2186 41)⟩,⟨⟨Z261,Z3062,Z261,Z261⟩,⟨Z967,Z3760,Z967,Z967⟩,(R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64),(R u105 Z2320 105)⟩,⟨⟨Z344,Z3249,Z344,Z344⟩,⟨(R (R (R Z1117 u24 24) u30 30) u54 54),Z3893,(R (R (R Z1117 u24 24) u30 30) u54 54),(R (R (R Z1117 u24 24) u30 30) u54 54)⟩,Z1866,(R u46 Z2436 46)⟩,⟨⟨Z565,Z3397,Z565,Z565⟩,(R u25 Z1261 25),Z2025,Z2681⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u49 Z2699 49),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z574,Z3418,Z574,Z574⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2057⟩,⟨⟨Z158,Z2832,Z158,Z158⟩,⟨(R Z747 u16 16),Z3589,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1440,(R u105 Z2200 105)⟩,⟨⟨Z266,Z3076,Z266,Z266⟩,⟨Z972,Z3765,Z972,Z972⟩,Z1724,(R u46 Z2333 46)⟩,⟨⟨Z350,Z3259,Z350,Z350⟩,⟨Z1124,Z3902,Z1124,Z1124⟩,Z1871,(R u80 Z2479 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u118 Z2770 118),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z615,Z3449,Z615,Z615⟩,(R u89 Z1323 89),Z2073⟩,⟨⟨Z182,(R u118 Z2882 118),Z182,Z182⟩,⟨(R u80 Z808 80),Z3644,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u89 Z1486 89),Z2236⟩,⟨⟨Z288,Z3107,Z288,Z288⟩,⟨(R Z1014 u24 24),Z3818,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R Z1763 u97 97),(R u46 Z2354 46)⟩,⟨⟨(R u80 Z393 80),(R Z3313 u96 96),(R u80 Z393 80),(R u80 Z393 80)⟩,Z1164,(R Z1922 u97 97),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2789,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z654,Z3505,Z654,Z654⟩,(R u89 Z1369 89),Z2117⟩,⟨⟨(R u1 Z206 1),Z2986,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z896,Z3679,Z896,Z896⟩,(R u32 Z1555 32),Z2261⟩,⟨⟨Z306,Z3146,Z306,Z306⟩,⟨(R Z1041 u116 116),Z3853,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1809,Z2401⟩,⟨⟨Z497,Z3330,Z497,Z497⟩,Z1185,(R u118 Z1969 118),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z703,Z3534,Z703,Z703⟩,(R u32 Z1406 32),Z2170⟩,⟨⟨Z244,Z3033,Z244,Z244⟩,⟨(R Z934 u81 81),Z3729,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1595,(R u46 (R u41 Z2282 41) 46)⟩,⟨⟨Z330,Z3211,Z330,Z330⟩,⟨Z1078,Z3871,Z1078,Z1078⟩,(R Z1843 u40 40),Z2424⟩,⟨⟨Z529,Z3372,Z529,Z529⟩,Z1237,Z2006,Z2641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u118 (R u113 Z2712 113) 118),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z581,Z3427,Z581,Z581⟩,(R u25 Z1292 25),Z2061⟩,⟨⟨Z164,Z2840,Z164,Z164⟩,⟨(R u80 Z752 80),Z3613,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u25 Z1458 25),(R u105 Z2211 105)⟩,⟨⟨Z270,Z3082,Z270,Z270⟩,⟨(R Z988 u81 81),Z3773,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1737 u33 33),(R u46 Z2340 46)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3263,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u118 Z1128 118),Z3909,(R u118 Z1128 118),(R u118 Z1128 118)⟩,Z1885,(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u118 Z2774 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z622,Z3463,Z622,Z622⟩,(R u25 Z1342 25),Z2078⟩,⟨⟨Z186,Z2958,Z186,Z186⟩,⟨(R u80 Z816 80),Z3653,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1497,Z2240⟩,⟨⟨Z292,Z3119,Z292,Z292⟩,⟨Z1018,Z3823,Z1018,Z1018⟩,Z1772,Z2386⟩,⟨⟨Z402,Z3317,Z402,Z402⟩,Z1168,(R u46 Z1933 46),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2793,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z666 u73 73),Z3512,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u89 Z1379 89),(R u46 (R u41 Z2123 41) 46)⟩,⟨⟨(R u1 Z213 1),(R Z2994 u121 121),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z901,Z3686,Z901,Z901⟩,(R u32 Z1559 32),Z2265⟩,⟨⟨Z310,(R Z3156 u121 121),Z310,Z310⟩,⟨Z1046,Z3857,Z1046,Z1046⟩,(R Z1817 u97 97),Z2408⟩,⟨⟨Z503,Z3335,Z503,Z503⟩,Z1193,Z1991,(R u113 Z2615 113)⟩⟩,⟨⟨⟨Z146,Z2817,Z146,Z146⟩,⟨Z735,Z3542,Z735,Z735⟩,Z1410,(R u41 Z2174 41)⟩,⟨⟨Z251,Z3043,Z251,Z251⟩,⟨Z943,Z3749,Z943,Z943⟩,Z1599,(R u41 Z2293 41)⟩,⟨⟨Z334,(R Z3234 u64 64),Z334,Z334⟩,⟨(R Z1090 u81 81),Z3877,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1848,Z2428⟩,⟨⟨(R Z538 u9 9),Z3385,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1246,Z2016,Z2645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u113 Z2720 113),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z588 u16 16),Z3434,(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1314 u30 30),Z2065⟩,⟨⟨Z174,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z174,Z174⟩,⟨(R u80 Z757 80),Z3617,(R u80 Z757 80),(R u80 Z757 80)⟩,(R u25 Z1465 25),Z2228⟩,⟨⟨Z277,Z3097,Z277,Z277⟩,⟨Z998,Z3780,Z998,Z998⟩,Z1752,(R u46 Z2344 46)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3295,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u118 Z1136 118),Z3915,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z1899,(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u118 Z2778 118),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z640 u9 9),Z3488,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u25 Z1352 25),(R u41 Z2085 41)⟩,⟨⟨Z192,Z2964,Z192,Z192⟩,⟨(R u80 Z825 80),Z3660,(R u80 Z825 80),(R u80 Z825 80)⟩,Z1543,Z2244⟩,⟨⟨Z297,(R Z3131 u57 57),Z297,Z297⟩,⟨Z1026,Z3829,Z1026,Z1026⟩,(R Z1791 u33 33),Z2390⟩,⟨⟨Z472,Z3321,Z472,Z472⟩,(R Z1172 u24 24),(R u118 Z1953 118),(R u49 Z2576 49)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2797,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z676,Z3522,Z676,Z676⟩,(R u89 Z1383 89),(R u41 Z2127 41)⟩,⟨⟨(R u65 Z226 65),Z3005,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z920,Z3701,Z920,Z920⟩,(R u32 Z1563 32),Z2269⟩,⟨⟨Z318,(R u118 Z3186 118),Z318,Z318⟩,⟨Z1056,Z3862,Z1056,Z1056⟩,Z1826,Z2413⟩,⟨⟨(R Z509 u73 73),Z3341,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1198,Z1997,Z2633⟩⟩,⟨⟨⟨Z150,Z2821,Z150,Z150⟩,⟨Z739,Z3557,Z739,Z739⟩,Z1414,(R u41 Z2183 41)⟩,⟨⟨Z258,(R Z3051 u121 121),Z258,Z258⟩,⟨(R Z958 u17 17),Z3756,(R Z958 u17 17),(R Z958 u17 17)⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u30 30) 32),(R u105 Z2314 105)⟩,⟨⟨Z341,Z3246,Z341,Z341⟩,⟨Z1095,Z3884,Z1095,Z1095⟩,Z1859,Z2433⟩,⟨⟨(R Z561 u73 73),Z3393,(R Z561 u73 73),(R Z561 u73 73)⟩,(R Z1253 u96 96),Z2021,Z2650⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u118 Z2763 118),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u80 Z603 80),Z3441,(R u80 Z603 80),(R u80 Z603 80)⟩,(R u89 Z1318 89),Z2069⟩,⟨⟨Z178,(R u118 Z2869 118),Z178,Z178⟩,⟨Z776,Z3632,Z776,Z776⟩,(R u89 Z1478 89),Z2232⟩,⟨⟨Z284,(R Z3102 u116 116),Z284,Z284⟩,⟨Z1005,Z3799,Z1005,Z1005⟩,Z1756,(R u46 Z2348 46)⟩,⟨⟨Z385,Z3302,Z385,Z385⟩,Z1142,Z1907,(R u49 Z2524 49)⟩⟩,⟨⟨⟨Z88,(R u118 Z2782 118),Z88,Z88⟩,⟨Z647,Z3498,Z647,Z647⟩,(R u25 Z1356 25),(R u105 Z2101 105)⟩,⟨⟨(R u1 Z199 1),(R Z2971 u57 57),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u80 Z829 80) u96 96),Z3670,(R (R u80 Z829 80) u96 96),(R (R u80 Z829 80) u96 96)⟩,(R Z1547 u96 96),Z2257⟩,⟨⟨Z302,Z3139,Z302,Z302⟩,⟨(R Z1037 u116 116),Z3842,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1799,Z2397⟩,⟨⟨(R Z481 u9 9),Z3325,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1180,(R u118 Z1960 118),(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2804,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z3528,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u32 Z1400 32),(R u105 Z2151 105)⟩,⟨⟨(R u65 Z233 65),(R Z3025 u57 57),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z924,Z3716,Z924,Z924⟩,Z1573,Z2274⟩,⟨⟨Z323,(R u118 Z3195 118),Z323,Z323⟩,⟨Z1070,Z3867,Z1070,Z1070⟩,(R Z1839 u40 40),Z2417⟩,⟨⟨Z519,Z3351,Z519,Z519⟩,Z1230,(R Z2001 u40 40),Z2637⟩⟩,⟨⟨⟨Z154,Z2828,Z154,Z154⟩,⟨Z743,Z3564,Z743,Z743⟩,Z1430,Z2195⟩,⟨⟨Z262,Z3072,Z262,Z262⟩,⟨Z968,Z3761,Z968,Z968⟩,(R (R u32 (R (R Z1631 u16 16) u24 24) 32) u64 64),(R u105 Z2321 105)⟩,⟨⟨Z345,Z3250,Z345,Z345⟩,⟨(R (R Z1118 u24 24) u54 54),Z3896,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(R Z1867 u116 116),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z567,Z3399,Z567,Z567⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2026,(R u49 Z2692 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2700 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z575,Z3420,Z575,Z575⟩,Z1288,Z2058⟩,⟨⟨Z159,Z2833,Z159,Z159⟩,⟨(R Z748 u16 16),Z3608,(R Z748 u16 16),(R Z748 u16 16)⟩,(R Z1441 u96 96),(R u105 Z2207 105)⟩,⟨⟨Z267,(R Z3077 u64 64),Z267,Z267⟩,⟨Z980,Z3767,Z980,Z980⟩,Z1725,(R u46 Z2337 46)⟩,⟨⟨Z351,Z3260,Z351,Z351⟩,⟨(R u118 Z1125 118),Z3903,(R u118 Z1125 118),(R u118 Z1125 118)⟩,Z1873,(R u80 Z2480 80)⟩⟩,⟨⟨⟨Z61,(R u118 Z2771 118),Z61,Z61⟩,⟨Z618,Z3452,Z618,Z618⟩,(R u89 Z1324 89),Z2074⟩,⟨⟨Z183,(R Z2891 u116 116),Z183,Z183⟩,⟨(R u80 Z810 80),Z3647,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u89 Z1490 89),Z2237⟩,⟨⟨Z289,Z3108,Z289,Z289⟩,⟨(R Z1015 u24 24),Z3820,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1765,Z2382⟩,⟨⟨(R u80 Z394 80),(R Z3314 u96 96),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1165,(R Z1923 u97 97),(R Z2548 u54 54)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2790,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z658,Z3506,Z658,Z658⟩,(R u89 Z1370 89),(R u46 (R u41 Z2118 41) 46)⟩,⟨⟨(R u1 Z207 1),Z2987,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z898,Z3680,Z898,Z898⟩,(R u32 Z1556 32),Z2262⟩,⟨⟨Z307,Z3147,Z307,Z307⟩,⟨Z1042,Z3854,Z1042,Z1042⟩,Z1810,Z2402⟩,⟨⟨Z498,Z3331,Z498,Z498⟩,Z1186,(R Z1972 u110 110),(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z708 80),Z3536,(R u80 Z708 80),(R u80 Z708 80)⟩,(R u32 Z1407 32),(R u41 Z2171 41)⟩,⟨⟨Z247,Z3034,Z247,Z247⟩,⟨Z936,Z3742,Z936,Z936⟩,Z1596,(R u46 (R u41 Z2283 41) 46)⟩,⟨⟨Z331,Z3223,Z331,Z331⟩,⟨Z1082,Z3872,Z1082,Z1082⟩,(R Z1844 u40 40),Z2425⟩,⟨⟨Z530,Z3375,Z530,Z530⟩,Z1239,Z2010,Z2642⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u118 (R u113 Z2713 113) 118),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z585,Z3428,Z585,Z585⟩,(R u25 Z1296 25),Z2062⟩,⟨⟨Z165,(R (R (R Z2861 u40 40) u54 54) u64 64),Z165,Z165⟩,⟨(R u80 Z753 80),Z3614,(R u80 Z753 80),(R u80 Z753 80)⟩,(R u25 Z1459 25),(R u105 Z2212 105)⟩,⟨⟨Z272,Z3085,Z272,Z272⟩,⟨Z989,Z3774,Z989,Z989⟩,Z1749,(R u46 Z2341 46)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3291,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R u118 Z1130 118),Z3910,(R u118 Z1130 118),(R u118 Z1130 118)⟩,(R Z1893 u33 33),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u118 Z2775 118),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z632,Z3464,Z632,Z632⟩,(R u25 Z1343 25),Z2079⟩,⟨⟨Z187,Z2959,Z187,Z187⟩,⟨(R u80 Z818 80),Z3654,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1534,Z2241⟩,⟨⟨Z293,Z3120,Z293,Z293⟩,⟨Z1020,Z3826,Z1020,Z1020⟩,Z1774,Z2387⟩,⟨⟨Z459,Z3318,Z459,Z459⟩,(R Z1169 u24 24),(R u46 Z1942 46),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2794,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z669 u73 73),Z3514,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1380 89),(R u46 (R u41 Z2124 41) 46)⟩,⟨⟨Z218,(R Z2997 u121 121),Z218,Z218⟩,⟨Z902,Z3688,Z902,Z902⟩,(R u32 Z1560 32),Z2266⟩,⟨⟨Z314,(R Z3157 u121 121),Z314,Z314⟩,⟨Z1050,Z3859,Z1050,Z1050⟩,Z1818,Z2410⟩,⟨⟨Z504,Z3337,Z504,Z504⟩,Z1195,Z1993,(R u113 Z2616 113)⟩⟩,⟨⟨⟨Z147,Z2818,Z147,Z147⟩,⟨Z736,Z3543,Z736,Z736⟩,(R u32 Z1411 32),Z2177⟩,⟨⟨Z255,Z3045,Z255,Z255⟩,⟨Z946,Z3752,Z946,Z946⟩,(R Z1600 u96 96),(R u41 Z2294 41)⟩,⟨⟨Z335,(R Z3235 u64 64),Z335,Z335⟩,⟨(R Z1091 u81 81),Z3879,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1851,Z2430⟩,⟨⟨Z548,Z3388,Z548,Z548⟩,(R Z1248 u96 96),Z2018,Z2646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u113 Z2725 113),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z590 u16 16),Z3436,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u89 Z1315 89),Z2066⟩,⟨⟨Z175,(R (R (R Z2865 u24 24) u40 40) u64 64),Z175,Z175⟩,⟨(R u80 Z758 80),Z3618,(R u80 Z758 80),(R u80 Z758 80)⟩,(R u25 Z1466 25),Z2229⟩,⟨⟨Z281,(R Z3099 u116 116),Z281,Z281⟩,⟨Z999,Z3783,Z999,Z999⟩,Z1753,(R u46 Z2345 46)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3296,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u118 Z1137 118),Z3916,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1900,(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u118 Z2779 118),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z643 u9 9),Z3493,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u25 Z1353 25),(R u41 Z2086 41)⟩,⟨⟨Z193,Z2966,Z193,Z193⟩,⟨(R (R u80 Z826 80) u96 96),Z3665,(R (R u80 Z826 80) u96 96),(R (R u80 Z826 80) u96 96)⟩,Z1544,Z2247⟩,⟨⟨Z298,Z3133,Z298,Z298⟩,⟨Z1029,Z3830,Z1029,Z1029⟩,Z1796,Z2391⟩,⟨⟨Z474,Z3322,Z474,Z474⟩,(R Z1173 u24 24),Z1954,(R u49 Z2577 49)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2801,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u46 Z678 46),Z3524,(R u46 Z678 46),(R u46 Z678 46)⟩,Z1392,(R u105 Z2145 105)⟩,⟨⟨(R u65 Z227 65),Z3006,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z921,Z3703,Z921,Z921⟩,Z1567,Z2271⟩,⟨⟨Z319,(R u118 Z3189 118),Z319,Z319⟩,⟨Z1057,Z3863,Z1057,Z1057⟩,Z1827,Z2414⟩,⟨⟨Z512,Z3343,Z512,Z512⟩,Z1199,(R Z1998 u40 40),Z2634⟩⟩,⟨⟨⟨Z151,Z2822,Z151,Z151⟩,⟨Z740,Z3559,Z740,Z740⟩,Z1418,(R u41 Z2184 41)⟩,⟨⟨Z259,Z3052,Z259,Z259⟩,⟨(R Z960 u17 17),Z3758,(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R u32 (R (R Z1628 u24 24) u30 30) 32) u64 64),(R u105 Z2315 105)⟩,⟨⟨Z342,Z3247,Z342,Z342⟩,⟨Z1101,Z3885,Z1101,Z1101⟩,Z1862,Z2434⟩,⟨⟨(R Z562 u73 73),Z3394,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u25 Z1256 25),Z2022,Z2651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u118 Z2764 118),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u80 Z608 80),Z3445,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u89 Z1319 89),Z2070⟩,⟨⟨Z179,(R u118 Z2870 118),Z179,Z179⟩,⟨(R u80 Z804 80),Z3637,(R u80 Z804 80),(R u80 Z804 80)⟩,(R u89 Z1480 89),Z2233⟩,⟨⟨Z285,(R Z3103 u116 116),Z285,Z285⟩,⟨Z1009,Z3800,Z1009,Z1009⟩,Z1757,(R u46 Z2349 46)⟩,⟨⟨(R u80 Z387 80),Z3304,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1148,Z1911,(R u49 Z2525 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u118 Z2783 118),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z648,Z3500,Z648,Z648⟩,(R u25 Z1357 25),(R u105 Z2102 105)⟩,⟨⟨(R u1 Z200 1),Z2983,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z883,Z3672,Z883,Z883⟩,(R Z1550 u96 96),Z2258⟩,⟨⟨Z303,Z3140,Z303,Z303⟩,⟨(R Z1038 u116 116),Z3848,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1800,Z2398⟩,⟨⟨(R Z483 u9 9),Z3326,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1182,(R u118 Z1962 118),(R u49 Z2587 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2805,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u80 Z698 80),Z3530,(R u80 Z698 80),(R u80 Z698 80)⟩,(R u32 Z1401 32),(R u105 Z2152 105)⟩,⟨⟨(R u65 Z237 65),Z3030,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z925,Z3719,Z925,Z925⟩,Z1579,Z2276⟩,⟨⟨Z326,(R u118 Z3199 118),Z326,Z326⟩,⟨Z1071,Z3868,Z1071,Z1071⟩,(R Z1840 u40 40),Z2418⟩,⟨⟨Z520,Z3352,Z520,Z520⟩,Z1231,(R Z2002 u40 40),Z2638⟩⟩,⟨⟨⟨Z155,Z2829,Z155,Z155⟩,⟨Z744,Z3566,Z744,Z744⟩,Z1434,(R u105 Z2197 105)⟩,⟨⟨Z263,(R Z3073 u64 64),Z263,Z263⟩,⟨Z969,Z3762,Z969,Z969⟩,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64),(R Z2326 u110 110)⟩,⟨⟨Z346,Z3251,Z346,Z346⟩,⟨(R (R (R Z1119 u24 24) u30 30) u54 54),Z3897,(R (R (R Z1119 u24 24) u30 30) u54 54),(R (R (R Z1119 u24 24) u30 30) u54 54)⟩,(R Z1868 u116 116),(R u80 Z2468 80)⟩,⟨⟨Z568,Z3412,Z568,Z568⟩,(R u89 Z1272 89),Z2027,(R u49 Z2693 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)

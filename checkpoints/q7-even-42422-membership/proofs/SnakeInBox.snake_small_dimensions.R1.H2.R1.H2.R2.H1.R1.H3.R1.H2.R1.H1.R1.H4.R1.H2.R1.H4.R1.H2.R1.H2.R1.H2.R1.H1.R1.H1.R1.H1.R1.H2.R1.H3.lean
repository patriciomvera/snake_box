import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s674307 : Store4 := (node (node (node (node (node (lf 57349) (lf 450613) (lf 123710025162959) (lf 1409068)) (node (lf 11476787339) (lf 95509714830349899919687708) (lf 69826438094895) (lf 11476787339)) (node (lf 118207768879239) (lf 1663051) (lf 70927023743073) (lf 118207768879239)) (node (lf 828759099802173576) (lf 7852433477) (lf 3342661) (lf 828759099802173576))) (node (node (lf 10000375941) (lf 3825655847) (lf 7852564517) (lf 10000375941)) (node (lf 95117487743115) (lf 140200686117051) (lf 16980549861) (lf 95117487743115)) (node (lf 1286173) (lf 936861435992506508) (lf 3514795) (lf 1286173)) (node (lf 33538124849165) (lf 16577716439) (lf 3211609) (lf 33538124849165))) (node (node (lf 40134925950983) (lf 11511056563710617616408) (lf 62129453998121) (lf 40134925950983)) (node (lf 5301723143) (lf 46734412161093) (lf 135256306548920) (lf 5301723143)) (node (lf 794641) (lf 53331750395977) (lf 3408169) (lf 794641)) (node (lf 26941189365801) (lf 15101272265) (lf 3457387) (lf 26941189365801))) (node (node (lf 92919001391241) (lf 12819325099) (lf 68727060930637) (lf 92919001391241)) (node (lf 114910844559497) (lf 118211393167559) (lf 114852675792889672121417788) (lf 114910844559497)) (node (lf 56628003282983) (lf 132506252353741) (lf 3227955) (lf 56628003282983)) (node (lf 106114751783081) (lf 123709890863261) (lf 3449251) (lf 106114751783081)))) (node (node (node (lf 1138821) (lf 1532087) (lf 1843297) (lf 1671244)) (node (lf 13624500363) (lf 69823350956091) (lf 1974385) (lf 13624500363)) (node (lf 3825410057) (lf 12175328519692063694858) (lf 70926889525313) (lf 3825410057)) (node (lf 58827026571307) (lf 14832803989) (lf 3424585) (lf 58827026571307))) (node (node (lf 4764852231) (lf 12416639127) (lf 16443547813) (lf 4764852231)) (node (lf 112709673787525) (lf 140200551866543) (lf 139104664330421) (lf 112709673787525)) (node (lf 120956816359564) (lf 1695823) (lf 3375377) (lf 120956816359564)) (node (lf 90673421238059478307602444) (lf 48934106505241) (lf 3514795) (lf 90673421238059478307602444))) (node (node (lf 40134926016521) (lf 12953526455) (lf 7181262891) (lf 40134926016521)) (node (lf 113809185431691) (lf 55530505150469) (lf 69827377979499) (lf 113809185431691)) (node (lf 4362313745) (lf 62127843418129) (lf 3260715) (lf 4362313745)) (node (lf 26941189333009) (lf 8255152219) (lf 3441009) (lf 26941189333009))) (node (node (lf 7379454313395251101828) (lf 16845856939) (lf 59930162339885) (lf 7379454313395251101828)) (node (lf 936845489248256136) (lf 1646665) (lf 16980541660) (lf 936845489248256136)) (node (lf 127005338443943) (lf 123709085524113) (lf 3178809) (lf 127005338443943)) (node (lf 132504104607919) (lf 139103053717661) (lf 3309947) (lf 132504104607919)))) (node (node (node (lf 2483134469) (lf 3825639461) (lf 123709958062288) (lf 2064508)) (node (lf 42334217674763) (lf 4362592303) (lf 111225898279994892218925104) (lf 42334217674763)) (node (lf 828746454143238280) (lf 42336231399437) (lf 3227907) (lf 828746454143238280)) (node (lf 102816082665643) (lf 9003002018649834291348) (lf 3490125) (lf 102816082665643))) (node (node (lf 10134610055) (lf 16577388695) (lf 108203214782563847118569510) (lf 10134610055)) (node (lf 95118293049477) (lf 4362592317) (lf 69826975162423) (lf 95118293049477)) (node (lf 237593) (lf 100949364644900102929465358) (lf 3522833) (lf 237593)) (node (lf 96768634470540) (lf 15101272279) (lf 3260771) (lf 96768634470540))) (node (node (lf 110510650499207) (lf 12953526453) (lf 16846250155) (lf 110510650499207)) (node (lf 927837190347636870) (lf 954875284611965060) (lf 69827243499579) (lf 927837190347636870)) (node (lf 24741763391493) (lf 114912858316945) (lf 3522861) (lf 24741763391493)) (node (lf 62125695688721) (lf 51133398229021) (lf 3539313) (lf 62125695688721))) (node (node (lf 2885787659) (lf 68723570860077) (lf 62129856897103) (lf 2885787659)) (node (lf 99516339658901) (lf 99135754491495030974873608) (lf 115457138711701987074490430) (lf 99516339658901)) (node (lf 57728185999397) (lf 712789) (lf 3375425) (lf 57728185999397)) (node (lf 106114751766673) (lf 1826911) (lf 3359103) (lf 106114751766673)))) (node (node (node (lf 9463472261) (lf 12416622741) (lf 1925349) (lf 9463472261)) (node (lf 42334217674757) (lf 69823216705583) (lf 2007157) (lf 42334217674757)) (node (lf 972878684850651272) (lf 100344827939109294114947084) (lf 3318163) (lf 972878684850651272)) (node (lf 1053944579064422538) (lf 7986667591) (lf 3490127) (lf 1053944579064422538))) (node (node (lf 13355901063) (lf 35737953542185) (lf 57731273269289) (lf 13355901063)) (node (lf 5301739535) (lf 106115624272048) (lf 16577781943) (lf 5301739535)) (node (lf 204817) (lf 62127843434573) (lf 3522847) (lf 204817)) (node (lf 91277957943850287122169894) (lf 15101272277) (lf 3424613) (lf 91277957943850287122169894))) (node (node (lf 92918464454789) (lf 12953526425) (lf 68726792478765) (lf 92918464454789)) (node (lf 82209907429028706310520840) (lf 47834058006599) (lf 2072701) (lf 82209907429028706310520840)) (node (lf 1026919682362613892) (lf 123709085573265) (lf 3506479) (lf 1026919682362613892)) (node (lf 62126769446953) (lf 123709890928845) (lf 3211639) (lf 62126769446953))) (node (node (lf 5033517067) (lf 68723839311917) (lf 62129856700463) (lf 5033517067)) (node (lf 117110136316053) (lf 7969930299079227113608) (lf 1148555359906676926) (lf 117110136316053)) (node (lf 89464347826477860678582308) (lf 1744981) (lf 3522881) (lf 89464347826477860678582308)) (node (lf 132504104607913) (lf 8523604059) (lf 1179664) (lf 132504104607913))))) (node (node (node (node (lf 90117) (lf 168229171806260) (lf 140202833862871) (lf 1425454)) (node (lf 13624270987) (lf 1564735) (lf 140203773485231) (lf 13624270987)) (node (lf 118209782161559) (lf 50033081294923) (lf 70927023743041) (lf 118209782161559)) (node (lf 828759099802157192) (lf 14832836821) (lf 3211591) (lf 828759099802157192))) (node (node (lf 13221601413) (lf 7986421815) (lf 6778560549) (lf 13221601413)) (node (lf 112709673787531) (lf 106115691372719) (lf 16980549845) (lf 112709673787531)) (node (lf 86321998758028) (lf 990906280989769868) (lf 3547567) (lf 86321998758028)) (node (lf 90673421238059478307651620) (lf 14967038103) (lf 3293529) (lf 90673421238059478307651620))) (node (node (lf 22541129293829) (lf 11511025036863824265240) (lf 7315742763) (lf 22541129293829)) (node (lf 43433863536647) (lf 55530505183301) (lf 16510550200) (lf 43433863536647)) (node (lf 794689) (lf 62127843418185) (lf 3424553) (lf 794689)) (node (lf 35737416622125) (lf 123709622395033) (lf 3285391) (lf 35737416622125))) (node (node (lf 110511187435657) (lf 12819325083) (lf 68727060930605) (lf 110511187435657)) (node (lf 792713258540826760) (lf 113812943986823) (lf 114852675792886373586534460) (lf 792713258540826760)) (node (lf 56628003266567) (lf 123709085556881) (lf 3277107) (lf 56628003266567)) (node (lf 97318524493969) (lf 139103322218653) (lf 3187075) (lf 97318524493969)))) (node (node (node (lf 1138823) (lf 12483739828) (lf 106390194929471084095537232) (lf 1687630)) (node (lf 7453250302387237781643) (lf 35738356211759) (lf 111225344864161882050265136) (lf 7453250302387237781643)) (node (lf 5973155865) (lf 128656686538890) (lf 70926084087873) (lf 5973155865)) (node (lf 32438613270539) (lf 16443416773) (lf 3490121) (lf 32438613270539))) (node (node (lf 4765048839) (lf 12819292311) (lf 15369543845) (lf 4765048839)) (node (lf 95118293082253) (lf 140200551833775) (lf 1135041811574325428) (lf 95118293082253)) (node (lf 516111) (lf 52232238784527) (lf 3408145) (lf 516111)) (node (lf 792728653582860428) (lf 48933972287513) (lf 3162467) (lf 792728653582860428))) (node (node (lf 40134926082057) (lf 12416639129) (lf 109412288176133265261412394) (lf 40134926082057)) (node (lf 96216999387271) (lf 11953940565910847266820) (lf 69827377979483) (lf 96216999387271)) (node (lf 6509764625) (lf 62128917192777) (lf 3309867) (lf 6509764625)) (node (lf 62125695688745) (lf 6107521051) (lf 3457393) (lf 62125695688745))) (node (node (lf 7379454317793297612932) (lf 16845856923) (lf 68726792233005) (lf 7379454317793297612932)) (node (lf 936845489248239752) (lf 40136939708425) (lf 2089087) (lf 936845489248239752)) (node (lf 1384489) (lf 132505178546321) (lf 3309881) (lf 1384489)) (node (lf 132503030849681) (lf 139103053652125) (lf 3391869) (lf 132503030849681)))) (node (node (node (lf 4630618117) (lf 7852204085) (lf 123709823844560) (lf 2080894)) (node (lf 24740152582149) (lf 69823350956079) (lf 16175186128) (lf 24740152582149)) (node (lf 972861642219094152) (lf 51132458688525) (lf 3260675) (lf 972861642219094152)) (node (lf 96218878664843) (lf 1761367) (lf 3539277) (lf 96218878664843))) (node (node (lf 11208351879) (lf 1515577) (lf 16577781959) (lf 11208351879)) (node (lf 7527046286980775231620) (lf 4362592313) (lf 1684411688424226870) (lf 7527046286980775231620)) (node (lf 237585) (lf 100949364644900102929432590) (lf 3244315) (lf 237585)) (node (lf 95119165653132) (lf 123709622509721) (lf 3309923) (lf 95119165653132))) (node (node (lf 92919001325703) (lf 12416622745) (lf 15772246187) (lf 92919001325703)) (node (lf 1187857) (lf 1026932878649892996) (lf 13946297033705294348346) (lf 1187857)) (node (lf 55528357437477) (lf 123709085573321) (lf 3359023) (lf 55528357437477)) (node (lf 35737416605737) (lf 68725987057741) (lf 3178869) (lf 35737416605737))) (node (node (lf 5033271307) (lf 35738221977645) (lf 62129856897071) (lf 5033271307)) (node (lf 117108525703317) (lf 99135754527527676485877768) (lf 140204310257855) (lf 117108525703317)) (node (lf 31339370061833) (lf 185823505596500) (lf 3408193) (lf 31339370061833)) (node (lf 132504104607917) (lf 8523620447) (lf 3383707) (lf 132504104607917)))) (node (node (node (lf 10000343173) (lf 16443154597) (lf 15705358564) (lf 10000343173)) (node (lf 42334217805837) (lf 69823216672815) (lf 68727329300565) (lf 42334217805837)) (node (lf 10404369013426366930954) (lf 100344827939109294114897932) (lf 3326211) (lf 10404369013426366930954)) (node (lf 1417261) (lf 14967054551) (lf 3195219) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 35737953542169) (lf 62129454227529) (lf 7305658333200028598407)) (node (lf 43433863553039) (lf 12953567416) (lf 16577650871) (lf 43433863553039)) (node (lf 532505) (lf 44535523155985) (lf 3260709) (lf 532505)) (node (lf 91277957943850287122169870) (lf 14564368585) (lf 3539301) (lf 91277957943850287122169870))) (node (node (lf 110510650499205) (lf 12416524441) (lf 59930564993069) (lf 110510650499205)) (node (lf 114910844559503) (lf 56630151028807) (lf 68727731888189) (lf 114910844559503)) (node (lf 1368103) (lf 132505178595473) (lf 3522863) (lf 1368103)) (node (lf 62125695639569) (lf 139103322218709) (lf 3252619) (lf 62125695639569))) (node (node (lf 9597722763) (lf 33538661785629) (lf 69826438324303) (lf 9597722763)) (node (lf 954862087250813060) (lf 972888033719779464) (lf 1148553160883421374) (lf 954862087250813060)) (node (lf 89464347790445215167578120) (lf 6241853525) (lf 3547567) (lf 89464347790445215167578120)) (node (lf 132503030800529) (lf 69825364418639) (lf 1245208) (lf 132503030800529))))) (node (node (node (node (lf 141837671120900) (lf 1499317) (lf 140202833862863) (lf 1572928)) (node (lf 11476885643) (lf 35738356244527) (lf 140203773452463) (lf 11476885643)) (node (lf 117659959222406) (lf 58829174317131) (lf 70927023611969) (lf 117659959222406)) (node (lf 32438747504683) (lf 14564368533) (lf 3260743) (lf 32438747504683))) (node (node (lf 13221798021) (lf 7986405415) (lf 107598678076773038304034852) (lf 13221798021)) (node (lf 86321394720901) (lf 140200686117047) (lf 16980549813) (lf 86321394720901)) (node (lf 120956816408724) (lf 990904631520952460) (lf 3383707) (lf 120956816408724)) (node (lf 90673421184014633310388236) (lf 14430036119) (lf 3318163) (lf 90673421184014633310388236))) (node (node (lf 40133315338245) (lf 106115288719529) (lf 8255266891) (lf 40133315338245)) (node (lf 5301985295) (lf 42336097181701) (lf 16376332472) (lf 5301985295)) (node (lf 4362313753) (lf 44535388905489) (lf 3522857) (lf 4362313753)) (node (lf 26941189365777) (lf 15101272217) (lf 3375473) (lf 26941189365777))) (node (node (lf 110512261177481) (lf 16845889723) (lf 62129722466349) (lf 110512261177481)) (node (lf 936828446616682632) (lf 118210990497927) (lf 139105000128732) (lf 936828446616682632)) (node (lf 10847144912193109417990) (lf 132505178579089) (lf 3309875) (lf 10847144912193109417990)) (node (lf 132503030849705) (lf 139103053717709) (lf 3219847) (lf 132503030849705)))) (node (node (node (lf 9262121092) (lf 1482805) (lf 123709958095064) (lf 1835104)) (node (lf 1155085) (lf 4362592311) (lf 111225898279995991998988336) (lf 1155085)) (node (lf 101715094462613) (lf 1679437) (lf 3195139) (lf 101715094462613)) (node (lf 10994736881380184383498) (lf 14295802005) (lf 3293515) (lf 10994736881380184383498))) (node (node (lf 9597689991) (lf 16577454263) (lf 7047274535) (lf 9597689991)) (node (lf 112710479126669) (lf 1144019321196298414) (lf 2023543) (lf 112710479126669)) (node (lf 778303) (lf 100949364644900102929465414) (lf 3440913) (lf 778303)) (node (lf 96768634470564) (lf 12691792317210438565912) (lf 3195235) (lf 96768634470564))) (node (node (lf 84122371432583) (lf 106115288703145) (lf 16040943819) (lf 84122371432583)) (node (lf 113809185431687) (lf 117111747322053) (lf 69827377979451) (lf 113809185431687)) (node (lf 6510092305) (lf 62127843385361) (lf 3326251) (lf 6510092305)) (node (lf 35737416622097) (lf 1810525) (lf 3482023) (lf 35737416622097))) (node (node (lf 1138699) (lf 35738222026797) (lf 62129856929871) (lf 1138699)) (node (lf 46732801122309) (lf 48933166948361) (lf 115457138711704186634747966) (lf 46732801122309)) (node (lf 31338833174537) (lf 132506252353681) (lf 3178813) (lf 31338833174537)) (node (lf 106114751766697) (lf 1135030266232471756) (lf 3416479) (lf 106114751766697)))) (node (node (node (lf 4630814725) (lf 7852171301) (lf 194620672491620) (lf 4630814725)) (node (lf 42332338626565) (lf 8523358271) (lf 16175186096) (lf 42332338626565)) (node (lf 972878684850667668) (lf 100344827939109294114947140) (lf 3285391) (lf 972878684850667668)) (node (lf 129204361732267) (lf 6376071255) (lf 3359055) (lf 129204361732267))) (node (node (lf 13355835527) (lf 35737953558569) (lf 62129454243913) (lf 13355835527)) (node (lf 1171471) (lf 4362575929) (lf 17114783959) (lf 1171471)) (node (lf 532509) (lf 1712209) (lf 3277083) (lf 532509)) (node (lf 96768634421388) (lf 14564384921) (lf 3342691) (lf 96768634421388))) (node (node (lf 110511187370119) (lf 106115288604825) (lf 68727060930667) (lf 110511187370119)) (node (lf 1140957193) (lf 1026937276696404100) (lf 140204713140459) (lf 1140957193)) (node (lf 55528894308389) (lf 114912858284177) (lf 3408175) (lf 55528894308389)) (node (lf 62125695672361) (lf 68725718556749) (lf 3195253) (lf 62125695672361))) (node (node (lf 2885804043) (lf 68723839311925) (lf 69826572574799) (lf 2885804043)) (node (lf 99516071190661) (lf 99135754527527676485861384) (lf 1148555360443678910) (lf 99516071190661)) (node (lf 57728185999369) (lf 1761493) (lf 3440961) (lf 57728185999369)) (node (lf 132503030833297) (lf 69825364451407) (lf 3408255) (lf 132503030833297)))) (node (node (node (lf 11074084997) (lf 16443154581) (lf 7315726437) (lf 11074084997)) (node (lf 80999653353768227677749252) (lf 8523341871) (lf 68727329300533) (lf 80999653353768227677749252)) (node (lf 102814874558603) (lf 121510062301325) (lf 3350935) (lf 102814874558603)) (node (lf 33538124898341) (lf 14564384919) (lf 3277139) (lf 33538124898341))) (node (node (lf 1122313) (lf 31339638497305) (lf 62129454227497) (lf 1122313)) (node (lf 5301723147) (lf 12953567408) (lf 1144050110474928310) (lf 5301723147)) (node (lf 794649) (lf 62127843434569) (lf 3326245) (lf 794649)) (node (lf 91277957943850287122137102) (lf 119311307448473) (lf 3424615) (lf 91277957943850287122137102))) (node (node (lf 92919001325701) (lf 1531963) (lf 68727060930661) (lf 92919001325701)) (node (lf 114908697043081) (lf 43435608825863) (lf 68727329235005) (lf 114908697043081)) (node (lf 30239724216359) (lf 123709085556937) (lf 3162419) (lf 30239724216359)) (node (lf 106114751783085) (lf 123709890928797) (lf 3277175) (lf 106114751783085))) (node (node (lf 10403029131) (lf 68723570810925) (lf 69826438324271) (lf 10403029131)) (node (lf 954862087519248516) (lf 972891882211819656) (lf 70927023841393) (lf 954862087519248516)) (node (lf 89464347826477860678582280) (lf 5973385285) (lf 3260741) (lf 89464347826477860678582280)) (node (lf 132504104607889) (lf 6376054863) (lf 1277980) (lf 132504104607889))))) (node (node (node (node (lf 1106053) (lf 1532085) (lf 139652943757518) (lf 1638472)) (node (lf 13624369291) (lf 4362592315) (lf 9372022478413690945710) (lf 13624369291)) (node (lf 1253401) (lf 43435877294091) (lf 70926889525345) (lf 1253401)) (node (lf 25841543503883) (lf 16443482325) (lf 3342663) (lf 25841543503883))) (node (node (lf 1105927) (lf 12819308727) (lf 16443547845) (lf 1105927)) (node (lf 95117487743109) (lf 140200686117039) (lf 139104664461493) (lf 95117487743109)) (node (lf 120956816408716) (lf 990906280989720716) (lf 3260685) (lf 120956816408716)) (node (lf 90673421238059478307651596) (lf 16577650839) (lf 3473761) (lf 90673421238059478307651596))) (node (node (lf 40134925950981) (lf 106115288719513) (lf 8255266859) (lf 40134925950981)) (node (lf 96216999387275) (lf 55530236715013) (lf 2056315) (lf 96216999387275)) (node (lf 6509797401) (lf 62128917192781) (lf 3244331) (lf 6509797401)) (node (lf 62125695688749) (lf 14564270233) (lf 3408241) (lf 62125695688749))) (node (node (lf 110512261243017) (lf 12550758555) (lf 68726792429645) (lf 110512261243017)) (node (lf 936845489248256140) (lf 1035945575865442438) (lf 16980590812) (lf 936845489248256140)) (node (lf 96218610196615) (lf 132506252353737) (lf 3326259) (lf 96218610196615)) (node (lf 106114751783057) (lf 121510330736797) (lf 3244411) (lf 106114751783057)))) (node (node (node (lf 4630585349) (lf 4094107701) (lf 123709958095056) (lf 1966192)) (node (lf 42332338626571) (lf 69823350956087) (lf 111225898279995991730552880) (lf 42332338626571)) (node (lf 101715094446217) (lf 51132458688581) (lf 3219847) (lf 101715094446217)) (node (lf 10994736881380318601226) (lf 16443416725) (lf 3391821) (lf 10994736881380318601226))) (node (node (lf 10134560903) (lf 12282290327) (lf 7986798631) (lf 10134560903)) (node (lf 112711552868493) (lf 1581121) (lf 69826975162455) (lf 112711552868493)) (node (lf 10551960982613441822734) (lf 100948774286038799349235726) (lf 3490065) (lf 10551960982613441822734)) (node (lf 792728653582860428) (lf 123709622509769) (lf 3228003) (lf 792728653582860428))) (node (node (lf 92918464454791) (lf 106115288703129) (lf 16846250187) (lf 92918464454791)) (node (lf 113811198713999) (lf 112713432342661) (lf 69827243630683) (lf 113811198713999)) (node (lf 29140078370853) (lf 123709085573325) (lf 3391789) (lf 29140078370853)) (node (lf 62126769446959) (lf 68725718605901) (lf 3506545) (lf 62126769446959))) (node (node (lf 1006739467) (lf 33539064438813) (lf 62129856929839) (lf 1006739467)) (node (lf 86321931657349) (lf 99135754527527676485877828) (lf 115457138711704186097745982) (lf 86321931657349)) (node (lf 31338833158153) (lf 8855446076609906966728) (lf 3350935) (lf 31338833158153)) (node (lf 97318390276241) (lf 1135028616360984732) (lf 3539325) (lf 97318390276241)))) (node (node (node (lf 78582687194285503361908741) (lf 12416622757) (lf 1892581) (lf 78582687194285503361908741)) (node (lf 42334217707533) (lf 4228341807) (lf 16174940336) (lf 42334217707533)) (node (lf 972878684850667656) (lf 100344827885064449117683724) (lf 3293443) (lf 972878684850667656)) (node (lf 102815948431499) (lf 7986683991) (lf 3408207) (lf 102815948431499))) (node (node (lf 11208417415) (lf 31339772715033) (lf 62129454243881) (lf 11208417415)) (node (lf 3154255887) (lf 96718788228421268288241712) (lf 17114783927) (lf 3154255887)) (node (lf 794653) (lf 44535523156041) (lf 3490079) (lf 794653)) (node (lf 1433647) (lf 123709622493385) (lf 3391845) (lf 1433647))) (node (node (lf 84122371432581) (lf 12953526441) (lf 68726792478797) (lf 84122371432581)) (node (lf 5435957257) (lf 1026937276964839556) (lf 140204713140411) (lf 5435957257)) (node (lf 10773348927599102173188) (lf 132506252353743) (lf 3440943) (lf 10773348927599102173188)) (node (lf 62126769446957) (lf 68725718491165) (lf 3277173) (lf 62126769446957))) (node (node (lf 5033385995) (lf 35738221912093) (lf 69826572574767) (lf 5033385995)) (node (lf 117108257235077) (lf 972891882211819716) (lf 1148555360443547838) (lf 117108257235077)) (node (lf 89462576903014139050622984) (lf 1753300) (lf 3473729) (lf 89462576903014139050622984)) (node (lf 106114751733905) (lf 6376087631) (lf 3539327) (lf 106114751733905)))) (node (node (node (lf 13221568645) (lf 1499191) (lf 7852630117) (lf 13221568645)) (node (lf 86321394720907) (lf 106115691405487) (lf 1675403389523623988) (lf 86321394720907)) (node (lf 12483518602) (lf 121509793800333) (lf 3424517) (lf 12483518602)) (node (lf 24741897609229) (lf 14967038151) (lf 3342675) (lf 24741897609229))) (node (node (lf 40133852209159) (lf 35737953443865) (lf 57731139051561) (lf 40133852209159)) (node (lf 43433863536651) (lf 12953518256) (lf 16510779608) (lf 43433863536651)) (node (lf 532497) (lf 62127843434513) (lf 3211559) (lf 532497)) (node (lf 1450033) (lf 14564368537) (lf 3391851) (lf 1450033))) (node (node (lf 110511187370117) (lf 8254873643) (lf 62129722662957) (lf 110511187370117)) (node (lf 114910844559501) (lf 12027736550504451858438) (lf 114852675792889672658288700) (lf 114910844559501)) (node (lf 25841275035655) (lf 114912724066449) (lf 3195187) (lf 25841275035655)) (node (lf 97318524526737) (lf 139103322218701) (lf 3342711) (lf 97318524526737))) (node (node (lf 10403045515) (lf 68723570745373) (lf 61030076637231) (lf 10403045515)) (node (lf 1237015) (lf 972891882211803272) (lf 70927023841345) (lf 1237015)) (node (lf 89464347826477860678565896) (lf 7852466261) (lf 3293509) (lf 89464347826477860678565896)) (node (lf 8855301943827497320616) (lf 8523604047) (lf 1376296) (lf 8855301943827497320616))))))
set_option maxRecDepth 524288 in
private def p674307 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x183c30683570c150db6307860d06da17e21acc60d0c160d642fc435b8c1e17e41ad860a8957180c30e85f8865313ac25e42e786520b9a243c4d909550b4e18682e905a5020e1948082836f06dc19484eb090d139e30984f70c19049609285fc8247048c2fe4127824e17f20cac1950c01065e0cb8600833306dc0cc41678c06059c2ff42ad836e13ac15642a98c260aa430141918c06064430042a18c0a0a84309429f8c060a7c30242a38c0a0a8c30142a78c0a0a9c30942cd8c120b3430342d1861a0ba41684183830617fa08cc1190bf5045e08b85fa85f70bec30343b7876e184217fc2ff0c0d0bf617e86068913181c2fc86250c190bde17b8606835b06b430041b3836618021b7c4e90c210c2e2738610836306c430042bf8c3e184215dc2bf0c090ae615d8604855f0ae430241ff88120ca4186848905d20dba032c6070bf201942ff40dd81ba17e2087c10f0bf5018e30385f900c617ea02dc05b0bf1019e033860680b317fc02c85f8809f17e402785fe81c303842fc419b82d60abc0db819b091207fa0acc16b02b10486194830a8167066c090830d0165038e07185f881cb03942fc40e981d217e216bc30d05ad03f609080fc81f7041c07d42d585d20b521d8c3b10c1902c630080b10bf902ae05585fc815f18242fc80af0c0107be30085ff03de17e20f9c6010c0a07cc30741f18c0a17e40f8860083bb180430281dd0c05029e2fc80a70c01077e30085f903be180a203c32909d6101a068c1b706520342073c0e70bf103ae07585f886a318242fc83510c150d3e304860d069e182a1afc6070bf20d7c30443638c1218341b185f886c3182430783610c190d9630785f906ca18221dcc3b90c190fae1f585fc87b718341ed861087d318441f485fc87c717f430883e30c1918a630886290c190f9e30483e70bf90c7618e860887bf182430683df0c210f8630485fd07c21832200c60b08021832201c61308061832209c4130c191046208860c8327180c2fc81930c01124e249860e892b125430743ef89b2048418683ee83d3180c30281e90c1d07860f0860483cf18142fc81e70c0507e6302860f03f217fa0fec60f0bf207f430240ab8bf202ac3004643894a13122adc46308ca0fae30883eb0c1107862ff81e10c050f0e1e185fa8a470d4c1e1831f8822104c2008628817702ec3234115822a0cca124c2510492082a172c16102be145a054c5230ab5028e18f80a90146003402882e505f1044e08985fa8b3b173c297c5a90a5d017603d805c87b30f641bb43af86ba0ebc208451d8a3a080a2c5c1a7035206140c4814f02a618c2123c2470c85096612c8604829316741b9406780ce17ea030c145029217ec03085f88a4314842c5465188ce0b0c18d464f866e0b6c16c85950b66165c2c783188b2b0cdc1988595066513962728610864f0c9c304406b8012002c03540698012002c03442bd857a18122d8c24b04a6082a298c5230a61145628a85b08a2f105428b80048c9b086c0ac459585b216ca292c331022b03642928594805f045408c802f00bb0064006405380a60174006464b822a17ea2d9c303060a0dcc20a85b30b39192623c848a89f313e430941b5836a180213ec46b04fa06a214dc15d053606f2323c185053206ea2d8c5b1082916be2d784148c8b0b641994643849e082a320c303060e144a1f2c3e506ed017e02a805f0019159e135811e8a3b159c1b9851d0b3d158e2b182028b0718442c18612897312e410145838986131425b84a5041514e629185388a37001428e851a8a1f143c2c14631840610542b185b38b8616c225cc0050972158a27ac4f50c25145e28b85a50b650e461df84a3072116261df84a3098915a62f08588825304a42fe44b5896a184a121c243040618c42b4463f840614742b345f38be6165231ec613096a130a31dc1150c5608c42614387874e130a0cac1950c050e0e1c183870989015e02680568c6f18dc315463988ee1232316c04f0c5918de1c183768c6b06f424685538aa617cc2e244bb8772092425d4497892e183a1b3c3670c0d149629285288bb3176425945118a220012152c2a1054a082a1b5c60706d6125a242c4850bfd15762ae82028c6712e400245378a4214da114c11304520462318c5e30ab9019e03385fe8af3148c2bc462f8be6154a316c05900190fb61ba83ec8b9717342e5462b822a046401781048c430ee425d45458a46151225dc4bb098517c62f985f08bd70ee426145a78bda17aa02dc05b0c0d102e248840b0b9617342d3405780ae0032293c0610bfd107e26f84e1083e127a27dc5150a4d120e220834309210b3e16782fe835706ac30042ab8946129425083770416120c20184b5055613ea154c2a90c4118a61ed837689ef100c25a84f68c4712843118483096a13d2313c36907c606ba312c36907820bf2311c4a306ed044608885fa8c430aac105461f894213a2289c2c505820014289837287730ec41dc439b881e104c1cd83b987720dda30ec0cb018e0032242c1fb092d120e24184850835186e1cf8376854f0a9c301458f8bda163a30cc5b30829185e0c281ba8c2b107c21081a88a33001428c85168a27167425cc5c30a250916122824d04150ede26284c3094a12e410543af875e0edc1bb41af8782104a0c9c0a1032606ba0b4c5ff02d2180a041c0830615) (ReplayFast.packedGroup 6 0x41229fc1890a29106626684c90c6106de20c8417036d0016002853e859f0b3c25545c1899a13ba2dfc0eb01ce016c25545858382182229ac11b05be161429a404d809a03a2258c4b109e10346003800901a10d961b284968b7b05440d445bb81d6039c06385268767100c1d984108b1b06140c486308afb15f42b142af8b1a152a016c249055d007e016801e8b73128c25082d488e711cc23786188aaf15442e840cd837a05f4228855681930334064800c899f146428d8619099e0dca21ac43b086a14522dbc10106ed16d608e820a8b5f0ee41dec413077a104200fc01f0019169602d800c8adf08cc08c43bd8802034a166c2cd077a0be20e2c527001a110402d40bb838a02ea29ec56f0a7915362b7854c8b4716942d1458d8b4a16322bfc5a50afd16162e185848a77170c29d45498b8615222d5c5db0b5d080e2ed82028a23176c288450d8bca1432002c5e5000916a62f285d48a3f178c28f45918b5216422ccc5a90b31167e2e6859e8863178421845618bc2158200bc5e1002d112e2f6844a884b17b4212444b8b7e112a2cfc5c1089510c62de8430884b16dc212459b8b7610922b0c5b9084910562da84148a3f16ac20a43738b3e0dca286c59b06e5080e2b08202802f147c00b40058a1a00122d9c3370c2110ce20b84328a2f0cdc28b458b866e16ca18ec1c10b1502ee24080ba81470c74051461f869e199a2adc3530c3d07860f0855a820f0774083464383ce190a0f2c1e5092d064e0ef81928cd703cc1bb43e787ce0dda334c3c505d1199e2a180d307661004208466589ae139230fc3c10c5509be137861e8cc7053c0bf4661844e049c09482630432082a32fc2550575190619b86408cbb0b74179465b88060dda320c3190c820c6a32cc2c105e9195e07580e7018e015a2d6c3c50c55143e20a82df0a1e16b232ac16102ba18c22bec5c30af9194e14d858a8c9b029c00645eb898e13ba083c2bb0c9a041a186c30d0bd5145e18c831b060a0c1c16182c50a2d193e25684c28c9b0a7c15e457b8b2615462bd85508c870af414f8249057518ee07580e900f602cc00380d08c6f00b406846098c1206ea316c3b90c57104c20883dd0c4f10041bb4625857a0a9412882ba8c470f0417f462184e2187e0c281a684fb053c13e45658aca080a30ec2a50571184e0938125004203ea308c64f0665006600c80b28c1f08dc0be455d8bc61572304c1bd0312182200dc64b01fa045c00d864a88670f1c17b84330985150e1e2841285ef0bdc17e801f05ad11462f0854285470a7c151820a83331144134819880bb00b402e438b87160b5212bc257057510a612b818082d710a40b5460d878e0bf2305c2510a45153e2f6854e8c13061c1724607874618a2302c3c50989180e0ad81bc8c0304a403e812487d30fa41bb45ff813e029400645fd81e204422fdc0a7095517e61b684968b670c6c16085b28abf17942af82028b670c6c18c82c30b6516c610e838f01f5156e15e82bb053e0912291c6430c210f662ad85fc863f17ec30886070c1a148c30542e98c16184418f860c8493092430240a38bf21824051860682d705ac32642478b6217ea030c0610bfd00be01785fa80bf181c02f85fa820f17ec123860480a717ec02985fe81a718241ec860c80d705ac174810700d501a60b582e901a601a21d7c6090c1a0ebc30345eb8c6e17ea2c4c6210c1912ee30684bb0c090e462fd83910c21149e2fc862d0bfd015e2fc80570bf513de30885890bf50dae307836b0bf1136631d85fa87cb18241f28610881318ac2fd42cf8c120b3c30342a58c0a0a943094229845217ea1f6c5eb0c190c36204830d09b20fb226ac61109aa184a253c4a70c2112862508610896f12dc30944a5894a1842254c4a90c2103de07b85fa81df17ec07785fc81e717ec07985fc81e317f407885fa81f303e42fd40f581ea17ea081c1030bf513ce30986110c46180a155c6130c061834155861089d713cc30944d78c26135c30842558bf6181412a85fe8497092c2fd424f8bf6093c302425384a617ea12dc5ff04b617ea128c2510c09043608685fa84b309642fd44e98c0e18442fe85f90c4e18321e3c607078e17ea17cc2f90c0d06060c085fe849b17fc1268604848b17fc1228604897b17ec29385f884af17fc12b8604890b183c24285f886430c843044325864a1822080c1010bf5014630380510bf1015630380550bf501362fd804d0bf1047608e85fc818f180c06385f88197180c06585f8819b182c06685f88193182c06485f887bb18341ee85fc8947128c30843bd8c0e0ef42fd43bf877e17ea202c60d0c26101430542e18c160b8430342e38c0e0b8c30540cf8c16180c06785f881b7036c2fc41e38c0617fc0f185f883eb18042fc81f50c1d07b6300860503da17fa0f2c6030c1e07942ff41fb8c1e17fc0fd85f883d7180c30781eb0bf107de30285f903ee17fa191c3230c1106be30681af0c0d0e6e1cd860c881b1034306440f881e18321e1c607078618321dac3b50bf50ece30683b30bf50f1630683c50bf50eee1dd86068783181c1e0860c815b17f430480ad0bf1028630080a10bf1037e06f85f8814b17f405285f8813f17f404f85f886ab181c2fc83550c150d4e306860b06a6181a1aec6090c1a0d7430343698c1a181c1b485f886cf18341b3860e86af)) (q (ReplayFast.packedGroup 6 0x45a004c009010e086a016c08d027e0504016400585ba0b6c002421b8b720c92104c287051a158a0f6c415099a18fa0d9c1bb037a06342a385ab02c61442016c3df036600b20eec3a1098505ae1e0835d04b2104c1d880d281130d741d7402d805a02240b541b583da0aea0ccc441092102261ef836f061609a4105821b0952129c0da81dd033200240448323064a0b541ae41b386de0c2c0b5819900120224191832506ba109c1c5416b87be0c2c1b781b1036607b40b58009004a0c94193844f05f900b610282a303ba082401642fd82420d3a176c4550bc50bae12c866685c7128425f42e188ea0ffc1994273847e0f12138c33f06760d82130c45f0c3d090628685a1075908ae006805f05c60bf2113c2730ce9087e05581b083ff010432e41a580c60b8c17082290bfe19fa0bac5650b9a146404c81a882df0af415d822702dd05ce078861c81f3050407c416f84c20ab20b6c1c10cd901ee08c811700f60084340411182221054264830508f6167a028c0e901ce01442ff411188ce115c20a40f983fa0aec09e825881eb07f407a40f7818a161207ac35b092d02fe24085c10ac618cc05f83070661037e2358270811703d409b808a81931194120408b80921a24119808b0576079c07c80f50682012c0ba816d02e600f406f80ad01ca13e405a80c908f2123c2e880a90c6206f2064c0ad019203bc08c8111073a0f9c09440df80921a2411982bb03e2079c07c80f5068205d40b6816f02e601040238465057203dc06f850707a6120c2e385c90a9e163c2d3855304e2087c111830d011a069418d818703120b0c17585190c3211cc21840f7850611e432485d1015218aa06fc6890466012c02480f901160aec0f881e705720a0c23280f502de05cc0208047007a037c08885fd01de0a94064850108ee0fcc0728483011a171c2e2854f0be206a40d284f1041e088c30840df8456037c04f85ff02020fa4335812504c6047a06fc0e50062032407785c28117012434482330116079c15d408b8ad608cc02486890096155c07b80f901ea0d040ba816d02e600f40ff835108ca0ae415d822b01be036c18684b9054a082c28083f304c6098424181270246171c1e683e9081603bc2c7810105da003418a8301011512e6078867302320e741f4430d8506119407a804b0d1205bc0b98041008e08cc28383d30906171c2e2854f0b4e17c42a9827104460c3423b83f309e10c3615280f1061a19ca138c6110346069413880910971154e109820f09c507fe07b834103fe11e405684f90aa6174405482b9050618aa1f5c3eb0572049c339822b04c6082a27cc5010a0e0fac27c462b818a06f22b5c13701e9155e025803d04660d2a2a9c491091e119423c835084f706f42a9848e81f30124344823303fa0aea07ac04b007a08cc07a83c5022d03d602583c501e903de0f882ba81eb012c024868902ea05bc0b98041008e00f4119811901f203bc07a80f70576079c0fe81f1041a0cd41ac836308f2119404d848b0b8e153c0d481a504f60ae4308856b05490836346841081f3012c0248689007a08cc08c817502da05cc2ab80f9041a18ac209841107121a32315c33506da0d641b182b905060a94115847504160a7c06282bb037a07c431784650b8a122a2abc04b00921a2401e8233023205d40b9868f05760ae40f381fd03e20a942ab80fd0ad6104431583a3080d15ae23b833506b20d8c06284650536154c245455786ea0e242068413080e0d62120c09b0c92155c0d440f980961a2401e823302320104023868701f20ddc080800d00da14642b582408d0f012c0248689007a08cc08c8041008e1a4c079868706ed1a4e119811901fa0dd41c48413081a0d64203861c8d1304d43444691811a0392347c21d0c091a361d183768b2316442e74607878a150c30384108d170f7c2a143bd878a0cd41a1833d07791a26025803d046608e411a8041008e1a22326c36d08250e16050864c8697044408b8385076a0dda1a0c34106960d82344c689077e0dda308c1850c210efe07983bf02311a261da811702321a1e080810301e203bc105800d04ba01b425c440b879a0f64205468586c60e6a338c46509190fb6314840c87770eec25184be86cb15942bf82ca86c319c41b0839b0ce20f841b283ed026a07f21f6c3ed0ce20d841cd43ed8ce204cc1f043b1876210441d083ec8d070f1420846818062003233fc0e501de032233ec17d02fe05840a986188cf7199c1bb4679851605740de44f98ce6187227ac4f9074213d2306c0630c1919de061815f037919d613685648ce703c4094467182820d940a181fc8b4b01442d2466f899a132c28e45c185321702336c17f02fa057c2e643a985b20ea417943af835e0ebc20180d289ab0e6c069841b88060ec420843b784b219b4185836f09ae135425084a308360ddc1da83b68cdb09641f28667876a18f2318c2830571176616d82d90bb1015602a860c8453044c11481048c2318442b24459831211640d3461f82a606a2308c1870a31110e264844309c117b609c861e8bcb15e415b45e3899213822f0c4c909dd176e1e1841286cb0d941b084968bab0a7427845cd82a2053c25c44f789ee0dda0c8c191036107260e4825686cb0d940a683650296160612c82ba82cb0efc1bb4005800a059229ec53d0b01170e08c8111073a) (q (ReplayFast.packedGroup 6 0x118c232800f0092014c12c83d9015a015415c830b06de049c08b8265023e00240314055815a0faa029c477053a0ed41e283c707ca0fcc2808441091e17142f885eb061501262c081fd03e2002c2318465076d002e029858103fa096402a800b001e079c0df804907e6140423b848d0b8a17c432785d480ab002c2c08259078a006c0708359022e01541d382310c52041420682b909d600442db405584b2010e1e284c280370f1412c8607082610441f183db0c520e8400d84a50981003e2c081fd066a003c34583bd06720c7a007c33504b20d041e384c304b20f1c0318117074e08c4082803900a9002e2c081fd04b2036402183c700c603b408b84c3074e08c40828007007200c40058077066a0d1c07282cd01fa02b2005c259078e018c08b84c3074e08c408280310016001c2c081f1001e0da40b580b301c901de02180ed04b20f1c031811701b20e9c1188105000e00e403b80fd071a0bea03bc25900860f1c0318117074e08c4082800b000e0364105825d0b0207f428380ff03ce07dc30e83f3053a01dc1aa822a8087014c2c081f703fa11040df80430682141c24885c50be203640f38259098603241f9861c819312b4283861d053a11dc27840438b0209641e28043001e130c1d383a1022e0384208400f878a160412c805f082603840074043878a03642c08259022a010c261801b0462006c08380fd000e0412021c25901b20f1408a858103e209fc0fe83bd03ee11040f381bf06f2010c206841307e20d641b180c508f21924064809b07ae17140a985f30b6504561ba84c3074e006a083c1190c96102407083750419036612c80d9057103b612c83c700c6046206cc205040e16040f38259055a011206bc053023101de0628477039612342e885c50a7202a42f985f1025e06f433b82e1066213c403b83cb02c20e6429a40d58396110424740bb818a0cc205cc1a90af60c6a05bc1a102f102c61da84c281270d8c26a408f869a0d141b04069878a003e007837680cf063c2a68414808b0114029c3b502c90126305861c808b131433384c3096e10241c7837680870f141c484d8805f04fc022800103c204e40a083c5027204cc02480f1027e093c1038043023201a408f802e80930114000813f05460ae409f813904b1011609c8141078a04fc09c8259008a04cc09f80430272019c03482b905420a9408f80f1005f00bc0914045827204fc12a867b02720504099813f04aa019c0228052808704fc0248141027204cc1e1804304b2019e0b98118809304fc09c8259028204fc00081330272010c1e1811901e20a8c15c4043827e04cc0a080490002010c2ad82710172012400081410266024c1f183e10272019c01e813f03b6118427e8475091a1744298808f01b101260248139027e0baa04ac11d0245024e024813902820f0c09f825903ba1032047c097020d012609981410272012202fc3dd06ed012602f8377008b0f740798600808707a41b38496805b0e041654017847a05540bf4001808a010c016800106c20a7405b8141027204cc09f808f07fe005c0f9816f057606c40d6824f016205640db8494802f12040248345012e036429281150a5614a42968531060e0c0c18282dd05b20b6c2a7858f0c5e17cc28980bb0536173400b843f08d2194c2c5859b079a126426e836e802f18242ca8415002e03b431f408f86ae16b203ec6270946096c3024045800204e409f81f90cbd010e0df81cd039100b609981410ab600041b381390786104c20883dd080e0e7c1b38361092606dc17b4013822e046407980ef06ee0404006400f81e60462000c139026604fc0e8829d016e11dc0a0801307c20d2400784fd08c212342e880a9037617142f885310b8e163c0168377079a0f1400082590976130c15c82ad095a0e9c12e84f109da045c1fc83ff088e00f42ad80d9012e023c13481b305860c52009c141078a004c0a0800f005a0f14078813f04b2103426182b9074208b41948417090e1812016c0f307ba0f14009c129024a01f4017813f04b1003e0a083c507c61034009813f04b2003a009c14107c60f142068011027e004a000c141027204fc022800109fa09640078011002709641e281dd06ed00461ba8406801f100427b4001801e04cc09c8141016e0044000801304e20d242f6401383a211dc02185da802302dc0e88477028204e400783c5008a0fc409f829d069a0044247844104b2130c25684f10bee14c406c8093036900461a6804507e2003c001847703a20a7405b85c70ba2171429880a90be203640dd81bd09de13c404a80930026004410d844704be0894016818d0a8e080c2d5843b08ba12742124045827205041e280b703a211dc0a08133001e01141a6813901aa1034021c3e307c2118402140d589fa0f1406a4045826604e40a083c3008a13f406ac3e3081901160a08139078600042084043812a12342ce80d88003003c000814108ee074414e80b7066a0d741a9809507fe149406c8115060a14a4297862f0be2173c0de84f1091e123410d8399083a143a007c13f026604e40a0847703a20354022800f01ae0f0c0b58043081a0f341f1846109fa0abe24685910635010e0a08139026604fc01e8043008a09541e18117023203cc3464269889206341578308843710b4217848f09e2040e2f885c4810f03ec1bb83c50206) (ReplayFast.packedGroup 6 0x2640488518802f002409e801680670cc42cc85ce804f07dc12b4017802e07f42fc4017804e013c0e5803303e2038401d8027006603840f8804f0396005c23c803d018a002408385d10b8a151405485f1020210dc21e807b09d206bc1ff829d09fa0a6c02f80850baa0e4c2ee84b28067013c0138009006616941b4805b00a2027c03f812702460f7407d82190575013e013804f00b217fc0fb80ae802f005c0768256806b0f84191401781da00cc1b480d101da009c01985a5013e0da40288081036201b40e5803d020a171c2e8854f0a8a02a400b86248067009c01a836301ba00cc22080950396002423280cc806b009c004806b0c6e072c07380ab006a02b2076c027037e07dc0f880e101da174401d8107804e03840f880d1020b11e419c846501ae01ec27e84e881db009c07081f103ee06fc01e85510a8a02a401d85a500da034403d801788ca0ce406284790206002414e829b0cee03b40de81bb0b9a058420a843d002e19242ae861102ea171c2b6809905920a042c7842509ba0c6a068c3e1035d00ee01a83e1073500d6220809500121194324803500f5009e0628009004e0cd41b6836306d211e401d81bf03ee07c4025844108ca19242e885c50b92151405485f30ad203c4068810106e60eac32c4101820603f408082370c7d040e14b8616820305fc0be815302a205742c282970c7d03f611e866281a30c0c1fb83308077009c1b6836906c60cd4004803b038e119412b8441019b192401a8624815f002415d82bd048a0934330826307ba03ec091403b815600ce312816f0361009e01381f1015603aa013c027014a034407240278066009c0fe803b0782104c208805f073e122201dc03b00f70e6c20d805e8077110404a81c1001200d403d864909fa0f64185836f0b6202ba01ac29d088202540258479038203142e885c90a8a02a42b48647053619dc0de81bb01da061c0b6823d0caa1844163810b05e9009e15d849701d203ac2ff80350912009c056808d0c4a0a7424082bd0066031400482330492094413180fd079a0f8c02f83dd05a20e4c01d80b10382012c32080cd0b2605840ae85510a8a02a418e817f033a06ea019c1f701d203ac2ff8033085103f620780110c250026017800881e30ff432240ed831211bc0dd40e38caa05ea06cc00d0331035e0e3848c81ab111426940b188d6118c1b040af824a18042b340a7830a0a140dd40a188b60c1418c409d83fa0daa04bc02f06d90256006833706c1014e0068052810b0704042408f838219f203dc47901c501c60fd85f880bb003406a4057812e1a4202ac1d504c1012627e82ec806f017403d403186d2176a007c1e30b750036047800c800f001c007803101c2050c2c0400f8062001c070800f00ae028400481350092048c07881270362017c0cb8589041500c60078037006202c41cd4031828600c201bc135006307c42c0400f84b2001c02b82470142043c09a8094801b0d041a1833d00a9001e01882590286001c0fa85f8800f00c400680d7000e0d642d6400781ae0f14038800706c6104a003c0a700e200c412c80070a12035c01b81d9048e097411980ab0252049c33080f304d60ddc273839308ea0a541ff80db0ba2171405485790be2036415b84f1018a09d433c81bd0c7e177c007407180620964003850901ae00dc0ec80a707c201c4057847501b501c606b80a707c20ce4003846100be0e4c05583cd0062096428483c5006e0764123825d0466171c2e885c50b1e02a42bc85f301b211e404e80e5016a19e41488071056e19dc0de827502c218fc2c382df05c2100c208409d80be0e4c1f083cd04ba0da4038c291018a0adc33b81bb0cf209d4320856300e2152427d809d031a0b14182831481b302ac06c40e3867a0352057c03104b2001c28480d7006e076405780e306d20d8c230848281c7077c32b85fb01d102be23c80af09aa036e2308339091902be19a80d506d1001e06b83c5000e10341f180a78062003609a8258800f00c406b83c50496003400380a702260e8c08240a7801a00c412c813501dd00ee22083690c45003601880d7015e003407180f2801b00c4057810d014e091c06b803704b2076412980fd0c4e0f8c27481270a861984220833d023a09ac133800d06ee139c0d8839f052a140c23a81df01b600ec062815b04f502be06b83c502260e8c303862906d203b41b140a78062035c1e282530156029c1c28101015e0fb2080c375020203f408940af806202ac06b80a7015e0f1407181130746181c314836901db0afc169839106ed038e129824701fa0e241c7854309ca0d6400884d681b3077c0c840d78062050c12c4031801204d4018408784721592018c0d7015600c41df83c5022e004c093838700bd004e08c80f10026021c2da40318062050c0f840b18762017a018c0ab01c602c4018834a816302c406bc0ef01ad02c605580e3001a020410f403783de12f412d8181069600dc1178105074e02c2064c35907720ba2059c4770baa040c246407780aa050c03b80548057033c0f180e8805300ac01481bc810b06f40dd81610a7d01de09e800880ab0d442d74053891e0bbc29085ce809302140d8401b843a121a007c16102ba12ca005c08d016a0392004c58103fa07c4005846308ca002409b8363003500262c081bf03ee07f40f3800b03e2)))) (q (q (ReplayFast.packedGroup 6 0x75c06d85d10af209e414a82b6809f00cc027406b821e054c05c40198012005c0ad806b0c6e0064073404f809e06ee04b8175092d013e013800900b2047c05881d5020a11d406d85c70ba217242a785a70a8a02a42b48083037601fc0c3804f0882012c1d4805b01fa06f427080a10a3618fc14c8676837b012c1d480b1099a19bc0ac83ab03fd061e0488187034d013e0418059009e005a0ddc0590106047c13f8016836f055c29e82ca836b066403280e8817b02f4198416d812e0792052c19902da0144052818880b302b402c4171823e02c421c843f02e2106427085ef0aa216340d14041807a010402b81a7018e061c044405980b206ce0ce862c80b304d402c41b1826a009a0d6c1cf0c7100be0cc806501d5002e017800a803f00bc00f40c9805e0322066c02f0199005e017801682b700bc0ad4007805e001a04ec02f013901460178050835700bc3064031805e00c207ac02f01e9003e017800e809b00bc02641a5805e195a065c02f0195029601780a4815700bc0554063805e018a032c02f00c9068601785fe833b00bc1ac4199805e0da206ec02f01b9065e01784bc832b00bc2934193805e078a0c8c02f03f5039601780e481cf00bc073418d805e07c20c4c02f09550616017836a82ff00bc274417d805e07aa0bac02f03f905ce017848482df00bc0f340cf805e033a04fc02f013d03a601780e881d700bc075411f805e001c09d811e827f049c1d582f4824711f42f0411f805e01640f8821f02de047a027c02f009e0f041b4841300231044008813e823f00bc05581f105760af4151829f0432085c0918193023d05b601783690b7d05ae00984ef09e213341118242822310e421f811108861052088c439087e0442050c133023a0dca03ec3e3078a01f42064035834e024c050803482d3094c1544167848e130a03cc3c50c0a148c03c410d8a9e02c40c4845908fe043426d844a82970b8c1dd861b029505961b381ae82c30f8c185406d80da0b2a080c3e3081a196c25186650201034609a800880e702c42a780730352054403f842306c901ce058854f0b1e05440d380d3040601cc08680d080ef0dd403b4001855e0002009c013000100ee01d8000815f02bc000415b8c76000203fc07f00010286050800081b7036c00040b9817200020acc17500010446088800080af015c00041558ca2000205fc0bf0001037e06f800080330064000415184fa00020a6c6410001052e17b8000828f10cc00041418a2e000209fc3ef000104f6188800082730c3c000413786260002099c3d50001049e1608000824b0c0c000412187a2000208ec3cf000102460488000822b0c1c000410f85860002086c3050001026604c8000820f0b14000409b81360002082c339000103b6232800081c70c5400040d3862e0002063c31b0001028e1eb800081270c6400040898a26000203bc2d70001012610a81a8806b01cc0c7402b8286002200ec16702d20b9a000c035000202240248009028e00740158077002e012601781430002024a00fc0650911000600f8009000201dc063801c803f007c0a1813507c1007e05686850003000400ec0e3009200d405683c106ba06bc06980a3003a007a071c0ad006a04cc0764049826a00bc09d804881a3151c0c740ad828600ca024c0ad006a0d7c1e38063059e039201ac0350092009a01ac02f01c600bc03b836101a211e4053800d0a1202c406b85c50be604d40a180ad06c6024c01a80ba81a300bc0248143026a02b408340a7805e0342005c0b1014e002c310403f807e197201ac301006901760ec8477052601742f285d080930d84082802f0092140c2858092809300bc082804901c7050c09d83630d150126017807706c204140ec8441001a038c0a1813b01260a5423a83ff091e17442e285c90af217c42b482b709e213bc11a823901160124266855f0bb20bca071c02f020a09e4068c13b000d01e6154810c80eb1734071406f80e60cc403a806f034d01ce0398079034d01260ec800d0a12110423a848f0b9215a42e285f10b8e169c11a823905660ad402480d1072e13c2024c47500920dec1d6866f0b4213bc1fa850c80930034024810f06fa0dfc17884e309be0b6c22e81ec821f0eb433785a10b52107a086c4f309ae0aaa082c083001200bc03b80c78262005a041c02f0c85016e0ae860e806704f4004401d83ce039c075801d0955007e1ef83e101a600bc082813500ee0d8c1b081e701ce03ac05a84ab0196031c00f805b038a0c8404a8301010611342278453035602c408684fd07fe11d40198490821b0a9c27a410786c6003a082c363037e01dc1b080e7001e03ac063801f03aa0c840d581950241011612d80448203091c2c140ed87820f841ae841281c30a2c11a82b68057052c0a68008802703840a180e1047208ec1088213041e08cc1e280ed005e12f400984c3096a04d40344013826a0f1425e8119000e0efc077801300560cd40068339034a1832015c1d7097a1424230802b0b8e153c2d381a909c602341e6812681770ffc05d402b891a02bc23b8359005503ee206863d00bd03b6070823900e300bc03840e1801208f4013c02f004d034616c839505e503361e2864c815f11d43384085818a0cca040c479037501fe04c85bc80db15fc2a5404f809e01660988008809f002409e855a8077) (ReplayFast.packedGroup 6 0x4140054003801e07840eb8011015e17142f885d10af211d400183ff09e212b400a82b7027608cc0214015802211d4001800f000207840eb80af0b8a17c41ff84ef098e09dc0b04013822a02f2008c1e100170674067800a801f029c0f0400b8326003c03080e880070a0c0c9829505790006056805900060f340008095020a0592000c00b00060474099811f009e00040e1829300b2120413c80b10022004c2b985710a9e18bc2f9807f030e19dc319814907f60b6404240138016000c1e6811f009e00040e1829304f20adc11f80210199004600183cd023e013c00080b1002215dc2e581ad02c900460cc800b0006028c08f804f0002070c1498279056e00bc119823f04e6066c0318051006e03aa005c11f009e000402c80b100160254008805900160254001811f009e00040e18293090209e405882b7002a01c406b85c70b8a17242f98569002604dc05d40138a9e004c04a80b1021a188431f85630486028421a81090751005602c800b012a00b2005c059003e047c02780010162004400a80230a9e01940cc811f009e00040e1829300b2120413c80b1056e006c00980d70ba202a4005813b04850056000804f023e02c401a4003823e013c00081c30526016424082790162005400e80290006153c2d3807f030e138427184c9099a00e42b885750aee18bc228867702b2146c2e68013093a044417281788073047c058804f04f2000c2d384e1099a00040e1854f030e00a400e8059002a02541498481056e09cc11c815902be0b7406186770c6a156404b859908220fc419940038052007402c8015012a047c027800103860a4c2408279016215042aa85730b2e171c2fa8677056e06b413982390116025c0b8841107e2048c2e080bf0006026403580748053007402c8015012a047c027800103860a4c24082790162080411a80e102ba01742b985710aea15dc04b854f0b1e169c317845100fe061c27084e30cee0a6c26484cb0c66146428d80b50bae044404781790082054c1b8849e803b016400a8095009e000408f80b10022047c00a801d0a9e163c058804f04f2169c27184e10052026401c84cd099200040e1818700b202541498481056e004c2b18633048601c408580d7086a17242b4803e8053047c0278001038609e405881a9042a00a201cc11f0162013c02c8015012a000401ac02d002315dc2e58010805b047c027800103860a4c02c848104f202c415b822100e2031431a4029823e02c402782790002070c02c8095035205540638107024e055c29d85d7093d007602c8015012a0072012c097092d005608f804f0002070c1498059090209e40588199002a0414014802f0ae615c42ba854f0b4e18bc2f8845100fe061c27084e30cee13242668035005a02340e18293046a057414d81b9016a009201ac059000212040278293023e070c33b80b104f2061c03f851902a218540ac85850c320cac258402f8332047c027800103860a4c13c8059056e08cc11f827300c603340d58117070610440a3839f00720b9a014c059002a007e082801b833205ca00ac11f009e00040e1829300b2120413c80b1002a006c2a7858f0b4e061c27084e309961334014801f013600bc15b8233047e09cc11c8063022e056410180ff018619dc299855902360ffc29b812e805f047c058804f04f200040e1801b0a9e061c03f829300b212042b8862f0cee00b60ac849d01ed007e058807f02a215f400f4029823e013c13c80150002070c02c848101c215c431780c5053500960cf80e5007a05da00fc0c70c2a00b200dc199023e013c00081c3052609e405885730b8e0adc0d68233047e09cc066806305fe04643028383084e006a00ac199023e013c00081c30526016424082790162019400f80230a9e163c2d384e109c613242668015011a0264072802f016a064431a80d70ba2171405485790be6020415b819f0026037c31f802902c61054199849b07f619ba00ac0490029008e032811f009e00040e1829300b2120413c80b10aaa15cc2e382b7035a08cc0c881b5030202d4301401f80ca066408f804f0002070c1498059090209e40588201003a153c2c785a709c60054046802f01ca064405a80d70c6a174411085e4802b06a40638421070200540db401d823e013c00080b10b8e00460d68070800302b402c8001012e05f400f81a5003a06841e2801101990076065804c800300740008021823e02c402781d301b217142f885f30ba215e42e3854f00b211d404a8279052a0ffc15b84ef00de08e411a84cd02b20b740608332803b05b400f805908ea047c02781d701b617142f885d10af209e414a83ff02d60ada007c193001e027c0d08195019603a2000c0010286013a000c199000205f4052801d00c60f0c0d280e90312032c01080230452044c1d282f8803b05140274001809e047c00e81d3033209e402c810508ea036c2e385d10b8a15e42f883c1003e018c012800102660ffc01a82b709de08d42668072806b074c13c828f051201ca000c05908ea013c08f81d301b6171c2d3858f0a9e09e405884e109c613340004025823e013c13c809b00ae0a540c482b701de15ba000c07f020a01540008035070201b200fc13b009d007602c8193003a02e40c2401d80ca064c0cc8233003e188c0c081830856007401280768173016423a811f009e)) (q (ReplayFast.packedGroup 5 0x66000800d00f1005e00680d0800f001c006c003026206cc23c813b0105000e0068097000604d4008c00100f500360008015078a0034202819d082100360008015078a003c0808105002a001c0768011000607642848279091a171c2e8854f015215e403f800d0522031433b818701c20adc0818519010d00360008015000e03b4082801100060764284848d0b8e169c13c800f078a00341e6805f09c6138425a8499098e13040b484e6801b005400380ed020a004400181d90a1212342e285f30ba215e42a285c70a9e09e40078031002e1104119800d056d005e00083c50a861034201865b00d203cc06e8128802b04ec00140138002096c1e28197077e196c07d40118002000c09d8044801f04d4001400d851a0a1c09682b1025601bc199807f05ba00142e681788017150c1d9805e80070024001801d0339000e004800302de04c400b862c80071894000c0010016000c006850309fe025c0118481001d0036005800300221204041400b8002141428080f880070004001850309fe04ec00540038026000c041800d02ea025c04e80190029003604180090026000c08281cb001a03b400f804b0882122c2e385d10b92153c2c785450ad203f402d83a9027e008400b401f803e0f040cc81af082218a41d0814a801b007c00481310019007e00084fd0375004e00080270a0601c2001c0010006004428184ff001f06cc0a2800e8023000c00080f509fa0322001c0010a0a000428080f4800302b400f8001004a000c005c0cd026a0f8a001c003003e009400381d3078a000400883ff052a11d408280ed015e171c2e885c50b92163c2a285790be617c42b4801309e213bc256813502fe1104014800b005a00bc015825d02cd00be1e4837b048100b608282dd01820b82005c01107fe004c001801f03a60a540ff800b04da134415b808901160bd2005c011000607fc1ff8013003e074c14a800100560f2404482f5008e022c2888519056e179c113800b044a02dc069402b802200040a68099007617a4005832d01c60b6c093810f099d00a600184410022041423a83ff05b203c41cb84af065a014c0608139027a0502012c13b003d008e0be84968043026c137851d02420494049401f8012004400ec0830262005a00ac18d004900460568011000204ec00a401b81da036200ac19d0cd1004600080330191003e04b8668801b02ac0c682bd07c6198415d4003800602b40384003800206c4008802b0036000c00a80ed004e0044015800f001a073c05984ad078a096c261401b87fe01f200ac007002304ec013400f836200040bf4003815a000a005c12501a9000e0b681e10006) (q (ReplayFast.packedGroup 3 0x400b800d078a00141f18019081a091c32d84a30cc9001600b800d002600440cc8441000606cc238846d0012001c0eb80ed0a1209e400d85c70ba217242a78579000a0adc143801d00aa054c0878091034615840c7849d0a92082200ec28704f21454104814f02a2068c0488066800b001c076800d0012075c13c8017002600440cc85090036171c2a7807f0b9215a42e285f30ba215142d3844103660414001847108da08d4045801d00aa054c087809102f60014178401d8116002411a823904f201fc30c851f0a2a168c2e98563003a030416e81ff05e20df41d6849f07fa138c09c832e803b00ec28c818b034d) (ReplayFast.packedGroup 1 0x15a005400780010006025c0054003801a000c0028479000206742028682800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok674307 : (runProg 5 (evenMask 217) (s674307,get4 s674307 0) p674307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  intro h15 h16 h60 h80 h94 h109 h116 h118 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have good : Claims4 f s674307 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u25 Z1256 25),Z2413,Z3902⟩,⟨(R u65 Z232 65),Z1523,Z2807,(R u65 Z232 65)⟩,⟨Z547,Z1871,Z3272,Z547⟩,⟨(R Z1040 u116 116),(R u41 Z2125 41),Z3641,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z66 65),(R u25 Z1343 25),(R u49 Z2531 49),(R u65 Z66 65)⟩,⟨Z276,Z1583,(R u124 Z2983 124),Z276⟩,⟨Z671,(R Z1973 u118 118),Z3337,Z671⟩,⟨Z1112,(R u105 Z2208 105),Z3726,Z1112⟩⟩,⟨⟨Z151,(R Z1417 u60 60),Z2647,Z151⟩,⟨(R u15 Z318 15),Z1723,(R (R u124 Z3101 124) u128 128),(R u15 Z318 15)⟩,⟨(R u16 (R u15 Z786 15) 16),Z2041,Z3509,(R u16 (R u15 Z786 15) 16)⟩,⟨Z1202,(R u124 Z2266 124),Z3806,Z1202⟩⟩,⟨⟨Z184,(R u89 Z1484 89),Z2748,Z184⟩,⟨Z398,Z1796,Z3182,Z398⟩,⟨Z943,Z2070,Z3557,Z943⟩,⟨Z1232,Z2370,Z3861,Z1232⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u89 Z1277 89),Z2435,Z3908⟩,⟨(R u65 Z239 65),Z1557,Z2840,(R u65 Z239 65)⟩,⟨(R u16 Z582 16),(R Z1897 u33 33),Z3279,(R u16 Z582 16)⟩,⟨Z1046,(R u105 Z2150 105),Z3654,Z1046⟩⟩,⟨⟨(R u1 Z101 1),(R u89 Z1370 89),(R u113 Z2557 113),(R u1 Z101 1)⟩,⟨Z286,Z1594,Z2991,Z286⟩,⟨(R (R Z723 u80 80) u94 94),Z1977,Z3392,(R (R Z723 u80 80) u94 94)⟩,⟨Z1121,Z2232,Z3763,Z1121⟩⟩,⟨⟨Z160,(R u124 Z1427 124),(R u49 Z2700 49),Z160⟩,⟨Z330,Z1731,Z3107,Z330⟩,⟨(R u16 Z791 16),Z2046,Z3522,(R u16 Z791 16)⟩,⟨Z1207,(R u41 Z2282 41),Z3828,Z1207⟩⟩,⟨⟨Z190,(R u89 Z1491 89),Z2753,Z190⟩,⟨(R Z404 u80 80),Z1818,(R (R (R Z3210 u94 94) u118 118) u128 128),(R Z404 u80 80)⟩,⟨Z969,Z2074,Z3581,Z969⟩,⟨Z1236,Z2374,Z3871,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u25 Z1290 25),(R (R Z2486 u80 80) u128 128),Z3915⟩,⟨Z257,(R u15 Z1561 15),Z2866,Z257⟩,⟨(R Z612 u80 80),Z1931,Z3321,(R Z612 u80 80)⟩,⟨Z1070,Z2169,Z3677,Z1070⟩⟩,⟨⟨(R u65 Z125 65),(R u89 Z1383 89),Z2600,(R u65 Z125 65)⟩,⟨Z290,(R u16 Z1609 16),Z3017,Z290⟩,⟨(R u16 (R u15 Z778 15) 16),Z2001,Z3399,(R u16 (R u15 Z778 15) 16)⟩,⟨(R (R Z1145 u94 94) u118 118),(R u124 Z2255 124),Z3771,(R (R Z1145 u94 94) u118 118)⟩⟩,⟨⟨Z174,(R u124 Z1433 124),(R u113 Z2725 113),Z174⟩,⟨(R Z352 u79 79),(R Z1760 u97 97),Z3121,(R Z352 u79 79)⟩,⟨Z895,Z2060,Z3534,Z895⟩,⟨Z1211,Z2338,Z3832,Z1211⟩⟩,⟨⟨(R u1 Z200 1),Z1509,Z2793,(R u1 Z200 1)⟩,⟨Z497,Z1841,Z3236,Z497⟩,⟨Z1004,(R u41 Z2085 41),Z3614,Z1004⟩,⟨Z1241,Z2382,Z3880,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u89 Z1317 89),(R u113 Z2507 113),(R u65 Z62 65)⟩,⟨Z266,Z1568,Z2946,Z266⟩,⟨(R Z617 u80 80),Z1948,Z3326,(R Z617 u80 80)⟩,⟨(R Z1094 u81 81),(R u41 Z2184 41),Z3686,(R Z1094 u81 81)⟩⟩,⟨⟨(R u65 Z129 65),Z1405,Z2638,(R u65 Z129 65)⟩,⟨(R u15 Z309 15),(R (R Z1654 u94 94) u128 128),(R u124 Z3034 124),(R u15 Z309 15)⟩,⟨(R u16 (R u15 Z782 15) 16),Z2033,Z3467,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1170,(R u124 Z2261 124),Z3778,Z1170⟩⟩,⟨⟨Z179,(R u124 Z1439 124),Z2743,Z179⟩,⟨Z376,Z1770,Z3158,Z376⟩,⟨(R Z933 u81 81),Z2065,Z3542,(R Z933 u81 81)⟩,⟨Z1219,Z2366,Z3852,Z1219⟩⟩,⟨⟨(R u1 Z213 1),Z1515,Z2797,(R u1 Z213 1)⟩,⟨Z501,Z1866,(R Z3261 u128 128),Z501⟩,⟨Z1011,Z2117,Z3619,Z1011⟩,⟨Z1245,(R u15 Z2398 15),Z3893,Z1245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2414,Z3903⟩,⟨(R u65 Z233 65),Z1553,Z2828,(R u65 Z233 65)⟩,⟨Z548,Z1873,Z3273,Z548⟩,⟨(R Z1041 u116 116),(R u105 Z2144 105),Z3644,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z68 65),(R u25 Z1345 25),(R u49 Z2532 49),(R u65 Z68 65)⟩,⟨Z277,Z1584,(R u124 Z2984 124),Z277⟩,⟨(R (R Z718 u80 80) u94 94),(R Z1974 u118 118),Z3339,(R (R Z718 u80 80) u94 94)⟩,⟨Z1117,(R u105 Z2209 105),Z3730,Z1117⟩⟩,⟨⟨Z153,(R Z1418 u60 60),(R u49 Z2688 49),Z153⟩,⟨Z319,Z1724,(R (R u124 (R Z3103 u116 116) 124) u128 128),Z319⟩,⟨(R u16 (R u15 Z787 15) 16),Z2042,Z3510,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1203,Z2267,Z3823,Z1203⟩⟩,⟨⟨Z185,(R u89 Z1485 89),Z2749,Z185⟩,⟨(R Z400 u80 80),Z1798,Z3184,(R Z400 u80 80)⟩,⟨Z955,Z2071,Z3559,Z955⟩,⟨Z1233,Z2371,Z3866,Z1233⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2456,Z3909⟩,⟨Z244,Z1558,Z2863,Z244⟩,⟨(R u16 Z584 16),(R (R Z1923 u97 97) u109 109),Z3284,(R u16 Z584 16)⟩,⟨Z1050,(R u105 Z2151 105),Z3658,Z1050⟩⟩,⟨⟨(R u1 Z104 1),(R u89 Z1379 89),(R u113 Z2558 113),(R u1 Z104 1)⟩,⟨Z287,Z1597,(R Z2997 u121 121),Z287⟩,⟨(R u16 (R u15 Z732 15) 16),Z1986,Z3393,(R u16 (R u15 Z732 15) 16)⟩,⟨(R Z1142 u94 94),Z2238,Z3765,(R Z1142 u94 94)⟩⟩,⟨⟨Z161,(R u124 Z1430 124),Z2705,Z161⟩,⟨Z332,(R Z1736 u33 33),Z3108,Z332⟩,⟨(R u16 Z795 16),Z2047,Z3524,(R u16 Z795 16)⟩,⟨Z1208,(R u41 Z2294 41),Z3829,Z1208⟩⟩,⟨⟨Z191,(R u89 Z1492 89),Z2754,Z191⟩,⟨(R Z405 u80 80),Z1822,Z3211,(R Z405 u80 80)⟩,⟨Z989,Z2075,Z3586,Z989⟩,⟨Z1237,Z2375,Z3874,Z1237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u25 Z1292 25),(R (R Z2487 u80 80) u128 128),Z3916⟩,⟨Z259,Z1562,(R (R (R Z2887 u116 116) u118 118) u128 128),Z259⟩,⟨(R Z613 u80 80),Z1933,Z3323,(R Z613 u80 80)⟩,⟨Z1071,Z2170,Z3679,Z1071⟩⟩,⟨⟨(R u65 Z126 65),Z1394,(R u113 Z2615 113),(R u65 Z126 65)⟩,⟨Z298,(R u16 Z1612 16),(R (R Z3023 u57 57) u60 60),Z298⟩,⟨(R u16 (R u15 Z779 15) 16),Z2002,Z3445,(R u16 (R u15 Z779 15) 16)⟩,⟨(R (R Z1146 u94 94) u118 118),Z2256,Z3773,(R (R Z1146 u94 94) u118 118)⟩⟩,⟨⟨Z175,(R u124 Z1436 124),(R u113 Z2726 113),Z175⟩,⟨Z353,(R Z1761 u97 97),(R Z3130 u57 57),Z353⟩,⟨Z896,Z2061,Z3536,Z896⟩,⟨Z1212,Z2343,Z3842,Z1212⟩⟩,⟨⟨(R u1 Z201 1),Z1511,Z2794,(R u1 Z201 1)⟩,⟨Z498,Z1843,Z3256,Z498⟩,⟨Z1006,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z3615,Z1006⟩,⟨Z1242,(R u15 Z2392 15),Z3881,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u89 Z1323 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z63 65)⟩,⟨Z267,Z1571,Z2963,Z267⟩,⟨(R Z643 u9 9),Z1950,Z3327,(R Z643 u9 9)⟩,⟨Z1095,(R u105 Z2197 105),Z3699,Z1095⟩⟩,⟨⟨Z139,Z1406,Z2640,Z139⟩,⟨Z310,(R (R (R Z1655 u80 80) u94 94) u128 128),(R u124 Z3035 124),Z310⟩,⟨(R u16 (R u15 Z783 15) 16),Z2034,Z3493,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1172,(R u124 Z2263 124),Z3783,Z1172⟩⟩,⟨⟨Z180,(R u124 Z1440 124),Z2744,Z180⟩,⟨Z389,Z1771,Z3168,Z389⟩,⟨Z936,Z2066,Z3543,Z936⟩,⟨Z1220,Z2367,Z3854,Z1220⟩⟩,⟨⟨(R u65 Z221 65),Z1517,Z2801,(R u65 Z221 65)⟩,⟨(R Z509 u73 73),(R Z1868 u116 116),(R Z3262 u128 128),(R Z509 u73 73)⟩,⟨Z1012,(R u41 Z2118 41),Z3620,Z1012⟩,⟨Z1246,Z2399,Z3896,Z1246⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u89 Z1272 89),Z2416,Z3904⟩,⟨(R u65 Z237 65),Z1555,Z2831,(R u65 Z237 65)⟩,⟨(R (R Z564 u73 73) u79 79),Z1874,Z3274,(R (R Z564 u73 73) u79 79)⟩,⟨Z1044,(R u105 Z2147 105),Z3647,Z1044⟩⟩,⟨⟨(R u65 Z71 65),(R u25 Z1356 25),Z2548,(R u65 Z71 65)⟩,⟨Z284,Z1586,(R u124 Z2985 124),Z284⟩,⟨(R (R Z720 u80 80) u94 94),(R Z1975 u118 118),Z3341,(R (R Z720 u80 80) u94 94)⟩,⟨Z1118,(R u105 Z2211 105),Z3756,Z1118⟩⟩,⟨⟨Z154,Z1425,(R u49 Z2698 49),Z154⟩,⟨(R u15 Z320 15),Z1725,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R u15 Z320 15)⟩,⟨(R u16 Z789 16),Z2043,Z3515,(R u16 Z789 16)⟩,⟨Z1204,(R u124 Z2268 124),Z3826,Z1204⟩⟩,⟨⟨Z186,(R u89 Z1486 89),Z2750,Z186⟩,⟨(R Z401 u80 80),Z1800,(R (R Z3207 u94 94) u128 128),(R Z401 u80 80)⟩,⟨(R Z962 u17 17),Z2072,Z3560,(R Z962 u17 17)⟩,⟨Z1234,Z2372,Z3868,Z1234⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z1288,(R (R Z2484 u80 80) u128 128),Z3910⟩,⟨Z247,(R u15 Z1559 15),Z2864,Z247⟩,⟨Z594,Z1924,Z3319,Z594⟩,⟨(R Z1067 u17 17),(R u105 Z2152 105),Z3668,(R Z1067 u17 17)⟩⟩,⟨⟨(R u65 Z115 65),(R u89 Z1380 89),(R u49 Z2579 49),(R u65 Z115 65)⟩,⟨Z288,(R Z1605 u79 79),Z2999,Z288⟩,⟨(R u16 (R u15 Z734 15) 16),Z1998,Z3394,(R u16 (R u15 Z734 15) 16)⟩,⟨(R (R Z1143 u94 94) u118 118),(R Z2246 u60 60),Z3767,(R (R Z1143 u94 94) u118 118)⟩⟩,⟨⟨Z172,Z1431,(R u113 Z2719 113),Z172⟩,⟨Z333,Z1749,Z3109,Z333⟩,⟨(R u16 Z797 16),Z2049,Z3525,(R u16 Z797 16)⟩,⟨Z1209,Z2329,Z3830,Z1209⟩⟩,⟨⟨Z194,Z1502,Z2790,Z194⟩,⟨Z479,Z1833,Z3233,Z479⟩,⟨Z997,Z2076,Z3598,Z997⟩,⟨Z1238,(R Z2376 u109 109),Z3875,Z1238⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u25 Z1297 25),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z45 1)⟩,⟨Z260,(R u15 Z1563 15),(R (R (R Z2888 u116 116) u118 118) u128 128),Z260⟩,⟨(R Z614 u80 80),Z1945,Z3324,(R Z614 u80 80)⟩,⟨Z1072,(R u41 Z2171 41),Z3680,Z1072⟩⟩,⟨⟨(R u65 Z127 65),Z1399,Z2634,(R u65 Z127 65)⟩,⟨Z300,(R u16 Z1618 16),(R u124 Z3031 124),Z300⟩,⟨(R u16 (R u15 Z780 15) 16),Z2030,Z3446,(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1147 u94 94) u118 118),(R u124 Z2259 124),Z3774,(R (R Z1147 u94 94) u118 118)⟩⟩,⟨⟨Z176,Z1437,Z2736,Z176⟩,⟨(R u16 Z364 16),(R Z1762 u97 97),Z3133,(R u16 Z364 16)⟩,⟨Z898,Z2063,Z3538,Z898⟩,⟨Z1214,Z2346,Z3843,Z1214⟩⟩,⟨⟨(R u1 Z206 1),Z1513,Z2795,(R u1 Z206 1)⟩,⟨Z499,Z1844,(R Z3259 u128 128),Z499⟩,⟨Z1009,(R u105 Z2101 105),Z3616,Z1009⟩,⟨Z1243,Z2396,Z3882,Z1243⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u89 Z1324 89),(R u49 Z2523 49),(R u65 Z64 65)⟩,⟨Z268,(R u15 Z1573 15),Z2964,Z268⟩,⟨Z652,Z1965,Z3328,Z652⟩,⟨Z1100,(R u105 Z2200 105),Z3703,Z1100⟩⟩,⟨⟨Z141,Z1408,Z2641,Z141⟩,⟨(R u15 Z315 15),(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z3051 u121 121),(R u15 Z315 15)⟩,⟨(R u16 (R u15 Z784 15) 16),Z2036,Z3496,(R u16 (R u15 Z784 15) 16)⟩,⟨Z1173,Z2264,Z3787,Z1173⟩⟩,⟨⟨Z181,Z1447,Z2745,Z181⟩,⟨Z392,Z1772,Z3177,Z392⟩,⟨Z941,Z2067,Z3553,Z941⟩,⟨Z1229,Z2368,Z3855,Z1229⟩⟩,⟨⟨(R u65 Z225 65),Z1518,Z2802,(R u65 Z225 65)⟩,⟨(R Z510 u73 73),(R Z1869 u116 116),Z3266,(R Z510 u73 73)⟩,⟨Z1014,(R u41 Z2119 41),Z3637,Z1014⟩,⟨Z1247,(R u15 Z2400 15),Z3897,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u89 Z1273 89),(R (R Z2434 u79 79) u109 109),Z3907⟩,⟨(R u65 Z238 65),(R u15 Z1556 15),Z2839,(R u65 Z238 65)⟩,⟨Z565,Z1875,Z3278,Z565⟩,⟨Z1045,(R u105 Z2149 105),Z3651,Z1045⟩⟩,⟨⟨Z88,(R u89 Z1368 89),(R u113 Z2556 113),Z88⟩,⟨Z285,Z1588,Z2990,Z285⟩,⟨(R (R Z721 u80 80) u94 94),(R Z1976 u118 118),Z3376,(R (R Z721 u80 80) u94 94)⟩,⟨Z1119,(R u105 Z2212 105),Z3761,Z1119⟩⟩,⟨⟨Z157,Z1426,(R u49 Z2699 49),Z157⟩,⟨Z329,Z1728,Z3105,Z329⟩,⟨(R u16 Z790 16),Z2044,Z3521,(R u16 Z790 16)⟩,⟨Z1205,(R u124 Z2269 124),Z3827,Z1205⟩⟩,⟨⟨Z187,(R u89 Z1490 89),Z2751,Z187⟩,⟨(R Z403 u80 80),(R Z1817 u97 97),(R (R (R Z3208 u94 94) u118 118) u128 128),(R Z403 u80 80)⟩,⟨Z968,Z2073,Z3561,Z968⟩,⟨Z1235,Z2373,Z3869,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u25 Z1289 25),(R (R Z2485 u80 80) u128 128),Z3911⟩,⟨Z251,Z1560,Z2865,Z251⟩,⟨Z605,Z1929,Z3320,Z605⟩,⟨(R Z1068 u17 17),(R u105 Z2153 105),Z3672,(R Z1068 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),(R u89 Z1381 89),(R u49 Z2590 49),(R u65 Z116 65)⟩,⟨Z289,Z1606,Z3016,Z289⟩,⟨(R u15 Z750 15),Z1999,Z3397,(R u15 Z750 15)⟩,⟨(R Z1144 u118 118),Z2254,Z3769,(R Z1144 u118 118)⟩⟩,⟨⟨Z173,Z1432,(R u113 Z2724 113),Z173⟩,⟨Z336,Z1751,Z3119,Z336⟩,⟨Z894,Z2058,Z3528,Z894⟩,⟨Z1210,Z2337,Z3831,Z1210⟩⟩,⟨⟨(R u1 Z195 1),Z1508,Z2791,(R u1 Z195 1)⟩,⟨Z496,Z1839,Z3235,Z496⟩,⟨Z1003,Z2077,Z3613,Z1003⟩,⟨Z1239,(R Z2380 u109 109),Z3879,Z1239⟩⟩⟩,⟨⟨⟨Z61,(R u89 Z1316 89),(R u113 Z2506 113),Z61⟩,⟨Z263,(R u15 Z1567 15),(R (R (R Z2892 u116 116) u118 118) u128 128),Z263⟩,⟨(R Z616 u80 80),Z1947,Z3325,(R Z616 u80 80)⟩,⟨Z1076,(R u41 Z2173 41),Z3682,Z1076⟩⟩,⟨⟨(R u65 Z128 65),Z1402,Z2635,(R u65 Z128 65)⟩,⟨(R u15 Z308 15),Z1628,(R u124 Z3032 124),(R u15 Z308 15)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2031,Z3465,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1148,Z2260,Z3776,Z1148⟩⟩,⟨⟨Z178,(R u124 Z1438 124),Z2742,Z178⟩,⟨(R u16 Z371 16),(R Z1763 u97 97),Z3135,(R u16 Z371 16)⟩,⟨(R Z907 u17 17),Z2064,Z3539,(R Z907 u17 17)⟩,⟨Z1216,Z2349,Z3847,Z1216⟩⟩,⟨⟨(R u1 Z212 1),Z1514,Z2796,(R u1 Z212 1)⟩,⟨Z500,(R Z1865 u116 116),(R Z3260 u128 128),Z500⟩,⟨Z1010,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z3617,Z1010⟩,⟨Z1244,(R u15 Z2397 15),Z3886,Z1244⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1341,(R u49 Z2527 49),(R u65 Z65 65)⟩,⟨Z275,Z1581,(R (R Z2970 u57 57) u60 60),Z275⟩,⟨(R (R (R Z670 u73 73) u79 79) u109 109),Z1968,Z3332,(R (R (R Z670 u73 73) u79 79) u109 109)⟩,⟨Z1101,(R u105 Z2207 105),Z3706,Z1101⟩⟩,⟨⟨Z150,Z1411,Z2644,Z150⟩,⟨Z316,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128),Z316⟩,⟨(R u16 (R u15 Z785 15) 16),Z2040,Z3500,(R u16 (R u15 Z785 15) 16)⟩,⟨Z1201,(R u124 Z2265 124),Z3803,Z1201⟩⟩,⟨⟨Z182,(R u25 Z1465 25),Z2747,Z182⟩,⟨Z395,(R Z1789 u33 33),Z3181,Z395⟩,⟨Z942,Z2069,Z3555,Z942⟩,⟨Z1230,Z2369,Z3857,Z1230⟩⟩,⟨⟨(R u65 Z231 65),Z1520,Z2803,(R u65 Z231 65)⟩,⟨Z512,(R Z1870 u116 116),Z3268,Z512⟩,⟨Z1015,(R u41 Z2120 41),Z3639,Z1015⟩,⟨Z1249,(R u15 Z2402 15),Z3901,Z1249⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p674307 ok674307)

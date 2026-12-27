import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050110474928310) (lf 57349) (lf 57349)) (node (lf 48929945329673) (lf 3178861) (lf 48929945329673) (lf 48929945329673)) (lf 16979959965) (lf 68725718605853)) (node (node (lf 22541666230281) (lf 141304359002353) (lf 22541666230281) (lf 22541666230281)) (node (lf 88521357582479) (lf 1966192) (lf 88521357582479) (lf 88521357582479)) (lf 57730333745161) (lf 193520556802136)) (node (node (lf 24740957888517) (lf 3424537) (lf 24740957888517) (lf 24740957888517)) (lf 7046766629) (lf 61029271330887) (lf 66528037642281)) (node (node (lf 7600842271574581174406) (lf 3342663) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1071953480082833550) (lf 14564384967) (lf 140203907735727))) (node (node (node (lf 2483200005) (lf 69827377979483) (lf 2483200005) (lf 2483200005)) (node (lf 32437673631771) (lf 3178869) (lf 32437673631771) (lf 32437673631771)) (lf 1613893) (lf 123709890863261)) (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (lf 123705863954577) (lf 1663051) (lf 876647)) (node (node (lf 112709673787525) (lf 3408159) (lf 112709673787525) (lf 112709673787525)) (lf 58827831877675) (lf 122609439662223) (lf 109412288176133265261412394)) (node (node (lf 6493974569610265067656) (lf 3490125) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 483381) (lf 53332287332425) (lf 1657386792662171752))) (node (node (node (lf 1006706695) (lf 1711436586065756268) (lf 1006706695) (lf 1006706695)) (node (lf 51129237020685) (lf 3187075) (lf 51129237020685) (lf 51129237020685)) (lf 1026932878649892996) (lf 53332690001951)) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (lf 55528357404677) (lf 51132458688581) (lf 6778560549)) (node (node (lf 43431850270731) (lf 3326251) (lf 43431850270731) (lf 43431850270731)) (lf 1351104630041640972) (lf 5973385285) (lf 62129722662957)) (node (node (lf 86321931657349) (lf 3178841) (lf 86321931657349) (lf 86321931657349)) (lf 12148056213) (lf 119311441666201) (lf 13724918087123332661300))) (node (node (node (lf 13355835527) (lf 8523833439) (lf 13355835527) (lf 13355835527)) (node (lf 10805813389) (lf 3408255) (lf 10805813389) (lf 10805813389)) (lf 118210990497927) (lf 140202833862815)) (node (node (lf 13624369291) (lf 3408145) (lf 13624369291) (lf 13624369291)) (lf 1324083581899038726) (lf 112713566560397) (lf 16577847527)) (node (node (lf 87420906365063) (lf 3277113) (lf 87420906365063) (lf 87420906365063)) (lf 3154468903) (lf 16443416773) (lf 69826572574799)) (node (node (lf 100615985504407) (lf 3539297) (lf 100615985504407) (lf 100615985504407)) (lf 483355) (lf 6376104027) (lf 69827109511255)))) (node (node (node (node (lf 1106053) (lf 8121131097) (lf 1106053) (lf 1106053)) (node (lf 84122774184073) (lf 3244399) (lf 84122774184073) (lf 84122774184073)) (lf 138550948757660) (lf 68725987057741)) (node (node (lf 79790579942186610048679940) (lf 141304358904033) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 122606218043535) (lf 12101532535098123534344) (lf 141302345490593)) (node (node (lf 81000833945388945089052676) (lf 3195163) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 97318121824421) (lf 12322920488879339946054) (lf 108807751456828358694338600)) (node (node (lf 1224988445433233416) (lf 3457353) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 132503030849709) (lf 16577716439) (lf 131407411798191))) (node (node (node (lf 9463472261) (lf 68727731871803) (lf 9463472261) (lf 9463472261)) (node (lf 10404369013426366930954) (lf 3309941) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 11953940565910847266820) (lf 139103053717661)) (node (node (lf 110512261177481) (lf 3285391) (lf 110512261177481) (lf 110512261177481)) (lf 123705863905425) (lf 58829979623499) (lf 1925351)) (node (node (lf 95118293049477) (lf 3260709) (lf 95118293049477) (lf 95118293049477)) (lf 10994736881380184383498) (lf 1071970524325265550) (lf 16846250187)) (node (node (lf 792721505079378056) (lf 3440975) (lf 792721505079378056) (lf 792721505079378056)) (lf 1532087) (lf 48933972287513) (lf 141303419363505))) (node (node (node (lf 1543626759) (lf 1711436585663037532) (lf 1543626759) (lf 1543626759)) (node (lf 1279072873654468620) (lf 3277179) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 47834058006599) (lf 69825364451407)) (node (node (lf 2885902347) (lf 3260681) (lf 2885902347) (lf 2885902347)) (lf 95119098552453) (lf 51132458688525) (lf 134155788124324)) (node (node (lf 25840603766799) (lf 3506477) (lf 25840603766799) (lf 25840603766799)) (lf 11068532857727317475340) (lf 7852499029) (lf 68726792429645)) (node (node (lf 117108257235077) (lf 3342685) (lf 117108257235077) (lf 117108257235077)) (lf 16577388695) (lf 123709622493337) (lf 139104933028021))) (node (node (node (lf 7305658333200028598407) (lf 141304358953183) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 127007486173319) (lf 140202699514015)) (node (node (lf 15944059559947) (lf 3522833) (lf 15944059559947) (lf 15944059559947)) (lf 96218610196615) (lf 990904631520952460) (lf 16577781927)) (node (node (lf 113810124972175) (lf 3277119) (lf 113810124972175) (lf 113810124972175)) (lf 7449468943) (lf 1761367) (lf 61030076637231)) (node (node (lf 118209782161559) (lf 3260771) (lf 118209782161559) (lf 118209782161559)) (lf 8254873627) (lf 6376087627) (lf 1684415537855905878)))) (node (node (node (node (lf 1089541) (lf 1153058410315284696) (lf 1089541) (lf 1089541)) (node (lf 720660063086346376) (lf 3342703) (lf 720660063086346376) (lf 720660063086346376)) (lf 1040443) (lf 51132995575837)) (node (node (lf 110510650499207) (lf 141303956250849) (lf 110510650499207) (lf 110510650499207)) (lf 999887088878043278) (lf 119310502125705) (lf 1153045214564942040)) (node (node (lf 86321394720907) (lf 3326235) (lf 86321394720907) (lf 86321394720907)) (lf 96768366002340) (lf 12322920488879339913230) (lf 7315742795)) (node (node (lf 149534722326536) (lf 3244363) (lf 149534722326536) (lf 149534722326536)) (lf 97318390276241) (lf 16577650839) (lf 140203773255855))) (node (node (node (lf 10000375941) (lf 140204713140411) (lf 10000375941) (lf 10000375941)) (node (lf 102814874558603) (lf 3252619) (lf 102814874558603) (lf 102814874558603)) (lf 112713432342661) (lf 1135030266232471708)) (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1008894837821472912) (lf 129206509478091) (lf 7852597349)) (node (node (lf 6346382602072256233604) (lf 3211559) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 129204361732267) (lf 712789) (lf 68727060930667)) (node (node (lf 29139004497941) (lf 3162451) (lf 29139004497941) (lf 29139004497941)) (lf 434197) (lf 66526426767385) (lf 140753663541424))) (node (node (node (lf 4765048839) (lf 16980599005) (lf 4765048839) (lf 4765048839)) (node (lf 86322065875085) (lf 3391869) (lf 86322065875085) (lf 86322065875085)) (lf 47833655336967) (lf 69825364353055)) (node (node (lf 9597722763) (lf 3244301) (lf 9597722763) (lf 9597722763)) (lf 125905424130181) (lf 59929625468941) (lf 7047274567)) (node (node (lf 43432789794823) (lf 3162419) (lf 43432789794823) (lf 43432789794823)) (lf 11611234469) (lf 7852433429) (lf 110016824868412175078228012)) (node (node (lf 954862087519248516) (lf 3293535) (lf 954862087519248516) (lf 954862087519248516)) (lf 991285) (lf 136904298930377) (lf 139104664461525))) (node (node (node (lf 40133315338247) (lf 140204310388959) (lf 40133315338247) (lf 40133315338247)) (node (lf 2080595991) (lf 1294366) (lf 2080595991) (lf 2080595991)) (lf 1035945575865442438) (lf 1144036915261587614)) (node (node (lf 42333143932939) (lf 3277077) (lf 42333143932939) (lf 42333143932939)) (lf 127004935774343) (lf 120960037978252) (lf 62129454243913)) (node (node (lf 113811198697611) (lf 3178821) (lf 113811198697611) (lf 113811198697611)) (lf 131403519221927) (lf 5973401623) (lf 110621361574202983892762670)) (node (node (lf 963870386017198214) (lf 3424615) (lf 963870386017198214) (lf 963870386017198214)) (lf 12550758555) (lf 6107521051) (lf 136905775440087)))) (node (node (node (node (lf 4630585349) (lf 140754200477912) (lf 4630585349) (lf 4630585349)) (node (lf 972865490711134344) (lf 3457393) (lf 972865490711134344) (lf 972865490711134344)) (lf 3959808031) (lf 123709890928845)) (node (node (lf 84122371432581) (lf 1157563659344281824) (lf 84122371432581) (lf 84122371432581)) (lf 88521357631633) (lf 110514207752328) (lf 1153045214564909216)) (node (node (lf 112710479093899) (lf 3473693) (lf 112710479093899) (lf 112710479093899)) (lf 1400875) (lf 131406606491851) (lf 7449960491)) (node (node (lf 97316511015049) (lf 3375437) (lf 97316511015049) (lf 97316511015049)) (lf 797232803100295312) (lf 66526963769431) (lf 1974385))) (node (node (node (lf 13221666949) (lf 139654822969530) (lf 13221666949) (lf 13221666949)) (node (lf 102265185853578) (lf 3424633) (lf 102265185853578) (lf 102265185853578)) (lf 125908377247941) (lf 69825498701915)) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (lf 24741763391493) (lf 128656686547147) (lf 7315693637)) (node (node (lf 7527046286980976582788) (lf 3522857) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 129204361715851) (lf 1761493) (lf 68726792478765)) (node (node (lf 10182836931263069331460) (lf 3293523) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 7852171285) (lf 123709622509769) (lf 68727597867109))) (node (node (node (lf 11208302727) (lf 1153060609606975708) (lf 11208302727) (lf 11208302727)) (node (lf 121506572230797) (lf 3506557) (lf 121506572230797) (lf 121506572230797)) (lf 118211393167559) (lf 140202833862871)) (node (node (lf 10403045515) (lf 3244303) (lf 10403045515) (lf 10403045515)) (lf 1026919682631049348) (lf 12249124504285601153036) (lf 7449927719)) (node (node (lf 81605370723245044522893318) (lf 3309875) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 11879686285) (lf 14564368533) (lf 62129856929839)) (node (node (lf 1252047977422454807) (lf 3440993) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 8120508441) (lf 9150593986187843240136) (lf 1135043461982617780))) (node (node (node (lf 22541129293829) (lf 1153061709118554334) (lf 22541129293829) (lf 22541129293829)) (node (lf 52228882882575) (lf 1638472) (lf 52228882882575) (lf 52228882882575)) (lf 48933166964745) (lf 1585320401457348696)) (node (node (lf 42332338626565) (lf 3277079) (lf 42332338626565) (lf 42332338626565)) (lf 1384489) (lf 43435743043599) (lf 62129454227529)) (node (node (lf 113811198828687) (lf 3162439) (lf 113811198828687) (lf 113811198828687)) (lf 792729753094504590) (lf 7986667591) (lf 140203907735783)) (node (node (lf 48929945346069) (lf 3309929) (lf 48929945346069) (lf 48929945346069)) (lf 16980074653) (lf 68725987057755) (lf 140204310323383))))) (node (node (node (node (node (lf 90117) (lf 2039929) (lf 90117) (lf 90117)) (node (lf 5972893717) (lf 3244397) (lf 5972893717) (lf 5972893717)) (lf 102266662387868) (lf 53332555767885)) (node (node (lf 40133852274697) (lf 141304359002337) (lf 40133852274697) (lf 40133852274697)) (node (lf 122606352326807) (lf 2031736) (lf 122606352326807) (lf 122606352326807)) (lf 12101532535098123534404) (lf 141302345490653)) (node (node (lf 42333143932933) (lf 3473689) (lf 42333143932933) (lf 42333143932933)) (lf 57727112224777) (lf 52232104501263) (lf 62129453998121)) (node (node (lf 7600842271574514024582) (lf 3375433) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1071952929991475342) (lf 16577667287) (lf 132507191861423))) (node (node (node (lf 4630683653) (lf 69827377979451) (lf 4630683653) (lf 4630683653)) (node (lf 50029859676187) (lf 3195253) (lf 50029859676187) (lf 50029859676187)) (lf 46734412161093) (lf 139103322218653)) (node (node (lf 110512261111941) (lf 3227907) (lf 110512261111941) (lf 110512261111941)) (lf 88521223381137) (lf 50033081294923) (lf 194620672491620)) (node (node (lf 95118293082253) (lf 3522847) (lf 95118293082253) (lf 95118293082253)) (lf 58826892337163) (lf 131405532684431) (lf 16846282987)) (node (node (lf 720655664502898824) (lf 3539277) (lf 720655664502898824) (lf 720655664502898824)) (lf 20535787572) (lf 66526963769429) (lf 202317723713644))) (node (node (node (lf 1543577607) (lf 1711436586065756252) (lf 1543577607) (lf 1543577607)) (node (lf 1279038238836817932) (lf 3195259) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 1026937276696404100) (lf 69825498701903)) (node (node (lf 1812062219) (lf 3424519) (lf 1812062219) (lf 1812062219)) (lf 10773348927599102173188) (lf 59928551710789) (lf 16443547845)) (node (node (lf 17043571204103) (lf 3391789) (lf 17043571204103) (lf 17043571204103)) (lf 1351139264859291684) (lf 7852466261) (lf 68727060930637)) (node (node (lf 99516339658901) (lf 3211609) (lf 99516339658901) (lf 99516339658901)) (lf 16443154597) (lf 136903762043033) (lf 13724936101521842143284))) (node (node (node (lf 11208417415) (lf 8523735135) (lf 11208417415) (lf 11208417415)) (node (lf 121506840682637) (lf 3441023) (lf 121506840682637) (lf 121506840682637)) (lf 127007083520135) (lf 140202699579599)) (node (node (lf 13624500363) (lf 3440913) (lf 13624500363) (lf 13624500363)) (lf 1324114368224616454) (lf 121509793849485) (lf 16040911047)) (node (node (lf 96216999387271) (lf 3309881) (lf 96216999387271) (lf 96216999387271)) (lf 3154468879) (lf 14295802005) (lf 69826572574767)) (node (node (lf 118208171548823) (lf 3162467) (lf 118208171548823) (lf 118208171548823)) (lf 1007675) (lf 6241869899) (lf 66528440279127)))) (node (node (node (node (lf 1138821) (lf 8121032793) (lf 1138821) (lf 1138821)) (node (lf 119307280507017) (lf 3260783) (lf 119307280507017) (lf 119307280507017)) (lf 138550546104476) (lf 53332555702301)) (node (node (lf 79791760605869319544422404) (lf 141304224751857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 720663361889681550) (lf 12101532535098123517960) (lf 141302345474265)) (node (node (lf 81000834017446539126980612) (lf 3244315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 92919941079177) (lf 12322848423038629232654) (lf 1925227)) (node (node (lf 1224988445433233416) (lf 3490121) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 97318524493969) (lf 14967038103) (lf 140203773452495))) (node (node (node (lf 10000343173) (lf 13946297033705294348346) (lf 10000343173) (lf 10000343173)) (node (lf 10404369013426501148682) (lf 3342709) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 11953940565911115702276) (lf 139103053652125)) (node (node (lf 110512261243017) (lf 3293443) (lf 110512261243017) (lf 110512261243017)) (lf 725166411895472272) (lf 50033081278475) (lf 15705358564)) (node (node (lf 112710479093893) (lf 3309861) (lf 112710479093893) (lf 112710479093893)) (lf 10994736881380318601226) (lf 1071978770998050958) (lf 16846250155)) (node (node (lf 792721505079361672) (lf 3457359) (lf 792721505079361672) (lf 792721505079361672)) (lf 12483739828) (lf 66526963769417) (lf 17181843694))) (node (node (node (lf 2617368583) (lf 141304224768245) (lf 2617368583) (lf 2617368583)) (node (lf 10478164980977407000588) (lf 3309947) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 56630151028807) (lf 52232909873183)) (node (node (lf 5033385995) (lf 3326217) (lf 5033385995) (lf 5033385995)) (lf 125905692598437) (lf 59928551710733) (lf 1892455)) (node (node (lf 43432789811215) (lf 3522861) (lf 43432789811215) (lf 43432789811215)) (lf 1351139264859242508) (lf 6241820693) (lf 68726792429613)) (node (node (lf 117110136316053) (lf 3211615) (lf 117110136316053) (lf 117110136316053)) (lf 135252212498582) (lf 136903762026697) (lf 136905641205973))) (node (node (node (lf 1122313) (lf 141304358887647) (lf 1122313) (lf 1122313)) (node (lf 8117288054694580748428) (lf 1179664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 963883583378350214) (lf 1144037465621446862)) (node (node (lf 24740152582155) (lf 3178773) (lf 24740152582155) (lf 24740152582155)) (lf 127005338443943) (lf 112713499443340) (lf 15503777959)) (node (node (lf 113811198713999) (lf 3309887) (lf 113811198713999) (lf 113811198713999)) (lf 11142328842320922066958) (lf 6376071255) (lf 69826438291535)) (node (node (lf 100615985488007) (lf 3309923) (lf 100615985488007) (lf 100615985488007)) (lf 1532075) (lf 8255168603) (lf 140204444672231)))) (node (node (node (node (lf 872488965) (lf 140754200477940) (lf 872488965) (lf 872488965)) (node (lf 7969714099905612644488) (lf 3375473) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 385055) (lf 68725718556701)) (node (node (lf 92919001325703) (lf 1157564759124410608) (lf 92919001325703) (lf 92919001325703)) (lf 999887088878010510) (lf 119310502109321) (lf 1013431976714764448)) (node (node (lf 95117487743115) (lf 3375389) (lf 95117487743115) (lf 95117487743115)) (lf 92919873962120) (lf 122609439695047) (lf 7315742763)) (node (node (lf 88520417992845) (lf 3260747) (lf 88520417992845) (lf 88520417992845)) (lf 132503030833321) (lf 9076798002144061472918) (lf 9372026984762366017742))) (node (node (node (lf 11074117765) (lf 139105067163835) (lf 11074117765) (lf 11074117765)) (node (lf 102815008776331) (lf 3277175) (lf 102815008776331) (lf 102815008776331)) (lf 125908377215173) (lf 1135028616360984732)) (node (node (lf 7379454317793297612932) (lf 3416479) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1008894837687255184) (lf 113813212455051) (lf 7047258181)) (node (node (lf 7526974222789667537028) (lf 3260711) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 129204227498123) (lf 745557) (lf 62129722712141)) (node (node (lf 46731190542357) (lf 3195219) (lf 46731190542357) (lf 46731190542357)) (lf 958517) (lf 103971162662587912732344344) (lf 140753663541424))) (node (node (node (lf 79187223900077411688054791) (lf 17249050869) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10537361557) (lf 3416479) (lf 10537361557) (lf 10537361557)) (lf 56629748359175) (lf 105785658228184424664186910)) (node (node (lf 10403029131) (lf 3293453) (lf 10403029131) (lf 10403029131)) (lf 125905692565637) (lf 12249124504285601153092) (lf 7047274535)) (node (node (lf 43433863536647) (lf 3195187) (lf 43433863536647) (lf 43433863536647)) (lf 95119232770189) (lf 14832836821) (lf 1957999)) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (lf 335897) (lf 123709622395033) (lf 139104664461493))) (node (node (node (lf 40133852209159) (lf 9445881521099734106334) (lf 40133852209159) (lf 40133852209159)) (node (lf 2080595983) (lf 1376296) (lf 2080595983) (lf 2080595983)) (lf 1646665) (lf 1843297)) (node (node (lf 42334217674763) (lf 3293461) (lf 42334217674763) (lf 42334217674763)) (lf 819750800968704134) (lf 1695823) (lf 62129454243881)) (node (node (lf 96217938911367) (lf 3260741) (lf 96217938911367) (lf 96217938911367)) (lf 96218744414351) (lf 6376054855) (lf 140203907735787)) (node (node (lf 963870386419851398) (lf 3539303) (lf 963870386419851398) (lf 963870386419851398)) (lf 16845856923) (lf 8255135771) (lf 136905775440055)))) (node (node (node (node (lf 1409392645) (lf 140754200461528) (lf 1409392645) (lf 1409392645)) (node (lf 972865490711117960) (lf 3482023) (lf 972865490711117960) (lf 972865490711117960)) (lf 8523309087) (lf 139103322218709)) (node (node (lf 92918464454789) (lf 3162371) (lf 92918464454789) (lf 92918464454789)) (lf 123705863954589) (lf 972888033719779464) (lf 1153045214430691488)) (node (node (lf 112711552835723) (lf 3490077) (lf 112711552835723) (lf 112711552835723)) (lf 32438747504683) (lf 122609439694991) (lf 8255266891)) (node (node (lf 88520417976457) (lf 3391821) (lf 88520417976457) (lf 88520417976457)) (lf 1080961229026328744) (lf 53332287348761) (lf 62129856946281))) (node (node (node (lf 13221798021) (lf 2072701) (lf 13221798021) (lf 13221798021)) (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 117111747289221) (lf 53332690034719)) (node (node (lf 1006739467) (lf 3514795) (lf 1006739467) (lf 1006739467)) (lf 55528357437477) (lf 128656552321162) (lf 7315693605)) (node (node (lf 1171471) (lf 3244331) (lf 1171471) (lf 1171471)) (lf 1053944578930204810) (lf 1753300) (lf 59930564993069)) (node (node (lf 10182981046451145187332) (lf 3342675) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1482917) (lf 136904298930391) (lf 68727597867093))) (node (node (node (lf 13355786375) (lf 2089087) (lf 13355786375) (lf 13355786375)) (node (lf 14832345243) (lf 3539325) (lf 14832345243) (lf 14832345243)) (lf 127007486189767) (lf 123710025162911)) (node (node (lf 11476787339) (lf 3293455) (lf 11476787339) (lf 11476787339)) (lf 1368103) (lf 100344827939107644646129676) (lf 7986798663)) (node (node (lf 87420906365067) (lf 3326259) (lf 87420906365067) (lf 87420906365067)) (lf 11611185293) (lf 14832804037) (lf 69826572574823)) (node (node (lf 1252047977019793414) (lf 3473761) (lf 1252047977019793414) (lf 1252047977019793414)) (lf 1405189057927249944) (lf 8265118743802991411352) (lf 1135041811574325428))) (node (node (node (lf 40133315338245) (lf 1153061708850118878) (lf 40133315338245) (lf 40133315338245)) (node (lf 6375596047) (lf 1671244) (lf 6375596047) (lf 6375596047)) (lf 57730333745221) (lf 1585320401457348696)) (node (node (lf 24740957921293) (lf 3293463) (lf 24740957921293) (lf 24740957921293)) (lf 2751782921) (lf 61029271330891) (lf 62129454227497)) (node (node (lf 6420178585566483398790) (lf 3211591) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1071953480082866342) (lf 5839052823) (lf 132507192058063)) (node (node (lf 48929945346057) (lf 3342697) (lf 48929945346057) (lf 48929945346057)) (lf 12148121757) (lf 53332555816989) (lf 140204310192311))))) (node (node (node (node (node (lf 90119) (lf 66528306077785) (lf 90119) (lf 90119)) (node (lf 5972893705) (lf 3260781) (lf 5972893705) (lf 5972893705)) (lf 138550948823212) (lf 68725987057749)) (node (node (lf 40134926016521) (lf 141304358969585) (lf 40134926016521) (lf 40134926016521)) (node (lf 87421577519247) (lf 2064508) (lf 87421577519247) (lf 87421577519247)) (lf 12101460469257547055112) (lf 123710025212065)) (node (node (lf 42334217674757) (lf 3522841) (lf 42334217674757) (lf 42334217674757)) (lf 7046766601) (lf 61028197523471) (lf 66527500509225)) (node (node (lf 1187857) (lf 3408201) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 14564384919) (lf 140203773485263))) (node (node (node (lf 4630814725) (lf 68727732002907) (lf 4630814725) (lf 4630814725)) (node (lf 50029725442059) (lf 3228021) (lf 50029725442059) (lf 50029725442059)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 92919001391241) (lf 3252619) (lf 92919001391241) (lf 92919001391241)) (lf 123705863938201) (lf 58829174317131) (lf 1892581)) (node (node (lf 112710479126669) (lf 3178789) (lf 112710479126669) (lf 112710479126669)) (lf 32438747488267) (lf 1071978770998051014) (lf 16040943819)) (node (node (lf 792713258540826760) (lf 3359055) (lf 792713258540826760) (lf 792713258540826760)) (lf 1499317) (lf 53332287332377) (lf 202317723713640))) (node (node (node (lf 2617319431) (lf 1711436586065690716) (lf 2617319431) (lf 2617319431)) (node (lf 10478164980977407000588) (lf 3219847) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1026937276964839556) (lf 53332689936415)) (node (node (lf 2885804043) (lf 3522823) (lf 2885804043) (lf 2885804043)) (lf 10773348927599370608644) (lf 42336231399437) (lf 16443547813)) (node (node (lf 25839664226311) (lf 3440941) (lf 25839664226311) (lf 25839664226311)) (lf 11068532857727317475340) (lf 5973385237) (lf 68727060930605)) (node (node (lf 117108525703317) (lf 3342681) (lf 117108525703317) (lf 117108525703317)) (lf 12282290327) (lf 123709622493385) (lf 139104933028069))) (node (node (node (lf 13355901063) (lf 14093884496544902529118) (lf 13355901063) (lf 13355901063)) (node (lf 10537312397) (lf 3473791) (lf 10537312397) (lf 10537312397)) (lf 127008023109831) (lf 122609976598687)) (node (node (lf 7453250302387237781643) (lf 3457297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1324114368627269638) (lf 121509793800333) (lf 16040911015)) (node (node (lf 113809185431687) (lf 3326265) (lf 113809185431687) (lf 113809185431687)) (lf 7449468971) (lf 16443416725) (lf 62129856700463)) (node (node (lf 100615582834823) (lf 3195235) (lf 100615582834823) (lf 100615582834823)) (lf 3959775259) (lf 8255152219) (lf 1684415537923154022)))) (node (node (node (node (lf 1138823) (lf 13872496543863466164312) (lf 1138823) (lf 1138823)) (node (lf 119307817394325) (lf 3285391) (lf 119307817394325) (lf 119307817394325)) (lf 483375) (lf 68725987057693)) (node (node (lf 84122371432583) (lf 141304224751841) (lf 84122371432583) (lf 84122371432583)) (lf 8191075032088930599054) (lf 119310502125765) (lf 123709890961569)) (node (node (lf 81000834017453136196747268) (lf 3277083) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 97318121824393) (lf 12322920480632667160590) (lf 7449976939)) (node (node (lf 149534722342924) (lf 3539273) (lf 149534722342924) (lf 149534722342924)) (lf 132503030849705) (lf 16577650887) (lf 140203773452463))) (node (node (node (lf 11074084997) (lf 13946306040904549089338) (lf 11074084997) (lf 11074084997)) (node (lf 87421711769739) (lf 3162487) (lf 87421711769739) (lf 87421711769739)) (lf 117111747322053) (lf 1135030266232471756)) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1008894837821505688) (lf 12175328519691929477130) (lf 1876069)) (node (node (lf 112711552835717) (lf 3326245) (lf 112711552835717) (lf 112711552835717)) (lf 102816082665643) (lf 1071978770998018190) (lf 15772246187)) (node (node (lf 1220629) (lf 3490127) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 53332287234073) (lf 140753663541424))) (node (node (node (lf 4764852231) (lf 17249050875) (lf 4764852231) (lf 4764852231)) (node (lf 1279072873654419468) (lf 3342715) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 43435608825863) (lf 69825364418639)) (node (node (lf 5033517067) (lf 3391755) (lf 5033517067) (lf 5033517067)) (lf 99517145063557) (lf 59929625468997) (lf 7449944167)) (node (node (lf 43433863553039) (lf 3359023) (lf 43433863553039) (lf 43433863553039)) (lf 11879686315) (lf 7852433477) (lf 59930162339885)) (node (node (lf 117108525670533) (lf 3244383) (lf 117108525670533) (lf 117108525670533)) (lf 434217) (lf 119311307448473) (lf 136905641205941))) (node (node (node (lf 13745036271623) (lf 140204578889967) (lf 13745036271623) (lf 13745036271623)) (node (lf 1302559) (lf 1245208) (lf 1302559) (lf 1302559)) (lf 1035941177416278150) (lf 1008928926440472734)) (node (node (lf 42332338626571) (lf 3195157) (lf 42332338626571) (lf 42332338626571)) (lf 100616656707719) (lf 120960038027404) (lf 1108016365720617126)) (node (node (lf 96217938911371) (lf 3350935) (lf 96217938911371) (lf 96217938911371)) (lf 97318524510375) (lf 5973401671) (lf 61029808201775)) (node (node (lf 118208171532423) (lf 3342691) (lf 118208171532423) (lf 118208171532423)) (lf 1532059) (lf 6376087579) (lf 140204444672215)))) (node (node (node (node (lf 1409359877) (lf 1153058410315284696) (lf 1409359877) (lf 1409359877)) (node (lf 972865490711134356) (lf 3408241) (lf 972865490711134356) (lf 972865490711134356)) (lf 1040431) (lf 68725718491165)) (node (node (lf 110511187370119) (lf 1157564759124410592) (lf 110511187370119) (lf 110511187370119)) (lf 999886538786652302) (lf 118760746303684) (lf 9445746397716005191840)) (node (node (lf 112709673787531) (lf 3391773) (lf 112709673787531) (lf 112709673787531)) (lf 96768366002312) (lf 131405532717255) (lf 8255299691)) (node (node (lf 97316511015053) (lf 3293515) (lf 97316511015053) (lf 97316511015053)) (lf 132503030833297) (lf 1777753) (lf 9372026984762366017710))) (node (node (node (lf 13221601413) (lf 140204578791611) (lf 13221601413) (lf 13221601413)) (node (lf 86871888846986) (lf 3309943) (lf 86871888846986) (lf 86871888846986)) (lf 117111478853765) (lf 1826911)) (node (node (lf 7379454317793767399558) (lf 3424517) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1351717) (lf 129206375243915) (lf 7047258149)) (node (node (lf 7527046286980976582794) (lf 3309863) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 102816082649227) (lf 745559) (lf 62129722712109)) (node (node (lf 29139004465157) (lf 3227987) (lf 29139004465157) (lf 29139004465157)) (lf 3557072917) (lf 103972048137830297584173080) (lf 17181843632))) (node (node (node (lf 9597689991) (lf 17249050845) (lf 9597689991) (lf 9597689991)) (node (lf 121506572230805) (lf 3441021) (lf 121506572230805) (lf 121506572230805)) (lf 12027736550504451858438) (lf 105785658223678075989245982)) (node (node (lf 11476770955) (lf 3326221) (lf 11476770955) (lf 11476770955)) (lf 810742502202318980) (lf 12249052438445024641036) (lf 7986864231)) (node (node (lf 43433863667727) (lf 3227955) (lf 43433863667727) (lf 43433863667727)) (lf 11611234445) (lf 14564368581) (lf 69826572574827)) (node (node (lf 47830836387863) (lf 3375457) (lf 47830836387863) (lf 47830836387863)) (lf 991273) (lf 136904298930329) (lf 139104664330421))) (node (node (node (lf 40134925950983) (lf 1153061709118619886) (lf 40134925950983) (lf 40134925950983)) (node (lf 52228882915343) (lf 1409068) (lf 52228882915343) (lf 52228882915343)) (lf 48933166964805) (lf 53332690051161)) (node (node (lf 15944059559941) (lf 3326229) (lf 15944059559941) (lf 15944059559941)) (lf 1035927981128999046) (lf 52232104534087) (lf 66527500755017)) (node (node (lf 113810124955783) (lf 3293509) (lf 113810124955783) (lf 113810124955783)) (lf 131403384971431) (lf 7986733143) (lf 132507192090831)) (node (node (lf 1253401) (lf 3178857) (lf 1253401) (lf 1253401)) (lf 12550774941) (lf 1810525) (lf 136905775308983)))) (node (node (node (node (lf 2483134469) (lf 2056315) (lf 2483134469) (lf 2483134469)) (node (lf 1269787) (lf 3506545) (lf 1269787) (lf 1269787)) (lf 8523210783) (lf 123709890928797)) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (lf 88521357598865) (lf 118760746303624) (lf 843877)) (node (node (lf 86321394720901) (lf 3522845) (lf 86321394720901) (lf 86321394720901)) (lf 25841543503883) (lf 131405532717199) (lf 8255266859)) (node (node (lf 97316510998665) (lf 3440973) (lf 97316510998665) (lf 97316510998665)) (lf 1080961229026328720) (lf 66526426882121) (lf 1657386792662171752))) (node (node (node (lf 7231862348606289805445) (lf 68727732019293) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15944730714125) (lf 3473785) (lf 15944730714125) (lf 15944730714125)) (lf 125907840311429) (lf 53332690001999)) (node (node (lf 1812045835) (lf 3547567) (lf 1812045835) (lf 1812045835)) (lf 29140078338053) (lf 128656686538890) (lf 7852564549)) (node (node (lf 17043571204107) (lf 3260715) (lf 17043571204107) (lf 17043571204107)) (lf 1053944579064422538) (lf 1744981) (lf 68727060930661)) (node (node (lf 10182981059645284720644) (lf 3359063) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1482901) (lf 123709622509721) (lf 68727597867061))) (node (node (node (lf 10134610055) (lf 69827243663455) (lf 10134610055) (lf 10134610055)) (node (lf 88521223348365) (lf 3359103) (lf 88521223348365) (lf 88521223348365)) (lf 113812943986823) (lf 140202833862863)) (node (node (lf 13624270987) (lf 3326223) (lf 13624270987) (lf 13624270987)) (lf 25841275035655) (lf 12249124504285601103884) (lf 6912794663)) (node (node (lf 96216999387275) (lf 3178809) (lf 96216999387275) (lf 96216999387275)) (lf 792728653582860428) (lf 16443482325) (lf 62129856897103)) (node (node (lf 1252047977422446598) (lf 3490145) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 1531963) (lf 9150593986187843240088) (lf 2023543))) (node (node (node (lf 40133852209157) (lf 1148555360443678942) (lf 40133852209157) (lf 40133852209157)) (node (lf 10551960965571011592206) (lf 1687630) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 48933166948361) (lf 193520556818524)) (node (node (lf 42333143965709) (lf 3326231) (lf 42333143965709) (lf 42333143965709)) (lf 57727112241161) (lf 52232104534031) (lf 66527500738633)) (node (node (lf 7600770206283894702214) (lf 3260743) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8781442908838841073806) (lf 103367511432038939215052822) (lf 132507192058031)) (node (node (lf 5972893719) (lf 3359083) (lf 5972893719) (lf 5972893719)) (lf 16980025517) (lf 68725718605901) (lf 1144050661371723990))))) (node (node (node (node (node (lf 141837671120900) (lf 8121131113) (lf 141837671120900) (lf 141837671120900)) (node (lf 10330573011789929414664) (lf 3211631) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 138550948823196) (lf 53332555767837)) (node (node (lf 40134926082057) (lf 141304358969569) (lf 40134926082057) (lf 40134926082057)) (node (lf 122606218076311) (lf 2080894) (lf 122606218076311) (lf 122606218076311)) (lf 12101532526851584983048) (lf 141302345490649)) (node (node (lf 42334217805837) (lf 3162395) (lf 42334217805837) (lf 42334217805837)) (lf 10920940888539839889416) (lf 61029271330831) (lf 108807751488355205487820840)) (node (node (lf 9346855575561) (lf 3424585) (lf 9346855575561) (lf 9346855575561)) (lf 97318524526737) (lf 14967038151) (lf 140203773485231))) (node (node (node (lf 78582687194285503361908741) (lf 68727732002875) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10404369013426501156891) (lf 3277173) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 42336097181701) (lf 121510330736797)) (node (node (lf 110511187435657) (lf 3260675) (lf 110511187435657) (lf 110511187435657)) (lf 123705863938193) (lf 43435877294091) (lf 1925349)) (node (node (lf 112711552868493) (lf 3227941) (lf 112711552868493) (lf 112711552868493)) (lf 10994520702001000833034) (lf 999912930287337614) (lf 16040943787)) (node (node (lf 792721505079378060) (lf 3408207) (lf 792721505079378060) (lf 792721505079378060)) (lf 1532085) (lf 66526426865737) (lf 202317723697256))) (node (node (node (lf 4764803079) (lf 14020088513050675347548) (lf 4764803079) (lf 4764803079)) (node (lf 1279072873654468628) (lf 3244411) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 1630279) (lf 69825498701855)) (node (node (lf 5033287691) (lf 3178761) (lf 5033287691) (lf 5033287691)) (lf 99517413531813) (lf 59929625469003) (lf 15369543845)) (node (node (lf 43431850270727) (lf 3457325) (lf 43431850270727) (lf 43431850270727)) (lf 1351139264859291660) (lf 6241820741) (lf 62129722466349)) (node (node (lf 99516071190661) (lf 3244381) (lf 99516071190661) (lf 99516071190661)) (lf 16577388711) (lf 136904298930389) (lf 139104933028053))) (node (node (node (lf 13356032135) (lf 141304358953199) (lf 13356032135) (lf 13356032135)) (node (lf 121506572181645) (lf 3506559) (lf 121506572181645) (lf 121506572181645)) (lf 118211393151111) (lf 140202699579551)) (node (node (lf 1155085) (lf 3490065) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 120960038027460) (lf 16577781959)) (node (node (lf 96217938927759) (lf 3211583) (lf 96217938927759) (lf 96217938927759)) (lf 3154436111) (lf 9003002018649834291348) (lf 69826438324303)) (node (node (lf 118207768879239) (lf 3228003) (lf 118207768879239) (lf 118207768879239)) (lf 8254873643) (lf 6241869851) (lf 1684412239321022550)))) (node (node (node (node (lf 9262121092) (lf 141303956283609) (lf 9262121092) (lf 9262121092)) (node (lf 119307280490633) (lf 3309935) (lf 119307280490633) (lf 119307280490633)) (lf 483359) (lf 68725718556749)) (node (node (lf 92918464454791) (lf 141304224686305) (lf 92918464454791) (lf 92918464454791)) (lf 999887088878043286) (lf 110514274869385) (lf 141302345474209)) (node (node (lf 81000834017453136398098436) (lf 3293467) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (lf 792726454291169416) (lf 12322920488879339945998) (lf 8255283307)) (node (node (lf 149534722342920) (lf 3162443) (lf 149534722342920) (lf 149534722342920)) (lf 132503030849681) (lf 14430036119) (lf 131407143362735))) (node (node (node (lf 13221568645) (lf 140204713140459) (lf 13221568645) (lf 13221568645)) (node (lf 102815008792731) (lf 3211639) (lf 102815008792731) (lf 102815008792731)) (lf 125907840344261) (lf 1008927826794610844)) (node (node (lf 7379382255801213173892) (lf 3326211) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1008894837821505680) (lf 12175328519692063694858) (lf 7315726437)) (node (node (lf 112711552966797) (lf 3162407) (lf 112711552966797) (lf 112711552966797)) (lf 96218878664843) (lf 8781650092016033906830) (lf 1126030764498567338)) (node (node (lf 15944596496389) (lf 3539279) (lf 15944596496389) (lf 15944596496389)) (lf 434213) (lf 66526963769369) (lf 16175186096))) (node (node (node (lf 4764917767) (lf 16980599029) (lf 4764917767) (lf 4764917767)) (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 56630687899719) (lf 52232641437727)) (node (node (lf 80396297311661228071944203) (lf 3178765) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 125906229469349) (lf 59928551661581) (lf 7986815079)) (node (node (lf 43433863536651) (lf 3522863) (lf 43433863536651) (lf 43433863536651)) (lf 97318390292621) (lf 5704818709) (lf 68726792233005)) (node (node (lf 954862087519273109) (lf 3277151) (lf 954862087519273109) (lf 954862087519273109)) (lf 434201) (lf 136903762026649) (lf 136905641074869))) (node (node (node (lf 22541129293831) (lf 140204578824415) (lf 22541129293831) (lf 22541129293831)) (node (lf 17044242358287) (lf 1277980) (lf 17044242358287) (lf 17044242358287)) (lf 1035945575462789254) (lf 1144037465621446814)) (node (node (lf 24740957888523) (lf 3227925) (lf 24740957888523) (lf 24740957888523)) (lf 127005875314855) (lf 990904631520952460) (lf 66528037642343)) (node (node (lf 113810124955787) (lf 3547567) (lf 113810124955787) (lf 113810124955787)) (lf 97318524477583) (lf 7986683991) (lf 69826438094895)) (node (node (lf 118209782210711) (lf 3359079) (lf 118209782210711) (lf 118209782210711)) (lf 2056379) (lf 8255135819) (lf 140204444672183)))) (node (node (node (node (lf 2483101701) (lf 136905708437720) (lf 2483101701) (lf 2483101701)) (node (lf 972861642219094152) (lf 3441009) (lf 972861642219094152) (lf 972861642219094152)) (lf 1040415) (lf 105181121517887267174711324)) (node (node (lf 110512261111943) (lf 1157564759124345056) (lf 110512261111943) (lf 110512261111943)) (lf 88521357631641) (lf 972888033719779464) (lf 1153045214564941984)) (node (node (lf 95118293049483) (lf 3440925) (lf 95118293049483) (lf 95118293049483)) (lf 96768365985928) (lf 113813078204559) (lf 7449960523)) (node (node (lf 88520417992841) (lf 3342667) (lf 88520417992841) (lf 88520417992841)) (lf 132503030800529) (lf 53332287348809) (lf 9372022478413690945710))) (node (node (node (lf 11074183301) (lf 138555311341754) (lf 11074183301) (lf 11074183301)) (node (lf 102265051635850) (lf 3342711) (lf 102265051635850) (lf 102265051635850)) (lf 125907571875973) (lf 53332690034767)) (node (node (lf 7379454317793767399556) (lf 3449251) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 29140078370853) (lf 129206509461643) (lf 7852630117)) (node (node (lf 7527046286980775231620) (lf 3424553) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 129205167055019) (lf 185823505596500) (lf 68726792478797)) (node (node (lf 46732801187861) (lf 3277139) (lf 46732801187861) (lf 46732801187861)) (lf 7852171301) (lf 103972048106303450790821912) (lf 2007157))) (node (node (node (lf 10134560903) (lf 16980549853) (lf 10134560903) (lf 10134560903)) (node (lf 10537361549) (lf 3473789) (lf 10537361549) (lf 10537361549)) (lf 12027736550504854511622) (lf 123710025162959)) (node (node (lf 13624254603) (lf 3211535) (lf 13624254603) (lf 13624254603)) (lf 1026919682362613892) (lf 12249124496039062568972) (lf 7449927751)) (node (node (lf 81604190059559036492267526) (lf 3277107) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 11879686309) (lf 16443449557) (lf 62129856929871)) (node (node (lf 1252017190694215686) (lf 3408225) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 991257) (lf 136903761928345) (lf 1135043461982748852))) (node (node (node (lf 13745036271621) (lf 1153061709118619870) (lf 13745036271621) (lf 13745036271621)) (node (lf 6375596059) (lf 1425454) (lf 6375596059) (lf 6375596059)) (lf 40136939708425) (lf 1585320401457348696)) (node (node (lf 24740152582149) (lf 3211543) (lf 24740152582149) (lf 24740152582149)) (lf 1035927981531652230) (lf 61028197556295) (lf 66528037642341)) (node (node (lf 113811198697607) (lf 3342661) (lf 113811198697607) (lf 113811198697607)) (lf 131403384938639) (lf 6376054807) (lf 132507192090799)) (node (node (lf 1677910037) (lf 3211625) (lf 1677910037) (lf 1677910037)) (lf 16980074669) (lf 53332555817037) (lf 140204310323415)))) (node (node (node (node (lf 4630618117) (lf 69827377979499) (lf 4630618117) (lf 4630618117)) (node (lf 17044376608779) (lf 3539313) (lf 17044376608779) (lf 17044376608779)) (lf 1432213954629058590) (lf 139103322218701)) (node (node (lf 92919001325701) (lf 3195139) (lf 92919001325701) (lf 92919001325701)) (lf 123705863954585) (lf 118760746287240) (lf 876645)) (node (node (lf 95117487743109) (lf 3359007) (lf 95117487743109) (lf 95117487743109)) (lf 58827026571307) (lf 131406606491847) (lf 7181262891)) (node (node (lf 97317584773261) (lf 3457357) (lf 97317584773261) (lf 97317584773261)) (lf 1080961228892078224) (lf 48934106505241) (lf 1657386792662171752))) (node (node (node (lf 1105927) (lf 14020088513050675347548) (lf 1105927) (lf 1105927)) (node (lf 51129237069837) (lf 3539321) (lf 51129237069837) (lf 51129237069837)) (lf 954875284611965060) (lf 69825498701911)) (node (node (lf 2885787659) (lf 3358983) (lf 2885787659) (lf 2885787659)) (lf 55528894341157) (lf 1679437) (lf 7852564517)) (node (node (lf 25839664226315) (lf 3309867) (lf 25839664226315) (lf 25839664226315)) (lf 1417261) (lf 6241853525) (lf 62129722662989)) (node (node (lf 10182981059645553156100) (lf 3424599) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 2007221) (lf 136903762043081) (lf 68727329169461))) (node (node (node (lf 11208351879) (lf 8523833455) (lf 11208351879) (lf 11208351879)) (node (lf 10805813397) (lf 3383707) (lf 10805813397) (lf 10805813397)) (lf 127008023060679) (lf 123710025097375)) (node (node (lf 11476885643) (lf 3375377) (lf 11476885643) (lf 11476885643)) (lf 56627600613383) (lf 121509793849541) (lf 108203214782563847118569510)) (node (node (lf 113809185431691) (lf 3211577) (lf 113809185431691) (lf 113809185431691)) (lf 1433647) (lf 14832803989) (lf 62129856897071)) (node (node (lf 87421443301511) (lf 3514795) (lf 87421443301511) (lf 87421443301511)) (lf 483371) (lf 9150562459341049888920) (lf 69827109511271))) (node (node (node (lf 40134925950981) (lf 141304359002361) (lf 40134925950981) (lf 40134925950981)) (node (lf 122606352326811) (lf 1835104) (lf 122606352326811) (lf 122606352326811)) (lf 57729259970569) (lf 193520556818520)) (node (node (lf 42334217707533) (lf 3408153) (lf 42334217707533) (lf 42334217707533)) (lf 2751766537) (lf 61028197556239) (lf 66528037642313)) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1071953480082866318) (lf 14967054551) (lf 140203907735759)) (node (node (lf 1677893641) (lf 3391851) (lf 1677893641) (lf 1677893641)) (lf 16980025501) (lf 51133398229021) (lf 1117028512710705334))))))
set_option maxRecDepth 524288 in
private def p700508 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c54387ed103215fc5b34c1f8a4e29f25b3c7ed173a0efc1d583ef10ed20565358a6f14da18b413681ad185629ac5378a6d054606b440a8c270aa6307c1e48214902b0ec400d81b911de229446888eb113a25445358a6f14da0a8c0d68b670b86085410d81e70b2202641d18c25102930ae1518a8307aa2cf453980a50436154c614c5850a75309e29d85c303d20852612c00f07ba02e41d581090f9212fc5bc4b43811a2d0a611cc1714d918b6535862d14e12e060b0800e969b023c5c0462d94de0a640d68b4f14de18b45414b458592003a316c25b053218b45a685530a7607bc5a24b4d96be2d32316c25b05322c2c3168b9f103216145a24c21982e303c29d4c1f8aa620625a7c3d707aa29b45398b3d014a078c5a74b7d8cce07bc147462d96fa12fc607862c983b250c5288845109215443e0869f0d7e20b460dc3e706852d3e5a7821a955b21dc43c86e11559306629d8c178b8630560f182149827069c0d5815b168530465418c0f8aa6157440d4c0d8e021e7a605cb6914e9302620b8a70980f1b741714aaf955e29f2602c38d14ed300e5c188de98031eac5404abf957e14ea573cae714f12d565c487aa847b08f405e801b07c20ec45aa4bff93a6243a5fec083031d2fee4588a2a97f3052c0c74bf787a62bda5fac3950f692fce4598a5110892fc620b8a8697df297c48f4bed9182237a5f5c3cb17d329cc1738a7697cf1ac43e04be58ea61dfc2878a7c97c72f345854be19146001a5efc84317bb1c3c4164bdb800e08a45e5cbcb11452f663ba877b0d552f5e3da8a80972f2e5c33f4911916224425eac9c70c2d2f4e51889b497a31e041bd4bcf86a20c420ddc1bb0c8219f25e6c7ef10f52ebe5d781be97131de45c44bcb9462242a5e4c77f0f652f1e1eb83d3150629cc4458af2978b2bb45434bc392a20e8a5aac3a312a2255444e88a511d6242c5aa81be978316942a88bbf8d022b244244bbd87d2210a5ddc8f117732b3c0034bb78cc61dfc2924bb585ce205c18887f305960d44355877706f506ee340867d0a8a18ec0dd8bb38a6e2ec64758a4113612ebe1d18bad91d62eae520895097531df43bb86aa974f02ac5394ba587ae2a0a4e5ca4513952e8e200862b14ea03fc53d4ba190b619aa5cfc5910b120a3a5cec8130b06206a5cdc55110852e663408b97831e2e564ed8b93943623925c8cb91097e18b25c8c5530c4e29ec07f8a7516832d045b44b8f90322a0a5c6cb6f0d012b6e44e89b10a6d27764ee8adb10892d365a6881897171d1c3d18b530cf92e263b986aa970f20445414b8590362a0a5c1ca5f12992e0604d800e96ff2b243404b7d94f6189c29d4b7b921628c44aa4b798a7218b25bbca5111662dd64eb867c96e70f741df83aa96e319f45b7cb530f4d2db650d8a1896d729f43bf8a8096d30fec1fa83aa96cf2d3c5b14b65877221225b1c2150436015c0f94885910a2a0a5b0c9df13b9240651d89008e47196443b887b0e4620da49cc8bd12712d7e3fa881894bb297c52e4b5d8b2a16ac10d80a714f12d6e2a9862c96b328545abca5314a12d562998228813b027453c4b539432286c4ed4b5190ee2a1a5a7c5530a752b265648a50969b0f243f7828f051605a43354b4b93ae19da5a4c6350c860a440b48a7c968f154c2bf853a968b15fc1474b438132003a5a0c1e104292cfe0ad800e967b0f5459b821096771fd42e188149673105453b4b37814a29ca59ac843108a1adc3e04b338fda2062483c907148223aa598c7030f4d2cbe218849e965b171c40c4b2b9652196c2e38b170d352ca62e38698964f002c16482cd06760eac3f78b04964b0b2418783fd16470b9c1d54b218cba1e440b5852c963f0aa410c4b1d8f8e1f1429d8af10cb21fb443d4b1b8cb22bf258cca91097a038c1c14b178c3614ea58ac65916271fb443b4b0d8f8a2c3457887ed10e92c462e8849c961f19743c88878961b1f1c29d4b0b87fe0fe41d54b09842229b2583c7c510252c163c3882f10e9171e2dd85c6960729e40428a72960306bc0d98ad095ff109c2118ad1800e2b4429b4afd8fda164a57dc6970d3615fc2e3c5c70a752be60b1815d001d2bde5398af587261ed2579c3970f692bc63c3878d0d552bbe001801706960d0439a832a95db1e043d94aeb868e2ba648c89479436251a231c49f093a10bc21886ab08c6003a573cabb093e1274348842d0b0e14ea572ca1d0f492b8e4eb8ae194a6266a56fc16b03492b7648d8adb93be296256cc7b115012b5e4f586a295ab1adc35f834a95a7001c45688aa95732ae40038ad1936e2b3e50688a690e721cc5434acd848e2b2e56286809593294c4eb4ac78eee29da562c9d71587294c48a4ac18f022a1a55fc42d09e12af624e849f085a10bc29d845f08621184355800f096a039255dc5b90b8a14ea55cc5fb0c0e14da55bc2a114d52ad630686808a9315243e14ab382260cbc1ae4ab18dde1bdc3514aaf896213b2556c3c903c61ffa54ec3d7153a02ac5364aab8dfe16ac4064aa994e60bac53b4aa78e7e1ccc3514aa58f4e1e8c37b8a92954710c42928aa18966003a54fc6370c7a14da54ec3d515370c4c5394a998dfe16ac2414a9788b210cc29d4a95885e13c2549c7570eba1a8a548c0dd09792a3e292852d01ba12ea546c7470f4d2a2e3f4880c9513122c241804708ad) (q (ReplayFast.packedGroup 6 0xf543818a8314f2029c2eb821a98eb155401e4c738f4e285450c88b3117229444ed8849108a19f434085510ad617ac5d94bdf950a29ac5ef885698e32bcc539440b853a102a59fc2c9167d2f7e5ef8a80983b254444e88eb037a14f429d4bdf848229b41d8801b01ce31bc538829d08160e5c1ca838f14e629d453b83d5082a10341d1895112aa227445288eb1442291c0de85330a8a154434089d7116629445ef8c1c98df0ec46128417081e25444aa889d114a23ac52381bd0a6615142a8868113ae22cc5288bdd90862f744244ba39476261a42bca6d14d60ec400d81ad01ce29bc0dc82a311d609ac44e895116b618be1f682a3045a2d0c10d82110c5b077c0f181e1001e14ec1d58555077600f20ddc62d03760f5c541862f10ae2e8a589c413082a2c4c5384c6d870a0e041bf82e7065a0eaa61ac14714f918be53f862d037607fc31782030bea1a044ed88b911ca063c1eb8a8307622a146288c4d186a31ae05d801b037e2ccc633810c989b233c468889d114a25445128c4c98cf1d145e04b338e862f02395c2cb0d5518c611d86308c5f2a041e98a7303fe080c2fa83b114fe006c34089db180a22e41d188e512ae063c45480bb114e001c0a3814514fa29dc3c1838d0f5906ee53f862d030a17d41d8801b035a29b4317872b1076319c5408b33150606ec11d80fb01fa03a453d86250a7615a46348a7918bb1bfc62e4c698156170410d821703c60aba62ec5ab0d0227644ed88b71172261c51c88e514321e943d3870d18b6001c44d889f114e227445088a911d628045178957037a1d441d185510d3a10443f48aaa837729b42fa83b1003606b453781b90c5223ac29d889d0376254462e4b339666215e07e8856966729b40d68a6f0c5214ec2e18b91166629c2633cba301f6319657a8a7498c701c462fc147031d303e206841115832b0453b4ba3974629ba5a0c7ed150d1cae53f85f50762006c5428b41047603ec53a8c0f18be318c34089d713b622cc45c8a5114321cac1d1895112aa255c44e88a5115223ac52389e9037a14cc2a8884910861c3c4168ab110be1e92395ca850bea0ec41f18843108a1adc403872b0f49318e53f8a6d0b2a16ac53c80ab0c62156c24f472b8ea62a142fa83dd081e10341f1841114e229dc4218a87070a15440de88eb113a278c5498a7d0cd205e443c837f0e5620da630c48b0912153c2268bba98bf29d457a8a80981f08ec6074a2387620f6c4ae895f113a22844a888ed14460e8c0de8b9b0a8a1a02428c77d0eee1aac165885106212eae1ed83a3175625725a0ca7f14da17d41d8801b035a29bc0dc88eb113a25445a086270a7606ec62ec9db117223941d1840f082229c4543829703c6199c1498211027601ac0c74c1591da22844af83da837729bc53681ad0d0206ec2ca8a71052e3052602c40d180a2f1262dc071091201340c74b418762006c0dc88eb113a25445378a6d035a29ec07f8a7516822d6e6128a7096832d6c14b8b4098b307845b44bc5881a10445e28a7698970f140f9462f8c5a29cc317823b01fa312c53983d51506215e42b8a7a98af1a743b84c55831e314e5ca867c98a323ac479889d115a25445148c4c989f122c244818f0a9e01345ddcbbb037931365cd83a2989729cc1ea8c0f981e2a0a622c4b109d518be1ea8a8314da0ec400d81ad14de06e4475889d12a20e8c3178629188918be1d8801b037223ac44e8951074623cc4568a2907aa29fc2fa8a850c5e31263408b9b93ae22cc52883e317362cd2317c3b1003606e4475889d12a20e8c53783d5150629b40d6862f0c4e311629d840f14e22e4614b8c168c5f15141d8801b14de29b40d68a7b186e29c414b8b908c5b18b431783d7150630d442b8c4496272a1c3338b1290af189442b853a988b08ec6224c3d87ee0eaa61ac23b181f303c3184b4f874622c44ad487781520c540d2815b02d20584007843109321bac238462f8c5a2d3c317485186ea0d72317cc4914d629b461a8a73014a29c42fa8a7f035a039c6258a75072218bc3128af30a762a0443b8c3d1506105c2098a8714ee31346158850989b16542d5821714f2163c24b81a508622be2317ca7314fe29c46258a75072229b4052823b0762006c0d68a7b0c5e03c429c853d0aa606f410b88eb113a226c003803f03e60f1418a4c4b94da02941d8801b035a041c53d862515e614ec5408877187a2a0c61b85451896276c45c8a19082e214454348778afe162c10b485190a2085c2e0858314f221ec37f87530f4921462c8885110ed312e2fa8680989308ec3188a710762006c623c53d186d3116607862e98870f741d54c35986a29c25d9cbb3037931064ea8c3f94be269261ac3d5150629b461a853b187b170c5994c3b800e233c520889a9873275433e4b33882e2ccc5434c37837a309e61388ea986b0f546084c33882629da5bcc21516c60f2440c4b4f94da29ac14e81ad16f22d3c5414c3182b62d1418b4c2f8d0230b65a987a298572d4c3404c21917228643d34c138ec21e92205cc13011a06aa204c40b074e10225bcc1ad14da29ac14e8c2096cf0cc453b48159482278a316c81507ae2a0c607853b0c5a215e42b8b9c8c5b18b440a8b6707520e941eb8a83181e14ec1d88b79097e101400d833f021e233c613c89d12a2309620783a296cf0f5c5418c0f0a76) (ReplayFast.packedGroup 6 0x11ba395c39715661ddc3be872a899f12cc25884630b9614ea087c299144504262678c7b150229fc42b83d314e6080c1eb81f514d606ec0738109021e08ec0d9887714e20ab46464877950a090434089db117228644eb88b314a229ec53583b101ce21dc3a28a7507220c5c1648a6b14ea0e4400d80e7189a042c05c800f02c2069243bc849108a207443b838b0f4629dc42f87530eca2a1c43c866914f921de54187b7173a21dc53c87a707c61be45a2cbfb0745043e54283b100362d14538810f0c0a309c0df410f84060f5c00d8681021e1d145e0410f8762006c626810e968b2a1453783d314e629ac1d8801b035a039c5a28391071629d453b874517be18140df899b91d622744a8840d074504262678c7b150229fc542885707a629cc1eb820303ea29ac0dd83b1169a02e408482410d0231244cd4c93871630ca5fdc95b17f61f02624c01b0e8a3134085499b94d629fc34089d7116629440548a7b1506039c42487b710362e742ed855509e1042600d8109119e234444e88a512a223bc51283a3037e152c624498991722622267cc7b150229fc542885707a629cc10183d714d618243a1868113ae22cc4cd8a51099e324c54183b10366041c424884514ea1edc1c88813173a0c5418b83c70dd20b1c165880107561aac42d83dd0e160e8c4a88955113a22945108a470f8220b435e85ef09a52f7e5e08a84968b2d1418b4a0b8ee222a450544cf94fe2a1442b820318f62a04304868113b622e450c89d9116e261c4eb88b314a21d0c1e98a7307ae07fc53581bb0762006c0548b4d14f202e45ef8a71192606cc08384cf14ea29f41c8815f0f46104c3a98c9794ee3256197837e9927006c5e0c2030d020f5c1d88bc118a206fa5efcb4d017202a453c808f14fe080c54086090d02276445b898713ae22cc528899b0e862a0c0ff81f50762006c0d680e702b6323c53781b3109221143db8813173a305c64984cf8e8621144248bdf0746133c41386f90de220563e086a3102a2882649c0b9150629f46498a870fd619a4237852701c20a52649c8231042207c1d1895112aa22744528a2113221f0425786bd09a532463348292991f0a645534acf800e2b3c4ab4c8b86fe29da63dc85707a62bce5398af314d52d1614c826b03422a9c11783bb02c22d142024c7187a631c2618c6ab05960d7260bc3c903e1133e2458489099e1134224884510522bfa5efc95112ae22744548a21114e001c2268485084a133c3e08848954f08b413548578376215c60b8a6b14da29fc5538a73014a0ec400d80e7186229ec5ef8a7118f60a8c5378241183a27644ed8c25082e104c45b88b912a2254c4ab8a771472286444e88a111520e2c475895d145e27a418a81bd07b60bac29885450aa2322455886ff0e1629e454a86aa9913323c3d24c7b94d629fc5538a73186229ec5ef8a6d014a0ec400d81ad043608442c28c8a989722744ae83da97bf29b453980a514fe0ec400d81ad01ce0a745ef8c6f1832322410d821114de29f453b859503c609043b2868113b622e450c87a3081a0e8c4a88957113a22a4475895d13d206f41ed853d10062ac42ec873510ee0e4453a4c3194da02940d68c3114e2312c1518a6f020e29d41c88317058e0b241658c7a987b29dc1738c3c98f7105c2098a8714ee2bc457c8c6c989706b45368c3114e20294073821b0422161463d810714ea0e440d0831500ba312a618c0a501ce0a745ef821114de077c0838a75072230c40d04c8f901a1b545454c8d882629dc1c581aa991729c4623cc470a75322605281ad01ce0a745ef8c6f043629bc53e859504821a044ed88b91432306453b8c738eca1e9260cc0a507162d7243ac875150d2a9e1ea8a8314da29ac1d8801b035a039c63f8c19154e29ec645829d054629c45378241183a276c20b841311722a1c53b8a1918e61d4c57887a5152a1c0c53c4c7398fe31cc40c881b042e32241e487eb0f921f1402e80630d560eac19b838299170f545418a6d035a086c639c5c30a752a9e1ea8a8314da0ec400d81ad18e60a741518a7114de03c46128417186e255c54385451152229c003803f1912175c53c8703154d322640c821707921fb40f94c7387aa2a0c53681ad0436170c6394aa780360904078868113b2276c45b88b9130e28643d28b31099e122c24180750dae001c5538c879156274c4f54c1994da29ac1d8806b014e29e43818c1914da0a741518a71190629ba60cca6d014e29e4381806b07aa2a0c1d8801b183229c46418c78983329b40d68c18990b23bc51888d09907006c1208c1d186e27642a2854f190322dc4c3848a955f2abc53d4c179502215c5358c7114da0f545418c1714e22b043d54c17835a0a7460b853b18ff173c3e3881a9583105c2098ac098fb29c463dc3b1003631e661381b89357286c4d54c778a9e1212639ca6d07aa2a0c2e7853a97bf0a74317826a90af06ec53f8a8510ae2f7a637c29d144705a40d1485790ae288c5354c1d8cfa1a042b5863b0a8a2eca5aec29d167f059c0d04a23803629fc1208a6d035a039c6378a71053a2d743a28a75183a29cc51180a507222cf418b81a103be2cfa60ecb5d0e8a29d45368c6f14e20a741d881ad07aa2a0c60b8a6d08160e1c53b840d183a0e8a5aeca6d18de29c414e83b1035a31cc63b8a2316ba2efe4038bbe98ef))) (q (ReplayFast.packedGroup 6 0x90442b4c3180d613bc1d8801b186231660748c7898632e4453a83b1037209043da8bfb071229da0dcc01b021a32140dc4b918762006c2a28c3689df0ec400d80fb18f107de536801b035a039c0fb8093013e003c48f8a6f01f6090453a8af5150229b4049809f001e02e40558a7905f201ac1d88b910d0227644ed88b71172261c472818f182a0f6c37f8c61091629f421084b309dd30564ae895f113a228444d88ed000e06f40268c76972329b40558a7905f20ec42a285ab182a06f243bcbfb14ed1dde1c9832f0eee1df461841f794da01ac1d8801b035a039c53983d5150621dc53a81f714de09040748b91150231c442bc68113b2276c45b88b9130e23946278a7907aa2a0c2eb806b13b622e4472818f13b222dc4c383b118b229f40a380071136229c44e88a91442255c1d183dd1736104442b4c7180d615140de88eb113a226c4d88007007e30cc0a38a9f18a9313e3818c4e98b301ac2788aa10842025453c8703091530ce53e8aa189e213b40178aa0972301ac3da838914ee2e445fdc68113b622e4472818f029a10545fbca7d150e1dfc3d54b91876215144cdc99b0379215e5428857150d2d6e0a3844d031e1214599cba311c521de53683b1003606b407380fb01d629bc0dc8297123e2e44475826b113a08bc44d853b000e173c01f8215001e078401783ab077e159a200ca7f02120ec400d80fd01fe29bc53a887716b60f5c1e98203150629cc2008b3315012f2643d8a8688030e4c18a8317058e0b2c5b483c71032204c2ab84010fb52d6e53a8a6f076206b453681b911d622744a88b5b052e31641084877821203fc53a80fd14de03b40dd83b114fe006c0738bc9150221dc1eb820316672a9c304868118a22ccc0df4bc9821203fc53a80fd01da06ec00d80e717ee21da5e0ca7d17922a1a5d8cacf074521de53783b1035a29b40dc88eb113a226c4a88007007e21dc539809f001e247c5ad4aa788022a1248fc297154d21de1d881b911d622744a88a6d14de06b41ea8a8303ee2d6a42bc81910361fbc3e483aa83ef0a5c5c88b690a7607842e7821482132f04084885707a629cc53581bb14fe039c6388a81123e21dc53881f714fa30cc56fc38b15bd21de1e98a7307ae2a0c1018a6b0762006c0738bb1048206cc34089d51182269443b8a750722323453e8c9317f629da64bc75318d9324e3b2840d074625444ac889d115a233c4dc810b153e030405d850e991b05a40d248778d02276c45c8a1913aa23044d28a7b14e6039c077887714ee0e2c5fdc167034921de541840d074625444ab8959113a22a445689f5114e27a44dc8007007e21dc53e876517f62a7c0a987a30f4a144435786d10e1121de0b48877187b29e45e6c4ed099f133c25984b10b7e118a43bc47310ee1d4c3d187a50d5e1cd437886a2976329ac0738a6f05322ec453b8b3f87162cfa5d8ca6f16160ec400d840d082a0e8c54389510fde227447581bf0a7a14ec589884f1025247e53f8a6b10ae04245e08c7107a629cc1eb8a83040607d4073891f14e207dc53e8bb114ea0e445e6823b055a0684209816b14ed2f3653a840114dd2ec65388c9314e2104c53b810714de323418a491f94fe2a041d8801b123e29f45e68391071629d453b81070e8e1d943d18a191172276c340867f0a962a7c5d881be979b29fc540891f14fa0ec400d80e7179a29bc12080f1020e1a0453a89d513b6230445c894d14320c5418b82db058e30f43b287a3081a1ccc1d1895512ae2294454893b114e0ca4003815306d52e060ad8b80979b0a640d5491f8762006c0738169123e041c53a839103492ebe3c48a76923f05a4537829903420e441c58b0b14ea29dc3a3891f0ea61e8c50c88b913b61a04206854b175d2eb65d681be923f10545438669179907de322820303ee0ec411e801b123e19fc05d89e104fa248e45e8922915f001c45888ae978329ac42b83d314e62d3405c820303ee06ec1d88a7f047a006c0738c7115022f0453d8c9914e2247c64b8a7c993329ec53583d314e62d340ff82030762006c0d680e7191e056c53782410d0227644ed88b71172261c50c8c99193629f264fc48509121acc2154c9b94f629ac5a680b9015229e40738c9b0216233c278889d0842226c242844d000d326e5a680b9015229e45fd8a770716326c3a987a30f4a1abc39a86f109e21a8c21089eb090a3276456844d1156001a64dc37f01c613b25fdc765081a1e8c3d283a30d5e1cd43788bfa99332d3464bc4b309d92f0653f81bb14d6215c0848c7115020f4c5398b4d0172080c0fb83b1047a006c5e08a71123e29f40af8c97020e105c53a8a870722104c53b87911929325e5358c93192d247e322867f13aa230448f827d184a05445674c9794d62d340af8c968f171e2c5434c97882629dc64b879117e1325e5378381191b0b9c5854c49914225ea5e0c3d314e62d3410183b1035a039c6478a6f0482041c3408a7513b622e450c8c49178229f23f6c7ed182d31264ed88b914320e445a6815b015229e46248a77065e31345594c7b8dca1aaa626c30b06f131263b28c4897830e445a6815b015229e40478bc10ea6312453b87890f1e1aac1658ab298931e943d1840d0df21bc43998c2787462fee351895717bf28344f44bc190ee325a511c3fd075521de20a8a870cd214b443d858d0dce) (q (ReplayFast.packedGroup 6 0x13453e8147000e229c454895707460f742088b0b150e0e943f782e7160e0c4c57882d9164e0e0a026c4f3179a29e424584850de2013422b800712f6291444f437f94f606fc47588f1113a22a444d89b112e6001c5c8804d14fa084664f8c3c83ef061c1e98a7303fe080c0848a7f01ce07dc07d824114ea0e4c3d6885110ed07de0c38a7f02120f4c53981ff0762006c42b854b037e23ac44e8951180a0e8a0c3c1b9021206141d8801b035a29b40c38a7118fa08ec157821b042216146234187821207dc53681b9080206ec00d81ad01ce18b453780fb048203a40c38a75035a29b43168a8114fe29ec0c283b109de0f5453987b113aa275c4ec89db118222cc45b88b9129a26945288a3911ca28640c788a114ee1f54298853d0a8a15441bf83a312ae22a4453800700e22afa1bfc3d514e629d41c283b107ba10441f18a8710862a1459288ed14fa1e6c44e88c706fe003c01f8c5d01150dfe1c2832f02da0d741bf82cb15e11e6e44d89e3145a001c5528c89008e2ac43cd87110a1923b60bc8a228fab0f5453981ad14da18b453f8a7b030a0ec40de88eb113a226c4a8898f1362278c5168007074601c402383dd08220f8c53c8c690faa0cc453e8a9f154a142c28887170f362a4c25686b70a6a3222198c17906611f5653681ad0b2a202410b884303c214ec54283ab085a1f542b348a1882a10341d1895112a6255c44e88a1115223ac51788a713d206f400385310a8a15440228c8915621d643d1871306d51ec64ad868089df29b41d881ad150613bc4eb89db116622e452888e5031e25741d183dd08220f8c2068a8714ee1ec40de855110862a141fe83ab03c21fbc10b83cb0bae0b9c58147b191d623b444e88a11136257c3d8495d92a2255c44e88a912ba229c3d8c3db00de001a277c3b10d0213bc2a2899b14ed061e08480e7035a06ec0dc8a6d0c5a29bc07d8a7501d209040fb8a8114fe100453d83b10036061c6258a7709de276445b898713ae22cc52883b1189629dc0c287b115060f545398385173629f40a38007114e22a44ab83a307ba0c5c18a82c716452e6e1ea8a7314ee04ec0d68a6d0c5a09b41d88a7f09e6256c198889d11d606f429e85510a9e288c1d189531142235c0ac804d090a2afe53c8c690a75288e20883e3150e210c3c88a8507fa31b2198c3851136254400383a3007e104454386690f2221ec636837f07020b1c19783310dd2003c355843d0079256e53681ad0b2a16ac10b8a7903c62afa3d8c9db117223944ec88b7130e29b41d881ad10061ec44ad8a790bae2f3410b8a7d03c2051c003889b114e22744548a2112ae0e8c1ee8b9b07560ff4542495b8762313c60a83da8f63200c53683b1035a16542a28217037a07844758c51113a2a144a883a307ba288a277ca6d076206b4340867d0b2a151431a856b042e06f45d981e303be078447586370c72227429d8a7d150e25443c883a310f60f7427783ab0f9e206a277c59515061ffc2d586e714f22a8c24d41f794fe06ec08481b912b629c41d8801b09de29d43d88c7d048203a40fb8c1c8f6305240a587b089df13bc5384bc5810a063a4adc0e7035a29b43168a6f01f629d407482410762006c4ad8bc503ef276c45c88e5031e2fdc00388a71152255c1d18c0f081a07dc53b4bf780de2bda5e2c3b10d0219f42a2856b176618dc31c8bf692b70ec400d8c4b14ee0e243f68a7d028e001c45388a912ae2f141d1462d852e247c135821b042208bc31647b194fa29dc3c181f787121ec20dcc40114fe04240dd83b100d606e410181f714e230c40c78b9711ca190431d88b913b61a04612854b1163256c29b88b1137530c61d8801b0176050c614c007114e22a45fdc95718491fb63c187b083ef29fc0dd8109080206e41e98a7304060f5c0fa806b14f606141d8801b01ce07dc11d80fb048203a40d982b314ea1a044ed88b911ca063c09d8c4b14ee1fb41d1895712b222a445688a713722fea3f6c3850d022a0c1d883dd08222a1c3f6889d14422e6c54283fd18f20eaa3f6c89b1362001c5c8803f14fa19a464887910fda21ea0fbca7f07a629cc10183b103ee29d4537806b003630a405d818f172e239445c89db0d02152c2f081bf11d622744a889b107462a7c29b8a7d0c7e2a1c2068a7702f21e441fd8c6c985301ac00d80e7021a233c468889d114a226c4778007037e152c34089db117223940c7814718ca29f240cc957074507de0758a7f040601ac53d83b10036039c61880eb14fe01ac0fb8a8104061a044ed88b911ca063c537826d07a629cc1eb8a830762006c0738c4b14ee31dc0a380071136229c44e88a9119e23ac4ab81bf18d60e8c29e8a8508222a1c58587ef05ce206461483ca98f31fbc1738b0715e20e0263bca7d18ca31c60038159113e291446b4c6594f600fc5504c4b828a10345d841f787a629cc0fb80eb18c907de1e98a73040601ac625824103ed21461c9885098b30e345764c4b840601ac53d83b10036039c42b8c318a9606fc475889d113626c45fdc007007e30cc5c8ca9f028e2e5a42bc3d314e6080c0fbcbfb14ee0e343da41b980d629ec1d88a6d03ee29c46188a8110ae29cc04980ab013e29e400780b90372309464189510dfe312a0dcc3b109de06e242bc3b1003631640358b9118622a045368a7b0762006c07384ef0372) (ReplayFast.packedGroup 6 0x2ce2455cb2304bd22a64cf88b91232104419348a5867e14f41ee83f7150a18541938913122a246448d88c1116622e445d89a5130a267c52c88a308421eb42b3850908921edc4e38afe9147135427c8487090a1bd42ce8810864f185429e824d04920c9c4608983115208ac48588a5114626d40038537084e11242ce84849153293c4cc84a3138e13543db84210acd0c9e4d289fd11520e8c0da8007114622ac45288ad121624ec4f58326915325544ab88a51152242c49d89e9064f08ac19384a3129924c629b8ab112611f2e3e58a828ca714dc32989cb13652bd622586f5091129463a4895f884a1372278c415150d097e57a825f09e22aec34d44f189e22fd405a489b889611243448811134e1ece57084d88d13143c4af85108cbf22cc528884889e3097c2e4869a88831d4c5c486ad130d097e12f87aa870313c453d425f94e62b04538829f0f65097606b800e849f0e0453b42159136001a0c0c65d150e197c60440b18016003405840b7849e097c0c080b715ea110405a82a50d3502de0c08689016e14e455d869b0d220a6c12e8567086608545aa8670842b2f643d5418183021a24014800f042a025459242158d12099405b82150ace172459242158d120d641ad81810052003c02c821517230c4453942158d1200a42aa826504c206040078057049e097c17c821501692c0e45e88e88f2f260c24246898d120e4c3cb87b4947b028c04b800e88d7016c235437d86fa29da3cbc68915260604344879707261c9c5c8835c8f2f2c0c344839303021e5c355877d147a2e46016800f01262c965918a6c8f2f222435288510f2d2c0e344839303021ebc3ba878317b20b2c51ec35d07ea0cf2517c3d717091f5e293852d0e4a12ea344c24f04be06042208689038a07342b18a2f01691a26127825f088229cc0c080b70ace00bc0078689012a1ece1e98a6c87070e0c53b4689830202dc127825f0882159c017800f00ae02d4152821488832aec2e480b484bf048c3eb424f830202dc02a800f005e00ac2b385c70b9228f20c0c5390016045c1278181054e1f5c1358b8102be156434d8693111219c20c0c117049e2c0c536800d001602dc05780ad08822aec1c980dd164a0a6c12f85670866123c0c08bd90f661a242924b699796001a0c0cb69072606045da8ba4964f1ee44244b2595762c0c536869b164722445d24b03854a07141354441801a002c05b80af015a11041998b030d560b2c21986c89607002c00680af015a110455d8b69016e0bbc54986e10f622a0c1a88a9c95270e4c3d7444187262aec127811701ca11042b1842d0866123c135895109721aac3bd87b30d122a3a4a8c7250f5d11061c9849506ba1ebc16586e30e4a1aaa127cb69022e0384276811701b21f5c07080b708822aec127895104a6159a4a8c433091e2f642944441801a002c05b80af0162172415281c5042a0e4c2b383c508820b2c18847d7872a2a4a127c22d0a721f5c4448671049e1a4a3ebc00d00161a6c15382a515ea02b205bc9510aca02dc152826b0aae1a6c44887d715062c0c1ae80df11410dfe454837e96070e4c55fc3d514e502de2ab85610a7228f4448869b0d220a9c57a80b5092a016c3d5851f0dc611c205ac0b7001202d2558ca4513652a963518c87000d2a4e15381a6947b2a0c1eb8a6c945f003c511c05b0929286631a86510d260a6c53849c78bfa266e41088428f5b130c3d6495b829619444c347d78d8a0f0c448888f0fad25464a88029022e003c02d81230aae15844cd895a93630f0c16b499b8052045c007805906b60e4c188498f8fc21f7c3ea49878312237c46089a50a22143c225895f889220424aec32d06f1256e24a80b692a3045c2b28557054a22da4a6c50908961a8c40f87370e4123be4c48a3c91db143c468c18b17da269223ac4750a11233e1c48a80916f085410d8057114f00a400748a187aa0f5c44eca7314da086c43bc093013e003a42bc21514d9205614f865f0d25204625184a50fab14dc3518bdf136d1ec644888108f5b108426085670f6e21223cdc66110f118b643c8a8689df1d3c1a5440189ba2b84470437f93d21a8a198c9e70d450c4e24f84951022016c373847085d7197c53e424188921442108c4a3094e2bfa0fbc1a70356056c5a641bb8f461e9c42488450d9a1c543588814830f189429d4109812a0284007404d94fe04241d8801b030e080c0ff804d14e230c40c788e51172276c3408c250a9609045d641b9915a23ca026c18707a629cc0ff82030372100453d8a7f021206ec1d8801b01ce07dc540804d01f609040748a750d02276c45c88e5031e04ec6258a77070a0c5c18a82c9058e0b2c17582e718da0ba41ba800f0d560eac25a823301c901361eb8a8303fe080c53d83b10036039c026818f172e238c47288b71172261c4ed86810a9617840df88eb11e2227445489b112e62a7c29b8a7d0ae60842026c3d7150607fc10183b10036039c05d804d0a9606fc47588ef11e6227445288ad12a223444e38a29074604341bf8985130e22cc45b8a5113b2285c33f83e30bc2185c3a2884117ce1e9a026c0bb07a629cc53d83b1003606b40738c4b14ee013453a810d119e227444d8331186a001a026c3b1189629dc101868113b222dc4c3813b14de0f4c53983d7150607fc53d833f06fe14c42a78c67150a)))) (q (q (ReplayFast.packedGroup 6 0x85c5364219843229b258fca6d14fe2c7c5354817902e2a0a409c8131505126e24d8a788933126453c449f893e29e224ec49d14f12c465418a79162229fa24ac49514f12a7653c8a9d14e502ce0fa847305f202ca1aec35d14e9123e2478a78812f29e404b8a72815329e453580a914e5028653c80a114d9082e1058a6c814f29e453580a714d9027604e8a6a813329ac04c8a6c814729e40518a72813f29cc04f8a6c833b06745354197832e29aa452c8a514f1026e539809b14d5023e535808f14e502b617c81f5030a02b2057c18503ea11cc057439b85f20d7c19f879907350b5e17c82d689bf137c53d44e189c229ea25bc4b714f912d625a8a7a897712fc25d4b1989e62c6453b44bd89e612f225cc4f3097e12e2259ca7b096629f209bc33f047612fc09b413184760cfc0c2813082fb13cc0c2826d02f905ee1af826d030a05ea0bfc35f09e606140bf41a1834229aa148c29114e10a5614a8a7085270a4c53841a3834629aa0d4c1a914d514ae2958a7c888b12fc22241d184760742221c473088516fe53c85bf150516ee53f85bb150507b60f68a7083df07bc53841e394e2078c536434f869e29d21acc35914e90fee53783fb14e92a9e5378aa714e90d361a68a74825329d40948a6e8247048c537412794f629ac0938a7486ab0d5453a439194ea29cc1c88a6a870b29dc53a838514e504b653a812d14f5047e535811f14e90e1e53a8a6b070e29da338c4f310b609b4338418386be13cc1368182873b0d7c3cc8185067e0e721ccc35f05f2061419f8398834f069c53541a5834a29aa0d5c1ab14d504ae53d812b14dd046e53d811b14e9045653d811514d5048653d812114d5171e54185c714fd18ae3158a6e89c7138c53d44e589ca29ea30dca7f0c362a12314ca850c5229ba311ca6f150a188c53f4b17950a2c5c53f462794f6189c537462594f61894542461994f6186453f46838d0629fa131c26314dd187e53d8a7f0c3e2a12318c673107618c2310ca7b14de188453f485590aa2a12347c68f14fd198e543866314f9195e53e865714fd1966543865914fd199e543866714e11a163428a7e8cdb19cc13684f30cd92e8633984f3174119be339885b04da19ba332ca710cca29f2334ca7d150e19a4538427f84fe29c2144c28914e1198653f8a870cc229c2175ca7f05d629c232dca710cb629fa34dc69b14fd1a4e3498a7e8d231a4453f46998d3229fa559ca7714d62acc53a47af8f5e2a02319c83b047612fc319440590760cfc2024897907619cc3cc885b112d224e41d880310b61e6444948959076216c339880311292cae5388a83150a2cac53f47898f121e3c355466b8cd60a4a091ca6b024629d240dc87f0f92206a51cca3b14712e9e3a287470c572a143158a7a974b191c33f428f851e086414980d902112e6e2e485bd0a75174e2e98a6c96f72c7440d4b558106064243cc82f0f0a21e243dc87b0cc614ea43dc52d10f6163429d4b39876a06f2593c5d10baa29e40418a6c964b052c0c648d191a21442173c1e105ce0f2a4a7c1c30435149e2598526917b22f44a7449789ca048408a800f0122118424b4abf8962149a558c4590a4d2a860d68213842629b2516c7a5144706344f5ca1d13d3277c47349cb8492091c07a80e903622ec24dbc8451092208c41089a58f761ef445848a781a2229a4c5c6190a75261e55d8698930b06ac0908b81035122c645883a292bb16bc33f428b85160a442c581f092b7182433e495785ce0e94636837b122b015406d800e86230c54188802d05b1241604085af172d22ce273848f0a511ed662981908f57104c3bfc28b14e113c60b68233052111064ae8a76871322f448243139122206a05ac221043e2ec2052c0a5016a1ed2150ca411459097e4db8536814b2c940528a6b016a2d0c089825f14e21ed44448bf0851b0a345384181851e29c2052c0b5014a22243da40a58542029430c8a7b0c3a29bc07e855f0aa615745438c0900d6064447088b3122a17d41248415043a29dc189868f053e0602189c699052222440b688a115050a8605280b50d061ed20c0ca2f14d902d61508a79014a1874537861914f6154c29e806b072a0e245358a77062602d434c818114fa13c40a6863501fa0c4c22087aa816b0e541c48a7705420e4c05a829f082629c2189c88909e10a86052855b0aa6288c1508a7d12ae1ed43d5838914ee1dfc27842a1814a14e42ad85530aba13cc150831315060f541eb88a4854302942ad855311122a1c20a8a7707120a824abc89115062c8c1ea88a5974e29b2150c4f30a72229212fc2a102b6069a052c25f11222a0c0528abe929b1d2459348c18842122a455c0e7032122a606e800e8817102c53840a584be22245438393014a29f44558a6d115221da45dcb03032122e63008223049122b64538aa09153105c20a8a7114ee05bc3c18c94914b125423886e30f5d029612f80a51649228e4cf8a1b14ad0c9e40f88210fa902de45d898a81570e8c5bd822a814b0e4c3d7887700d6097c4448a87016e29bc4478a85014a29ac4568a7b015629e407e841514ee02e42e4861511222a0c19f853d0ea62ea43bb86ad01a2034c4ad8a71053e1a4c31a8987028e10441458209115222941938407122a0efc4598567130a108445148ad84be222454388ab14da21dc08d8a930eee) (q (ReplayFast.packedGroup 6 0x29ba0e2ca6d038a29ba0e1ca6f038629b20e5c1cb14d9071e0e38a6c83d307a453641df94da077c5384209841229b20f0ca6d03c229c2291c52314f9147e28f8a7c88bf117c53c445b94f2116c53e446588ca29f2594cb4115052c365438a8515062c3453b479194fa29dc3c88a86963b2a0c5438a7714fe2c745424831950e20c454243fd950a0ff453a4b0b94de2c2c542425b84b629ba1faca6f07ea29d21fcca8507f229ba55eca79157a29ea2ebca791506175c53642d385a629d2165ca75059629ca168c2d114e50b3e1678a7286a30d4453a435786ae29d2583ca85160e2a0a187c30f14e50b1e53982c714e90b2653a82c914e50c5618a8a72859b0b345394af394da2cdc53547c795e62a02275c4eb14f507960f28a6c88c3118453c41e783ce29b2234c46914f9024653c809114d5025653c809514d9024e536809314e50236536808d14d508c61188a6e846708cc538422d94de08b453845178a2e29f2290c52114f9057653b815d14d5058e53b816314d5059653e816514d5057e53e815f14d505de53e817714ed05c653b817114f9056e535815b14e105b653b816d14e105ce53b817314e10586535816114e105d653e817514e105be538816f14f90a061408a7082cf29c453b816714d50a0e1418a708c3b29fc30e8a6e8b9f2a0c3e38a848b9b29e42e68a6c8b932a0c2e78a6c880729b42e48a7e847708ec19f84028cbb29fc543865d14f9116653e845914f112c653e84b114f5145628a8a7c8a27144c53e45198a3229f228dc51b14f9147628e8a7c952f29f454b8a7888bb29e422e8a7c88cf119c53e416b94fa29dc0b58a6a8ef729f43bd8a8095fb2dac543478394fa2a043c18a7682f329f453b817914e105a653e8a6b02d229c23c0ca8714ee1e045404199833229aa1c5ca7714e60e2c535439594ea29ac1ca8a80919f29d44678a76871b29dc540838d14e50e5e5408a73072e29aa3d4c7a915010e3e53b8a81071e29aa1c9ca7515020e4c53944ed89da29ea273c4e714f513a62748a7a952b29e454a8a7a95cf29ec5738a7e95f72a0c57d8a7e95f32a0c57e8a868d2b1a5453f4abb94fe2ca454146978d2e29fa107c20f14d9174e53c85d314fd08361068a6c8b8329b42e08a788b8729b42e18a828b7b29fc2de8a6c8b7329fc2dc8a78956f29e455d8a7e8927124c53c4491892229e22eaca8314fe175453645cb9506172c53c448d891a29e22e2ca7f0b8a29e22e8ca7914fe174454145db8ce607d423985da8bbb07d433988030bb91766339847310061762407c80f150504be5378a7b025e29d2092ca6f14f60494535435386a629d2132c26514dd0d6e1ad8a7484af095c537411794ea045c537411394ea044c535426784ce29ba12cc25914dd09461288a6e823b29bc08e8a6a832b0654535419f833e29aa088ca6f022229aa08cca7b023229ba14fca7114da0a7c53f429d94e229ac14e8a6c853729c4537829b14fd0a665378a71053229aa14bca6f14e20a5c536468d8d1a29fa44cca7f156e29c20cdc19b14d5064e0c98a6a84c3098453742a594de29b41528a7e854729bc53682a314d50aa653f8a6d055229aa153ca7f14de0a9c535486990d22a1a343c68714fd21364268a8490a7214c542468b8d1629fa435c86b150d219e4338a86910b2a044428a86910f2a0c53f8887150d22365418a85111a29fa441ca8714fe220c542489195022a0c4488a7e91172a04541888b150921fe5438a8310fe2a12440ca81150e2204542488995022a1c4448a7e911f2a0453f888f15091ff6401885b0ff9177e401847303ea177a3ccc80310761e64339889885ab0be419f82d485b30cfc16c4139867e08ec0c284bf027104ce11d84bf030a04ca400ca7715f229aa1cfc33f05f206143cc839e826b08ec19f84bf030a04d2157c23b0ce609b40c282ae856307d4339818504da0ac2159c23b0ce606140fa82b28f2713cc3cc885b0f251e5642d880088df11cc237447189e611c2236c4f308e611b21afc35f0f32216c3ca4af1950e2bc453b47db90761f6a294c52914f90dee1bd8a7688c729e42318a7a951f12fc5478a7c906f20ec41b4a9189e62a4241cc85b107121f643e8a86962b2a0c5438b1514fd2c3e5438a7714fa2c3c53f4237847608da203c83b0476101a11ac26d047608d2156c673047607d413682ac960b29dc5428b05150d09ae1358a6e866f0cdc53b433b867e0cea5b3cb6714e90cce1998a74865f29d41978a76866b0cd453b4339867229da19ec35f0679216642c8a8486ef0ddc53b437386e629da1bac37514ed0c2e1858a7286db0db453b42e994ee0ba453942f585f20bd2184c30914e50dbe1b78a7686e30dc453b42f185e229ca17bc35f05ed0bbe1778a7285db0bb4539430d861a29ca179c35f05f20bca3ffc8030ffd07ce13681f283e307d40f841cf83ea08ec0e74409907608ec19f84088fb320ec40187d887ef2a141fb8a74865b29dc1968a74855708ec0fa818504da0aaa58dca83150e2c6c53f45258a4a29f2296c52d14f914be2978a7c964329fc5438a6b14ee2c8453e443d887a29ea217ca7b085e29e2551ca7b14fa2a8c53c4439887229ea216ca7b085a29e221dc43b14f510d621a8a78886329ec2188a78886710cc53c4437886e29e221fc4bf08e610fa18bc31714e5086e10d8a6c842f) (ReplayFast.packedGroup 6 0x1b8418a8ca780ae0f2a652c14b0a1d328e04280810bae0862650c1c5042d326e3a187a29933175c24e4c97802a15145dd4c95832227ac3d24c6b853a0f4c6354c9393a624aa648c45d191f1e2424e4c8d88ba1272643c89517ad32163a486bd1091320e3c187ae98ff22145eb4c7d88ba14a263cc88117ad31de24c849d0aaa1112637cafd0a5931b6270849898d70eec0cf819b062d31a6410884498cf19a42964c6595621eba62ec8b70f5d3166334852a98a316543404c4f896211a623486aa989b275c4a1ca531285312e4458ad8987b16542d5849e983b162c58b4ba783c60602567c5d5170923a60f1828e91cb23a4567806b11c92b3e5eb87af1102313462548e997ae1ebc4408c4b059e0c5c5eb888f174e1ebc440888b187a312c6238c1d0f06190c33f89e112de23a4035819101ce2b3c4284c1d97ae1ebc4408c4b0d4a0e9460e4c4d859e0c5a625c4151561311e3e982cf188b10bc3644c3d874a16542d58c331736127c18a86e3085e019c17b8ab0825704ac00748e597ae2204447888b174e0eb461988e507f930d606a800e982b0b1c5c848e5982a03fc47248e791ce0d2c4ef8948986716ac2d788a49863104c3348bc8887f00bc21f4c25829a0632611caa910b5286e07f806b11cb286c4728190983b0b3c42d8c19862e305e02c82f68c5318a429d4c1593b619fc340863f0c72180c29b89b913a6303e4ac841107452b3e1d683a5161603ec208818d03220e8c0a3814100f62b3a605c3c317212f6644c829297530f5c4454ba78f8e222c59383d715e52e6e2ca85ab09392e2631a86430a592dee088811d001d2c9e1dd83169647070c5844af7916e2b62562c22d05212a1e27d84d2950b047c4004a83853a06a2540ca3d062d280e22e852c93cf1a8c5018a3113cd29c626e842314e129fe48c899f9436267a53ec11f169a003c53dc2e9061d29e607381070532068253bc0b9001d254e5228953074529d63408ac5049929c626e84d9084a2042537c88117a1216e1dd8b908f1316fc2e5853a8ce712fc600466b94fa1e2453b44f390b613cc339866b14e1206e5418a8510362a1a536cba714dd0a3e53c8a6d051e29c2539ca6d173629fa535ca8714ee2a1453f8b7b150521e653e8a8510f22a1a43dca8710f629f24d8ca83164e29fa173ca6d14e629dc1738a70929f29bc4a78a6c8a4f29ec2938a7c892f29ac53d849714f10be617c89b0814b2a0453a80a514fd2afe5408b2314fd2ac65408ba914ed0c4e5408a83062629fa51eca79147a29ca50cca6f143229fa459ca7d156229e2456ca7b115a29f23ebca7914f622cc53e44bf94fa2f64540447394fa12fc3eb446b89e611cc23548b7950e2e2454047b194fe2a043d88a82851722dc53641f583ea0a2c5384441888229d24abca7314ee255c53a4a9395022bdc53a479b950229cc5498a7489e329c453f879b150d0cfe53b84f114e1042653c810914d90c4619f831114e526165388a7b130a29aa43bca6d10ee29ca40aca7f14e229b440a8a7c931729ec55f8a7c830b29ec4c58a7e81630be42398185016125464a88a80930f29fc4c38a788c5f29b45388a6b0c5e29ba3bbca7514ee2a043bb8a728e5729ac5398a8114ea1cac53b485194ea29dc540885114e5302653a8a7718da29ca560cac11501301653e8a87192229c25fbcc3314f52d365358b4d14e52d0e5358b4314d92f3653d8a7915062f3453e491f94de29b448f8a7097eb29c45378c8f14d507de5358a7303ee29c25becc0f15010136339804c962729c45be8a86955b2c4c5414803950e200c5368aad14e12fc653e8c4514f5043e5358a7114de043c53e4bed94fa29c46468a6a8fdb2a0453b87ed14f92f965418a8518fe29b2205ca6d081629aa267ca8314f629e42678a7c97c707d460b4adf94fa29cc5358adf14ed2f7e5368a7714e629ac60c8a7097a32a0453b8a8718b229ca59fca7314ee29ac59f8a7096bb29b45358a7716ba29c25e7ca6d14fa29ac6378a7096f329d45398c9714ed09b6541826d16f229b25e5ca83184629c25e3ca73189a29da0c3ca7b030e2a125c0ca6b170229c25b1ca6d04da2d8a5dbca81150e2edc53e4bc1950229ac5e38a84965f29d45e78a72907729ec5978a788e472a1c41d872314fd2e7e5cf8a70976b29bc5428a8717c62a0a5d7ca8717ca2a02576ca8714ee2bb45404b5f96be2a0a59dca83167629b25d6cbc115012cb65418b2d14fd2e766058a6e96d72e745414b4994d62d245384b41950229dc5e88a86967b29b459e8a6a8f171e2c53e478f94fa1e3c53b478d950e1e3453b477995021de4543477d95021df453b4b37975e29f23c2ca7d0f0a2a1a3c3ca770f0e2a1a563cac715011dd653e877515011dce5438773150120d641a8a86906720cc542486f90de2a1a417ca85105e2a1a129c25314dd09a61348a6e84ab095453741cd839a29ba436c86d150d1fc63f88a828fef1fdc543487190e22a1a3fcc7f9150d1fce3f98a828fd72a1c3f58a82845f29bc1178a708fa31f4454247cd8f9a2a0a3e9c7d315091f1654187c51509213e4278a849097212c5424285850a29c2143c28714e10de61bc8a768ff71fec54347f58fea2a0a3f7ca830fde2a1a0f5c1eb14e10ffe53783ff15091f2654187c915091f3e3e78a82847309b411c41c9839229b20e0ca6d0382))) (q (q (ReplayFast.packedGroup 6 0x172c67249e589da14ac29485871b01278e55489150629274e4428d2c92db044c53e462f84ae18ba4b2c96d12c923764b688dc91ab25b446a48cb92da232a47ac96d11e924b64b6892c928325b44a048fd92da23f24dcc9d3137127464e989d0932b274c4ca497f93a625fa4bac9d312e9236e4e988da91a7274c46948fb93a623ea4efca0d1409264e506899292fb28344be4929941a24a2464ca0d119124f6506893c92672834499433194620cc2461ca3111850e8e51883a2937f28c45f049bd94622892493ca31124d25565228954917f291445f4007948a001a4bcca45148524265228908919b2904466496f948225e2497ca41125d014e4b78052923b25bc48e49a193be26824d6c9df1359246e4ef891a936b28ec4da457d947615f245aca3b1169009e51d80268e43294c39040cf94a6033a4ddca5f137526ce52f89b2918b297c462489f94be227a390c9ff0e4126ee4fe87208dbf27cc36f49b593e21b7a4d9c9ef0dbd1a8e4f686a292ab279435148cd93c61a8a2bec9bf0af923164de857c8a6f26ec29b48c3936a14da45fc9b30a6d0e8e4aa83a2819f23340674053918a014a45ac8c300a5227e45f8052804f22d40134007913e001a693c40b02260a745a18d26998b1a946624a6b90fe29aa577c01315dd32c61c68cb096b701c45ad4d99870a2f1a6b9c14b1ae52c7643f8b1c9a5b2ca44094ca990fe2ed2177c2ef19510d361a68b2e961b21fc5864a7d871629f24abc38512ad18be129862e96f31d945bc4d2b9a5a349a60ac3851829338e2f48ce2997f021465f4c31882a30c25d6c885175929e607f8a789693191c5a44a9d87aa2a72657cc0b195d28663218a18967b0f5c59e4d21872234aa686c3911a41342e14d8d0c992f0a6c68542018402325a595c88d1655043e092810e980b05e46024d97910e2bea58dc5bb163536564678bd698470e346114d93871a2f5a3e3c8810f8d364644587c697eb04445fa4b15910e2c52559c38715652ce60108b3897c716445f14d8f8a5214ac332846e9b1b102c08a8b42974f199c5d34d8b8212118a6c4c173001d361e2e08494825704640954d85838a14ea6c1c0fb0c1a35426c0c6270a7535fe0f082929afb05bc0074d7b8aa618c26bccc4d068d35de25985289aeb19643fb8bc89ae719145cb4d71885a14ea683cab71a0d35be15c83449adb093c06d833a9ad715a429d4d698b0212626b3cab70935359655b869a9ac706bc1264d61889a12226afc6990c3a357632c853a8423136410884dc9ab73564090811510022d0c0d44d598356069c0ae8b429aaf0ad401e4d55830a13a26a9c091013a124c007811509d135462d58d4f99ee06426a6ca730d3534fe0a586451a7d352e1f5833a9a9329cc6834d478b561a026a2c171001d350e0498d4185d20c5269fc6091a7b19f469dcb95031934e6218849898931a8c22a8c4913c934de22a82e312fe274c49a4d358c121a024b9ca0d12e534ce04081909a6315fc2ee4d2f903a2112693c1a91a4e06aa696c091013a2e040078113034d34ae0fb8d211a4f047c5c04d239a4e2d0c0d48d23035534a608f800e9a4f044c0af81a6937326e429b4d258cba14b2691c11f02ca003a690c1a9034e044c5a64d1f8b8214ea649c2eb02ea14b2479cc9311e5347626c84dd094a129c21284271549346e16383169a330cb46454c159552305268bcb6b0f29345656188e0921f08ac195890f13a624fa689c9a3129725bc4a54d11868e343e4a188e09a1b171c685c69b0d321874684c65b0a75341e34d86990c3a341632b853a9a07174424f4d018a9e008c0df4cff8be217a413e4cfd86360d1a277c2b709dd25664ac83a299f7125424f805b08e133e65818a5a99ef2e543404cf598a633ba651c06b194533ce0e1885699e3116424a4cef81fe0642676c1b103661f0244dc89b0a2133ae0148136978729045e1421594820852674c7eb170d339e33287890a763396216849499c7191432084af17a714dc5e9899099c322ec4f04cdf8292063266ec85719b7074466cc2190056215a662c5d7198a1b9c5c74cd782de14aa66ac5d50d35334e4098b8f0b9e176a662c495093a00bc2224937856e0d2a1aaca3b126d0cf620981ef05290bb61768355198a0bb42fa8cd30c1613b439680e307ee0cf2669ccc5154d334624e849f0dc61b1c3554ccf8b5a2e5a666c6c70885331665e860905da17d4276872d01c633061f5833c988b143c25084ec953f0b2c6224951882a2202176c95107ee0ff41d58aa70c16331420a8cc105960d74096811b001e0bb45c84951998a17d42fc86090c1a181465e83fb173a0d741658ccd153e13b41c08bd70f5e254421688b70d561f6c44a86e50dc20c542498816999b12fc3d74a9f882a2a7c57b4ccb84a6060254fc5ab029a0f5c1e88413081a078414b83a312b2274c4dc8a9f0a6e2e5c2b4806b161208640e285d8999306041298b0895ef221457b4cc58bea3314304860d197a0fec1ae8cc905ae1b1c1c04cc980760e02663c3d5111533161ea8cc391162f5a660c88115ed32fe0358314997b1824306812e99770f0c36282d8997312ec2944cb7947a0c3a65ac60b0c122a9a659c1170252003a658c37b06f22ac4165835d061e229e02a88a6995f0c443628b9085f31b1417c4cad862a2e44655c02d122b0dec48a824e9953) (ReplayFast.packedGroup 6 0x1ab46dc88c1172e2e6437a863d0c6e181415e825f0e720dfa6dcc14d0b5601ac038807b1b7217d434089e1160639440c680eb15a53a3e3d785ab0cf62f5c74687810f062b1c3bb889510aa12f42764e8d85da1a044f08b03082a2bf445b814d0596063c745c06b062d3a26620850a9183063c5cc88e30bea2e8c46083809d0f206449482c2857b3a1474380f7032223842068943068e0d2c18f82bd0582309a743ce851a2216ac7358145031e2e6447185f90c0a2e8c72889751372114464f4e859a2239e6038807b1cd5344609f8d109cd72b4c7284d1181d60c74688818c9ca310341e889589c6b11243ea4e31896a003a712c13b031931ae259852a8cf7394433d8e811132394433d8e811c4a38d47188121022a049c6f8819b18d62f5c3d784151cd62ac4407842f0d92126416a8e6580ce0c52718c67b1c6a394474082991cf2059c5eb81a5111602443d78e650f062ac43be842f09d638c46da4e8389661dec22d85289d032614048809d1be22e040d34e6388ba398a73fc5f5070119ee728867b113238d44488e2795f606142dd865b0d3119ee7288d8d1cf2059c33d8127034a0f4c7134e7592e6327a713cb4d0e561eba33dce511b1a0f4c33d4d918c8619fa33dc67b1be2045473c8e749b1f030c288467b9ca236341e98e511cf2059c0d38299034a01ac7128e351b1a16b47138d910cf62d3404d860d13ae276c05c8ac313120f3c6c7841112b225d473e8ad3089a327c29981b30156091a73ec1011ac5363e72881670f0612cc4f18d8e9cf70c5c1648b809cf310547124e2f8532069a33dce351b2238947288d8d0b5a07dc14c860d0cf618d4321816917da2d3404784b319ae149c3bd846f1c5e2fda73bc3f1067538d67288e349ceb2d346a04d8d853a36344c24e738366181c12649c3938616da634c5f918d139c625984bf1cdf10bc2754e6d90762002735c7af158e118a734c1ab034e399e04e88009ccb2a546324e63947612fa730c2a91ab1397e4488bd69cbb18046344e5b855202340d44e59863a03bc1a34e578f76184c4244e558f8610ac729c9751451394620b8e249c9f112c2844e4d97d20c3a725c2c9062d39265dc86050bf2097a723c31d017a0d1a501cafd0cd2280a722c2b90695390e21d853a9c8325fc51a4e3f85920d7271ec4eb1bfb37f41ae4e3b855a029a3f4c40f169e28dc3f44cc199820d7271cc16918b1389663f8e251c6938de4448bd69c6b0f5c1ea829d15e62612719c5af014e30f2718c4711c5f14e43184e2d8e2a2112715c7810f5d38a60d581a702ba2d32713c08f02c60692712c7af08261e02711c1850cb238862de86989c3f25cc40c4e1d8e8a1e8a70dc085192938664ca893e9c2f22bc70ac9970959384e3f78b8e9c23353434b869b0cb215542ef4e0f885a2adc29d8e0d8cb21a42705c05f00ba0f2a653c059194d382624e8e07801e118429d4e058dfe122a701c0830939380602a8dc69bff322c0718c8b1bfb1cb425e4dfb8ebe1d6456b4df98c0e17ec29b4df7885e139a3ebc10901ae1f5a5f0c177012a11745f04df580d622946ec81909be7002400681309be3048408a800e9bdf05dc6f6c2e9049d37ae2e18dda9bd32c1c6f38875109e204a6f3c78b0f0a1aaa6f2c9b9146a1f9a6f1c16502be003a6f0c67d1bbf2d4c3d2483990b20fbc41c4ddd8ee20cc45044ddb8b9214ea6cec6470cf92a8e27684b31b66367451e8aa31b41376637f85ab11c62e4c4f48ba313b6287424584891a8e19fc3d287a70d721b5c2a3863b0c821cd43ea4a318a4a14b42598a3d1461366e29d86258c4a366a6ebcb290cc621ca6eac6f90de20dfa6e9c7351ba31d643d14dcf8322063c07580f702862ee26e6ccaf1709369634d8da50d31372e56d844f119937260b2815f09d6371e017800e9b8b156c3184dc3834e06ac0b2815f1b830274007449389da124c5e64c2b8b5a30ac3ce4dbf834e06ac0af8b4c9b7b1e946ddc9eb031d36e663d83809b57145422c8daa9b6f14546364db589be14626d9c4ed092636be2768aaf09662adc2314c7b862e0c543638c7a9b5b003c35585850dca01a228cc7890929124e28c85150e4a0e045fb842f085a124c02b86ab0a761b842c9451b8a3636b4551852508b2061427684e701a200d40074aa39b5a145c55b8aa3093536b60308dae8a37195c28d8dac9b6310b42734daf956e12726b3cd6708ba11646d680d7001e2adc41d4dad830a36ae6b884e69acf14a42708d669b531ee441f4da789da14ac6d2c6570309368e0c2853b08760e026d0cd9d0a5a14ac22e84590966003c0c28d9f88620e026cec657030a14ec6cdc42d070134b631885530935347e2708ccd9486127a5f0c52914fb1384521849a825b046c096800e94bf31b42944a5380763332522c05f062928c628b851b14622a8c24c4a438b9a347a520ca0d0a2e289429d85c1093928c602f845d146228ee2178498946312c4355849d09321bb421685830a75289621685cd0935283627584ed085a18c2502c60d0b5a1a044eb89db15862d5c5b6824d109206c44f9c551037527c64f989f093ff072c29d49fd82ee093c033852c93e718343a280fb032223845c989e916ae276c50e88490d0220143d349f18c1a1d1407d819111c22e4c4f48ac316ae276c50e824d10921a042a283b9037527be25989e493db)) (q (ReplayFast.packedGroup 6 0x2fa41638eed075529ee10784151906190c33d8a7b18aa2e5c30686050bf2165c29b8f171dcd29ee33d820f082a320c3218efd057a29ec1e98f2a94f719ec10784151906052c09d8a7b18123a4c77a4a7b8cf6052c20a820f14f53cc6107841519060af433d8f310cf60214793812d10a13cc63218efd10a20f4c7958c55172e3c6e30285f90b2e3c6a795c6430276052c0a381411e563cbe306867d13c22c0c79481911e5b03d45694f2b852e2e740f084f30efe094c5e54f27810602146a14efd81ce32f43da42db8c6a14aa107c2bd1dfa0b6c4458aed1dfa0b6c15e820f0b2a3c9a794c3cd181d3c9e4458ad91e4b2ac43eec7c51709083e77e82db057a222c3f686430cf6083c042867f13c227545818a5d032203ec315888b15b21d4c55887c510b2207443287dd10253c7e754840f1e290b6e77e82db057a221457642db9e3e19ec77e820f010a0af432182db0b2e1684790867d13ae2d5c78b83cd145614dc791c82116693c8678b8ea89e3f3bf46414f1d96ae31a478dcf170a6d3c663e088409e2f104478ac3cd169d3c4e15d83069e23199c0c3853b0b9e216268bc229183324444cb420f857a19ec107806b01060c5460c80fb1dfa2fa45548c831846190c785860d1116312c55887c51a2e2c1a785c67d13ae2b0c12683b11e25306615e8c1918460af433d820f01063064641806b062a2fa46a183171e16105c09583bb1e213c4e2088baa9e230a5c16c83ab038208bc1358f0f97963602785cbe9059e0b441d5800f04620cd478584171e1b05b46454f0b86ee105c780c29705221dfc75ec1e31741306615e8415110a083c035867b01060c5c18a8af70d8a30645b58dda841f19ec15e8efd041e03ec0c888e117262b0c4ed8c23057a1044724860d1116312c3f68ab11d7a1f14727c5951709392633e8681049a15ac31c85a1195f0ec4458420f9dfa0af41078c23910a2f42107cefd190619ec321820f0b5a19fc5cb89e1028e0504581819112cb03dc47ecad30623104478042db8cf6385c47e86ad1561083e77e82db057a222c6258ab10efa1f145838b6b0f2a2fa420b820e85b7105c77e8d430256320c33d829705b62ac447e859513360c440b689650d550c465548c230621266e43b800f0382086a4b2c339096a08b407248fd8c8619fc5cb8e1713ae278409d814702821d2c4a18b030322104407b8c8b15a60c644ac83af06850b6e14b8efd057a350c0958c830cf61ab43528e170b2a165c2d082db195e0c5440b887702da08b43bf8b9f03c21e5216dc2971a86190c16d8be91336063c62a88df0bea3aa447e896503b20f6c1d683ab045e09ac0e0800f017205b4724844d113d266e321813b028e0504724867d13ae27845ab8b030322104407b8ad3115e256429b83b31335392635282970bea3aa44578011001e08b448f877f0412078c18b87950d8a205a70bc6430cfe2e5c4eb89e113b6051c0a08b57160626ac4c48191082203dc10a8ad3115e25c44ac8e4907662124421873910be20843518e171c9d3c260a6818f1726276c4708ac31e0f1034782c24d0cfa1a042a283b10ad618dc4584f038c0a26e42068f01879e256277fc7ef161537360f08b0a841f32bc18a8dcd16d621dc1078d810232247a60cc6a5171e30645c24efd857a3bee20a8c7e9d4b19fc75286809df312cc2754c198d8a1fbc60c4bd397a612b265fc3f7197e0eaa1a9c353061d3bb619683ef06ba32c416582c905d22aa455886ab001e3bb406e872e9def0d7419788769deb0b1c61183bf06ba0c5c5b380af0d5600bc3644a7b94f63bce776817302da21dc778c00f05923bbe1ae837306293bb64288eeb9812322c163832f10ee0c5a53dc11b025a0d6c43b8a7a888311041d54ee986a60de2773cb9d17d20d346584ee58cce0a4a771c2c7061d3b8610f82489dbf0d6c18b4c3b9876043276ec92d12ed3b6e00788771c953b6635c848a9daf0bb40a68b989dab0f445fd4ed383822c22724c6051c92327a599cc9f1666063a747c5ab1d3a01c403d8ed30d02278476a8e8e9da73b4c76ac0eb1cd53b4e2fc8e8f13c23b4c33f4e9d829a2e5c74e8b989da718f47674ed181f63b22767c6051d9b26e47284ecb84362c242c281f29c9311242268e489d7b19fc34086430c1a220475e4ec9829a06345c989db0cfe1a041e88ec7881a18f4762cb4f1bf13b0e322814b1a7619fa760c6350cfd3afe4f08b0316a93af63218bd09d77053404288c09d73078c33282929d6f10f40074eb583be003a759c6650a753ac60f182929d5f10842754ead989a1a02755c22d10ed3aa630285f90a6d3a9e2ac85d89d4b18142fc863f0a6d32fe5f48cbe9d4726242444ea192e6097a15ec3d505793a7e3408d5113c201ec74742bd857a1eba74dc1df052e29141494e8f960639440c6813f15a50af6747867b057a039c2d58e9b18f22bf40a6818d1726276c6a3867f1d3b10341e885f90c0a18f44584e9b882a3a3e15e8e8f0f5d3a4e1748173049d3a3e33d80e70b561e043c18ab10c8619fc4f08b031d26064215ec67b1d1e1ebc2d582bd0f021e0c55886430cfe27845818e93172e064405d814701ee3a665dc8e9788223a561e888189d2701ac041807100f636e2748c22f075536e620883d11032350c18b8bb905a229da15ec4150cf61ebc74785ab18f22bf445b8773029a) (ReplayFast.packedGroup 6 0x28ac5ab89db1d4a165c2d085371d523c8a014cf7d110a22b4014841702f100a67be820b0f5200a4741c12b08ba1f5e29484e10a3100a67be8885041622b41c788cf071a1ea46f98f89005202b408487d70bae12cc06a8e830a521164318855d102e1e541e383829f1b0e0c40b8f8b878e0bd27c4c4cf0a5211643c48f879ae2127a7bec20b115a3db61ea838c915b22b4764c359041522b64568ec8935b26b45334e159eda2562456c20b115a0e5c1ea8f7c915b25447be88ad029a039c0c68b9313b610341e88b4f1e4e18f431b8ecf1c293e1652e88649f0713cc2bf8292915b22b44a84f8183be0a4a7bfc07b177122b64568f7d882a221274fc925058522b610587a9112a22b474f8f7b87aa0e5a74fc5ab01ce104c3348e9f0a5a04ec0ba818d02562e4c4ed8ab49d3f19a42d580e71d3e06345c989db156a0f5c095829702ea3de603282929d3f039c09d814514be1834095806507ae0a5c1494a5f8b563a7a456c89504161ea452f8399115a28c47bbc4130cd122b644a820b0f52297c22e88ad082604ac3348c5919ae229c0988431107635ec2734f75905a210a39cc31f0e720d1a456c45d0256116422d820b0f52297c27184e1096212cc355853b026222b441d80331ee7155c3644a5f832a06746f8845d14bd3dc6670867e9edf0aec1a54f6d863a2b4a105c20b17ad083e330829f1c461a5a105c20f1112105c1054f6b8ba6229424e4f638d1e1a2c10c4f4990ee0ba4165830e9de7029429d4c0b98161f6271bc5ed049136e6216849e8417083c44883d704151a1e0e282130d070a1c135420b841e38dc105868311220f547794683841e38dc105888f0d063d9414f811b025a077c6dc86871e8e0294109856309ce12f45b38ac71ea936e6105812d03be38dc107829f1e911a0e14f8621030a1a0c0f18f491b720cbc196823703013d26096817305253bf60e2821a9daf174c2168f469c6f083c7644db986ba0eec20383ed0301361e22c842f1b0d2afe21c8efc8cf729cc64b420b841e38dc5eb87af1dae19ec10788911e92082c035808300e201ec20a8db91561082e3a98ed70cf63d0c10788911e92082c07380fb01d603dc31084ed09422afc0c788df187e143474b8e99889a2ee255fc1471d31082e107867b082a06445638ab1157e23845608d4315863d8c63d816d041531ee007887705a20c5a105c20b01ae0e0453984391e8d082e14f84ed09ce034c21c8c7b0efe082c7a34f69882a1e0a7b3c3a508093d9653988149ec70a7c2fa8621030a1a2c12681e3035a215a7b0c81f10893d767a3842d038a3d7424f4f5f83be11c27aec09502123d6e095891e9e8f0a7c7a34f59888e14327a3cd090d253b5e76b820f0f5e2f5c4448f49082a2ac43be842f1e8d3d5e1d484049e8f2afc6a18f469e93083c5eb8f2b87aa224277ec38109ce359e06b84bc8a37146c6b38da09daf320c1078bd71d9310544444e9b8ba61a6a746cea91c2b273470a480f9c56203c0378079115d38ae07581410319385679386370a6d203e0c8818f01d603dc0a388ae841f203c1078e2a98cf05e46334c8782f2316254fc13b02923162107c20f0f5d27362d1868090d7195446189cc841f19ec407820f17ae31fc57e88b70ee61de4435842f153e321c2d78ed701023a32643c67b041e203c63f8bd715fa1dcc3bc886b116e10bc54f8c8701ce04bc08d8ec9021216542314a9f87ae2a7c643c4eb097a00341ea8f46953f0f542098f47114a37cc74d485597c204b2407c20f082a2f5c407888b0cf63d0c3d786430ea62ac42178a9f12ba27844ed8b0313563d2442a806b11552a7e1078415101e1ebc558842f17ae222c66683d51149215642a8380901f083c20a8bd70cf638546438c830f5e190c5588ac7085e3cac4078a9f09d612f47a88776953f01ac77e480f885e127c40783d3153d3cae10784151c2a321c3d78ab1085e320c321867b0bae125424f805b00d622940968f2b070217d462a4f559916017c1bd4f5387c209227a8c00b001a02b27a4c499093e111c2c085090bba12842a984e69a8b10c40bb8d449c2b3d243d74767831e237c61f864318aa17e45cb8f210ada14442858f170ece3852785c64301f6183469e8f0b028e050479780791e9f2b4c7944f49841e10546438c830c8619ec3a98ab1085e3d2c7a78f51070213ac2fa84a11b6a19f42238f489ea304ac08c83d3147a35027a7c0fb0c1a19f47a6c9d713c22b0c581824d03fe06427a5c6430bae125424f844700b601ac08488a501723cbc095838109d617d4250867d1e9331042844f2f8c863cbc0a38d3c9e8f229424f84990b8211c27a2c6350c8e05e42954f43882a320a696c98108a92fc62588bf109ce04bc096845d0a52229c6964f4189d6145428c4f3f969e3aa279ec7bd10853cee5e188eb03793ce615c82b717611d2e3dc874b10913cde09d81491d6614b279ac4590a2a061c6fb4f339bf21a02798c3bf07761b22793c67d0cfe16647544d3d81f634f277ac9d90d0134f63068d3c9dcf116429d4db78cca22ca59dc5af1a9d29ee51e851509310af62178df7070236dc2598a3c841f083c15e8c7e841f0af453d8c4b082a083c15e8a7b11162ac43e283fd07ee0eac77383d316763bb65f2853a9dcf0b2c5f48b9094f710541078f3114f619ec0358083010a3c9c0968315062e))))) (q (q (q (ReplayFast.packedGroup 6 0x30cc5cd4fed8532078c5a18f8f845a0a32797c753180139c66008029097e39c421784eb0a2a12646e0c0911b813ade4ca8ad68ecf00a410587a91f02222c20a838d119e0e3c75b8fe9070213b47808f8f010a03ac07b8767028e3d3a780c42d08623c04007853b07a63e22780c00d0172037407180e10f122af403580ad1e5e1d9c0a58f009fd3190c2fa867d07a627847858b031b0238ac20b81e3052e328c5e5876704aa04ec7804eb79fd202147648fed070213b455784b308d23f6475b85390aaa10ec2b1800f02ee14b433783d31fc53ade29d85691e42315409d852d082e1992234ceb70a7610ec21c8469001d3fb604285f507a636043138ff118aa04ec20b8fec9fe3191c0bc8ff09d9303ec7644ff18c623fbe29d8fed852e3ae27f2c2971fc93fae759852a9fd32f346a284df096212cc2678789092a3f84084845b08ba14ec05686ab0aba00b43644d4589d635144f24fe782ee003a751cea313b53f960e0821293df057c4f74fe3852e077c42b4a0d852e33624f2ca0d13c92f365e68381155e2fdc02d842d085e1aac02c853b0fe21bb27f0c5bf08b2125424e84df1c0214a25f8c45b08ba003c2188bf10d560b4c3188fdf8aba1b227eec4b309d6156c29d4fdb8b5e04245cd4fd98c8e05e45c44d7782e235da721cfd91686068c7218b809fb336145fa4fd78546068a7eac06b010e2f3a75bc46508ce38c675b86aa88c3117c2308e310d553f4e5c081df053a0a327e8c83b17013cde0a68f369f9f208c41088b082f71164296852501ba05ec26f8055093123a62e088e89f9b290c6c54fcb8b9e14ea7dfc4490b3e1222342c1850d0a35965948bc890e335944c386590309065622588d0805300a46008fcb1f9a3efc0ca80290b8e1a343488871171d1a360c2868d1f3d3f361058195082e0a7c1e98f9a9f973efc0ca80291c4e105c7e4cd97030a19642ddc5bb0d313f1e2e386909f8b1e0c20a8afc9f8722945734fc180f62b4a2efcd4d0d2e1a6c32c85de9ef73dec1054fbf9f0200a4600819500521e04209820f87ae083a7decad314962b5c4168fbb8f7221027dac3d507253eae7b48c009f5310740ba4f9b882a0e327c0c20b1edb10547b64e4987ae0a7a70bc145027e2ee20cac1951c2e00a46008e491f593d2e45b87731cc71f145b58263830e22b20cac263024a082c6f8819f072e06541c7802901ce39247318c009d5b16547564e6395fa18341e98e630cfa275c5618249082608740ef87aa9cc718d43228f809c93098c1058415071d385e1058f7b04c7098c731826300523eac70b8e490c5630045638f9b15613b9614b81df02e63b947a54e1784c6385c7314f3f8b2e3cfa7a5c29703be05cc3bf853b04a217241454e1781ce098c7d58fa90416233c1c687530f062ac432186ad07a63d2c04281911e2e385c5c9859713b63aa433e4f4b885e3d2a7cbcbe5109e3e5a724c2631c92398e3c08fa89c933eac731820b04c6233c1c6802901ce190c1e98f0b1f5e02140c88f171ee210444708b930b2e2b0c4ed8df91c913ebe2eb8c010efa2ac421787c5092a33ec2c68b869f57082c1318f6c9f2b1e046004ec9810a06445c989db11c22b0c30686810cfa09241f083cd0b2e16842f688b09d83064420888e117262b0c4ed8e489cc7098c3c18fa884c700a41058e631d9204bc09583991f5610541318faf01ce05340c68b9313b616ac761867f0c6a0f5c049829703be06041288b0884c71054731820b01ce3eac0a6818d1726276c764812f073204ac0148e8f0826098c2068ec116523e545c285950d0219fc31e8ea9169e0f3c6ed4f958fd63ed47ca86ab106a3ee2760cb8f179216547604fb996521fbc29d87cf07553e563168f950c6a159433f85ad01260a5c7dbc1df16113ed63e5853b1f672ca47d24f95955a14ea131c263005222dc3b98abf1f2a3e5e5b5853a9f2b098c08c80290d863e5a131c12b1b02098c0f68f949d93398c073820b1f563b241c984151e0e3b440148faf9f5e30027d8c72f0d553ebe0148fad916e1f147d6885910da2c1a7d6c7c516d6061a768c5ab1da13c1e0a6818d1726276c4708ac30c1a3c1a784c4151f313b26105839906b1398e01480e704163b24097812b0732025c60087531cc605340c688df187e105445b842f0932111c230850d1b0212842734ec984163b241c98df301ce3eac20a80291f4630040358a3d116e035c21784e70bea3c22764c3d31f56082c0148ec9073237cc45284151f453eae20a8afd1f5300a46004fa79e2218b27d2c6671791390622a8e410fcd3e8e60088b70ef210bc24c849f0b0211c27d0c5c31f3f2ca45c74cdb97ca2dac2e181e317961f2466d4f9d95b6114410a4f9b8f8a20e27cccafd18013e5e60084e70ee612f27cacd8104b2199c0c04f938b8614ea7c8c6670a753df621785189e47025464c4cc78efe09445218212915b2afc29d4029841622b47918029041622b41c7838d01ce3df46638f8f810a06445c989db07aa22143218f711e3619f27bec20b115a0e347be8cc69f1302542e0846109393df610588ad071e00a4467838d07a60f544428f0b0256025464c806100ca118420b829709e500a645680291e57082c791cf2b07190b561dd82d48053082c45680291eda222a014c20b115a0e3c1c680e71efa2214014808503223c5c4708b93079a) (q (ReplayFast.packedGroup 6 0x3a3e3758a9a95232a4410583d508260e32548ca9100be06141eb8e218cb60a7c7104e71983e35f60ba8d7c9cc7380424a4b6b87aa017c4448f9b04152a4602f8889082a017c79548ad9c1e0e023b9c8b70c591d9e0d181c11bc51706561824684c715441dc8bb282f7008c5dd405f8ece082c0bd88811f32017c1cb8c01116e1dcc1ea8e6280bf1d9c0bd88810416098c02f838d07a621ba02fc26300be1d9c0bd88810b8222b45488b0b0fde334c5b58b8f109e15fc43948ad82f61d9c4564abf813e2a6a2e0c5c10ece05ec1318a9108262afa57cc7eb0d552afe131876702f622047d9876702f6098c456820b0726220402f8cd30fd63e9c418882f109e08ec5c286ab0a7615547984a9191023eb2456c88110df2f943d445c1882617023d4cfa10a7517062e0876702f6098c1e988811f2e3e9a2e0c76702f622047cc82631e950cf631b85fb0cf1098e0bd87671102300402f876702f622047cc802904161e0445b8773115a0e4c768862b09da0e0436188591616098c25e8a9110de038419e417b8ece05ec2e08c011ef622122e0c17b00be1d9c10587a90b820e4c4678af907a605340428abf172e31542cb85a10bf239c255fc3d50c6a2afa57cc05f0ece00a4456888494bf18f431b8eba8b83017c10585c10b5a020c1e9838d113b05345cc8af9172d170602f87670052082c52f838d0b823a3c4428fa11b02104c44e4e438c0a17e42cb825e913b3e8414b853b0b92071448f889c94bf017c3b38029010a0f54764888514be390c0a586451ae631542cb8f1e9c870a5c55f86670a7617246c1c1c504d60a1c42b4abf8c5a2f243f78b2907de0eac1df853b0b922e1252fcfa11b0123065d9822517751ea60bd87671802221446083d70f51230602f85ab0ece00a41058393119e021438288c10276052454f8669096212cc637844708d212241c08ba30bea27646a347a98ece05ec600888500be00a410583d5071a104c33487a909da0e0455784b310ee11a46378175001e10ec01c853b03c62c2414b860d01f6360c0388a5e8f531d9c02f88850bea351c20689e116063fc41e88a5f103203dc0758bb882f7082c0bd839707a6082c0bd83970ece22dc3c087a900522afc7838381087a104c1518e430cce3c0a783cd8107aa3e82781cb811d3b3fb40d14abf841605ec1ca83970ece2bf43b988b70f021ea4014860d07aa3a742768381157e128421e8f030cfa275c4ed894313562ebc20683cd029e054c1b189591e722b4c08083409e0718d4322829d1702068c5a180e10a763c060f1828c9d3b3e84608853a82f7017c3b38afd0f021d4c014814d02f616b40418b991fea2be62fc863d1e0505ee3b3878115fa053402f8773116e082c3d48753005205ec1c980851fea063c31a86450c7a18dc46f8c3f115a3a742768abf09421434223853b0b86078c57c4ebb8b4226e274ec085029a17d45cc85a11ce326e46bdc3cd1ad310344ac48ad8b561c1475d417b8b823a3c7d08d811159017e3b3820b00be0e343c0817a84ab029c2eb849e80bf082c12a83970ece017c0bdc17b180134f63b6837e97e335a424f405f841609541cb805f0ece00a43d488b70ee610bc27584bd001a3e8c1e980a6976f2e04053829d03451f6607488af1bf219f434086370b4614da12ac76704aa220402f814d0052300445b842f0fb20e02589c789170d170607d8f0684ab1d9c014825509da0e042168431085e22dc600820b00be1d9c4428fb5073214ec2308b9b1d3a01ac24e83d70b81095602f814d0ece082c2fa87d91802221412a8c550cfa01ac4f08b03031a004c5898d81176e0e4c6bd806f0826078c7c485c118763f9453b4bb78826199c5f84b139a7a3ed212ac5f500be05343b3820b0c6a19145db8d8117e20e4c6bd81e30b820a5c5898255045a04241094b13852e2c4c5ce4d7b810216bc5cc4bf187320f5c45281e30b820a5c5f8825504252fc614b8180976f3c1c07d8fb48fb317d43b3802904161d4c3d488b70ee610bc27584a1097a00347d1806b1732063c2ca88df092a30fc7ac405f80be082c1cb87671ce205ee1ea888480bf1d9c57e8c0111021d9c57e802902f613b41c08aaf096610b4218842f08d214ec00786ab0cc61fdc376805f18dd05ee3b3802902f6198c29d842d0aa60bce2758513092905ee3b38afd00523c040bd8a3d1462116422e8d81001e35ec41d417b80521d9c57e8f0118022214105839917e23604313817b08b22edc63784df096205d424c8495001e00b42c187d90d561bb417983a91f0320dc43e47d98d923cc43ec4bf18ece2bf45f8852509be18c42a984949e0312cc7ee817b19ad2d7e316858910e91d9e1058767082a0e34467838f1e023fe47d78f810c8602147fd85950b2e16b48008be50a762d7c58550038fea14ea800c0fb1e2e06446fc8c5299c303ec6704faf841610547fc8f01071a1d9c7c083d31f5d3ffe2178ab118013c863c18c009e03082c20a838f119e0e3478080851ff2190c7fd85971e4219f462a89e1028e05045818f2903223ff607b8ad29ff7190c5cb8f71028e05047f4c0f71e9d3c067c0820b082a0e3c467838d00523fe47f484ed1e020e027fcc4150f061d9c6004ff79fa2068a66dccdb0a7509a66c0826917953fd60c78c5511be17d4622cc3f18893fce3ed8b849fe301c40a2818e9737) (ReplayFast.packedGroup 6 0x276a81cc91920632db43d28765179d31460738113023e09240078ac303be275c6288218959740c40b081df03420864073859515960922818d03115a6256481c8d29822634a281cc40d16b940c605c800f023e2d740d0813b02d21d943d28a15143e2b0c45e8249017e0daa815c1df050a003c08f81a0989b15ec6fa83cd07aa021403a807f010e01ac81585c3189a087481886810b2a086410d81df050a40140d1503180520f544eb8ac30492091c078804d15a63ca44424c4d80d6021c03f8075010a0bfc1ea83cd1bea15ec2e1902b189a40c252fc67d14be1a0281bcac315c2093426a842303793c160b38b5d0efe044c08f8eb4989b00a40838c4d169219f44eb8ac3128609247ba8340989b00a40838c4d1e0a19a481ac169052131361c781670f020a446458635063219f462683409e0b385420683411292246c5b08f04a067222c5f25031872a349a7c9cb09043215647c9502f87ee0eaa621c5950b2e168410c89b903c2310c4ac502d83c22e72815c0290c16170a814cfd304d607045858b8103c20a327e9cb7b023a3f4a2bdc06b010e01fc03a83d5079a37d4182857b0b87170c813d0210a75385618d8e14a04b1f1442c5021838a172410d4f7587ca03245d84acd9a260d12426c94714ad170e2e182190436079c0f4884c8af701ac2bd8acd0b8608642c89023171d2b360358acd035a376e6ed821a9beb0f341ea8305010a01d403f808705460a74154857b0052182c7ba8df513ae2b0c810804d2047105c4425021816a092280dc3dd12b13dd615482a3053a2b362bd80290c162b343058f74a02f19042cb86789eeb02d480b457b816a15ec7ba8acd202f103c4ac82471586275c340867d0ad618ec4dc4acd816a16845664f758af602d46fa89d713b62b0c5ab8b6d0f4a1e9c386840f082e25645a782490372293402681bd10fe14cc2a88f749beb1a0433e856b0b4218ec5d9457b8c0e30dc2fd86070c1a182c05a840f12b2206456989b913be19042cb867f13ae27844ed8ac312462db44c482430f4a1e9c07780bb0e1a1d4413e86b90af6120a560c6d7090521360e181c10bc30eac00783dd01722ec2172c6d7060e014422b876505c9177e5a1815b024a08b4148877f0cce08246c0891e8a8f17842a385368517177c6cb42618e3e12bc70c832a83cb039c5858265154e098480b81e50436215c145806b114e07841e280d5023206444f48a1d109a2b042098382909b1d1c20987a30ea60e0a0f2cb0b04ae09945538261202e039c6fa81e10792079409584171099376637f8a8c909b16545398ec30a76290c29e85c9203e278450f867f0c6a18ec320901b1bb214dc426807100f62f244578afd0f221d1c688501f960606440c68ed500e201ec80ec13d177137660c889e9143a29cc80d884d0a76290c5e485c91bb22b0280dc87d16a21d4c44090198e8e1e8a6facb0914e6229c073877f082e01ac2ca8ddb082635cc1ea879117d237d41c6824e960b2204582501796160984132811116f62d0c0f28b08a02b352c1bc501390020e3c1275011942a250c1a34e3f87560fdc5ce8def025a38fa807c13b01fa288e51187a6a01b0eec096835d065e2d9c00786ab087a3cc271fcdef1812101c0b883eb1c7e003a805c7630ec205e2804c16d001d401e0618ad2a00b034c018800ea0031d047ffc6fb0f4d3fee3aa87350f453fe61e386e90b121e527fac63505213fb62c485910525172e2e58fbd8b9e2e127dac5cf170d3ece0c681910082056403b88d9937e23627d7c45d001d3eb64ed895c9f4f01b403b8ad29f4702047cdc5af1ee139de06f8e769f1f18f433c4f8980d60c3a7acc6390c7e26e22ecc5530bb13c7e1ba830e9e1301e45d84f0382da3622713c16f1f1d31164ac897508512ff622e8a91812e1272105c421093d017e2a985dc8053017c1058029152222443388baf88260e3a338c8991c4d00a602f8a91112230047848c4500be2a447ac867117fa052c7818083031e237c61f802909da12844488f1f175d3c0e02f80291eb20e0454886711122175434886590a7610e445b8c00988b19c47ac805f152222447814bfd9522017c4488f590ce219847e34671882e082c338838d00be2a444488f5915f60f4c14f46719e123d64014814d0ede2ff43288f890ce2020c0c78c4511bd19c602f8a9111223d642e8869117fa3c243388f978b122e3a7c4cf0917fa19443b7814d00be2a444488f590052082c66a85d5054a1a4427684a10ce23e2428789af16062fe40c6808501f60e4a7c4c05f152222442ea802909da0e04600842f0e4a1aac3f88b8e97fb3c243b7814d00be2a444488f5900522ff446f8c3f09da12842878f1f8c6a3f1a5fec05f152222447ac8afb053e3c7c5fe8f7b8ba210b468486909e3f3c7c7acc05f152222447ac8f9504163d641c683d300be2a444488185082e38827acc05f1522224420a868d1f913c26548805f11223c24548805f11223c826b1c0f51ac53c1e1548d4c9dc30aa474dca730d3138461548e9a96d703bc7704a919e0e017c5b58a910052082c1ea838d082a0e0470884131c913d2e39c8cfd068e0c747de4f2b854a3a6a2e2c29b192e1a5c2e28d089e0f3c1c5b58fff15223c7e01483809e0f2dac54884151e0700a402f88ac9da301740074c0f95a6303a764c2a514e6369275dca730d21))) (q (ReplayFast.packedGroup 6 0x33448118d7d08ba116422d800f04fe01ac24880ad03222e4c4ed82d519ae12dc07186ab0a760f543e58f8c85ab18d47598cf512b617d43058297045a07140f2826a84ff334422e800f08b6320c4678783204635f413f833901c61aac29582d51d6509fe668845d001e116c5408c830052233c3c190231afa422c17a83c5211a144c13f80e50efe04e41e9829684ff18d413f822d0c160f546518cf4a11b335c0708294a117408c6688d7d0f060e0a65cc52d210e3aca2abc00d08ba32e2219c6090e9e137216ac433093e155c16a86c8a10f12742aa8498a0ff029c21b506796f638ba7b9c00f021232327b6c3d5082a396657e8e58940705d45014ac582de2b12756c2eb053e1a6272cc885180134ce3c1909299ef147c291829099a3002c83f908f08b2421c846849e999b12bc0668344975f33dc6994ba9868e0d8c0c64a8385320e5c0fb47759372292a0e7c1cf013a423c22c9087093e422c3ba4a818f06419a53ace5919fa08aa3bac1cf013a1dd45e7803519991dd60e78baf039e0274847800b086e1dd40d280331502408c56c84130f051dd629187ae886f05a454141cfa12e10dc014874f0016073c0848135020e182c8478459210e29d221bc43718021ebc4458f6d110110de0e7800b021212fc21b8ccc839f3ab40058029026a425c083860b175212fc3ba843719a228f4168849f1ee6073a668c437010234cc59d8b930f8a276c3648681005a16546684ba997523002756d08f08b200a484b860b020e1d3c843800b026a41f453acead093e00f42ca81ad14e93ab615a803b06963ab424f509b871a1eba84ad0950a751f4e08485d3093d073e364803d0fa6073a84ccb170d21425e847845900162adc29d843520fe127a84ac29b0c3a1a4a60ccc19095d424e46787aea123223c600502591164092847d079211b290c845c3d70f11422607f8aa6a10f10d429d5085852e09aa841c38d21032aa4187507f814241f61e98a3ca0f70a6c1355079893a00bc24a507791023e6283ac39517ad41ce0048b7b03820a8c1355071831a063c076806f17713f5e5bd8fd6a0df0e3c5eb4e3b834a38ec0d3506d80ea3582835c32f09751d9e053845d04362dec3b350699bc6068a833c38f0f5d4196110906393724186525882ca0bf13bc56a87c0a0bb039c0838fd6a0b7256479c8ad3020a0d2a82cc3951a45408e1ea9022a0af03b4569505580f203e40c8505397d20c5247cc8f903b541462a2824ca03b050c80e49c3917e270a827c143209b01bc62a504b8446097c1a09049927a0caa823c427091541161e081d08dd71bac0338470a08730fc288504198663dd281fc7c515ed09860668260a07b191433e50398c7619f27bacad9062e0b2c45b4ed1844209225bac24915862dd2711c21b043203440188ed09c2b14142444df58352069c0488b7a9b87370c5bd809102ca06a26edc5390f291d2653f824c8e6f1d2439b86a296972b0c5a545e1849217841264dcb8292063a23bcbc3103223ac5dc84a701e213542118477037a142c061824a99ab191c3218169035130760d180e704991a6e1d988488bc30ec405a42fb8c1e2b420a7c59d08921f844624087860a021403a807f010e01ac1ea83cd1bea053c2ea8b1f04360bec34d81c90abe072c2f084171b2d17860f081df0bc108d6007823503bd1a6e043806b0baa086c0428b1f183a0ef434d4c4d83c614ea60ec5d50052055c31989448d37021c03585d50436074401881ad010a2c7c03a807f0d352b2e0f4853a958318543a187a709b229de4d08a1c8d371a6c2ea81a3128a18543a187a716da246453b8d090d3215ec4434a77816a091a4a2c5d5111a335460e86988d37068c2bd83248b873d1c0f181848af7105c20a8166864b221c7118d9685f7021c6fa806b07aa0f3403a807f0b85055e448869a829f37d41e683d500ea01fc043806b0b8631342bd83cd07aa0c1417d82ff010a01d403f808700d629dc30586070bf62b040ab812720762f3c3b287a5143e287445e8b6103ae37e44578b4f064a053c1b541d78b2e18f433f415782ae38540eb83df12b2254c0dc89b912ce06f42cb824312322b0c5b689d70f4a19fc431841e83af03bc56983df12b1055e6ed8a3512b2251407380ef179e2ee400388f904be235c0eb85970c7a112433f89db13aa26ac462840d0822055c28886d50fc925161a08acb128a250c1218ba3142a2ecc0de87a50f4e40042cb88eb11e21c346e589730856120a6edc1b915a606f40778acb04852b062fd86070c1608fc7ba8ddb068225144a18ba3142a1e943d3900107c21c344ac881912ea26e41bf842b0b2e2b026edc12720762f3c3b287a5143e22f41b583e11887030c0554acb9232251c1a08127207240ea53bc57b1bea0f3403a807f010e01ac5658ddb1586275c33e86810bda16542cb85a11886086410d825f038e077c53b8bb89bb701fc03a83cd159615ec6fa83d5010e01ac6ed503b870e2d726edd03b049a06b45e58ddaa07702f4818cad307c22562565cc4d079a0f54182807500fe2b2c8188249048e03bc0268ad304021a044ed8b6d1e521e9c3a2887ea06324645618b6d13ae1e943d3867d0d021d4c43187450c6a165443f8c518c5a213c5c24acb989a15ec6fa83cd060a0bec042807500fe021c0358acb070e314481c8247035a086c2ca86812062) (q (ReplayFast.packedGroup 6 0xdec5298be9061614e42b181f3042d1fe65788c09070a3d545b3832d0d560eac3fc8e0aa15b1e943d3873d1bf542ae16382cb15e2302406e84ea9d333a6424346018c02184c4dc50a99236296442150a78dde2b5a851c6f70f39427e52b904d96da1e8a7d8c93d10313e2639887a29e7b10c42744db59842295a6d7c459030a36ba6d0c4310142126a667c1711b412cce5d18a41890e12242a0842a93cb11646da45c19b6a307a20cc18f05bf27ac3d342758e7a1cc416282df06fd08fe3b287a2809f104c4f2804f082e4282027c41713ca013c07d8419070a039c1fb83fd07562fa413a8af105960d7419785c11f1208fa4f2c0fb08320ff407d804f08320e141fb827518120eac09d8be906f60cbc2e08314847f0abc13a818f18aa2e5c46f823f0b2a2fbc13e81d303fa08622e0c06b10ee333c51e441981fa00a420c873d04ea183433e89db16da275c5ab87a70d62212220cc0fd005209d4306867d13b62db44f089231606275c5ab80f501d217040a48419031e27943d187631bf61d643af8ad306fe010c524827d044620b442249e581ce03f407480fb01ea00a413a85c10292183433e89e11606063c7d8806b124610644eb8b570e622ccc3b187651bf61d7c569837f1fe201b40218a4904fa290411189e5105a206479e84ce966700a43988fb100d6183433e89db135627846f08b33195a1a8c28886ef0de2133c7ee89e50a42323a7d8c06b0052183433e89db16da26ac4f087531bc21e8c3988cad0a222ccc35186ef0de2133c20e8f6189d638fe2178de6966725044578045166532b636880471549170607e82750c1a19f44ed89ab13c22c0c02780fb01ce0e142e08417195a2bc43c882cb1d162fe2656c385195a0e141748aa91c7e40342034e3f870a2aa45f483a7065a0fbc6048e3f06ba04ec28782cb09423ec2716c7311ec129ee1c28b908b8303f413a80f501d2039c20b860d0cfa275c5ab8ac3081e29ec40c85c10762088c1234a7b8c1a19f44eb8b571c021d4c4ed89ab13c2248c581901d17720dfc0c786d700e2010c036827d044629ea700c70d1c5929ee4c984ad0a16425c6a245c1949220641d9869b10861c34416404f84ea03d407485c1009d0b1618383af0589282637d873d0f4d1706306840f079a256440c8ad3203a4132027c4171412170407e8a7b01ce0f640278d9b08b2198c84b85248b831704504c0f501d228245698dcb881e315e1e689589413052c13a806f17f235cc62a88df047e2fbc13e840f0ae20f3476245c1882e03f453d80e7009e366c22c86630a4a14b42598e00809f03f4014827501ea03ec0748703010a17045048143031e31545cb88df11c627a4303823f0bf6165c5f78ba3143a09f412f87a7009e277c386909f0ea1282601480850e06170410a89bf115e28045048ed913c2276c5818b6d1b961e9c3868c570ea13b6633f867d0b2e37e2229c4530b2e19fc4ed8b6d13123b643d344539bf2115c33e89db16da2624229509f8d72121a7f3c5291aee3f9a7bec45909393bd63358f351ef929ee20b875301fa00a413a80f501d2428453d860d0cfa378462a89db0de61bec0378b6d115e1e8c39886a294f7428407480f501fa00a413a87531dea29ec84f8569030e428c2098af0a14b1fbc81750a390fe1f1442c886d0f123222850c14b02921e4284fc0fd01d203d413a87530052427c03788af1bf20c146f0509f8ea609d407a80e9031e315446f823f1bf22fbc61f841304fa22bc3c8804f0a213bd638087a51bbe378450f85991bf22c0c457814300de063a644c7c5170d2cce45e841906d61c4c1944a8b8d3a115253dc75300521c0c04285c18f4a377c6f08a1f0b42165c2fd8b0304be40740c742758b8209d251ac42f09d612cc53d45c18826328a13ac0fd01d203ec07a80e71f9a09d433a909e88a7121c35c87a684eb039c07e80fb1f9a190407a80e904ea01c44578df9213d09d607380fd01f63f3401480f501d209d422985c10c8e18d407d860d10fe0ff45e4862d0fde20c41d545c18c8219143408b9913b6050c5b6800712f6115c36b86f10f49114e32386410c7600a437f84530c0e3bd46a38b991c0a276c4ec901d0a9a2db451c8a331911114e014825f203a063c4718ba31472381401486ff04be26e44b98bb9146a10ac22986bd151509d607380fd01f603d47e686410c762ccc3038ef5090a153c3408b9913ae09d42e04ef597463bd2599c25f12e64074599509f8c8218ec84f86810b42097c4dc901d177201c40c788e1081e09dc56189590762091a84fc9d713c22b0c581840f04f609dc0c7824700e20ec45d84fcd8c8a18d47ee84b309623f3432286351fba12c4259909f146214b41ec8e01899e380428c509f8c8a3f7e22e845908b611a4007853b0d560e041698fde9fbb149422e845909d613b42188fdd001d427624784eaa12f12cc2588fcca11f1d843288510a11b1e04845c8cf15b13f6e2a7802317653f661ea83d30ba93dbe3a08f6e9f5f0a7c7d1c6610d2938d62258e349bbf377c33f4d9f8242367a7c6c19f0701328e32386450f212a0614b8c4d05251246295852d096e3eba16aceb31dce14b213fcf6d19a2408c6be80290f062a0464188cf01fe09fc2968c671fb232e4332806b032233d47b88b930c12276c4458fa305aa3f6a13fca81190600a446780ff0f06) (ReplayFast.packedGroup 6 0xed438c86b5184f1b34613454f820e137426c854f0046103c1d88b4f1e760f4c8a3834b128628543d187a70e2e1acc36686a2a28f008c1da86c11d0d45163c09143871a312a8a0c5f7094613623b4c4a50ed2143a7c7c5971f1d44fe2e5853aa27b275c7278680a05f0ff48174ce38e3e338a89dd0330a7544e64668321178544de6ea88188b07160c7985135865e046c1ae4d6d9ada0dea899c2a71f91449e2d691289e6321fc5c2458390fe44c42c187ef0fd6061c89386ab10b214ec41885551e620eaa898c87f102544be05b8948a25b1d94224863d0a2144ae0758344a2531e9c5a9867ea24f20bc42c51258eca448e616867ea24320ec5c28b8f093a32ec3f787eb1536019c17b511f8cc22f2211ad11322220a7c539853b043608640e481e1046a08cc1d5511d8abe18ca88dca7321294466035821aa22f020c14f806b222229cc29d821b0abe205288acd1503191b8e371846ea227444414f8d8594e63612888c29f03c616f410c49ff93fe086a0e3c21b0432071c75a4e9185260a440f08e90a21f3dfc07b8bb89eff06340c880411efd3a5e2d58e9710c619fa74bc75b0eaa276c5b68e97220a0dfa886c1c51fdd442e3ad90e0a21301e456951078eb61e92882c7410dee1e9a881ca310a56117409590faa203178c2f88244a1ff050c0368188a1fb06340c88077203943ee0b885171e7a003a87cc6ff01060b7a87bc719068d43d61248ae995d20d2a86cc74511c227a45ab8a1d21b21e9a871c6070bf6438a879c32b21e3250435150ef8cfe19f42d185fb04bd43b601984e8826700240068132a1d7183433e4fb9970a3ee45c74b639bd62d8a874c7ef16a12d8e5c28fa1171e1fbc5b185650a7509b62af826ca1cf197434c48f3858623cc0de50e594e61a52871cdd304be26e486f87411bf60dfc870c6ef0f49437e3d387a30dee37ea86ec5990c8219fa86dc5f9207143663068ab5100a21221e0c3a51a860f0286bc06b18663dc286ac06b114a1bfc16f43c1862e0f0476550d3914a0c5a16fc2df032143463aa8ad6a19f17bc41f50cd81f201e40c550cb8c3a14ea864c9eb0f45431e459853aa18b1bcc56b4195810a0652013c2b9084e009a861c54d085143062a28244a17f18440d98244a17b10943a684d6a1770ad45c84d49854a3522383c95513ee1c1a580cb012173005422b50b78c2a1d3c42250b18c2a0932852c54d0a822032801c5d3114a3dac22c9002a01b16542445003854a36166c2821a9d171bec56b4e05836606c44584db38ec61e926bac95513ee1c225e6c5d1025a11744f6849d092a341445384e1183d29de3d18a7709b922a650e87a287e322a45c7423987e2037c11c4b2d917a26ba572c04f154d278e49c83068927124c5e648a991521aac4199003075522a63f8853a85cb20c4172446b9c260eaa1abc71315490b961d587ef1659076e58a853a809f076c07e804f01f6039c1ab82e5082e11ac1fe8413214a36ca235ce05029600a420988a908d62f1474589e90eae2b92235c46b0f1b2bc43c686ed85962fda235c385110e278c5fb87eb155235d4376846b061d278e16589e30d553f86196837a9def0d7419684069d6f0b1c60a8bf6915300a438586a916ce1e1c745838517ee0b1c164840707de30247aa88a90e5d3a2e0a58bc513d22874737c7a50eba333a702c413110e19747e48791055617543488d65030936ce44385c7163a2e1a667ca0913bf103c1bf83cd10310b960ed804f01fa039c4ef82e494a71a34348435783b603f402780e706ae294c172c413157a2fe446f8c3f199e00a41c084ed09420b944438e0e85cb1d841724ccf882e221c3468870957b2af46d9866b030a27947374abd979a333c7f0818494a7104c07e80fb157a294c01486f90e061bc40738bf705961aac3858daf86fe103c1e7881897ef0e141ae832d17222fa4174900d07552af607e80290e0603ec20989e3870a2aa45c882c9082e1e344f14a5381fa00a4381804f01f6039c20b841314a60e1477b831686af03f401480f501f603a403589df0de21c0c37c8071115e1a8c38583570d560b2c18b841307090d5e55e831506ae2a6a55ec4131551277e02781db01fa105c03588871f921a763468ae6896b1c4475b84ac88af0854463808a83b703f407380e901f603d402783d703b63b545dc803f0ba60f544528457082e104c1c285d3114a1a74328818513be1e1c5b38c8b06ba05f416384b5080e280641a872e93bf22947b5831708be24ce16586aa8d3b187c328c49f09da10c400780e101c6037455e44579b5e1272228cab70d250b963288ca483b70f5c01486ff1d16187c85990b7131a287c3d287a70ea642c438681db007e050c0c788e306aa3b54499897d13be1d4435c86bb090e111c22684511aee2fdc172800f059242ba0edc70d00521bfc10a80071772280447b897b0ea21a7435c84871c0a169c2ce845704be052c5fc85010446237c5f781db04f942de581818f216b407476a50b380e22ee476a50b18c3e00a463987631d7719744418ebaa15f0e14855c3fd07ee39341d54e8b8826105c85583d5070a3a2c01486ff08260f541c2841721563b5480e8bb9031e00fc4f48a1d0f4e1cf4398835d06fe0fac1978b670d96101c43b800f0d560ef421e803ca1570f54529ca73070a0b2416382cb15e21fe4007832f2156)))) (q (q (ReplayFast.packedGroup 6 0x1ee43a58d259082324e2f2882c98d705a4209816a989f220c30f869697db324c1758f7888cb12cc6d3435f86be226420b8464940b20cc42c478b805e057c295852d189e003a347c6f922bd1196232816b06be104c44c446586be19743c5802f1a4a11946f8819f1cc911961af865d02be00bc29584b11a4a11a43c5809d034a2814007868f05a21aac2328da28d1f3a3c237858d1f1a1a3c5e44a0586be19743c581a502be00bc29584b11a4a11a423381851f19057e017815f18d51e2e017819718d62d322c4c5eb10890d7e04e835f0b1216b43c58127072228141568bed08262b7a5f6c09d005e01ac0cb8b4d096614ac29486350cc6111c33f8d8113b613a44c48421090928160178e3917da12cc5a6478b813a16242d6835f005200bc3c58e77055a05a48ac86ff0df240543a2860d140a1a0408089d713b6250c5b6840d0f46309c1b28342a2b300a41eb9015229b1d148a650158b0621fc2e7887a9cef1e2c20982989bdb1d14615c5cf0b051e2e2c4835f005e1e2c156812515be27bc5a6478b871600bc71c8669096627f45a68df115bd16260178af3053a104c56f838b1bde37c21b8c41317b10d7e141802f06be0dc4295852d09662d3420a8adf0716093c0338df086e310540b5435f8af602742d6802f06be105456f838b1bda37c21afc09d005218d433f89db131200bc035819b169a023c2598529088e161c242848908de108437f86e709d22d1c6c081870c62225c2ae8b868507105c14e41ed9eb219fa087c12722b1018e20b878a805f00bc3c584150f1d00be3a9809d005200bc2c48169021e07b41b8829d0b5a018c14180e71be2049c0cf83d3185639dc3d290150cd60f5c1af4e7780521bfc059835f082a19aa1afc6a706be0ba403483790a3e39dc14a428383da02742c48371053a16b4017810f00521d4c5f683d307222b7c80a87a50f461bfc3a2835f082a379a031c58906e20a741e9802f0b12018c5f68371050607b404e829d0b5a043c01481690ea60e4456f90150f4a1e8c37f874506be1aac557898b0b1e138a1afc0290d4e0d7c6a95015943a2d8420a86811bce0f5c3068d5280c716241b8828303da027414e802f021e00a40b4875301ce37c408a8127033e01940318c2b13161aac1eb8d5306be40521b8c02f0b12043c0f6809d005205a43a989850346039c6f8812706e2077c0328c2b22da262c35583d71aa60d7c1e9838aa2db02742d680290c6a19a46ef8703229f10541c5437182d20a4c28f866900d210541b841ed8b1205a444c82eb052600bc2c481691132068c6f882eb03be07b40c2869307ae171a7e4c4170f213abe1e982a89b93088c2f282488b13105c2c44bd982d60e1c0d2458988261e422c0c8871f9100be017808d07a6023a017c02f09662d0c1e98b4c864b221c6d2402f9be201ac2768dc9005e2bcc2c082a9030a0f5419284171d71160604e80291be213b42fa87530b02307c31a914e8b0300a43a987030f4a285c5d184471d5e121a059cd531bcd00be6f884ed0bea01ac04e802f0b5a1a044ed898901663abc24540b3805e02742d680291be201ac6e486ff0e06026c27685f50d02276c4c484eb0842156c22184850a761b0c2238c1f0b1215fc40b402f9b9237c4276809d0c3206146828c1f0b1e16042c6916d1be2069c01780b317b20e2a8b6cdf109da18643478df1005e13ac22186c307ae2e1a6e4cdf11b9100be01784ea9b5b015402d8c1e9aab37543d24d538f8a160a5ecc41317b133961c5830e816f1e9405b8482985718343a28c2b0dfe281205bc0b71439138e01485f5030e1a04179c7451859027617984e3013a1174291851f1be213b486384ea98fb10c4217800f0d561c9c0724a958e3a20b204ec4e3013a378c54a908719ca154c6a9409d813a34e254ac53b09c6307c75982f30cc615fc24a842f0a43107433544e385e612c428e84b30a2a370424c8463210e10c42178dad0a750bce8b78c7d0a420bcc6aa84b10966138c54a8dc10a5a118c8438d309aab0bcc290852908ba37c42764a9588ba37c422d84b1152a1aaa271c4b31b82133a179c52118fa45bc2718d5522da0bcc2bf805f0f113556290852d0a56116425884b30a7637042a984628a43378c04e81210862126429085171fb931f628d809d012237046f18df1096614a422c848f1aa9138e0908df109c6378c63e5065844641928b9cb4f145545c611185fb049145be0538a4322de10b47be853aa2df029c24f516d885a137c29d84590a5145ae27585150935431e21684df218d45a684b8528a2cf2c2476583c5061d328e32280991686378c2098387065e328c645516595e221d28b1c41708260494151816b0f22068c4f78b42a2c3350c6f8515f8de22b5a791cb3108ba3c8a8aec38b22b72bcc0d05159872206927f9d021129e08645c7859107921e543528ff2a2af1c2c35551558f461e9450487310de61a8a8a9cea90a6e168433b5151985a256a8a7c7031bc1307630687a7142a2b0c60e514d8c1a2e323f9c3cb049e0de43f987270f25452e3d18b5321d5452638187a49a270d2c68984dc9d0f0714540481b87ae205a235c81b08d5309e18083af1d0d153e083854f049a24644cf894716da137426c834b068e1e8c3d386c10e3e0ebc1ef8c268a9f041c2a789a315c224744a58a151da20d2c1a387a30f4e) (q (ReplayFast.packedGroup 6 0x1054437c87f10dd3306306841519823ae4334829101c231643718c1e9ef307245a181131bc63c8c2ea84150b9111ae43f846a9e4707245a181130826378a76fc1131bc6104c6934dbf8e0636fc50491490ebe0dfa6f1c3871ab137465c0877e9aff0e543c590752046349a6bdc88721cd2b2e3a18b30950b0e1c1548e61150a06a2505c7331ba121763e68a090f4e1e8c42286f310ba17ac416894586fe29223e6c7311c021e8a0e4c78b159607244a28d7f082e1f3443f860d1bc63b7c6678a1d16c2436c34090eb081e0f342a18a0a999f333c7bc8d7b0f4d333e3798cce9bc72b2c0e48d7f128a1e2c20b87cd10fe1cc46f187a30eae1d647918d2917b1378e398860d142a28745ab8b611092211486d8de30d0139be398860d171a1e9c50a8a1d16ae2d84424884521b6378e8758543104e0f34505c64111611f364a28d7f159607243c584171bc639bc5058b8f170a1fac3e64a0b94163b7a7bcc60d0c8a43ac6f089db0eba2db46674edf8c1a3b7c3a1802f0c8a43ac4ed8b6d199e3c463798dec9dbf212452b8b6d199e1bcc3d347cd8f6e183438587310d56212436287cd14b6296448e8b6108260e1c77b80e7049209dc8754e6f8c1a16542eb8e6f0e061cc45c64e6f8c1a16542eb87030d022e344ed874316da39bc0174ded8eba1e926f1c1c9082e21ba6e2cfa1227535fe0e4878b204641d23bec7810efa1e524a2c2a90baa086c58f81c91596251420b8d97223a16026bdc743005d07ce1d281f293ff11243f341c98392175458f89ff03be34a414e857b034527fe0e485d5053a172644386610d31119e6f589fe8397072c10d41c983920a7423383bd15f1119e5c0829d159617240ef800f0226068a0e4c11f0392119a60ec6691afe0b4e1d583ed05210726565811f05a640ec14e878b082a307466085d7043608640e48c4c99831d948a48a1d16c2297c6bd4c1d8c1a182c1fb83fd10fe160c1d5884f1e2243a2169c11f20760e5420a800b05a633043538af685a70b4c57b4b6f849a091c05e822a96271d948a44acb973a0a8c8108acb1f252be66f5821a9543105c63f478b95e60e4476f878a8b932c2410c85c903a1282e3db8b848f170e4457981a514161e2c2098b8094172bcc1c88e4a8f172bcc1c88e4b07222bcc3c582831a8220040078113065e322c57882cb06b91e2e57983910f1606844afce4b10011e2e1c88113023e350c00746658e7e257a0cfc4a10a5504860cf812113de282c0cf887f0cca20c43c48fb88ccb00bc09089ef0fde21fc3a3862d16161e443058107013a44f40b4866512862b843c5824d069633f426e83d3228d282e43f8b12833f04840cf89ef8f8a11966f3887f179221e457c419f833e048443f802f013a05a43c585ad08c91e2e083860b0cca092410e809d053a0a42332cac322791196083860b0e8e2e3489e86f91586250c570824d04920d2c26e802307c2309a0cfc12110fe067c3e28de717690d7e594853a833f3bfc898412190fe00bc33486630a76173c04e8eff102502763a3860b0a9d016e0d8824c805f119402d81250cca0d7c01481270242378c08a8df1013a1c0c017841708260f4c5a189ef0b2a16ac4fe878b0a5a354c03280670e8a093c0cf8aa1183927f601486350cc614ec615874516de43aa4f7c029013a0d7c2328665082e016c093870307aa27bc31a8663225237b429d49ef80b619941af802f0242378c1ea811507a62d0c2098df10a5a27f4032819f1f2519961af83d30cca016c093846500520d7c0908de3022a37c404e8703005e2d0c14e81df1ef218d43348ddf1d2e3e4a332c05b08ca04546f8809d0b2a16b45a1829d02bf077c10c405b86be016c0af83d308cf02645e743718c0a26e20afc15f08ca0d7c02d800b013a0f34332860d06e2119c86d90170b4226e4337c40f12b119961af83d322c5119e0af846500b6002c30683710d01057e1af83d5082e00bc43f85831856057c29d44398f92160a0afc84f1bad016e4f78de3005e057c00684390f1614b402d86ad0d4e119c234853b0a7a19943378187070119be014846506be0274381860d1a8e1a041e98597179e436c4dc8a2908262f643a287a7142a2d5c42483cd0f8119961c08371030d10e60af800d08ca27bc6f1809d0c6a10e433f90eb0b5616b45a181a30506110e3318fcb0b0510e60af800d005211944f7835f1bc60274381802f13b62db44c487a70f4a1c346e284b10cca0e0421084430a76158421c86ab0d9619bc7ea848b0b5a2d0c5e7466f805219bc66785830826282c76a44438a72198c221875b0d5a41a678b86a28ccb0dc40c38665082e198a1b8c35f0052027438189db16da1e9c3a283d316860dc45e74dc58a5213ac27685871b8a061a0afcde3013a00bc00784b302be14a42c3846f0d4a13ac221855b09d93a8e751867e93df27bc8af82a293df00bc4f7906906be0f4c5a1405b9bc600bc0af800f00b614b25f6c039070111960178bed18d6457c15481a308ca2d0a8afc3d306bd3f1e32e88871f8d36fe3ac87310f3d2fb61af8eaf1be204846f1802f17da36fc8acc4170b0136fe1ea835f86be457c5a6811502be36fc1c5841322b1457e1af802f1cee104c0b481a31be245647bccf790a59456620a8668a02b37ac4cd4f8d925a0b0c1a14e8f85860d2a73bc16b071606a2732ca4d1b4f) (ReplayFast.packedGroup 6 0xa48f6874501fe05340c688e115c2136425184dd0846109c52888e31726250c1a58cfd068e276c5d188df187e2d5c20a8365110a226c8fa8a5f0d3625628fad1eb0ca6020c6138fbea3e71854126914709b947c65ca8c24a3df0e4c1658af6a3db0e4c77d51eb8baa3e848658fae927f25d449f51e98e021e9a8f3d1e315ad479608280f315a5463e1d0918ea3c716942cd89b8a31f0adc422918f068547863348ac4a20306bc88051df878e1ba417b51dd8152476e1658316a3b31bcc37d86a2a3af0f7c1b551d58946192c28751d396ae2b844a187450c2a041c1a384d922f242dc06683e709464746416894192820caa8c8c995149543162c28d808483193c1204d4b82c606a25f7c9db13561442542cd59150a044c5a14329819a0ca24a0c94114992dc6305874716e127f6305874717190ae63a288448287013c4eb89e113b62b845818b6d031a06445048143027a01e48e788af22aa0ae43a184d90f4e1c5c86242b993b62db402789e11606063409e8143032201e445791550ea60214035813b164a275c4a184cf0a5214ac22e8bef05721d144fe830306952fbe0968d44974b352c1c14571914e126a20dc18d032201e480e433188b211740968d9a8573013c8008ffb220e0cc456b893b0ae204f48e780790572064447089430682106c1954571a20e40047fd833112760dfc323804f031a238446f8b9312862fbc4ed8d9d174a17ec303825f0ae209f420d821f0656464440c51cf828604f456951cd80d64082883c6f3220d472e03588ba94db17d45368b8ca39316ac37f8b8ca2d335dc007817722d12f564618bd4a38f093c06d837aa38b10b427451c38e8e0b7a8e0cb170cb21a628dfc219222207840e583aaa37b051c56851af8432071c8d751bb828a2e628dcc5a104bd235e00388af15a6235c3518dfb0eba05628dac60d156a2e346a889e113b61cf439880e901ea2c0c5b6898918b61e948da8488a36f15cc12f4da79b4e0b0a8dac6d715493cb60748f2ca3671eec42445898bf2162433b4ccb90ee2c2202ad1b1001a01521dccccb10ad015602a8ca682f72b0c5708b57049a137472b8849077205ea8d8c21b0432070c8d7c1e1075546b62ea86950f16215a789cf130f8146ae6f58856a35315cc43551a7961207140e0853b170246963338a80a3472d3c8a9403795e60c5c58482190ab200da8d0c71b105533663e1880c994f215c10c8cd9038a070c007853b07563fb4653519f90ae08640d6806b233b093468a8190a2671d8c3d18a15143e28745708b0316c213740c8818d0d0219f400c85410c7e44ca617c60b0e8e30ba8cdc14d031546660c28f64a32f17d43495195830a1a4a8c9cb81001e08cc1485191856e0d028c7c31f1059355e1a3834301ce355a42ec85d21d5452e3218761229546360e08f02a317086c24f883b085a0742826c7532099462670b8818909b213442450df91c22e4c4f48ae113b6287426c867d0d02437c2f491518b32168c4dc50d99726276c86c51498946129c5684a2381fa1d0c5114357978a27ac8a442fd8c1a43ac6f08c5513c2276c37986fb00de01e417e8b03117a2db40c6836b0f4603a41ab474f8e8645423a2c74f0e8a00a28c3c1091486086a66ec1850c32078c66e51858806186c34a51838f46460645d8a1ea2ff2d6442441cb8a7629cc0e54235875608cc43b82349833306453a517d8586249c4c849c18b662b6c4e0517b83020a4c06c82369c0b3b44124824d044638128bcc73b094a13628bbc8e1184945d62268075113d1a26344864f0c9626e28b7c4131b2945b631b867ca2c72f5c822d0450725447e594911ea2bf0f3454951339c2e097a898c1c5223b432c6848694982f2e4418b83c7182d44361c98c7ea1f72fa41d550cd8536171c34a504b919e32c4187832f147904e611e904a826b04d4005813893fb27f432e4275800209d2271c4e303093b960068ee4998f0a5c6634f23852e3c8a0f4c2a503d141c686690709d3b0a6474e502b853a40aa782c29d1e09291602a8a449bd321fc6f44e099076382203fc06121f5009e03f802685cb22341725029853240a21a7c34f06a53d260068f488d1b221c3464685910e1a12141c297050543a61cb8e5e9b0b0a946c250898dfe204a748c2971d21417607f905ca0eb03f484450459eda233a0a7c64d029d177e14c85de9e8b190c7a24a9f829a2a7a701c06b1c051fa620b87e89c6716ac7194b25809e2c927c9c8872265309e35a8c269ef305e48864e23914e388a643c791190d319e3c88c669c530e2c7144037806e41126bfc1991afd3c8e116902d0efd3b7e1978c8a9cdf1e9c3d287430eca00ba141c1e1045a1dfa0e4c3bb06b906660e48b43022606641518de3050617542098e6e83d3215c1358b9d03d2432a737c2a3168602645c0822d205a215c146878b838a3422141c199054607245a1809905062e04116878b205a37ac42b8ca3851a0714759478b833207245a18283045a02645c082a31fea0724053878b03320a8c5a181131bc61d948a48a1d16c206640e48b43050608b404c8b810546044c6f1867d0bea247c10487aa850706641518f2283330724053878b0e060664154829d050621bc7378ccf143a2d8465190ea9983182c73f41998392029c3c58b43022602346f18edf03323c8c7bc8cc11f253f566fc8a5e9f27))) (q (q (ReplayFast.packedGroup 6 0x39c2200c1210b5a165422e840104fe2a42200c5ad08ba00fc04881210b2a018c2d2859b07a6025c24d84211ea23eac3998a0b142a28745708b61080202ce059867c9f573eac2ca85ad0b5e0f4c22e80970936108401f812120c2485e20a8f68a0c319d404885af0b5a018c2d2859b0e8602cc570899f14ae285483091ff8f461e9c3af86b11ae9418633a88489fff478c83040b389ba134c07c80ed01653eae2ca85ad0b5e0f4c22e809709361084048803f0242018c2d2859b080219f44eb89db15c22d5c5b68f51082a3da43a187a30f4e1374269875f01f203b456988af15ae14dc35890ce9ed30fdc2354f51870a3502750c7ef17390976379875f0f4902462ca85ad0122097213fc27f22c532d639f8ffe8f672f8c40b44df97e62852200c121196a018a12ec5ad02420f4c6948391015231ac0d241218b2a16b403185a50b36048407384010e8e137c3d98b7b0c1602740b48c8d13ae28541e9867d0f46333431a8753006a09742954c8d9586250c57082491cfa0d2c26e84d90d8210a42f88ea08f6716b426f85950123024464644df840a018c20087470242039c2d2859b19de470c26f87b29df312fc36383169adf222c7314121840a018c2d685950802048421084df07a63336054849e89bf1d1c2d685a50b3616bc67780ff238623844f484df0d66250c50e85f70f46478c56d825f0d9a27e44b8837f0e1210a438c8d6e8243018c2008747040a16942cd812119de03fc8e187b391c227a426f894315c228742fb84d70f46478c46186cd0e2e2b5c4c886b51999048620083d300c61d1c2d685a50b3616bc0548adf079e1ecc50a8a1d16ae2d8477c841502413be63048415108a104c33e85eb10d51ece3a387a30ea61d8c09086090376295c4cf841309a6128471c4401840a018c2d685af0b2a1ecc1e9849d092a108420080a919de03fc4708ae10866398a200c88b04fe1d1430480a919de03fc20047b38b5a16bc10280630b2a3be4442888b04fe1d143048fab0f663da47a851e7815206923d9c4a1152e127c0548cef01fe1ecc4704f5180c618243a285a50b363d4442283cf1f9d3eae20a84bf21353d4652c8b61082a3d1433e4f378f6e33bc67cccf910913be62d78fab1cb1398e3ee86729c8b04147224ad1952e19ca26fcb9313b619f44f48a1d11c22b843a38a8d09ba13643d186b30bd21c5c36691e685ab031c059c5e915a1018e2d685af005e018c26f80b31c0603ec1028e62816702cc2d684df08ba00bc2ca80e70256398c035883b093e35f421684e51b560b52731c59b03220f3c10188e1158609341218df907c22d3a059c5950b5e16b4014806309be116422e802f1cc604ac7c3806b114e27c420b887f016630ac43d4e638b2a16bc2d6806309be11647018e6300d63e1a731c02f005227c46cd4e0388b236042494dad899e12cc83e44df8b5a16bc2ca8dad092a137c24a842f029212742948e63082635da6d6c5ad0b5e16544f6c49520f227b46be8eb3183e137e26f852189c2124a031c5ad0b2a3be4290806293173acc60f4521885a10bc09684e108ba12744538dad0a523acc0a4c5211bcd018e2d68ef9085a10bc01785af0b2a124c2fa81490d56116c24e8e0307a628f429380631f9a35dc79b8c548a4f05bc29341499df216b42d78493085a3b9c77c85f50b5a10b4217802f0b2a127403583d3147a262c31a8eb318aa05243358d76931710c42178a31131647fc6f3841d1af93be62d68595092a127c7a8845d147a04b477c4f518b5a00bc2d78595092a127c22e845908b63d44096800f092613ac01683311b0212c431886ab0f961b22880c9751372440421442f385e643aa0fac00d02b607d25c5c60b17154856095845d02ee14a42708494a38703fc8e152138a12144406384aca4231d843218de0a41f030425647b58c1603f43da45c1899e483c2e08492a41f1164247920d9b020e02905c02b0acd4826759842d0c4e27b428984e8a40f1d743ab8ad69d171bcc745520581ea0642552c801032e20ea519c6470c12256c827874f18aa27844ed875b0eaa2a920a1c60d028643aa193c7610c861cf4398837f064e28cc12f91fd13aa29743f38864954b04f45818b6d20aa28245524f8b80b23e2a375c3150dd6126a673c11b09d5149e6738526a407477c40b5201943e28745818b610322063c8fe80f7237947fe353866b02e212dc29751fd8c6e17e433e51fba3d603ac07b91f99c2e47d65dc806d031d45fe8bf87a2a3d706440c680771c2d3f86453883b1af9325e321895a936717a44354983992e17142dc90ca8ed73f841d544c18ed6178c4c786f50896230c4c884ad099213048f58487131a260c58189b3233647d48fbc147031547d64dc893507aa0b828f5c07100f645227fcc0290982129c71a859d1ff212142418fc10dea2b5a7fcc0290992129c7fc51ad838a215a7fcc98d16063fe27e0c0711f813fe62088a6387a23dfc40c47978b3a053c3cb49a98a12269c4d48ae109ae2bfc2ce857c9377129440f89bb0b3a11243f0857d14c621924ddc81f0e8a2bfc26b8999133e26ec52b8321134a2102476c8d111da129471a4289871a22442ea91ad23d62e3c34a81e303c20a247fc877d049d47b68f68745005203fc0a6818d11c22b0c4a18ae1069633f48f9802923ea17d43048891082a433633090cca3eb) (ReplayFast.packedGroup 6 0x63c0548b81021d0f1609d8359029a02a408743599d6e2fdc60482f985962bc2085c8d502160734457412180c616942cd89dd23fa097c4228a5716da02463d387a30d9a0242070c74300c616942cd89dd23fa097c070812110890ac61649008839b01b462f41218e86295c52c899f16da2d8464d87a70cfa1acc54340e18e86211452b8b6d193602b63ae80918eae0dfa031c5a50b36018c0488fab05621d0c30482f9078a02b412f812101c207340f8cbf311c107362d785ad00c602447d582b10e8604843d187a70d9a0be41e280ad0b36169412f8a0f13f20b5c3b8869f07a61c22090c59b0b4a02b412f82f900c60ac43048091143e28745818b610cfa21ac87e80f901da40748fa40e1941e1d0c3d387a30d9a1c543b88ad705ae1ac467c40ad878a27e403182b10c123eac3a185af0b5a02b42f585ef104a19f44eb89db15c22db426987a70f461acc3668e8b0e1102b603182b10c123eac3a189dd078a0be403182b10c123eac3a181cd080204842ca85af0b5a19f486d86350bd207c44b884df141e1d0c3d387a30d9a03843b88e8b015a23320f8c063056218242ca85af0b5a024433e8635078a283c17c8fab0e86073420081210b4a0d6450a87a70f461b3407087711d1607c21accae106b10f1603182b10c123eac3a180910b5a16942cd897513720f143d18a15143a2b845b0867d0bd217ac1acc4d909a60d6439743c58b4a166c4dc897505f2018c1588609039a3eac2008091024216542d785ad0ea612a433e90db0c6a17a42f580e107a607c40bc8385191614bc5b3906a83e3018c15886091f561d0c2d785ad03e20d6450a87a7015b47fc35980ac86b32b845ab84d30d7a20fa0f8c063056218247d58743012216bc2d685a50b360d642918a1500da01dc5708429016503863a9870b0eb205e429784bb01c20cbc14a838319162f8c1e2838510fa07c417a88370a721a9440b83a70fb512a63a189d713c2276c5708b5716062db43d38727096e12a426c84d30e5f03e421447278d661ac486784d2896f1b344aa89f7140e1c243b8808106d2063a17cc06305623eac3a185a50b360be425b875b0e4e2b5c4dc8f5912b6275c5ab8c688e4f018c15886091f561d0c2d2859b062226e47ac882112b6158e4eb89db16ae2db441f86b10f4d12de7d58063056216943a783f19eb20c4217cc6090e861d543d18a1516ae38b2158c2b123c60c442ca85af0562478c17c8063012216542d782b10b36169412f83f11dfe03f430582b308022f8c43f8c0521fa2e4c4ed867d0c6a1f7423243f190fe2e3a158c5af0b2a0fc415884b710fe33a2158c5950b5e0ac428f84b7840a12da28fc83108d512de0908063012218e43da8aa68563048403185f7012216542d782b1096e1f7443f86390cfa278458183d3070a0b2c18b806b0a3e0642158c5af02420ac225bc6ab0cd612da2b0c7ef1bd112de2d6812116ce1cbc25b84010a2f003c1e98385147a392a1f8c3f10b5e173c29d85950fe2214c5c743f18b5e173c3e487c50b2a145c42583f08a2f16bc3e286ab0b9e14ec0e68401024216542d68333082a19ac5b3872f096e144e83c800e8667379c43f8dd685f310541e7901b08d50b5e8f580f901da47e20e6c2051f56018c0e6874302420ccc1e983850b5e0ac62ca9216839b0be4090833307a60e142d685af08b611640488fab00c616942cd82d70a461ab435585610f461d4c3b181cd1eee14ac158853a886b17d433e42b18b5a1654158849f147a104c0b742b1880202442d6855b086a158c0078d7d01b20ac413541cd88b2145c28984b7092214ec51e82c9086a073401e4561942a287c50e8ae116ae2c0c5b0818f032204fc0a280f9115e14dc2fb867d016617ac35e883f154d148e1ac8a15143e28745708b0316c2063c0c8813f028a03e445789770a6e10a42fb80b286b3282c3d387a30ebe35d216bc0911f5616b403185a50b36182c07e819105be23844f48ac315c2287416b42f982420d6419942d789ba13643d186b3220237ea056c4d3114620fa016c45b08b200b424f803b0d8e003c17c82d70d5612dc0b883a5170a205c295879510d100b601680ac8667148c2ca85ad0666127c1e98a3d00d602447d581210b5e018c39383f7154e158423582b30f6a034c3238cf68e4f1d4c3a186090f46285450e8b5716c22124422867d0f6e21845c28867102d1586048812100c6147c0c888e104062b0c39345238b5a1654199849f07a6148c51e806b0122100409080630ac2147c0c888e115860b6c1018727954e330412642db9966035c16d87b48ac316b42ca8333093e0f4c2918a3d00d602447d5812100c61d0c30485610c6a19f462a89db16da1e8c1b48ede8ac316b422d85950666127c1e98523014628f422c81210b5e14ac24880e30d5614ec16587cb0b2a206c60b8c8a8a4716b40518a3d1afa104c0b8451f81fa2a9a199c3d30b5a116c199851f152e1aaa28fc51f0a2a148c2d6848f0802024409080630b5e16543538785166e1c9c18b841d058e0b2400784450ac21ecc8228233052603941598cb2866716b4247845b08b23eac200812100c616bc2ca91db0d560c5c16382c9001e111425b83330ac21cbc82283a9106a20cc3ca8897170d41161d58315078e205a77cc49f1df21eba7d5c5af02423d0e8228e719e8631fa548c6350c8e)) (q (ReplayFast.packedGroup 6 0x12a44c085370bca17bc33e8c551bc2276c0a389ab0a121b4422a42a180c6214c3b083d30b5a166c2d786db0f461e9435786cf0e121f9c15089f48db7209c03188530ec2190c2cd85af1426287461f8b610cfa178c28486db08221f9c2548a3690a700742d785951116214c3ee83d3082a219e558914290a700742d7888b0b2a2e3c00e85af16523f2c00e85af1116393a3cac01d0b5e16543ca887f10a630043ee88b690a71e542d788670fde2ca400e885291cf02a48904867803a16bc3ca887f0b2a2e3a429cfcb10a616bc00e879510fe16b42d2859b0b062c2c3a3860b020e323489e48538b5e00743ca85951ed11e5620b84150f2a16b40b383d3107f02a41c581a51a8237c241bc1250532068a41ac2991d0120ce82983aa8f2b018c32187950cfa17dc413d1e30621206e445906e8f2b018c00e85ad0f291fc63b090188f2b276c5b683d3178202a43b084150f460e2c3a38675862a137e1fe83f721f500762d7801d07a619d41c987951df6137a3cac063003a00a43ca8c9713c22c0c0e68311064e1f2607c90568f2b0f4c00e8675072616bc2ca888518462e3c8f787eb182d19d61e9801d0052182403185ad0b5e165433a87950c8622143a280290b2a081479b8a2e8f2b16542d785ad00c600741e98675005218241028cf48ceb00a40548397093e108433a8c7e8f0b22148464675992e275c570843301ce15ec0d241fd85d2025c18a401d8b36007475481fd09510f163ab8f8883fb169400e85f923c628a4306860900c616bc40d83d3078a1d1465e8311081a07f21e2c5ad0b5e018c00e85f923c61694514881b07a61f243ca859b04be182433a875d0eca0dfc3c287a70d6a1ac41e28a5b0e4a21021e2c5951606252c1e247858b36169400e85f904be16bc03191e31452206c33a875d06fe0f4c3e487950c1216b42ca8a15143e1e144a18b571606210435f83c5840a0f7c0c78343078919d62d785a500c600742fc91e31452206c3e486090cea166c3d187f11426001461f8bd30a1d206e1d0869f0eae209a3e4c3a1003a17e48f18a290b4a16bc3e4881b0d3e209e39888270f821e8c5ac884090371f243ca801d0c12018c2d6859507a6206c0a68153078a1d143f8481b80c600742fc91e307a61f2409d87950c1a18243d981470fe21d1465e831103f91fc61d085a50b3600742fc88c3132222fc4bd91e31452182433a80630b5a16bc3d18a1514261e145ab8c3f1082484c54587c08f9304ec3ca859b0b4a00742fc825f0c1a3aa430480630ea61d743b2875706fe0f4c39e87b30282051c45780770f92302465e8eb68f9303dc16087c591ce06423d9c125071638ba3cac40f003a166c393cea909530f3c5a741fd870a1cf456b86cb17ee0b2c57886ab16ce0dec0ddcbe91739007603185ad0b4a16bc2ca801d0952191433e89d713c2276c5ab892316da1c9c3e683d3079e07f420b83e303763ffc3a287430be603840a5827c8e4f104c254c01d00c616b42ca87270eca1e143d18c9b0e8a1c3c39e879523fa20844f089db160626ac1e984a9184a0f123cac0630e4e1d9400e87850f461cf438787450f4a326c2d6859523c63a2c1e2879513c2276c58189ab184a0c44254479580c6478c5258765003a1e143d1870f0cfa190c1f1882c8f0b018c2d2859b143a2d848fe83cf07c622c2397c2c921011c9e00e85a50b361c961e783e31f9e1af64a98967083d158e16482cb001e1aac39280e483f3091c0fc827c89bf16b405484df034a148e694896d05d23ba226fc5ad0152257a070c0a91cda043a00ec0630b5a16942cd80e1003a1cf409091fd0cfa14dc32281f109be211452d8a5712962db43d383cf0d6a2d3c1ef834289bf1cf42ca84df040a063c4228507213d137e1e983c581523f4408741218e7a158a00ec0630b4a166c2d781210e620074466837f1442097c8fe89d716ae0f12193c1cd0322063403b820382822b4a085c387053234aa00ec5af0b3616940318121003a1d143ae810b1bc218dc32291e30a6e28a41e982028217018c3ae86cb0b5e166c2d2812102160074398874501c21bcc36883270c6e19148f185371452080e1e7820504062d3c59a83e114b62c0c48e8191049612de14c8d20864f018c2d685a50b3619f44eb89db158626ac2888509018e2f4c2f88326878b0f3c59a4327849204bc1e2410b8ec2190c1938de10cfa1b3c7c289d4803b0484398874501c2018c2d2859b0b5e00744f089db13aa2c0c49189ab16da29741e9810b0ec2190c19387a50d9e21920fdc6a30eba4552085c0e700c616b4254864502161d743d286d10a2204ec0a5839123cd042e03186450b5a16bc0738595119a1a8c4fa87090f4a1d4c3b283851d6e302409d810b18aa02a455281aa821707ec009827d017a042a254c5ad0b5e039c03185a50b3612a4466837f13ea097c38486370f4a1d9475b8b790276059c1028c548953039c365875d078a1e94368850d0a22030431b8bd2803b039c03185ad0b4a166c8fe867d23c614dc46186430c8a2b5c4c886cb0eba483c25487a5143e284c5818939117a30fc00e83d30789007636580630b5a143436e84b70216004c00e8307080112de07380b9017e0dac1e9835889531d7436580e71d161b4c36883c50a1a26bc58188bd0802042c05c80bf06d60d665fb835905923622200c0110026) (ReplayFast.packedGroup 6 0x3fc0c8818d027e39e2568c951005203fc0c88c2515a20f3c8f5840d10312b460358a4315a12546545895095a31274568849e951700a407f87450c12153c5038bf31a2230040c6819100822a2c3408c0f109a212400b82ff14ae115c4cf847d09b9303e2ca87b710122e12600c74511c22e4c4a18b5713b633f442488450d0219f42a185eb0ad622c25f9c4910e8a18245f988e117262d5c4ed8849082a1a04404888497e712443a28d11140e03fc3048cef031a16940a2888507aa2a2c3408d471012115c00b884c9517275c4a18363068d12462488a07803a18242a7868113c22c0c2068959103247ac07c87c91c2e01b45cc4491940e0f541c984150922153c5458d3513c22c0c2068959126622947ba4a8b87aa0e4c8204a07882a1244304854f15162784340867d0b2a15ac2068b4f140e23845618be301fa42c412485450bda14da5f1ce1317392d6614b91b0963f35f47434a8b8a9e2c0c2068a0790322eac82a8e1720e126461c991ef062d24ce7f887c9104f06340c8813f1f811246304841309221054340888507aa30cc1c9831705963172248c54f13ae27844ed8b57160626ac206841512b2206444283d5129a0e4c248818f031a01ac07c80ed01fa2b4c14b803f008e0c5c164800f23c2209c31a87691a7a1442413c22d052e40b40c04491872604ec0a6813f1c2e19a457e801101f23dfc4528cb909220c5c22d89328a9f07a420983cf079a0ecc1d7854f104e213455683851a8607a430483d10762281c5458990955b0e146a18eda952f392c0074a8b87660ebc2a78827109a18241e683ad0e861a6c52b904d181126461c28c7f0c8e19f44eb8ac313222a2a503c3851a86182409d8a0700d621dc0b8864518a92a2e3bb87ae940f0e143048315062e0ddc164800f02e2191433e89d716ae21243a187ae904f07a42a78609079a0f441e783af1afe1d1434d8a5b14ae29644a58b6d16c2104c1c588270cfa19143238bac904f104c3a286090f4619f41a187530c8a0c646358c8a8a9f07a41e683d1079e17544138a0715e635fc20b8887171e2ca46c287430c2a153a543c80122b9281e41383d1079e07a41d889f7140e2a1c20b8886950f0a942ea84170cba29a634a8a679f3e432a503c7430762185407e90b115ba1a6a4fbc417110e214407e90b11a2a2c92428c2a516c5209e0f483cd07a20f3c1d7889121d2209c6a4814b12be457a413c3d1079a43a41d783b101fa42c448c894712da0f441e6847f91222a4a0f4c3cd07a20ebc1d8885103d2224432f915f0e8a11fc57490b08cbf2244685447f81ce03fc0838a8283d321441e683d1079e0ecc3a181e915e635fc888847f0cc20bac3f88d85142a185432f447f875a0f3c0f483d110a217541e68af3163e07841d58d7f053e086c3a189f9075e11fc1a58943128e285452b882688ff0a7c08381c1232507a63a183cf079a0f4442885d5053e27e41d6847f01ce03f407f899b140e08b44fa81e913ee1e8c50a8b57232e1a6a4fbc76502de3a1a23fc74310a20f341e883cf075e0ecc1d689f7069625244a189e9142a1e8c23f86610fe20baa4fbc74310a20f441e783ad140e27dc47089e916ae2874413c69b104e1e8a503c743079e0f341e888510baa0a7c4fc866105d634243b087a3142a2d5c34d85f50c2a266c65981c5123d27de3a183cf079a0f4442885d5053e27e41d983ad08fe1e8c50a8b570d3618544fb89f493f3024c0af49f793360fd45ce91b103c201ac8cd8e2693eb3a444aac173140d11fe3a18827109211fc6da4827853e17542fa86150d2a221c3b08763104d11fe36687431092295c4cf84dd09b21acc38b895513ee1c2423f819090a30f341e883cf075e0ecc1d6860910a21d0c4248a5b14ae2964581894b133e2db45b089f5109a1e8c3d386810cfa18d44fc818d0322137426c80c709020104507c01908ad27e62ca875301da03f407c829713f20e147498c09140f05b44cd49f9852e16543b28369158a063c4cd8481007e115a4fac29d15e635fc1a587a301ce041c5ef90210eca3acc0b48a8090a318241e683d1079e0ebc1d988511afe0e5c3a2884914b629644a58b6113ea0d2c1cb8d7f15e60a740838a7902b631ec4cd8af70b2a335433b49f595e6058453c834a90a30f441d783b3109a457c442841507a20f3c1d983af109a457c44283cd072618241d883ad1a8625bc64b89d7158626443cdc8510f352646073824d196525be0bc878318112136304874501fe21341a5496d8e8a0d2a4afc74501fe214e1a58d0f0319209e0bc82eb1d211f9e14f85d5114a1f9c81085c304311f9e2ea88a523151e5620886db87a22d3a367c4490ad612222f2c31d019d055e2ea8156804f041401345af95862b8412484d50be208aa2d6ccd11ee51696304874501fe0634020859b1346278421984d912b634d42a080190ad60b522cdc04112960d2c1a383af002e031460744d1827606340b542a180fa411a102c14d1b7631ca031cb29155a459200ec01d0b5a16bc2ca806310fe172c1af8b8e80c708141e9879510a6018c2d685a50b3616bc3218761054229a45328a67160626ac5b68b61039a06440c787a30f4a19f405d86af09a2179438489f713ea22fc4b785e308aa14222f2c6a10da214242f18bd28543018c42987610c8608143ca85ad0b4a166c15088650822)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238450a83270f460c443a98cae9b8b1d14561894316ae09241a388450be62b426ddc0fb0e8a00a46dd83d70b021d8418887a313d60c9a6ddca7303c6467a30cc619030a36ec20b86591b8a0f4c7704dc587aa221a6dfcdc1086220040d24dbb8c320e2c7148e6107ae105c3464caf87ae1a1230cc1b712322e4c30c487b809e0644592806b1b7d1866310804f0c32105c0c68191164a134409e90a100d621ec28d88871efe3b520dbc621009e187c0c285690bea3b4412688b9195e188430f85f5009e09246dd8b57005222e41268ed1036e154442488430e62105c523c82d0746291a6dfc4590a36126c217866a9b77013c4708273031936d627584b30ea600a43d28a1d16c21a042ca801d021245aa678c1850b7233c26bbc4930bae35dc25884b31b1535de2eb84eb085a10c47b98d7708b2380c0c38631030935de4f6841d1aed343e7fd910b220a1a8a67cc5f51bf20f5c2678c91025613b266ec01d0d3e3fec39a8a15143e2874891894316060e245b086471eb2190c8fd86810a960f4c66a806d00ee2b4c16183232255335600e8191031e081c075804902b114863d28c95143e285c0758b031746316c88745198eaa1d6c1bf45138a26279429085188a271e2429c85290a4a198c759841d02ee35dc289446f8fd62ca42374869874e198c29d8deb0f9e3ee4434881698a3314443b879119730e1476f4c518f222da66048b4b858e0e1418b49d18e7e1be45c649cb95fa31424b1c24d076208024a9c29d206919564a98967123629644ac8ac313ae1a0433e89bf083e00742b589d1169e24645b689630caa09742f58bab1012210a4dfcf5910c2150c421496392a6259c5a78ac313ae24645b686431d1a107c12e8baa817b093412380bd07c21f9e2f680aa848b1834561824507c2091a122c60d15862d5c1268247017a09121abc413082a10341ab860d12c60ecc1d887e716ae09bc42487451afd1f9e306802913ae2854340867d0b42165c4df89b90fce42b24dfc5eb0bda210c56e824692c700a4206841508260d5c306895910322eac4e88dbf142a287c50e8b0316c21a0433e8a5f0b2e00bc32a826f04ea32e21abc0290cc20a7c44385d50ce2369434a814d0eca33741ab83ad17551f9e014840d12b20ecc1e783ad082610547288a4b0b2a085c37c868f1bf61cc43d184650cc20a7c4438cdd0d29085e2ca840d12b20f341d883cf075a104c20a8e51114a1f9c64c918b1076127c14e842d085e23dc13781d10fb6238410b8817031a077c0f187eb01f611c4488426f95862d5c1374911992219a441d849f025a35f4863849291ef0534267849f1c7e2a7a232c60d142a28745ab8b611092210c20684150cfa1cc42f5882c83bb18340ee8b9884eb183407a80e901fa00a429988f704ea007434089d716ae278458189db16da06c4090846501f6039c1e9804d03fe1a9444b8b9915e204ec484ceb7181109d647b85330a6a03f401480e901f603d430683b1009a06f45dd879911e223d40dc8929138a28ac4b18b3514b6295c52c893916da2d8434085b707b61c0c03882750f4d23de1d8860d0bd619f4414853301ea3cec00e8829047a275c56185330a6a013c306872503fe46ec4e544658f9a11940c7806d15a628a456b8dfb21c22cd2232c7cd1c2e051466a8a2715a61e948538b34880f229423143a181860632137c60d049a03f40148247043a03a407d80e704f20eb41d083cd079e1a6c1d983d104de1cc439e884313260dfc2f9920f16de2444526882d0eb61054430838508ca19f46f0840707d63bdc62a89db1baa1b44164806b13562ab42848d7d099e039213cc60d07c2091613c826f01562f0c4b385330bda17cc510867d1086211459a812113b6201c398837f16da1e94885875f083d0776306824503ba1a044eb89db15862d5c5b6824d048e03d402780fd01d200a43e683e104f2259c1378e1711ee107c1e8910b0f2a02ac35185f3024109be486826f103123de123824d009e03a41f0827912ce03f401487cd083e11945d58b4f1412441c3514465849a03a407d80fd009e03d409d83ad079a0ecc60486a5108619ac410814716d22dba13cc90912a609be11583b30be6210a122c90113b22ad20eec60d040e077413c8b4b0489077610380490c1a09bc07a80fd01d22b4c4df8029000e28a44858ab511ee275c4ed81dd15862d5c5b685310a6a091c5b787cd07420fa44218b350242201c46b87a484df18348ce4245809e09bc12244438886354c2324873905e21ca67bc18107e645ea674c573091133566fd8759239e04fc0a288d684bb282412e86a30eb245524e7cc8d143e36cc4e74c8d879a32324e7c60d13c2287c52d8ab521d61f34639825d141215ac1bf8ad7139e32e44708ac30492104c2f68654997306340c8813f028a4422646cb03031a0644206813f028a3c22635c3d50a3e0f5443f8dd71f960f547984c5f87a637aa62ec74505be1e9c5c6912901d6287c50b860516062e8c62d8489221e46da352c6a5070a0b2c18b8b9117ee01640964c338cba21fc3488f9f162d29d6327850e920f1d1408386151586250c5ab824d04920d2c85b88490be6154453a89071671303e4478e21162e3532600c29f111a2f2c7764bf392b202ac0dc84a7206d2b461f280c9015525464a8802901fe06445458ad101062fcc20a8dc497e7) (q (ReplayFast.packedGroup 6 0x404280290e06104c183804f082e064464a82df07a627a43a287310e7a103c1e68a1d058a20645a785d5110e114c0fd8684860f0f4c00083070baa0a942ef8a1f16062f140a584170649177e183802900021c0c3d38a090e62105c20788871d923c540fd44538052282428c8580860f00a4000870308a60c1c3d24453943e28745818b61178a0f3413d840f0cfe3cfc33e430780521c0c3d38a090e8a1cc420783cd058b02143818819169e24a41bf86d90dae0b1447189d9178a436c13d91530b2e3a8a000c3d3000103be4438fa280970bac349400180520004025802f08a603bc18380b1162628745b085b583ae0f342068b4f1faa2562077c00100960a746e6862b01de18bc8398b810f55114e4468670860f1c0c3b086431bc2377c2cb8f171bf103be0b3829d005e37342ef80ef16160fe41418f83194d012e000804b010a00a4381823d840a1054221404b800200a4025861f111a0a7c2ea8bb31b4a2ddc077c88d0baa0a7c30f86951a120714600404b8002012c077800100520c1c229887f1856354c11e44538e061d843d28e1b143e03dc0758b6e860f0a5c0bc827596160fe40f082831bd6329a11ecf9115e22ed2077c00100522a9c058804b16ee09d2025c0b1010a00a43818b7700961e9c16f8a1f142e28740748b0317462d8411e80ee816321fc6158d530b063e44578884f0c59012e01480850e06110c02580ef01d2325420880b0809700a4381804b0f4a287c50b8a1d16062e8c5b0823d98b63c5c79485a11eb23b62025c029079a104440c8b4f12b2012c28c40ef8e0603bc70d80f51e9d03be20880850e0602c643183cd0eb620645a7897d08a61462025c0850e061ae435d80b1091626345818939178a012c18340b1810a165c2d08df91eb23b6462a89e10096278a000c0b11afe0004014839b1b1900060148703016235fc3a287a7142e2e8c5098c3f142a2d5c4a18ac3053a00bc0b3823d0baa16043b08087106e3974000848b091241b422485b501de394c1a389370c6a03247ed9197049516d63a28f2908223c22000c0290e0635fc3a287a7142a2d5c2c08e5d005e1d842ea8a13187e250c561800101de31846c18e53068e3dbc286863501920c8c8cb90c11c69000601487030e8a1e9c50a8b571cba1d8450b8ba3142630fc4a18f171e5210444bb8997138a3c24000844d090e1504215869f0b6a1b3c9094f0995a63ce4080834a906f188441b8f47168607145fa423d80521c0c0588d7f0e8a1e9c50e8b61142a2d5c017823d0bbe18344228a5f07c625ac20f45df82ce0a742ef8eb198d240847c84c69a0422a0211ec02f00521c0c3a287a7143a2d8450a8b5718d208f2729cc610a1e360e06280bb068d318606080cd068d08f632181d71e2e454a058c0b106ae02c411e85d5010a00a43818621040a20525d9c5d51b0502c611e85d517661884058881518c2360e4438fae98c300a43a280850e061e9c50f8b031dd20b7c6318fe8976708f42ea829f005209d45bb88870cc23ebc0c281e319ee2c525bbc7030ec21e9470d8a1f01d203d45b7cb0318c63d3a13ac5d5053e0bac40a81791d620612058c5d5053e0fd45ce91b103c202c45068055001d08f604280290e0608f41028b6f04ea1d143d382df143e03dc58183cd031e10348c44275882a37ac13a4b6f86ae08f213ac12f04ea35f450681c1166b078c1428d81210909d614b83fb183908f604280290e0608f413a87450fb61e9c16f85970b4203ac9004275847a2dbc04280290e0609d41aa81dd0c1a2ad41e68b990876276c0a08b031312481463043559bd60d5213ac23d16de021401485950b2e16841aa860d08762c0c0c78c631606064407a83cd04ea030c818443b93c2287c52f8f11078a282456b4355852e0d543138d811f22078c1dc4355825e0a5c1aa8d831f210d5614b8b9d03c20ee211ec08500521c0c11e87db1ca6183455a8b99171a27844ed87310e7a2c0c5b6898918b606443d280e901ea235a11ecb6f0cd205e404280290b2a08f44f882971d0e47847878e9115023f8c00787cf0876159a11ece530c1a16842cb8b6f010a00a438183cd047a26344f08a1f14b643ac3d28a090f9a21ac2f58b35144228a451388cd12ea24a436c86d7090e0b14215801f11c6064211ec60d1606247413a818f0322030c11e8279017a2dda162c35517460b141838025090d09d63068b03123a064412380f504ea2eca5b7c0290e062dbc32187611bbe3c6c6f04b6f8052225c042870316de1f6c72981dd156a2784581804d0321394e6f58e5296df00a438185970b422dbc3a287a71e3a28525b7c59500522dbc729cf0f1e112dbe2cb860d1ca61cf45b74f0f852e3de47874f09825e3de47f1891f001e2e740f08a0c9ca7165c44b87030c1a2dbc3988e530f4a386c50a804d04dd394e3ad90688f87394c3e14efb88960dfa776c60713711a1632e87910d0a1a42774c0eb0282062a62ec9e9143a28223edc74518ba17e45c646c593f204aa1e1c3c30d8a1f6a76dc2ab07ae4562727c6ff203e287c3d34e3f8ea61d84805852a96df1c0c04287a705be285407a8ac316ae21144248e5d07a63ca4411826317fe2dba709c1810526087409d9115049137a61c28ef7226a0e9c43b91ae9b770f4c1c28eb71ded32be014861f030a18842fa874501f636ec14f83cf1b8a) (ReplayFast.packedGroup 6 0xee45ce839d0cc20a6c310802b046a0b4c5d38181148a05fc0958159123d0ee6330829b03c229cc1dc4209882a00820acc2091b0902ee01080bb07ae056458584150fde30ac43f85831f22213c5a8415981762ddc01040bb80520084000829701761bfc2d5841502b20ffc58581e107961d941028ddf00d618d466443cb852e30743348ac51afa21dc76941598dfe16ac14b87c5173a10340f083d1169e05643ac8ddf0c6a06041168253199502ee01080bb161610540e140bb8052008405d814d0eca10540e18b9d0e8a1e8c50a8a1f142628745ab8b03187e2d8435c840d225a47f434d881883870a5c0f08deb10ae20dc1dc40bb80020a5c01084150cd22b1443b9021150205d480a402b8386276459340218002008405d83d700420a6c0158b2a83d727a450e878f0f463fec3d287410de21a8a015c1eb005509a62e380ee83d7008447f800101761884014812f120207aa015c0210c4200ac0f5c887219900ae01088ff000202ec14d8621005224041c28b9d17d200ac83d822d14f60d441648d8906f100ae5ce8be904a600ac0f588dc805706fc01580ae837f0e1418a40bb85361884024812b04ca024c7db4049a22621dc48f816d077a07142ef402184d20f5c0108269003a020c01480bb0092148405840498dc21be402491fd03ae1a0430289b904be1a3c0df86b881770004014812f154e0e145ce83fb18ba2fa43f7878d07963024749837b238e0a140f78281001e0d446c0826b00560c3a010c26907ae09a400084f3004202ec05844f3825e0fec37642698052000414b82690dfe16ac27983070aaa29b43708b0b05ce07843fd81e50a76071448f8cca8aab2e742aa82e70ff63602370c745171a1e9c89485f90c0a287c31e8b030d72097a2aac297025e2e7417381e10ff614ec1c081c50aaa215a279c297000205e47bc84f3161607841418cca89e7000413484f31ef205e42d580290dfe0a5c3a287db225201ac31a8e9107762c8c4a781df15022b140958c75001d13ce0bc8297173a0fec1738c1d18123fb437087fc84d30a5c000896504d2317c3af8b0b01620b9c0f087f509e509a614b82688ebf0a5c014875f0e8a317c4f9809310ee04ac116891f04121dfa4f9c297204227cc7c88c6898bf0a5c0b9816d202927ce44b86430ec23fcc2ca91228ebf37ac3af496580023de4787896513b3024c7ad887692cb0a5c7bc8bcb204d148632187610a42448a05dc02912ca0074041831108220f3c46d88191252276405d8cdd1ba927663aa88631baa449a4b2c0290a431cd43a0801d01061e3c20883cf0d4620643ad86f10a41240e3788c5a9203020c3a287610f46287c5818c6303223ba44b248ff853618842e3804a8f8b1d1468886ff0b5639e43ed469b84be181434d41bf93d228741e240498e8a27844ed8b0316da318c0c781911dd20f143d180f711ad0086014801d01061f6c62f86f10df21d1447f804912021a0433f85f90c0a21ac2b983cf037e03dc01087c4837f00040df88eb11e244e449489730586327c89783429203007404187450052275c4f089db12862d5c5818b6d1312063c0c88d8301ee0f3c46c85f90c0a06fc47588f11f3a39d246cc9f31091012600e8745040e0124340867f0bf218142bb886a8093007410389d713c2250c581818f032233540248d8301ee236247fc029003a020c3ed8c5f0de21be43a2800111fe240c480894316ae2e4c4c489d903221a0433f858901ee0f3c302886b0ae6327c4b8897722723e3262fc6f10df200743c78b6f96de1a8a5bbc083003a10542068b77172e2e6462f8637190318f430283cf11612dde2068029028a04fc1b48e15003a020c1e784a912b22064569801f1baa1cc489187a3143e28745818b6103222ddc340401f8f4a325450b801f190138564818b6d0f4a1e8c37c86f10e62329e25486a298bf0074041818f172e2e6447185f90c0a24045d1886b0aee15cc1e78207090a2f0c4758d0098bb00743218761060e448c37c86f10e62316e351878f882212a2376c179181219ac3c786ec81bf068414880df1699313e14e915a98030e146a14bc5853e175434a4bb597262db44c4818f1c2a1e92544c251042523be2ea89f891bb05cc3bf475f852e27e44cd816d1e451ae66318e2b221d1ade3af87590b561bfc35c86b711ba351c33f8df90aea15cc40688ef153123762d586ff13b627644c48a3915322a242bc880c8eb31d643af86a282b31cf43dc91290f4e2e3450b8ea9147215d440640bb8f4a32546ef8a1f142e287431f8b0317462d8462d818f09161a0405d854711ba05625bbcea9003615dc1034b6f8e623a943aa8c2c93cf225c7f9400187aa00024f1c661189d20de0e28f908f5729cc4418fae8ea3187c7b246cf909221142f789a48d77052c3ab875d031e317435146858c4229cc02545df9a123a42183c6430ec2377a162c9e70ea100060008413060e0b140178001082e21fc6a9858315e2213c58e84538c5a2d7c3364307858a00bc0008029060e105c7578580860f1c0c1e986451afe1d143d39129143a165c5b090db079a103c8d142c580020b1450f8413060d0b16162800116062f140a58325882e110a183c2c50002021401487030f4a105c2c184430296063c5c9840f13b60f345a783071fb2147c586430790fe1d4c3228c5f0a3e3b6477f8874858b))) (q (ReplayFast.packedGroup 6 0x15d659988e28a8f0084074801f05ca0a7c0358fc112d6107c1ee8a73237d140e39e8fba88571e943d383c50eba1cf456b432d853e05e475c919885cb00a402b801f047b224c0df41db9826287c5818c6308220f4440c89591e5a06340a08f7e837f0a7c71081851a99015e02b80210052007c196861f037e020c11e81db01f606441e789e9081a206450e8dd31ba9076e00f802100ae0cb41fe841518560b940ed423d847a00a20dfc88d037d0cb6014840d06ae0f3c254881912b203144f48a1d03d61be46ea87591f1107ae3d287a70e7a1d62062cff11e5a209a02bc0210052007c062805701f6064447089e9128628740ac87450e8202c4208832d03d60f3c28c8818865b223430f81bf978a2f9468441598f461e9c1a3834b0e320f7c1d7913680af00040ac83fd065a00a40588675070a0fdc1d58be914f60b2441980af00ae05cc3f94159865a03140108029000206fc290876102b203a407a842b143e0f143d187a50e7a240a0acc76116aa32544f483cf08221be43788a1d169e0562215cb0318c623f2196c001070a05e40e5812d05d2093c352866a83973adc37641bf80020e14010801f1a86013609685d5070a2ab40b6832f06f20134554830b17ed0316010801f005201ac04189b1053e086488881e1030a2ecc40a8761018a03ec0678745111a072c29d83ab0b9e281441c40cf8dc21e8a062c001010601ac00f89b1004219d4026c29f11de04b410c81e1237e06fc1d3832d155208d46f484f306ee158a00fc0210052031402686ff0b56105406782050856051409f8e6b06d2007a215c18f17322e5c47185fb0c0e21ac5d18ce8819f16ac37f807100f6033c73c80e9027e063420689e9143a39443d287a712fe0f445a786b6809b031402680210856020c00e8415088605341e78b991d8e2e5a215c0c5009a10541dacc2b10fe1ea2067c76518e6377c50f8a1d0c7a2c0c5b08c250d0203a455c40c58d0a0f5c34285ab00521bfc01087f501f61a6c0628d5103220b7c2fd860711c62e4c3a087351746276c244867f1c6a46a2062c02101f616ac01486ff000201c403d80c5019e1e946ef8a2d143a18f4281814116c202dc45785471a8d033e37f83d101f616ac3fe8d470cfe0cf40eb860709f6141c12f8537031a2ee45a788e107c20f7c06740c580f600a4010869b01f616ac37f804d018a1e946ef8a15142e28744a18a3916c2351c1e885fb0c0e21ac2ba8573101a0ed405b40c580f601c401480210d3603ec2d586ff009a00043fe8d470cfe17ec303886b0aea15cc0628a15142e250c5d18a39153220341e883b595aa3952062c0210052000437f85ab00e201ec3fe8d470c0e03ec02691050f4e1cd42158b03031a235c06280c3076910ae2d580290dfe263451f8a99101a10ac1e887c2876b24744a5824306820ed447947fd81f6275c4f089db1586250c5818b6d031a44143d383d10e6a235c1d080c50186181c1a088f304851a6e74b869a8feb1a142d580290dfe013401080010fea1ff446e8191192a238c5c98ba313b6122433f850107fa20da46ec04d0d0a008401487f50ffa00042d586ff01ce03d41fe83f707560b9c3fd8187106e2ed41c089db0842075c5ad87d8906f1e440bc8c088ffb00041c283fd197d1fd600085ab00521bfc18381790d361f163a9875f87fa302234dc5ab0dfe1e946ef8a1d0c7e2d846a3841107a23b12342c04d004202c4342875f01f61a6a3afc01d16aa07b64708b93079e104456189db12b239cc0f6469b800201341fe8685003a020c058802101ce03a407a86ed0c862e5c0a388fc8d0b013405880290042000433a80fb044a064447089e908222b0c4a18a1d17563fec1d783b10682090c12685e70192243a112c0fb00e201ec11286850d361a3c7fd87350dc11a6e03d80fb1f820e843038f590cfe275c4f08943160606340628411184e0d02342c0fb0d0a1a6c3d386e18056287a342c7a51bbe18fc342469b8e6a1d0407d875b0a321a8c56b8961115e0e843038f590cfe275c4f08ac312862c0c0c680c3018a090c1a083b507b50e8634089d713c22b0c58183a10491089603d807101f6165c2d084810d0a3fec3d287a70e820892342c0fb142a287c5618943160606342088bab075e0ec41a0824d018a2ae2112c75b0a321a8c56b825f115e3d642fd822516e919d60008385017621dc2efc16d065e366489a40bb870a19d2026c0290042183402680bb081a0d5c1e78083003a195440c8b991ac6385a026c60d0dfe16ac55a8799171a46d44eb89e113b61cf4398807100f62b0c5818b6d0f4a0f44122804d031a092406188d6817702ec010802900020774290c3850d4a2bc474984f3825a3adc158c38518120ac477b41dd8c1a27c407d874500e207742408ab513ae276c5618b5716da0b4e1268b6511b107763a280fb13e218348a687a7142a287c5618b0304920634061896281770084014889701760b4c1ab81dc879716847ac42d38c1a1bfc2d58ab5171a276c39e8b6d0f2a442c5b741dd805200841698897017610240ee42d38c1a190c3b0914b21d63784398841113ae375440c8209876209ba0eec0010d4a0e140bc866b1dd502ee041801d156a07744f08b03009a2d52015cb030b360632010c02b01760a6c010841507ae16020acc3c50d4500ae01080bb0536000434282090052) (q (ReplayFast.packedGroup 6 0x7ac04182d90296063c4f48a1d078a1cf420783cf095220643518dd51bd90b660f5800b0c26007c2c082ab0c423f1a0f5c01f082e07ac00086a5070a007c57882d9012621dc096832f1dbe072421e42d9803e07ac00086a5070a0b6421e82c7226a0c3c174817c887b2bc41c287f902fa0cbc06e91c715522fa43558a0107550b6600086a515e22da20f5c0010d4a007c0a4838503d600041c2862f02ee05c40968ef0801700a400f80010a8e1d1420b800b010600746b987db0df20b6437087190dca03dc1e7840f178620644928dcf058610f447046e1a2461e8c50f8b0304f6063a240cb7f0f990cd618a831715520b3c35542d98de21be46ea8ddd22461e8c31d8641143a097c5b086050d01002e014801f0a8e105c3a280010d0a1e9c3d186f900160f149038dd505b212047e080eb1d850b66322814b1ae6390c62a400b8052151c3a28001003e105c34287a70de21be43d187911bba1c2c005809310ee05c425982d9061a0cd41d6852f881e2eaa19ac383066a101216cc1710f2208c41d388690dda14ba118cc8b049e0cd487d400b8a8e00a400f87450002105c34287a70f461be43788ddd0e321b9407580f701ce1c2c0ee86e105b2002c0b8836f001e2a6c15a803b0686251c1c08a570bea1f32005c0010dc21e4400588690e4e14bc25982308e4f0e9c376c46f1f0110f64a1834280171b843c8800b046308c400742d98e8a1e8c38a8719007e0ba45698a9b14520ad41a1894714ae1f34420860507661f02118c1c1174a2aa4184843c80171e4400584b304620e0c54d833505b232ec36383ab0fde13a45f590c5102d1b961a3894913d22d840c8818d090209ec33f436d803e003c0e08f571d9508c65f4836d075608c407246e18f22350c18a831715521aac1678c7b02e20c545548d431066322c35bc335066e31ec35546858e8a285450e894316ae2d8486d840f17560ebc1d983430696210454a80eb0ceb1c744a04547803e151c00e8675009e3afc55a4675803e151c041801d1ae60004309879107f619d46044613882e007a2a3c029003e184c342814b0c8a151c30980010d3704bc1c28eb709f11a1600086a5070a007c0a481eb000218bc33ac17702e2003c5ce82c917d229ea317c0010d4a007c0a48b688c27007c000841700ae19145928b9521d5151e0358d73031e31542cb85a113d217e44dc825f143a0f146ea842a89f30fd441941eb90ee07460b88ede80af31440b88aac803f007c000805703a222640f5914f13c5085653989f883a307441eb821486bf2fa4010421583a2015c00f802f00520854615858310fe3e44427835f16a112de3f586e517910ef66158f9110fe160c42783579dfe2d4210ac01d0c861d841838d9122461be437889db13aa26ac52e878f146e1a8c387871110ca27fc28441d18052015c00f802f03a21bfc2d582150eca1e9450e8b6106ae0cf47288d4703ae3bb21abc001003e2bcc14e862b1b9a0fe45ac8b090c5e3a9c2bf902883a3015c00f8001042a10546f5829d15e608640f181871b9a27e46f8821b185610e45f681d080af015c1eb801f06ae2264000802900ae2bcc0df88930cc24444539919486af015c1eb8356875301cc6b0435780ae16ac01486ff003e00bc000835717be39bc50a8a1d16ae2d841d487450b120ef2044c041003202221dec5ab03ae3b3c34043a9803e00a402b86ff000216ac1ab8af3053a0e4473d81a086af00a4093914d0249015e00f805706ae226420a858086af007c017802900ae1d941d487450f4628745b08357003a1a0420681d70e4d0d5e02b801f00022bcc1ab8415053a40847c88125053a469c54081e3050a2e046c081c121090ea60148057003e00bc0008d7f003a0ea437c86f1096e183455a89d713b62d5c5b687cd081a329a1d4c01d0eca39bc6ef8a1d0c7a2d84206832d8e4e1a0202bc01f00020e2c02b81eb913226140fb808f1be1015e014801f0002015c0f58745042a007419683a90c1a2ad44eb89db16ae2db442287cd1baa0f3c1f188188753049414c8b3f169a08b40fa83a91ecd0cb600e8745003e059c0008029224e453431a812505320a4459f822d16990856000801f041f0e2c8b08bde83d7059c093878d1211015e014801f005e000462e8d7f17be1d148a5812480432cbc1bc401f803e00840148057042a10540f58883041d0b9658180c5818a39420f5c6ff081a39441e880c5169e27a450e81ea842b015c1eb801f042a187c014805700421d443d581db8dfe076a10ac05707ae00a402b86ff003e0b941968215077a1d143d38a15143e250c58183470d720f7c4b4841e877b085400f832d0052015c37f802100020e14600812d077a32540c882df0ea61d5c3ae88e107a21cf446686a315862d3c15881c911d60f8419782490486003c309801103790ef6000801f05ca0cb460082150cc20a7c02b802100f60ef450a8a1f15862c0c0c6813b02820f441488f7f043a23c412482430c2606f21dec06b025a00041c2802900ae1bfc01087a508561d4c7e082b1039202e41de8315058e2d9c0078aa9087b00f421e86aa842b007c172832d0052015c37f802101d203d42a38675142a287c50b8b5716062e8c631818f1e5a08544b58971083e0f8c1ef8503240e290422584f915ae1cc4390467581ea00a43d3842b0e7a25d47968c63089a) (ReplayFast.packedGroup 6 0x378439886011211007e0008179003e1744175802d0cd610bc67889ed0a2a37da016c0010ba214ac29684b1099e12cc22c845b08ba11a40c2853b0d56003c3e5920a803f00a40bc8001005a007c03180c903963bd4014802f039600742e080e70e1607b4000806b099e36dc29584e31b623aca2e0c029005e072c00e870b01f617040f6c1ed03211706000806b099e36dc6cd41cb803a1d143d18a1d16c21e3c75240c980c6007c00e802d005e170406486350cfe3384000802d003e03243c48753242a4822064c001005236b471f409b80023d02031c01f0002018c096811b20fa3242031c01f07a6072a00fc02d013600a401781790002175c00f80c913da11640318613032227a450e8ffb0f461d146cd81870c02229468f854b1bee19aa300cf1723b1152e00088a51a3e180424f4063800200b42eb801f005200bc0bc87531aee018c4528109073e144e06a8c8a80c700040318028805b00bc0008c67190e1e4422c845b08ba12c426784b30d5611a43c4853b021228f43e5802d0d91026e014802f0002026c00e85130f4a377c50f8a1d0c7e2c0c1c48b610d02192c18888db1eb2152c66a806b0f1e33e2325c0290136007401785130f4a28745b086810bea00043258c9501ce124a289c09b003a00a400087530eb61d54289870d225236b47a2470d80521d0462d470b800218ac74184928b830004014806b099e38fc75987891b71144e3a981790002170419885130fae366a2e0c09b0c961d4c00e8029005e05e4000870b05be44a45c680e70c6a3d1430685c08e1700a43aa875b0e7a316a376c001025e351424989e51b01192e017806b0102072c7a8812c813700a4017809b01923254309c0c9003e00bc0148179000201ac2678db70b06061c6fb84e70cd618062168fea8b071d1406740c9803e00bc00080e701f63c3c249409b803e00a401780010ea635dc0738be10256026c0c882df0822218c4708b930e822b0c4a189db0a3219f448688190bf60ec41d7824306820324115409b805200042eb806b00c7133c71f8db91d65007e00085d700162cdc335842f13da362c28a8ce68017000442a8d768003007c014800b005e018c000809b08f2187c23c841711060f5c78344798dfe19142d591291bbe1d041b6c0ad1da900060148063001600bc00f80010e1611e41c583d70552356a080c39107ae2bcc1518a8700120b240e0916680c711e42c1800100160e2c309836d0b02018c6f8819b1a81018e00f80290002002c017809b0e8a184c1b68f930b020aa4207838b0c5e0f3c4cb8a371032256449480630f4628545098a171586250c5ab8c3f17461bb408081a50276200412080110c02192c5b58c9c8c97007c288850d0c963184256410180d62d3405c81008ddb1a843f286ed0c02075432784490b3e2312376c69f0e8a39f442282c30e3a0d0a080c929127a1d146ea832b1f7e0d1c1a186010202212435f82c280c700a4000800b005e184c1b685810d1a1d4c3ab875d06fe1ab4376880102ba002c017861306da1604346888709da12f439480631b451bb61c5802f1bfe13b21b6c09b0e8a00a4005802f003e19141b69127003a15d637c86f122461d5c6d7436d801600bc00f864501361d140008575024a0db22bad0eb0c1a14be4eb8b5710920ecc297436d8002002c579838b0136007c15181a102c605741e0836c89572f1c559409b813611e6209801e8137002c09380010c261e3475b8c091002026c1648ce515522fda0f5c645003a19fa005c01f0826002c1eb81eb0016007c23c8a1f1606407c76a80f701d612aa23cc1eb0052002c37f801f220a1e943d3870d08f21d742a4c37f1da911e6014800b0dfe1e940f591050f4e1c3400f84171bba1b5436b84791daa103c1e88b4f12b228ac2ba901f13c228fc2a4861f1d7515d64b9801f01ee03ac7e085751b9d15266a38549155507ae00583d703d511e6014800b0dfe007c1eb84790e8a393c3d380f701d6287c5818ed509572ee40388dce88f300a4005801f0dda11e402787271c9d11e600f814b0052002c37f87511c9e1e9c50a8a1f1426285c5818c3f1472318c0c7807b081e0f4461d80c1017e12ac35087570e42090428688250fd211e44d2880c8957007c014800b0dfe1e9c20783d1169e293450a8b57082e12ac3dc8503192621223a8c01f00521c9e39e8731081e12ae00f814b0052002c37f8ed513260dfc1e8875d089625643d28a1f14262c0c80f8c3f031e14347e084ab241d1c2e37f86450b56377c8948ed50eae1d7439e837e8ddb00041c2802900161bfc00f86130f221bb46f7812d0c3205c4027901f1c9e287c39e87310f4a2abc1c084ed1bba12cc3658e308ddb184c000800b003e16ac0b8804f156a1b9680f89e082e31e441c283fb173a30245f4817106f621dc370c351061d002e00f84130016160e30985479856354c2c1887f15e214ec4278b5e85b3473c0c7400b8052007c16c87450dc2020c005814b031e103c4f48a1d078a1e9c1e791368017002c2e385468dc3002c014801f05b21d1420b88870baa151c37088e113d2250c50e8159009e2142370c01f029617544438b25031e1884152806b0d2a40846ae45478016007c20b88870cba294c6d242d98052007c0f5808305b2052c0c789e9143a0f142a387a70df21bc46d7462f881e12a22a3c029003e)))) (q (q (ReplayFast.packedGroup 6 0x42e889830c4222344438a190e8a1d843d18a15143e284c4a18b03187e394c27940b1805200042e8829f165617243a287610f46287c58180b101f6033c0c840b1800218847ae402d805a0f4c000801b0192340c058861f111a3dea064c3850002177c51e40b1803601360008d03085a174424e838503fa0c5c0968651078606142c68816805b006c00f802d009a000414f85d10b92032450f8b0301623ca2085c47114490326000829f165600a42e885c90ec216da058c06300d6063c0c881471e59018e00081bf0ba2340c2168ed70b863d8a026c01b005a0a7c59588ef009900b6000829f0ba204bc3108f47038a247c8c3401b805a1d4c014800100c6006c06480b115e21d1421787a304aa287400e854516c22ad2064c01b02ce018c0168753003e032400e8643000200a489183070e6a180441f40c98036018c0af8244803700a4031801f0002145c00d81bd01620d5415d83cd07be1af2031c00100c6049c0b38387021635fa031c02d00c6048457883d30d49018e0318311003e018c00e8d9113c22c0c0e68001064e3cb41e9838507f60fd45ce883317d2008651e816d0041018e00f8643005200b43a980c900c643ac4eb8613082208245d54063803e190c014802d0ea6000403186131b2219f48fe8605138615bc2b685c110ca207c41e87a3142630fc78b8997242517062e08a648c27276c2e0cb6d0b6f3c5c8aa457993c2276c5818b6d101e07ea1acc7610c86448a016c02d06b2145c0b3800107a602a41c58e931be206922a2c51702ce0f4c3d94517803a00a400f851701621d142a188e1172627a45ab89db143a47f433f8681078a1e8c3d3863d0c0a1d744dc872515ae1ac442045438e8a007471581cd0a8a2ee456988af0a8629242a885f91d5218f489191290cfe1d5c90389d7105a1ad44a18c1a8aa32e3434089d713b62d5c5b688490f461ac4903454580ee03dc0c845438a422b4c4578ea90c7a448c894867f240e275c3588b57108114864ee86808a2f00746c889e1160638ac279c1cd06223ff41934359805a0d6400dc4f302be006a279c15f0162000400f84f30c1a1d14014800101f627c40e583e311c227a45618b57143a0b4a1f1ce2b031a051c22b41cb802a005c574824c82bf00042eb801f07c6072c0b380a7053a068c0af8df0839700a43b0864305e6072c07d851713d228747fd86008a2f1d84407819123b21cd406743e380020f8c279c167107d0f8e00f864300521d8400080fb07c6238446f8b9313d22b0c61f89db143a364433e8ffb082217ec3038bab13860ec41d7856d0486363c1cf43e381f600a400f87610c860bcc0008e2b031a06440a38457019e005400b8735073e269c4eb8a611b2219f420885fb0c0e270c2b7856d10ca484c8c8882a873f2b0c4a1824d04860d042fd83e5121d0d6600085d7005a007c0148245037a02c41aa839f05760c647aa8c8b025605b4084800f03822cd47f242bb8e8a0aec40788e113d2250c50e835885771d1451581fb142a250c5ab8343079a0aec35e83e3108a210430287c083f740041e281fa86b30d0c18087a686ab0a5c2eb88a5129e40847c889f4837b0914014801f0c86018c0de83551b2219f478b853f000227144e485b70a6a185a1aac9e113b62c0c5b6880f20023fec78886a2837b00a43b08745037a1e8c5a991fc848b0a5c00080a7024a059c0d141bd80521d843a287a3143a2d845098a5d187e287c58186431b22203c33e89971d5215bc2b68865103e484a031c2970002175c01488a516b2279c1fc402d805a018c0b9816d025a003c09083d300020e141ac8a3d0e5d0486090835480c700b4031812107a60e146048e93025a3ada090c0b10a42006e01480b10c1a007c1e686bd07c20f8c27989d713b604845618b57048a2db412487cd1086006c0fd855111ea06f2279cab50c1a00048fe90eb0c7a270c2a28543215202f2031c02d06aa0f4c234402d8002018c016817302da145a016c063005a0f4c3af402d80c600040168127070e042e0d283d3015100b6085801f00c600746c889e1160600b418880e7064d042e5538063003a00a400f86430ec200040858ddf22461abc6c889db16da26ac4f08b03078a0c4419384f308d204ec5cb850f0a2210040608cac89e7007401486430ec218046ef446987f63022031c01f0c8600a43b080010bae0324031817302da042400784690c1a452c6f087310c0213ca234d02d1fc9032600f8001154e03240f6c8a5017503266bf81cb0052190c3b080010df61bcc06491230f46284c50e8c3f14ba2d8433e85fb0c0e270c2b7856d10ca14241f191a10e362512064cd7f039600a437986fb0c861d8400082c50e221c3c06485fb0c0e07b46c889c30ade15b443289ad0a1107b64ed89d51356297428488650af23792064c0290c861d84000867d0192276c4ea89ab14ba143c43281470af239020e5c0290c861d840008de10f4a377c2fd8607142630fc52e89c30ade15b443285110a1210448d081411496265438d84ac8193190c01487610cfa37844ed86fb0de626ac5b685090f461c441624063805235fc00f86430ec2000403180e7025e04b465e914b21d600fc6f0873113ae27845618b03049209340c8818d0c02030c85c40638052225c00085d7003e00b41fd8e911f2e2e82016c029003e190c3b0860d2296) (q (ReplayFast.packedGroup 6 0x2e4c20689db23fa1a04640867e81d318f429b406d8052002c02680f500da01dc0a68765000203a405f80c1081a046450f8a13117a30fc1b5850d0a1e12a42b986dd1a590466005814d00521d940008c73078a1e8c39e8d750da61b441b58b2d0a1903d600e889c81d3007461d810d00da23545cb8b990c7a3aa2001c0010bae066c08c800310fe30ac7c8853b1652147c5a8400381d21834014800b009a05343b282fd0c7a18dc07a8c25191a23840928a5b15860f340018279049103d6026800b029a00a43b282fd0c6e18f407a81258c1a10341e68655169e02f4526825d04c61192074c029001601340a68765000210345d583b104de23844d389d7142a30940c7840123fa2ad463983c50f4603a410b873d132a32b4256850c8233066c058c1c31739013600584130002066c334804d0ba2160409081851652279422c8593050236da026c19b088600040588119057601346c084530bad01360cd844302321d14058804d0052002c00082bb1b0203ec4f889cf00d60c0c47b8852823301341e98001024a04b42eb819b13da24441928108816301341e9819b088602c43a2804d0052002c09281b701ce04ac646840d0c1a278450f8a5b10b902c60cd8443033206dc07381bd025d01360cd8443001600a402682bb016236041d7839d0232114e07d81bc875f066c334804d000204b41d784cf1ec23f72058c19b00020134014800b01620e742298493857a379a229c001009a066c33480b10232114c62c8cd71afa10c451e90ed062d114e0008dac876702a458843af800228f4293832589664272179ceb31afa431a15dc0010b7e11644f642099b1a0e6c00080a90bae0a7441d89f91be22eda0fdc52b1b56307a0dbc0010925066e20a800a824b000409241998002124c096812582ea025422e84cf144a262a08cc0010016175c45290d310760c5465d9202816300040968492809b000404b8c9080372ff4096400b8002002c2e880b10a8e013400d8119092e061208cc0b10a8e002c02680010b02006c0cd888715cd006e058800b110e000400d861911590136014800b000202c42e8801b009a04640928199030a06dc68a887a83330f3444386910cba2c944f4840f143a2d3c0fd41258232002c00080b1110e18841e98f2a8233002c00080b10b02221c00d81190556229434e41198002002c44385d1003618840cc869115ce052c31a806b147a383c0c7811909d2125446f84a1088e30fc285404d8052002c058801b024a01341048b2513d22874122c143078a3c44504837e8413221c0008621025e22b2026c00b000202c42c0801b04120aac452804c8413000400588870c4204bc1fd8ae70f1a302451e80dd1c1e13a20f9c93b0655066600085d117fa1884095815f80022a8a092c00100162f3455e409b856e1f02005c01b0002002c04d8125055a0f4c1c58e2903fa37c2092c029024a026c005802f003600042eb8417033207cc43f8d5302bd07ce32290eb05e6276c3ab8b6d199d066600080a70bae39b441f412581360004005801b0052049c0cc8387055a38ec73381aa8137002c04d83d3024a0004054838b1c5206943c48aa48137049400085d7014e0a8c73681a28017006c005801d0136013c7618325037b00743068f4d1569026e00580290036026c0f589e1160606f420b85430a8d06f6005801b003a026c6b9808100d60e140a4c3fb09f1026e005801b082e110c1e9809b0016006c0008745082e1e440a48635146211646c08dad22050526014801b0016007420b8001224644a4366862f13f62844384869f0ee1026e00583d3003600041c283fb0d4a05241fa8b9d10662fa405189148017006c000800b0c8a105c04d804f164a3b0c5c989db21d619f461585fb0c0e35ac4e1409b8036105c04d854682bf2bc428f84528137026c00d800b0296191401480010e8a06f42bc815f21b619fc33e87a3005a410c50941bd8052006c0058645013606f42fc84170d0a0f143a2814b081e2eac1d983af10a603ac10481f3134d0826014809b0036103c5d583af0766002c32281bd0bf2105c34283c50296000407b80eb03e6238449089d7031e19fc22b802d0086142c13e8d17241d07ce3a2894316ae0d0c8e88840837b1d14297867c8137006c005809b154e052c3228029000206f40af87a32246284c50e8c3f16c2144486d802d0cf9057e0148757000219140a581bd079a050c2078b4f015a256435d91d9141201e4037912915a6287c5098a1d160630fc5b0818d21b619f4060815e837b052c32280290e7a1cc40de89df0052000478886f3142637846ef8c3f0bf200b428841bd80521cf4056814282bf00b42854143879a2fea04dc001114a1a6a016c56d0a7e270a005c0290036002c01682af0162110c4f8806b0002175c04d40b1882e006a04dcc990432462c22c845d03e500b600085d7005a2cdc3358d8b085e046404d402d800200b4031cbe1025500b600085d71c06007e0008da122d1002e00085d7005a110c005801f166e046c6c5402d805a006c0008029082e1e4402b814310aa3f32016c12f003e1e443768442803f0004005866b085e026a00dc0010036007c44c8e8107160f4c00080a700c5007e00f800100361744014802d016203ec65781210192223434885cb1a11048633088870d2103263a287610b06460a058c0b10052) (ReplayFast.packedGroup 6 0x28f40b68ede83d7017c2508447003e00047e6814b1d1207aa0c1c3851a36302403080dd1de1025602f84a1088e007c00088a5012a0e440878d27035604ec03080dd0c8a0a8c28581831b7e330461f8c38812b098c223805f0942097400088a5003e09bc85783f707fa0b2c16483ab181211841738061012909be02f84470942097413183850002229400f826f0aaa37fc7498eef058e0ac2137c0290006190c3b08509187e27543ca8f2684c7017c2508447003e000c0008fcd0296142c4d78c3f16062754592818f031a43740098ae51d1a232c46a808b000a013212ec029003e000c0008765029a14344d78c3f160622f45098c25031e31cc3d180130dde1bdc10482c50e260dac022808b05c624bc4634209800600a439880e1881a1b6c351405f80be036e1ea8002812b1b9c238406d9b02189c8d2405f80da111c00084eb09da10b4218842f091a123c70385f5003e00a402f8765012a043c09d815b0c8a2fbc33e4095833217d400f80db0c8a18f431b809480bf007c000838501c20cbc02f8d1b087a3c320f7c32f070a0dea0dbc14d0052000c0db8005018203340c688df172627a45c189db143a0dac34087a50da60b8c2d18930812b17d4014801f000602e404a813b02da1d940f74095817217d4014801f0006025402f814d03df06dc2868c3f142627543d2880b0d0106de0a68003000205dc50f8a1d160622f45b08c25031e1a0400985a308ae2f4c022871f06d505de01480030f4a1e8c37786f70969036e014801f0cfa276c4d580db155a04363b2814d0a21036e014810d0276036c2888765070a05b489a81c9059610f2086c029012a14440a68cb8812b1d945bc8385065e0722036c447003e00a400180010c861d8403680950152043c09d85111882257204ac06d003e00a43b08643088e000c4ae89db1356144409d814d18120b1c1d283fd1b762e72036c001114a01b42bd810e80db007c3218447005201b404a8c3f09da275421a406d888e007c01487610c8601b427640958ec214440a68aac80db17d433e89db1356144409d814d00bf0e1460482c72269007e0148003000200bc02f8701003e039c096811b08ba05dc04a81b700da1d4c24e87a50b2a287c6ef8b030c6a063409d8c1e80db000422e806d021906de0008a7c82ef000c1ec805e821b00bc00080030a4a14a431a86630276229c29d8905144901b6000845d01ce00bc0db85291712138424c8003000201ac7cd8108803f000c014805f0e02000400f806d1bce10bc73f8db480db000c00080e9096614540368177093901b6001800103dd007e02f8003000205dc036810d096612c400f8209000210b4218842f0a76003c35586630fee14b402e8592841301b408684b30006017c000849b03df0f64084406d803e000412e401f80be01b408680030002007c0bbc3d91485007e0018177083a0f6400f417780021254000842d08623acc6be852c821b12cc25880011fbd01b60008fdd09d610b42188eb3083a3f9c0008ee680bf0004036805f01ce04b404b845d0412043451d8de6821b000422e8097005e000c51885290c6a19a4331817719be14ec5c98fad1449017e036800100be28d46f3405f80da0004131810d0966002c51e805f03dd04360008fdd0cc62d1c086426380da0004092825d9fba198c29d8217885a13aa036c00100da04b404b845d036e082460f82170afe14ec0009086842f00045fe4209800231b20dbcfa902ed01b6000800300da03a425884b30016049428a851d147a421c24c85dd086210bc2c2800f0d560bc403440e9800213b4275842d086210bc335841d05e5017e000800308b2123402f838080db01b40748199001503a60008fdd09d613b421684310c623acc198841d1fcd01b6000812f00da06dc6f3842f057a13ac6c084b301d106de036812f000206dc259800b024a28f410481ef8002000c51890870cc617720dbc12f00023f740cdc6631b0204368e2853a80db01b420e810d03de01b420e812f036e0004001819b096628f410490871a6228c2104c00108b2123490641b7824a06da0f7c06d083a002c0dbc12f021a066e00084ed1a8a18aa092c001024901b6036819987ae000a092c4b1096628f4231410d8cd60b2c000842f070a0af489a8d8101d328f45f8406d8002290c0058001114a04bc5fe849f10761274007842d1afa116c1168eb318fa3f72026c0130219002e00090968007002c001804d0336221c2098670809b002c209804d003a00a40058003005e1d9403680e902420f4c000819b0f1221fc473800a82431d146168ab481d3013400180e882331e2423540e980020f4c05483911cf6043a036c04d003a00a40058003005e1d940cd8001106a01b41de8745081a1e8c8918a1d0c7a2d84196406d800601341e98390809b002c20980031afe002c10480288007002c209800b009a01b40018121003a046407d840d184a23845c98ac313b639cc33f833d095203a208cc19b02320ef2090c19b076a046603680030052002c026814d0eca066c00087450f46287c5818c250a86063c07d85d700d603d614b9021189a0862036c19b000217442c0868d0241000e001804d0336002c03682b301ea21fc61584391f2214ec5948b51106233dc0f783aa81eb007455a80f513ae07fc137406d954e000c1e98003003a002c026806d184a))) (q (q (ReplayFast.packedGroup 6 0x30433f8681067a18f43038df904be2d3c05f86ef0dee0dfc0568735064240443d140bf8c7a02fa060c0031016000c2d1859900022294107812100a201b408780e7007a030431b80bf04bd04b600a83e28183000c2cc90ef0cfa17ec05fc029000600041e886bd07c20f7c05f80ad0f4a32545168a150282051c56180c0817f004c0148003220a1d04808406d800204ac0ef8173198d0146107803d002600a4001800100a201b437786f7017e03ec087867f0d020cf431e860704be02b41bf87350f46285450f894316060d2c0c8801707c5043e009820f01f6048401e80030002275c4f08ac3160606441f1801507a2043c35e40bf841e048405f41278002290a090c0130052000c01e8127025a0484183412d8006202c00185990b2a00a490887951bf20a5c3624127807a004c014800300a201b4090c6ef0dee0d6439a80e98f2a1a8a036c0031016014601e80290026000c00080510f4a285450f8ac3160638ac03683071bbe18d431e863701d203ec0c6819107a21af40a383e101832c04121406d807a004c014800300a21e9450f8b031c5628545618595018201b407d818d03220f4435e81470402043e1f082428183000c2cc8029002601443d28a1d16c2287c5818a15128600f40008643018203ec8778191082224f457783e28183000c2cc8595143a2d8400088a5052e46c41e8841107f22d3c7464051807a00a4009800300a2030431a863d0c6e141c07480fb031a2e4c4f489db143a1a048828607015a097a074c001114a290c04b40c180a200f401487610eae004c000867f13ae27845818e2b017e03ec0c883e3002a005c1cf40bf8002290c0364051807a00a40098001114a000c2ca85990b46014431a86370a0e097c0569105143e2c0c0c680fb012f0a5c4a789f480a3000c2d185990b2a00f401487610eba1d5c009800100da03ec02891050e82285450f82df12862c0c1f18017069501b600088a5052e253c4aa829700da3a443438f90807b00a40098001114a000c0058179007a02fc04b866b085e126461e845d1e6a048409540978002025a05fc0010ea6025e521854a8117000415e866a80a30dfc014800321de097c4eb89e10bf62b0c581824d049206340c880150186010446b403d8002321c0bc80e90a56085c759401f984a27ac639401380060f5401e8127025e039c00f8003002601163228ec3164a16645c989db0cfa05dc6fc4013805200f4093812d007e039c00f8003000201443b2814d184a066446f8b9313d201140098b83187e276c50e86ef0dee1e8c10480bf058a143c389863d1a6e0daa028c12d0002025c1748173070a0d4c1bc403d80060f54060803d00a2104c04540c180a20302045c0010152043c1bb880105923392028c00307aa022c209803d003e00a4045875300060664028408b807a060c5788199082e022a0c1c38500020b2c89a835d147a3c7a045c029007a1d4c0018001114a060c10681ed0dde1bdc04583850052000c875860d13ae276c5ab8b6d0f9a1a8c3ca82f9062d022e521808a841b007c01e8183000222941c286350c862bc41658d1b061e3bdc1bb8e9083db00a43d28a1d16c2377c87585950115060e00081ec8117000402fc8a5009b0fd45ac403d80060f5c00183d5009a022c02f84130002029c1c881ab021e05744008dbf1b420b24106803c8117000c1eb808a8183000400f80a90722043c0ad8b8108620b2471e408b8002013402f80a71a722eda026c00307aa00040458fcd009a0074060404d803e022c0a580011f9a00a400180c10b3209740268765002626bc4f08a1f0a2232943d186ef0dee02fa060c029003e052c0018ec30cfe2b944f089db009a26ac5b681770a6a0f144cb920f14ea1d740c180c084bb0004452808b00be007c2ca849b085e2d2c20b81eb887a3022026c029003e052c0018b03164a063c0c68ae502ee26047938ea913b62db402683c5036f1bbc0c1c6f70d45013600f802900023784026875d008e11520bbc3d10129030601480031e4e1a8c4ed873d184102562078b4e809b007c01489ab16da142c21580c111a60132045c0db0332007c0148003012a1d94028c0130dde1bdc022808b13c2287c3d18051017f007c00184f50e2219f433f8ad7058a17e48a840518052000c00f8765008a022c50f87a313c226bc00986f70dde0534000850f0c7a18dc028825f0b461a043038605154d01464be837f08aa1c4c0238051031e300c1b54045800600a400986f70dde007c3b2825d017e18f431b81b7008a287c3d18711058a0dc456b4045800600a400986f70dde007c0a6876500022c0c45e8c25031e10040608457008a0dac8eb871f21e20ca205fc0290eca04344d78c3f1606284c4ea8c250cfa03042f18176811700a43b28001029a2c0c45e8c250116063a009c01f029a00a43b28001040a31cc50f8a13160622f461f8c250026022c12e85110bd2030422b804506d6475c38f83291c32483a045c013008e115c04580bf118e0dac4978c06812b0e1400088a5169630240b681731de1017e00183d500be007c000809501520e44087806101ba003c1648dfc812b025400e805f0942111c00f8029000600040c18765029a14344d78c3f160627540e68c25031e2574340801300d618f42fa87d9070230ec216848d017238220c1c385012a07ac02f80010306) (ReplayFast.packedGroup 6 0x33ba031c00100961d1407f8319068e25244f4831500bb01ac677404f870a0b1c164804f1e061102025c79b009601461c283fd07ee0eac5f48b91009f2fa41c282cb05923c0c604837915e219ac1978b6700a21e4a025c0010f361d0c02587530f46287c581805d070a013c0008385010606440c780fd02760d7c5ce405d870a07241ba885a80a30bbc007404f955a350c0b6832f06f20d745f48aa90ac60fb41d5404b870a012c16381c91a360cbc5b38c1517220efc35582e91b8e010a025c38518123c0c164835d06e62e42022c8911b29010e16586c8803710fc00040139696000c005c38515620b2c78f835c80070e146048e4b1e05000600183d50002104c00d40018002004c0548043001622644388045030a1a2c24b8ff6808b004c005889900861984025401b80060f5400d40299672090a00dc0130716000c005801b1be2058c1eb8e5a8037004c1c580010152006c00581a50c32367c400401b8006018c009c043008a004c027801b0002002c0018b2511c227a45618b57143a00a430f888310e20aac1ea8fc28053000c014801b002622e40bb83c51daa2934207882d0a0602b487086a2808b000c1eb800b0086198400085d3053e1a4c47481848087105c00580510c3e0004021889900ba01143498d090c4a0674000800b0d2636e4684404380060f5c028800b0c3e00042e98f471dae01fc02140bf8f46022e067918080ff14e4005861f0036004c000862509ce37cc6b380d70d52042408540438016187c00085d3053e1a4c76b81bf0086046c3e940699b82352a031c05d07aa0e2a02ec00b000222647404051882e06640058003047a00a2025c00108a100be45c8add1cb9006e00183d50016000455b80010016049400d86571a0a06146d8401b80960494000800b0036061427284590ae222ca00dc04b005e004c00d80510002002c34986910556229402e840911050176028800b00021074045851a8037000400d404b80a200bc00980010016012c0c284591db63daa028c00b00022adc06d80510002002c092805d030a139422c85711b6d0176000800b05d604940288fe1021d014600183d500160004092804b030a36dc0b78d7d147a20ea009c0db0332004a025c00b02bd0116000800b156d010e000800b000600a43308d091126189201ecab70095004e00088a50016174c31082a50d263dac24f85871ae1002e06d803d08260664005803d005e191400980290006010c33f89db16da3b5488280ad0f4a448c377873506fd010e005838b000200f40548595082e010c1c580011ab604546f8819305d2093c3c38406808700046ad8aa50349002e01e841300060f5c01e80030016010c0278044808700f4009800b00c6105c0a586450006000403f90dd0cfe19f42ca85a317aa179c2f1812100a2017403487530f0e329425e89af01722c0c491818d031e09f407b804308ad017600088a5007a03740be805d017e2c2c3fd8e0a817f328429d406980a2165401e800300d219b42c38b9a80d318ac00088a5024e02fc218842f08c201a432840bf824e000445280bf0d4e311c25e849b04621634075830910fa2f2442586c8817f049c00088a50182049c00088a50936163405f41278c56000c000853b085a07142b387d101d62fa455487ff017e1aaa075c0eb163104860a586450052004c001800101ce04ac0c6803f11be27a461f8a1d194a142c88287570eba3122034c2e903ce01a2060c6ab08be126a03fc03d029619140148013000600044f089db1606248c4d58b6d1c5606340c7910501ee115c02380430a22142c13e840f240e33fc5ff822880c7000c03190dd02ee3a32031c0130052000c4ed8b6d1daa44140568e1c8017004c01e800300c6013c157841700fe002c06884d102622e4c207803113b643741e888a1169e1654799400b8f22002c00088a50a56198c5218f8680ff002c3c88001114a004c0148003024214ac51884d108b2030403f41218002198c521853b043610b42af84e880c7002c00081210f2204bc0318126825f440c51884591b01049e000819a8243105c01e410f800207ea01ec199007903ae3968382817f1e1c394887c80db0ba45548470807b0004036829d007a37c452189f8807b00f4014806d005e1d940008013114a2edc21880bf01d62fc427140eb8002367a05fc001086238cc001406d807a00a40098003017e039c09380eb00da02fc093803d002600044528003001619a409784e5021e1d4c090412f8016004c05f806d005200f41ce8001114a124c62c8d7d00660c5a093c001114a0a5c09581df148603ee1328212817f00f40148013000602fc09380fb01d703ac6128b9313d2276c50e867f0d0218f48714127807a00a40368013073a049c00088a5052e00f4001802916b227e418a821b07de0fe48ef81c50f323e445a840eb8052000c075880b003d03ae001880b002603ac07b80030b4616640a680290eca00041028c7308ae284c0238c3f1ca2144431b89b8817f01b401e801300022294001800b0cd202fc276810f0ea6379c217812197e230f4271410f802603ec0008029000628c454f8459031a030686c8186817f19a40058001017e13b46f38d871b0102fe0008a310a5611646be8d811e7901b620a803c80a318ac276403d841e004c0148001114a000c01e812100a2039c036810f07a2)) (q (ReplayFast.packedGroup 6 0x420685ab01b226344f08d470cfe17dc301812101fe0824742873b0e9a131c10788e11ca22ffc7e08227027e1792107c00113c2351c30185f70b5619fc20a8933184a063456b886b06ce0da437a844f0fc61b7a106c3b70695082600080ff032223841e8894312b220644dc89290ae6122424286fd084e1334747420583862c2a100c0010d0219f42cb85a108fa0b5426a41bf8002007425481bf0e761d3477f86a3160e334c36588b70d56199c43941bf80022064494834b068e0c7c0df848b0542109416141bf80021ad46138707084e1b44242412187260bb202ac011024201540df81ed8002103420a80fd04020a7c2ea8bb30bea467c0f181ed162d0806000840d01fa2d544f48a1d0002020c50583cf0952079c40c873f0eb2375464a41bf80aa004420a8201053606fa100c12100aa00440fdc40d03db00043a181e91756079e0f38818830f061c00041e780020b5c4f48a1d0f4e282c6ea41bf8c4609a20c3cb9316da24cc3d38a0b0d1d01560908011081a015400086ff05ca287c3d387a50e7e05fe36d875880ab0004008841502421bfc02a81bf0106470c5534055800204843a180010242004437f87a7143e2c0c50a8943082a01541eb815f01fe0d1c1b19117031503660008b031266394202ac1210dfe00440ee84150cc20154041820480ab0a6c0c38293030229cc06c822f00aa05fa0eec00101fa007a0cdcfc112b1057e1dc8b9c824304840af8011082a171c330888f06261f7442787728243057c0088121082a2bf484841218002057c4478011033603fc0908c2511c22b0c20a866107ae0a7c87281c9853e17d458b8249043a2e9a090c15f02420f5c0dfc3b91615066e0af801107fa2a9c20a866107ee0eac1eb81e1053e45ea0afc0010022057c8f688911526342c07f87450c2a34440cd8cef11c22b0c4a18ae104921ce426c85f11831067644885d51d59066e448808313623ab20afc15f07ae0484444819b14e63ab20cdc00107ae03fc008819b120e45da0cdc3d7002206140ccc06b22250616000840d029a1d1407f919b11c2237c471894316ae30fc5d1834706ca0d840cc81850a6a16742248af5090a109c7a5418580021d1407f894306962b840a68211030a17f430782c10ca623b20ccc001089a22d4468850d0aee17a4367860f0ca5061e0f1911a830b00043a2894315c20d1c108831d0bfa0bea0afc04b02431054008410b8002109421187d481d70bac14f8e2710ee444a025c88915250056645824f066e43ea008c011071a03ac0258015024201240af810b052e09d2085c001071a1d1c07f813b021604ba098c3ff1d21048600a8011071a03ac090404980021d1c07f8dd9142a287c4a18b03031a0d1c6c183df14c500560008011071a03ac0258747002a18248e481dd0262000414b86090092060c31a8f91239a33d20c1c29705223aac6344131800204ec09782b512bd0126000829701fe225c06481791ef23ae40248c111fdd012614b826b123e08bc43b84670809005600080eb053e012c008838d01fe00542ea88ef00921854098816f019217220b7c2eb02f20a42098c00101fe0a7c8cf81e1043a08d412483a71232286c8df4049853e046c4cd816d045a247c3c58290802b00040258011071a03ac6ec86ff142a2b0c4a18b57009200043a380ff0c2a288c8588e57238601046c1801516ca2eea024c11b009104be781836f157d049e86a911282370a7c30e8d09150229cc4aa411580021d1c07f811a81d7012c008838d00bb01fc4f48a1d01d50046000804b022a1d1c07f805d0021037618b82b506950046025801101ba0454093812f0262057e43780010e8e08943da8cef13d2218c454413187fe2c2c1fc883317d2027c48a412f8002012c3a380ff0dfe16ac86a89fd02570c545f48b0a824f037408a801102430494000829f00961d1c07f812121aa19844419111230a2c5c1454125853e2caa090c0010e8e03fc6ec86ff143e046e01591c2822b000400888e501ba012c07f810f0f5e1e043c186431b26222c2d590d70cfe0c544f08be916060eac35c83dd1d29043e14f8c0e82170ad442940f78b8e29aa06ec04b00fe27a450e80dd01d723844a180e580021d1c07f815881bb00441eb80639116364a008c0630021033e630832a80c70004025874501fe018c02ec7530f46285450f894316060d2c15a805c80c7012c0578063019e0c5c64580db80020ad409d895e819f3c3443b40af80021d1407f807f11c227a44a18a1d02b1018e000804b0e8a03fc18c8347129227a403f8d4300c602bc5f48aa906161adc1d582cd019e0cd2057ccab0629018e000805d80ba0c5a008c00100961d1407f806301b62fa41748011056a0d2c4a489e900fe03745588783158e0ddc1678c7b015e0eaa06ece2519150046025806301b60ba45f487af15621e0c56383770d5a0c5c03580dd07560eb400888770172000455886ad0f061d1407f8cef11c22df440c894315c224f4494834706960cac16184a5084e135a008cb7d0021037600083dd002221dc057c23309720392008c0010e8a03fc057807f002223840f4894317863a7c1a540db97220dec55882d101833c0c1bc40638002012c3a280ff06320d1c4a489e900c62fa41748aa900fe1adc1d580c1062e0b3c16686ab019f0ce400740c180ba000203fc0010106) (ReplayFast.packedGroup 6 0x2052242c413090906de1ec8b4f036e12363d287a704ba1d62242c485164a27a450e848d082e123c3a98af10f4a1e8c35686ef047a1522247c38507fa0fdc1d583d717d22294370837a891b08d4048d10501223b52242cfc9082e11c6441865d08e111f63b290c9184911de38f832a88e7471c65b447190f22adc0fd845921310a2600d889100220a2409a8a9281f7224414f85d5155a2e3c71180d3053e03ec5cf877d029d0a2600d865e84cf0a6c14490cb04ce2f2a000c84d0001119e4af800088cb241c000446394ee0002230c9d10001117e2a7800083d307a4000445b8f6a0002229ca07000111468588000889f32d400040b381660002222c5a50001110e3e4800088834794000443fa3e6000216dc2db000110f65f98000887316bc00044338866000221ac933000110c64fb8000804f009c000442f97160002216cc97000110ae3f88000884f474c0004425a3aa0002150c2a10001108e8e18000880f39140004401946600021ffd0df00010fbe617800087db27f400043e38cca00021ecca0b00010efe8a48000877b1a24000417b82f600021dcd13300010ed68bc800087632dc400041338266000209ac13500010ebe5658000874f326c00043a59446000204ec09d00010e7e3a78000870745040004381a17e00021bbd0bd00010dd63b4800086e731dc00043719a2600021b7d0b700010dae2ab800086cf417c0004363a0b600021b0d05500010d7e69a800086b341740004353a0ea000219eca5100010ce68388000866f256c00043358e6e0002198cac100010cb6807800086533764000432599d60002190c4ef00010c4e6778000842308440004309998a0002181c89b00010bf668e800085f733d400042f99a7e0002179c4bb00010bc653c8000826f04dc00042ef990a0002176c63300010b9e538800085cb11cc00042e390220002170c94d00010b5e262800081fb03f400040ff81fe000216ac4cd00010b462648000859f184400042cd8c1e0002162c42300010b063018000857b131c00042bb89860002159c4cb00010ac62518000855f17fc000428b8bfa0002140c5f7000103ce079800081e303c40004279894e0002076c0ed000109d6212800084df12940004105820a0002081c103000103e607c800084d3109c0004107820e0002132c6090001098e305800084bb1cfc00042598e76000211ec733000108d63a380008467136c000423189a60002115c4d50001085e26b8000842b1374000420f8c2a00020fdca8f0001074e26c8000836b2bfc000419b951a00020c5c445000103663a1800080370004008801b026a03644478a9281f70a7c5f481e10316229c0528d09052503660008011003604d406c84150095036607d80d9033322245e840fb8002006c00881351a650366000801b0022039c20880fb01b224645c9818d028207a40cd40d9800201ec038801101ce10441eb8615049203640c688e111be2b8461f81e908ee19245f940d98822050406c819a81f7000400880e700360f5c14f8615026a06444708ac3216209240d6821d01f50366000813b002204d41d68c090ea61ef40a081470822185407390b1049206d45698bb9115e24d448682e1045614d44e380d914aa1cdc37a844b0fbe26d20c5c39306290616558837a829f0e4c77540fb81f63424539811b814a086a07dc29f05220344556401b8022006c44783d70c460a6c06a86950b7a079206ac65b03c9006e00d80d51112046c07d806b0106444a08dc3d71a9103ee008818519660f5c14d821480ab077c02a40d5882a006a02ac29b14e603ea021c2eb0536205484a82591e01006e14d8011071a006c3c088890cc22f241eb83b90236035434a8f03114e16f401990830ffd006e1eb819907ae0e34008801b02f21e0c06a401b871a006c1eb81fb0e8a0a6c00880e71a86062c47088df12862d5c1a580550276051c0a080d515621ab463d80d305221dfc31a8d0903a614f40a7804301b101563a2820f00aa26da107c4490c9a234202ac0010c1e17f42088054831700041c6801b07ae350c0fd811b0e8a0a6c00880e703163ba409d814701aa2ac43568c7b01a60a443bf86351a1229cc0e9853d038a010c06c8535029e1f842248797149e1eb44d4404380021d1400880e70bfa010a0fdc29b00221d4c06a8a731c450356749829b19160354539899a81b300044db88a30421015600087450a6e26945a78841057e218447640439376263c71a89a91ff21304408401b802204a46598f0305d20e34749837915620d3c052801b1816010a008c0010022015410781871232276c06c80fd0c16351c340801d03cf093420683b117550366000801100aa083c06c81fb082a10345538b0b0e8e070c1e781e6830f00045c98b6d030e24cc505873f1bf61a3c3d240d980021bfc2d580d9042e10544c689e1143e17dc301867f18e61e9c43584cd0ae62a62107c00100aa083c30580fd002208c410b895111c22e4c56189db049a092434083b107c200745d5420196c208040c6423180020e4c02a820f0c16004410b8227198508a63bd84bf0596305c58342278922000210bc0d913c2351a103c4851a02081a107c011082a0154104840d042e083c0df81c3044b2a2c58541bf80022214041807f11c2238c50383cf12862e8c0df420f841e000210bc00101fe083e2488aa68413))))) (q (q (q (ReplayFast.packedGroup 6 0x28745708b6109a6074a171c01904ca000c1ea88a501b20b8c3d38a15143e28745708b0316c2074c262818c85c71bbc37b849f05c610840e9846315c2481c4eb84ac89af036426ac2651719134e33e85990bd214dc3ca886a899f01bc8fb410d8a8227042b5856d021910fe40f8821095d08ce132845b03fe0932001c00307aa10fc070417f85360bac34990950bea11646db849509421084119400382fe000c1ea8415071a105c1eb88a51ed64444266c06d062913061058214897f1d144a181f306960c8420386c1188907ce3a2894315c20c841a382170746318413781f2888b0e4c77c43518a72062a0c2c393173a2fa418782cb06a2061221fc41500050d06175849d08b2425202fc5d300bd05fe001801902fe1d140f781eb888a0c4a0bfc003003222540bf8d94800707ac444800308261e041a0435d8e8a083c561894316ae22e45b58ed1068e0dbc33a8a94800700641ae87450006083c07e848503d60d74444800300320f547cc841f81fa10343a28c25029a23842338ac315c210fa1aec1eb07aa012a0f5c0030032083c07e81eb0e8a2a2c0f7818d0322072c85a848483d7107c209878121250346467878109823bac467878102fa0cbc0688b4b06ba0b2c0f5441f8032000c113820f01fa12fc00e835f13ae2b0c5ab824907c2107a25fc019044e1e041ea84be883f107c35e89670f7a25e442185f317b9132e07e818d11c22b0c12483d107c21af2001c00311120f5c264c5d3054a357c79540038032000c545878107aa426a263c0ff0e8a07bc0c6813b04ca0f541c68c8b06320d1c4a489a116c2074c262c4fd0cf907be13288e117262d5c4ed884910120d7a001c17f1a6605fc00183d50f0207bc05184c392ae2e720f7c781119e2d2c60481ef05d23d541a8904a83df05f45ce8be903dd13061748f491dc61fe2001c17f0f020f541fd8b9d0006028c4ab44bf914a2d2c00144b5814204247818f2282ff089c00c40218b72383200cc021154e05fc20980ff097e05fc00c8021096a41dc6128b9313b612e225fc41502fd12f616089cc89770a5c6be8293158a3ad225ac623111e17120bfc021154e05fc00c84b5002e1e04440834187aa0e3456c401787a203fc208881912b224f425689d713c2250c5818313031a38ac0208ad3002e166c1a08259065512d600c83d501c105fe00c83d50289006600c817f143e2c0c50a8943004212d455344b9895a394225ac0ff046a2ea223bd0dd08ee168c4dc8281207111de33f86810c7611da0bfc01900422a9c2068235220a05fc3d144b383c6084a258c66903822c7a256c4a722a21292253c28122d9129633f86810c6e18f423bc2c1137100660108019154d07763d387a30dde1bdc3ab86a2803303fc00c802107ae0a5c23b818d032204ec03581dd0947125c2e68efc892f3e4454041dd846a07742cd8a1e88ef08d447089e91286287488287a303ba11dc0568969083e0f7c1a344778cd205e409843458d022b8c0e940198042125c251818d03220084553840f1daa04f480e8019002e08d449e84a5142a250c570834508ee085a252c235220a066c3d186ef06fe1c5c38c8acd042d128e0108aa713d228744708943046a44140cd87a30dde43dc2a4449193d22874248428385062c2a24cc3f916b1125e07f8aa685b33e9c16c4471a21611c2249c65b1b0912462158aa6891f0ffc3d1403d853600f2238c3ff0f4e1e8c37b90d087ff097411e8ad6863b0c741a343bb95c208521b4cf7d213104b6210821480430f5401041158336045450f402181fa0084096836904c60eec83b8c251726276c340867d0b32168c31b8ecc877710540964369804204b420983d7021d04b6010814504c60e3447280fd06d2220407086430cfa275c56183ff049a04b41dd43ff882e22021ddc3bb18123c0c26f82c920950da60108bd100420e343f6814504c603f4321867d13ae2b0c56c8ab1049a0da4096c67d13c22c0c17d83d702590eee558836989be0b2c825430d8cfa278401582fa828b223c6c940e1871a320a010c02101c2051411e825d082603f413183d1081a20645a7837f0eb21bbc3d28de1142a287c5618b030492063406187e6828b03f413183ff0322063409f81451ca22b4c1b4801908c50386010826301fa0384238830d0776013e1c284df009e0c3a1ddc0fd046a022c242430d81c2008413180fd077608d4186848587a21af41f083df15d609221ddc0fd0042098c2388385077619ac16590aa88e301ac59d88a487770384238430d846a0c34561894315c209241a381d307ca17c4130430d942a07763ca8d0e81c3008413180e10c8a314c59240e18042027420b8791070a37bc26f91c7001e0b242394021890a0084070841511060f5c05f40e181fa077423e86ef0dee08f4070423b8ba6205205fc5d31d59008624280bf070a137c0278021061d02fe05f80fd046a08ec3a987a3142a287c4a18b03069606440c68e2b002e051c1eb8456847703f41dd8485017e022c4418661179213c4418882f04760c3424743bb87ae229211dc83104760eec54d430d861a2fa455487ff07ae4442247cd6d17d22aa43ff85911c9233da045c23508561d8404540bf890a02fc238866b0596137c54e447182f21d7a05fc0bf0f2211c205fc23501fa123c3a980be891f121417581790a5a116458b8ab707ae) (q (ReplayFast.packedGroup 6 0xc2e880150f22221c32e8691219611646eb85250e5207ea00ac0030ba20364000841702f20d040bf806b1176268a003c9bd1275000600a8007000608cc1e985d700de00042098c2511c2119411380788003000c003806f110a0054119820f037a1e1421388e1227a06443db82ff000106f60378003002a0f4c2eb8007008a06f403cc29f0b9101be001801507a6175c1198007082e01bc4488e21053e2bec34c8d090aba156c3d884950dce33ea037c417041e10b4321841113ae278422d81e915862c0c03c806f12b20924803818c846700540038f6d0006001c1198e58837b0d7447081bc8467000c003801507a634cc3a28783041e105c0ce830d03d63d1447084a100972b840e940158006001c02588a504661d141c990d3062a0b2c57b8417082a2aa400a42338096229400185d7000e083c11982f3110a26447d08b85083e0e3486986eb007632ea179c003041e001c0258233114a105c20a838d21a60c5415a8aa9002a3c2c1b884211a0500561c68aad05960b1c0b68014846722942eb8445093e108410a837113460ad448e90d303ce0e32025c003000e0bcc3a28327046622140258bd0864f000c7a142f3800e0bcc1198327083e012e229804a864f000c00382f3184608ce0018007082a0e3472f842d0c86275c561823285e7000c0038e59000e083c20a82d180060e343c187ed1a662244186801d1e8a12841a24015956200543554007841e000c06c82d1000e0bcc06587a30f4e28240cf86f306fe29241938ddd065a06341b084cf0282235a196c0d9041e23845618b5708a20f3446c4327841e32344d18a5b03a6211420685ef10590bce00380d9041e000c17980cb81b2083c50a8ac315c22d5c228824903a621145b280cb07d217cc05542f38f460aae15587a6800f0364107800703e2287c52d87a30f4e28243e686cd13bd07c658181bd8836050a003c0d9041e000c003814b164a0e944f482ab1151001e003841305a20364107800303e20aac3d3832d037a2852155c19f0d9a0bca0cfc717033e38020f8c8a50bae0364107820b08c506f61ae8c50800f0b4406c820f000e020416f81910de61bec47089e915862b8450e8ed103a61e8c38b837f1492104c6ee82b1105a07c2003c0d9041e000c19381bd0296001c592875d074a07341dd88e0837b0b4400182ab037a17446bd43278006036410784630f46108450f8b03032201ac0de8d0285a303641078003082e0b443d187a70eb61d5430082f3839a35d410a86b109890b4606c820f142a2b0c5708b5708a209240e98e5d108a2d9406583e90155087e4d1891d049107363598d74833f295c4cf81d281c7322c39480e305e501de14d8d06800f1a843ab814b04de074c4d189991606247461f90ff0312109426d8a7500ee11544bd8007117e087c1c0417b85de10a2086c761074e287c06ecb03008f0064188400387ae000a00cc1cd08860c9a001c003003204342fa8265041e174c152804709c2341a023c019021a0f54166828b01ba000c0a584c102f6063c0c680ed01f20b4422b80470a16193c0afc1770a6d043606e841701ba006400183d502be0434801841301fa174c45280d90cba1e442498331065a067a249c0d90dde1bdc24f842108c608546ee899f14ae38020afc0dd00060f5400c80d9029613040bd818d031e03b407c8457008e136c26e87a7142a2b845ab817712ee138c42487b90f7610a429b82b10461037600183d5114a00640af85f504ca083c2e9829f047613641d38a151286037444984930d29057e00183d5114a00640af810d0ba602fc11d88930966139624f84cb8ab60bb2259c2eb053e12c4259909482bf000c1ea801901b2132c3d38a1515c2057c07e83a505be08540a084d3828e283a0afc0030032036426587a7142a250c086829f0ba60f5445280dd1126086c888913081bb229406c84d302be03fc1ce80dc89b31d943b084d28997000c00c80d9100e132c8bf44d38ba61362265c10d0ba60f5400187650ec2136400187610eca006407e84d309fe132a086c10d0006006406c8bbf171907764eb8b57100e2122086c0030032165408681dd0bea099410782a51a92138634988930cb90776001801901b2202c3d38a1516ae2024424410d821a000c1ea80190296077417184c1031a063c07680f908ae011c0bd84e105160b3416889c10c9e142a270c17b03ba0b8c06c84e10f4e28545ab8177138a138c8d985b289c7293426d908f01b214d432785110eba103c351882d1b5113860bd84db09bb1bbc37b854889b71d5c137850c82f7036461f8a1302f5130606c89e9143a05ea171c2652079077606c89db16da05ee0bb81dc821b16541ea88a5021a03fc07e804c821b165400183d5114a006406c82e3021a08ec2fa817b0f4e285457084c082f71654402849f0842131410a410d85c6165400183d50032036440587a7142a284c5708c3f02f60cc40e9821705160b3408689c10ada15ac26c87610a1105ee00c82e307aa2294158817b059a083c4e085691b0905ee13c82b10006006406c880b0f4e284c61f8a1516ae2b84171859507aa08542108541021a27042b484db074a051c0bd44db853e036486588490f6e1364449911d038a159a26cc8a50cc2025a269c0d903a613164cf8a5710910b8e2ca80030032036413285990b460b8c40587a7142a) (ReplayFast.packedGroup 6 0x17442358831005a010423e823507ed010643f8b0d162a2c5c42c402d8ba221fc32e909908b22ca46448de7066620bc0fd4015805a000400a80030082013c5c983d313b60204321867d04c6105c20a80c30142042478182828187175c24c4097828209e428540818006222c8b18bd707323c82027c02d0002005400181910102175c0c08d6e8083000400a8041082e043a020c3d3005b01045c989db11be30fc00080150006013c0318097029a190c253876f0cfe19f4288801d0059025e445812d0bae398a027c001002a10540a2404180020054001888b0082175c3ee8867184a19ca020c191031a010409f8fa70621010600080150006018a00ac003002a013c02086430ec2025c46f8b9313d20f4c61f89db143a129c6c8867d0f4600b415e8508812f01043b080150c86013c00080030322028c0408a4b012e284c50e8c3f14ba2d842538d910cfa0b0401689c30a1215bc1378865082220aa020c04f002a105c000800300820f4c0618415018f0a5c2eb8f791b9a215a061c9e9143a441c2278263068208f48344041809e005420b8003031a06441b080410102175c061813f1e9d030e035804118e2030c14b8f790435030e063823d04ba098c06182491e2e24643518b6d220d031e13180c7018602fe10f81d280bf3d641ff404f8002013c05f8491017e105c0008c25032201ac02f40bf809e005420b8003017e2e4c4ed812d0bae229407a412d803a1a0433f82c107e102fe02784170006064403580bf0bae03d205fc415002a00740c8806b031a000c20b8fb30172031c05f8235068a0c441608f590cfe44a489189d70eaa1d6c57081cd042d02fe7a88385152d013e00a84170002098c05f8643011619f422d89e100d62c0c612804e817f00541318003017e23845c98ac313b61a0433e801d0c7e18e4060d051138502fe000818d032201ac05f80c1082a02ea060c041002a098c11a81cb0056115c4d180c703a502fe00a8417082a007413183a11f65005600a80010006223420b83d3017e1d8479480a313d228743d187a5047a1802051c18d06c2133c1014097a20e123a037c23d0f45005600185d10002223420b806f11c227a45708a1d002a1d8404587a30f4a097411e8d750d96105400185d1111a0e143ee86ab16ce013c05184df0181005617580150d22426405185f508b235f424a8c1f08421284115406f80061744000888d082e06340c8806b002a053402fc08b009d005617583688003000c000801500de221402f80971a162a2c113405f80060054037888500be000404b8d0b04ca0aac1c0908d0e8a032409688e117262b845ab89db07062124340867d0a9a18f44e1412d852e0c4c0de818c81931d14132821506e2268c17f88ba812f000c00a806f012e0be472c409780be00540378003110a00041e984c880df01bc064809723e210b2064c06f00be00547b6406f80be01bc04b842d03e22782037c06f00be000400a80030f06197c132827f03d61d14470830d15c23d1425081d280df01bc17c809680df017c00a90231e41017e00a80030192017c0378a8b221901be02f8003002a308a02fc0c900be10b44f08b03184a032402f842d13c22c0c00a800100de1d140c8806b030901be064805f085a278458189d715c2099410a81d304f206340c8806f09a50326001801500022244685809708262f4204bc0150002000c44884171a15017e00180150002017c04b888522c62a2c6c94097882a0324000801500be09940018d330e8a0c3416886350bae229404b40c98002005402f8265083a191c69980778e8a0c3202fc0031122364c2098076802b0004001801500be099417c80c904160aac14b812d031a06440dec13b00d63ac2096c26501b223845c989e915c2276c50e81d30cfa13ec1d340c9802a017c17c80d908fa0004001812d037a00741aa405f802a000400185d10192017a077d021043634248c68a808193032414d820b110e299c077420b81b21d843d18a1f03e32c0c0c0c4cf031a0d840a08f4e819307c450f824480bf0004105829b0006174400a80d908fa017c443866101de432c5948b150e463e945c383f3067e2bc40c08a3d0d86163c24d405f802a0004105810d0192017a105c0030ba2005406c80010296063447089e9128628741d383c50f4e1d843ae8d75110e1ad41a58be2802b036400080030416005413282ab0bae0c1419684b1064e23845c98ae113b608540e986810cfa15042b589b2870319a414b817909760284634432d84ca0aac06c8341065a1d8c1dc8639073d0d064708b9313d22b844ed8a1d042a074c340867d0f461e9c38b85411eb23a2a196cf79064f0a5c88c8190860b082c00a82650556036400181f11346278410a86810cfa436c2a0864113850bce13280d9080236744ed830518410aae00e8bae846715044e1420b802a06f400e88a50b2a0994001820b01b208542318ae1142a0aaa0dec26501b2000c34084d7068a275c4ed8ae116da08543d186b30e2e05fe3668d74825b099406c80010006225c03785d7114a3fcc14b86471b3a0e7c4eb89db0eb61d545708b6d042a07343d3406f84ca0074340834513c22c0c0c681910622031c7d340158006036400085d1002a01bc443865d00ee1a4466f85f52196238422c8ae1025a1252037c0030ba21d8c20e87a30682472c50f40158002))) (q (ReplayFast.packedGroup 6 0x2026c41307aa007c02680ff119e03f420b8b9d17d20d345a0404d87aa007c026841714dd0136000804d0b561b941af40ef81722ab2068c2690429013600083d7003e013420b88891a92052c077818911be30fc4708ae112861e041c6840f01a21d1476a834707a224f418c89591eaa322c0be80b906561a8434f83b50e320b341de40d18f02034404f84c281df0f5c00f804d082e22246a4814b000201ac03d80d10e8a119c80f818d14b623844a1834702120c8c1ef8177149a0f443a28ed51252369a06ac10b09150136000804d04c61b946a340c5912a364a026c3d5003e105c0cc404990322d3c1bf8335008b09bc0e9401f808a0d4c1ea8049018a000402680110dfe007c06a8c9508461d8c094866907ae12ea06ac0010dfe012400f80c5009a004404180d513d228740cd87a502521d8c33484ba81ab012400084351ca1031600086ff07a202844f48a1d091a10345a740a1818a0002026c413009301340248001008a1bfc2118aa6809b0124000804d0022011437f806b0142066c3d2838519661d4c17481731dc63022050c0010106004450f8a1d16062d840c6813b014216ac33f86350261028606a81308093013402280010dfe01240c882df192a27a412e823d0ea628741eb80a1016a03a61318d50816b0a7c3308883230a13c45e48cf70b2214ea050d10b01d101260008049008a1bfc05082631a8e27844ed8b0316da06343d2813b0f8902860008083009a011414f80a10cc2220c74d40a1800201340ed91170001013602280010dfe02d42d5804d01422e3489487a705820a043208a1f04be2c0c060404d809a03ba05ac04500021bfc05a8423154e03be00086ff05be08f412e8549000206444718ba311c22b0c37f82df11be325436b86d9090e09a416a82490bc209c4139889e816b011400086ff009a02d40c689e9143a066c55340b5808a013431183d7054a052c05a88830cba439205ac00100f6473c238901f143d0136000807b00e20f5c02685a701de238456183d1016a30dc12140ef80021bfc0778a1f0f4a1d4c02480c1164a134460483ad17f5013600080ef143e105c37f87a5147e2634026823d04ba04344708ac30a920004038807b0dae120c16a85e0821b1d4c026823d04ba000402480450dfe030459284d1144e377460486d70daa0eb424190a519b103be80f8000809b393c0004045800203bc02280e707aa0042022c0010dfe03643d382df010a011407780cb009a049a077c0d900021bfc07780ed01f2042485a8418821342cc00040ef8002036472740dd8f7a2062060c001031a04f47bf404d81b2000437f85ab09a9011606c90f9000100f6570843904f208aa016c24d228e085200cc93f0851000e1a3826103a5000600080ff01fa000c553401581fa2a9a001c00101fe006400182270079000e0018015000203fc3c280198032005400080fd01fe000c016841308a602c2016c0030032005400080fd0ba2221c20980c08033005400080fd01fe000c00c802d009a01141e985d7052e12d4810821b231a125a022c14b05c601144f0404d8032005400080fd00061744443804d0183198414d8a68809b221c1e98850808b2c0c026402d8032005400080fd000600b41e98380805b000c000801500321e4407e802d04ca036407c83d3008e01344708b9313d22b844ed8a1d0089013619c8142808f40740a1404594121e8c3d390db0d0219f4366856b1bba270c38b8541046100b62e888870cba1a446b290ca8033036400a800101fa03fc001803d04ca00b40228355003a1a044f08b0300321542022c00101fe03f400a802d007a09941c2814b0c8a31540358148805b0e143c881fd005900f600080ff01fa005400185d1110e2f8a00ac00101fa03fc0018015007a1074113865e807b005400080fd01fe000c022803d04fe10b44f08b03008e175c06084b5009903063218265209e028e2218f28807b005400080ff119e03f401e88a5029100f60018015000203fc0228d33085a03744f04015882a00f400a80a3085a1d8430940a3807a0054179800101fa03fc00183d31ef20a5c2eb84b50435005601e8897000203fc00183850146043400a40a38bae22948698b85171e0c541e183c70dd2376a00ac00101fe00f406c80fd003a0d7c4f089db002a2db40bc87a30ea611a201ec00101fa03fc001803d021a105c15285d1096a03ba01cc039031500f600080fd082e0a6c01e825b02dd00b61c281d1001e0b240dd8472802b03e40768b0305b20c42000c0030002005443f802d0212175c23580a3027e050461288e117262b0c4ed83f90232129c131867d0d0218f40604141a2c60e645eb413f8146000c0008015021200b42eb811910fe39646128b8f11c22b0c77f80f584c6079a051c00300020054084802d0bae11ac1ee80f5023221fc3c0862d10ea451431a8e591dfe098c33e89e11606028c62b41098006000400a802d023200740848e59184a2e4c4ed868104c6020208cc87f0ba2424445b8c89165221b458b9024821300040168003002a0f4c8a240f58bae147a061c23504c60fbc21784630c7a18dc119402d8002000c00a887f005a3e8489f402d802a0004001802d0101028611a8aa681030fe408c406f8ac22c2a016c02d003a098c7a68680809f0fe42354041969e206435180ad00dd00b600080150006) (q (ReplayFast.packedGroup 6 0xa7c22881ad17963bcc10d404980020cf40a68015009202ac3b685ed0329028600b80fb002a03a414f85d5014240b408d8cf31a1205c474840a1802e03a42ea80fb1122028400080c9010a03f40c888e11586005c07485d5002a0a7c07d8891021a233c1078249043a05f433087811766384c1488bc903be07840b687eb05ea0bb43b580a5038d05f6000808501fa06444708ac308a2083c00a841108be3ca45ff8173807a04e613482c51e750496166828b0a6d03ee0648015002e03a414f85d501f604e48168cf3082a049209cc017002a0004381808501fa064447089e915862d5c50e81391b6607245d9412583860fd41d540fb802e03a42ea8015019203ec816812502e328347814125802e175400a829f235a049a07dc001010a005400b80fd032223844f48ac316ae287409c812481d30f4c064c015002e000400880e9053e23bc65980c91122067407d91ed2066336a07dc01501d2005c064800101f60042064c001002a00440748017053e23bc65985d51c4607b406480cb8002005400880e7002e036410780cb0f46067c3d387531baa30244b083ad07b503a600b80e908fd053e00a8289000103a600080150022039c00b804701d2052e4438d0a81d3000400a801101ce011c041819113d228744708b571586005c09c81ed01d1011e0008083032227a450e809708220f3c0234139802e036410782d28193005414f8017165503066ea848c808f000440c851900371e8c3d2823d1ba9005620980170036030481184170192052c00a8eff0291005600a80ff01820004042819111c22b0c023814b04c609245c989db202e09345b58ed122e2250c13b86790b422b6c29b88eb169e2ce449b82590271052e1e980c082931e0443a88311bd611aa064c01501fe0004042819111c22b844a180470e8a0994064834705f6074c1628c6119c50306023801501fe03043a2826505f205244a18ae116ae0d1c0e988450bde0f9c1304149808e005407f88e113ae063413d867c8183005c031801b802a000406080850035030606084170292005c43741498182105c0238015046a03fc00b800104ca0be4342819b0f461be4378819f1bb9050e77f81430d29011e209804682873ed46ae40cf846a2cc2023c017019e011c20b8130819f0f4c02380170182105c8a240c18002017400a40478826011a057c34703a60ed4067404788be011c00a80ff002e105c443885106ba23840608bfa808f104c1e98015002e00040578417184500560238015027f408c8b740a19e4a422a04ac393062e0b2c6324047802a0e4c00b8aa0802b025407e80f9002a2a9c0008703010a03640238418802b025400a813f0142050c322814b01b20994171841318aa276c00f8c2082870004041801d1ae5028604a80fd082e028420981708143025400a813f003a00040418095082e114c1328791173204ec0508c08827f025407e8417002e221c428813f012a03f4553800101062fe44f48a1d029603641e283a708321d740a0c6f91b5d04fe209809501fa105c00b87910cba221c7508bc8814303f41fd409580020254042870303222e4c4ed80a1012e386c09f8ec3094e075c05691b8827f025420b841302430004042870305be08f470d8753012e06444f48a1d01de238c5d18ddd0dae403463540a18142105c04a8001010a06444f48a1d01de005c09e40ef875e0002050c3d3012b104c20b8121012a03bc02b814b0c8a06345c989db014219f2090c09501de105c00080d904ca0be402b8cdf030e23844f489db15c22874340821508f61e9a04ac0ef0002020c00e809503222e4c4ed80a10d0103be20b801701de048409ec5d51ed104c64438b1d159d048600b80ef082e221c42880d9002e03bc20b8001041e104c02b814b164a10c41d288e1081e1be43788ae116ae2d9402440ef812a104c00b841701ed03a600b80f6812b0004041819113d2287406c87a70f46025c3788daf0002020c0c888e116ae2b8400b87170e2a074c16683cf012a28ac78c40a184c62a9a00fc0ef003d025e000825d0df20b7a026c38503762e4200fc385000201ac7e08317062a1a3c1658aa922ad006e3818422802f0f5404b80170036013400f82090001025e00d8097000203f40744097802e006c026801f000202140088097026a082204bc04d0002021400880e7002e020c00d806b0b56007c090868113c22c0c612818d014204ec659802b83be0a5c4fc8b0904a21564759828c802f0f54015801f012e006c09880170f0504c600f909a8057007c1c68c79012e03fc00d80010b56013400f826506be1d146a889d713c207bc015834500e201ec4a1818d0f0231842638c70812f007c04b80e707aa1e6a04bc3d5003e233c00d80010b56013404b88e512de31e4321867f13c22c0c0c8804d003e233c000801100d640bc1ad8e4c812f013400080110036099404b8cb31aa2007c02682e900020044035834f1961025e00d80010b560d7c4f08b03003e025c0c4813b07ae04c444a8781029d04c600f8d92812f006c13280010b560d7c4eb8ac3049a09244ed89ab16ae013400f808300e201ec0f48129012e230429987bb177a10f204bc0010a62112431e8097177504a63c18179029d006e1ea801a82370a6c20181c50235049e6848a8082330b5c243410d919e1fb2084c7810169006e026801f0036) (ReplayFast.packedGroup 6 0x40b340ab80022d72052c0010e55028e0008bf48143000459e409f8002057204cc00102b5025e0008112812b0004088409380020262045c0010341021600081a880ff000408f407b8002069203cc001035501de0008ab280e3000400f8d7f07a6000420b88991a4101a60008b4d065e0e1c2554063858a16a4245406180fa01cc569405d895e08c413a8057858a1f02024c0011a52044c5a68f50808f00040538bce803f10540008387082e0f5c693401b80020e1c0008015022601a46944017800205ac0d34015800239a2008cd2b0003012400a801700ae01740e18b0b0002006c3a2801f01fe011c23e8a8a8003006c3a2804704ca015c00f801700020044042806106260bec442878111c218d402fc62d16ae34ba008c04704ca017c00080150022012402e82970036011c0358877114e0bec0698ff480bf0054024805d052e015c00d80172042125c06d812f062d017602b801f003603fc0238015000204d41318011079a021403d831311c21af45618f5280af015c00f8047003603fc20a808b0c860004208805d010a3dc417d85970b420a041e688b080bb005c0314057803e011c321801b01fe099403b401f80be007c0248015002e01740e180470002006c02b8085062627a450e88e112860394112405f802a007c02e80170cd2011c000801b00ae021418988e116ae03fc0908791110a2f243168eff103a099415c405d882a005400f80491ef2017c00d8057000202141898f2916162e4c4ed88e116ae011c1328337137e028202bc049002a007c02e80170cd2015c0008011003612ec004809f00660c5c1ce888515fa2a6c8ef8c3080bb105402bc049002a007c0238f7900be017402b82651615017600a8179003e012400b86690305015e00a8049003e005c0bc80570c6a060a02bc015003e01247bc805f0036011c33e89e1160607ac585401f8036000400a813500220174038401b803e006c02b8079154e01ee0238001010a05340c78b9313b616d203cc057003e000400d8047010a05340c789e9143a2c4c1134057803e012400a801700ae02c4038c001010a011c00a80fd04c6116c0c888e117262b0c4ed86810b2e168471b886a80af105400dc01b0092005400b8057016101860008703010a011c132843b01de135c06c8b03142a28742cb85a105be318c5708b61016603b425381b480af015c00f801700c201c44458d9480e3011c3218001010a09942168c5513c2051c58180a3032101860008085008e1c0c3b083072422386c6de85970b420a0407680f92379006e0008057003e021400b80fd00ba006c3c240578092005402b8f79173a017e00a8049052e005c0f091aa80af007c00b80570f0a0176023800104c6021407e8ec080af011c0008263010a03f40c88b9313b61a042d089e9143a116c0908b31220e017a00fc001002a004400b8049003e0a5c6598deb13f1007e023801f0002005400880e700ae30944708ac30092005c07a40578092000400a801100ae32cc04981750055015e00f8017008e015c1138393111608a46254057808e098c00f8001002a004407380170092061c48c81e6803f005c0248001002a004402e801f1dca32ca00fc05d070a005c023800100ae31fc00a801101ce0124131801b003e01c403080d90f4d006e02382630002116c0c880970c7a18dc5c989e913b628743408a5f0b42481c00d825e80c3011c131805d070a005c000805718fe005400880e70092007c03887a70f4a09740309207027634ec52f4071800201ec0388047142a287c50e8ae116060802030c3fd16f1015e024805680bb012400080150022011c030805d155a190c08b809500d6116a030c04900020054008806102f201e46598093005501e6023800100c200540bc8011009204cc06580bb00d621dc04f845b01a6035c16d863515220a542c786e280c301240008015002201846008cb280c3011c321804904c6116c00f921080bb0054094804987a60184000804901fe01fc03c8047002a005c02e840d037d0176000805d009102861af804680ff0f4c000804900fe27a450e8b9313b623844a18079008e007400b868104ca03948a2408384ca2a9a03cc049008e000403f8b9313b604b2024c049154e0186023801d0002020c07e82631a9d0126023801d0002020c1af89e116060f4c00a800111560042023c015002e01e432f80010142021400b8047002a018407f831311c22b0c0528bb30392018400080a1010a0c4c05580ff11c22b0c00b8015008e02945d985f504922b844a18079033a1d141908cfd1c8e0122055c06101fe00040508085062623845618017002a011c0528bb30bea09245ab8ae1128601e40ce88910f0204242788745103a0d1c10a884707ca0b141b38007015d029603c8047002a028400b819d02fa043a03cc017008e175400a807900020284381811500c1028600b80470baa005414f80610002004409a8e23014219845d98e871796432a050c41500c20054023829f002e175400080111c4604d413380ff0116010a023c3d30142005400b814b00c203fc023814e814301840008015026a0f4c00840618142105400a801701d2175414f80a501f6224408d911d205a0674000911f1636049c3bc806108d9029600b80e9014a04f420a80a0814b0324000808501fa06444708ac3002a03ec00b80e90baa)))) (q (q (ReplayFast.packedGroup 6 0x6600c810901fa063420b81150109006620b80130e8a0064011800704ca0074290881f1042190c19b89d713b626ac57089431586208c07e885f00ae039422f8e5302f6206407f893d045a07d41958be921760d0a02bc2650e8a041c739824d04920cf418181b11885003e1328433067a015a003c00701b6003c0ae8175034e046c09388910baa055c176855d1709069e0b18178824f0f540d3400f87a6069a003c013034e008c00c8745166228541e983d5082e001c0d785f5016217540ae84110352049c2b287cf01463a44099821303be0a1c0dd800e835f069c00c83d5000e105c1e980130e8a2cc450a8b570046211442488230f6e06a605885d502ba049c30e81c50ace028c210813303e631a410980e70d05001e00c80130e8a2cc450a8b5715c2250c38180230ec2041c107893706620dbc1f18463068e0ed4424827910460b1419580070f81069e009840901890156084811100aa046a0bdc0b101fa085c178811b12da0ba415a830e818b04d400f40318e8a0e9c50a8b5710922b844a183e308c625b40578269076e05ea00fc0fd0302025408d80ff02c6021200cc01907a6105c05380b1022a00c406d80848033008c00c864304ca004c3a280fd01520cdc4eb8b5710921edc00f80c50bae326440b83150b1a01b2062c0190062031200fc01901fa02a400f41958e8a09944248107032a0bbc219401f80261d1413280230c860cdc4eb8b57108a208c0c68417010a0bc400f80e48063008c00c86430ec20e7a00cc1a70032036c1e9815d014e174c0ba808501da00c410d40198026069c0118761074e28540d480a7035e00641668411097d0066011876100260e9c50a8b5715c2250c3a288451092208c00c41af802606341ac4019880e3dbc23180af0a9a00620d4c3d3034f00ec0114043826a010a02ec0fd027a02c402e403b815203f40ce83d70412340c18a83170d8e01b401d8350833b03f40ae85d302ea388c02e411d81e60c7203cc1a90132052c0d2811d00f106560838ced0499051e1618edd085101760548084808700540d4811d01d9008e011814700860f4c20b841501d2036c0b6819d012a04ca021c4150046010c0098147082e0f4c02c8745166228545ab826507aa2b844a183cd00b90166072814f034e0e6c7bc80a70342077c10985cd1fdd010e0a38043082a0162021c41705d6053c0a381af0cf6224c2ea9095008606520b2c45d06d61a9c1b94059826a036c059878302ca005c08d8059049d01760098745108a21247168821104625645e189951442000c079805c819b0d1c0e980cd21e5051e20a82250046051c20b820f01b6089c4eb83d31e521a0433e83cb033d051e11280130e8a10541138a15028e1e8a112c013044a105c0a7813d05d6105406d8783002e021429580d70649089620a84170046004c3a281af044e285459885d30476029c1124227841e004c083874512862b845ab834703a639741b7882304c1089624f849d0ab63b9a0d7c3d3004505ee1618927127500be07d808e80471054011841701ca05ea015c02b0235008e20a80e1004606bc00982250222051c08a802e828f004c42f886306de2b24875402f82120fbc2178595028e086c4fc9004804706bc009810704ca1d14323802f082a0cdc4eb8ac312862b845ab824d16d63b4421981d306de2d9401182ef04c210fc8be8348835f06bc20a81a2811f053c0b2808f035506be20a8417027a004c07e801703d60c94069816e82cb01e404281650235068e09a817b81fa005c0f580a5811e046a00fcb5715860994739824d035e06c45a7895912ee2ffc0bd803c8027007c0ed83d3002501c609181a28027105c03884150162032c0fb801301fe0cbc0528c8a80e3007c0ed8071044b099406c801d0a420d7c4ed8b6d10be1e8a080c0a900f10006000810081130004044421780022cfa06fc00101bd082e0008c4e841300041d942038002254a100c001199907f6000881a83f700048ee41f78002148a0fac00103e907c60008a8483df00043b341ed80022a1a0f5c0011ced07a60008de283cf000469441db800235fa01bc001006d072e0008dd0839300048d341c7800245720dfc00117b106f60008a828377000483941ab8002419a0d4c0011be9069e0008dc2834b00046e041a3800238ba0d0c0011fad067e000907e833b000421b4199800238420cbc0011dc106560008e9c832700048154191800209520c7c00120750636000857a83170004782418980023f4a0c3c00120b106160008f06830700048094181800238a20bec0011c7105e60008e5a82eb000473041718002348a0b6c0011ab105ae0008d2682d300046864167800234820b2c00102c9058e000816282c300045e7415d80020aa20adc0010325053e0008168829b00040b0414b80022e020a3c001169104f60008898826b0004153408d8002023208ec001023904ce0008b4282470004091412f80020e42094c001070d04860008bc0811f000404740a78002029a054c0010151047e0008196823700045bd411780022c8208ac0010539044e00081f6822300045ef410f8002102a086c00115bd04260008af281ff00045a640fd80020e2a07dc001072d03e600081a281df00040d340ed80022002074c00105450396000829881b700041c740cb80020e52064c0010f8d02ce000816a8163) (q (ReplayFast.packedGroup 6 0x4600180fd01661e440e8804901fe01ea005c003110e174410482010006006c07080a901fa002c32c84cc8017132c348400180060004441817080030f54000801107ae0602000c00b000200441ea80fb01fa04bc06c86ff0f3e2854561894316ae05da008c3d50021002e001800b11060f5c047400b87aa002c1eb80030ba604d40548219043607146ae86932196163c7b540118002104c07e400b8006000407e8413027a19841eb85d30d2602a4272400187aa000409e800b07ae00440a6811b02250046084813d0109002e00180291112004400586ff110603643ce8a1516ae250c5618001027a05dc0b34013812e064a008c00300522224441800102ae0f5c0a2400b8006000409e80291106222406c80790022083c083800b0026014450a894315c22d5c67e80191091004e03c813d0022041c10780d9074e28544a18ae116ae004c424400b8006198409e80b1002a0a4404280d30349000620983d50006002c02180291112220c0d180890002002e20980030052220c107888901b2002c37f879d142a285c5708ba3018a0f54022865d0166045c3c8852b013e111c25085b10912074c03580e70219002e0018029110622241ea800a805300a40b8c3d70149040e00180b101fe085c08d812305d23a4c1bc87870675029600181850c3635740cb408f800605742e991c10331022e0fb808a80530f5400180290cc204f404786990d2e044c2a982ed014a05c2047c02901b2040c0ab81730dfe0ca450a8a171586250c5ab8ba3023a05dc047840d02f60606084911282f71bfc2d882a107520f445d8408f827a023a0bbc0d9041e041c1b7846310920cc467e834712da451c3de85ef15a2092a0b9c0030cc204f44c341578006005c1d38a15084e0f5c02a4103805204f40b3402987aa00a205bc849108a1eec83140298826364c01480d90dfe1e7450a8157018a02240d140af87821012044c0d90dfe1e7450b8ba3142630fc50a8b5715c2250c1e883d702ee3b542078959127a23240448125109202bc4d2844102a21092044c6ff0b3a11241208089016d031600180c48003048c000404581b21bfc3ce8a13187e28545ab8ae11586083c72b8849108a1ef41eb815d081e2fec5a78a4d008a039c08180f1038e3cec5dc813b048e113413b8510808b000c6e480451059055e1eb812680530f5401440c5820e0d72028c0d9181900a620980290017002c1eb815c8037000c0548117005a0432005c0c50152006c00581ea8053000c576400b80063874003c4271429000e0018181000e1054005876103f9002e20880030052190c20b800b035201440bd815704c6041c33e89d7158609347948bff079a05ca0abc417022a06340148003000e37340ab8f83043101460d48415000600a432184170302001c0fe842b00a2045405385d7085e373410c4191855e0ac40e940c7822a053c2fa82631b9a37ac0b282531945000e20a8181000e06440148007030205ec20b80b3022a3ae40d781db020e098c208800b018e08d438180cf142a250c57083b10c72000a0d7c1151b9a3de43148deb02c9064606d87831895031e20a8181000e00a40fe800b035205ec20b80c7046a02cc0538359079a098c2088959103206441f683b110c63d642a084628323060400586fb032214642108462835306040bd81da8053060400384170051069e18f8259068d06061ea800a82f70f4c00541658426028c0994045847a011203fc0b3037e079c03f816482eb042407280a104320704753814b0afe082c128818882e3039407d81bd010a053408d402f81ca00ba080c3d91aa901e6072807881eb076c08380f4805704240a7802b008d002e20a800a8113022424440e1824604bc09a8100813f05740b8402d88ba079a012c25d2145002e00380fd004a038420b80b1013e04240558115001637343bf8f831511002e01680fd082e02c404f8109022a001c01288e500160bc4070864304c619f44eb8ac304920874148877f0b162e8204fc02d000e0f5c0fe400b816203f4604809f09be03fc1bc834f001504b608480fd0255027e07e8097013e0cbc3bb83f721f60df2070c0e1005b00b420b80e5003d014650e8b61025900b60288025005a1d84321842e805b00941318051020e08d407e8175005a165400e819f0212045410d81ad049a24644cf8b6d042a11ec0cd402d84c6041c11a868113ae1044561894315c200b41a54175804a0274028405b820e016a034c06900f505a6156816382d206040b181e680a3001c20b805082df11242cf81d50af9051e0e081ec828b30040f38110824f05740f84069859203b2012c007028a001c20b8025005304f45954025804a105c00b842b142a2b844a18ac3046a10441e883d7103225640888055127a06e407380af06960d1c15782cf15a200a202bc0af042a074c49d82c50562230a00bc13d01fa005c0b781eb01a603fa012c0fd031a105c09e806903ee085a003c415000d008e05383d50bae086c10c81c103be052c08d80f880331d1420383211c3e085456a90c2802708341a582150d7e15340128146800f001c01180130032105c05883d300ae049c1ac8157822a04cc049822d03963af414841278822004c00c800704ca008c09389d70859049e3a2894315c20c847d880ae80af001c13280230026006420b8643020e0f3419b8dc513ad) (ReplayFast.packedGroup 6 0xd5a008c0030002001400e80b101fa00c431a804304c600643c880111ce2322c0838235063235e434040198002000c00280310c6a010c131801d0c6e18f400c81070d02275c5618ae116ae39cc4dc8a29032a00ec8a2404381fa02c40728291045a08bc081403b800208d400e8263020e0fbc27d83448063000c00080fd000a02c400e80310cd21e446458319002200ec7388001046a35e433f403b81fa02c4073810701ca037a00cc005016203f40fb807b003203fa018c003000203f400280b1003a005433f89d713b62b845b68043046a066c01d9123006202a404086cd0eae0bc413181cd0429010e0018c228077000400e867f13b62db44eb894301fa0014058823522461d4c0ac8e93020e06aa002c3d70826001200dc00301f6221481f8812800b000c0028885000600147ca4007836614da002c3d707a60004001801b000a08d400e80070062027403780010c8a448c3b280fd015204aa018c001046a099434089d713b62d5c5b688490f9a1e8c358817e803700040028235003a2e3489482c10502190401d400788260004002801b000e0274018403b8c5e14da018c00310fe00c4331853b0b9e00d677f90888063000c3c88ca8803700040028235003a19142ba9128800f00040028235003a09943408b8d08c2276c3788b6d0c5e1204351400587a6104c00d804d02d2000600180050002222479740058002001402180070eca053c01d8031006a0e6c0bc81aa806b00c40218001000e1d940a78005021203ac0ef81a08063000c01d80010ea6010c003876502fa128400280450062041c02480350736067a01ac003000a001c02180010eca00c4022875302fa128401d8107009204240b080d7026e00d43e940498dfe0cc2016c02d008d00ee0218031000a057400bc3d502cd001e0018043000a00043a98055016a000c01d8055020e010c00087530092005c380800702fa12841984007800608d400391e880ab000c00280430cc205740588291092e08b41178403026646fa00bc0030092001401d804300aa017400b80070651012600180430cc200140ae80b1052200043a988870baa13c41f98fb88087104c021404580060122021c005008a017c02183d50259010e02f83d5008500a63ab80ad0051010e01d800500be01140ae8001034603f40218003065228545ab8757046a0f4403183dd10322d3c73280ac80c7042407e80ae80bf01140344051881e0dfc5fd82b706420d0c07990f2808b0014022805107aa0672028c003000a011401d8329142a0314024c88301490116001800502ba221c2ea804503321a6432c826d1ab901160018045000a221c01d80a5018a28540674045800600142ea803b02ba04240ce821b035a04c40838235041e03141268a151232251c0ac403b800a04a40934005800a0f5c018c003011100a6001840f14922fec3de8d251091008605480ba800b0f5c00280688017088c157821f032100161e9800500a2001400087650eae1d7400a800b0bea00a400180010eca03f444387530ba20824010846b00da0fac1bd4029846a00a44a18ae10c5e01243514029942a023a005c0010eca00543ae8757007608d40058a15008a1e9a005c107046a2b0c4a18ae11da20f8c066400587a600142098003110e00043a9865d016603f429580e3161d00161e980010eca083c06c8005018a28543d380450075001600180010eba1d9410780d9110e002c2e3805f1aba14f4014807300fa0f3c0ff8005185100a6001875d0eae083c06c83cf00c61e9c50a8a1716ae2e8c4228fbf006220a483282b1041e2b0c5708b57048e08c413a802880bf000c000876500161d743ab88870ea6036402f808f82821e9a02fc003041e036402f8a1480c7000c6ea8b8f170a20643f78b728063000c7df8063041e00c4085848709ee140428282311346267c48e892314ae07e4832884480633efc06a4001800600040188089827a171c2e440318826000c0188001110e3e52034c003110e01a203bc00300af036c63f403180060004443808902ba17548738003000202242ea815d110e00c402b86230285015e00180010112076c11a87a3142a2d5c01880770006000444381848063000c000808903b608d40188887020e025c04787030f422854561894315c2104c04f85f5162e3b442b48056813f000c000808903b6221c04b85d502ba1a547de8d5c812f000c11a87a30826001a044c3d30063000c0188661027a00044438aba80ef17d48658845103a2c52018c003000200c407d8c7e80d304d46cb861d219635742dd4031882600c2028c0030b8e30ca024c107068e0f7c1a5869f057e0ddc5fd8c61209101161e78107046a1bc437c8045125a12a41108ed121ea2464161899f01a101160018107146e1a8c3f283b51346267448e80451c0900c6001800101ee000c02881a301fa010c00a8001110e117c4288003074e285c5d18a13187e28544a180d90c5e293451b840f12b200c409280450c9e1f9472986f100c23efa018c003074e284c61f8a1516ae0364422803100921102028c01501b2031450a87a28093054422684db084a20b2022c64f02dd001600280f1049a29fc17e4029841e21245b2917319d9006e00182c905960b1c0768af1181100560b180fd002a006c07e8069062d006e07f811f00330cbc1bc830b00ed005607e815b03ed))) (q (q (ReplayFast.packedGroup 6 0xdd469e80068033104c00281db00270f5400a400f800a000400780a700260994131801b0002009411a801305020b0400c8645005211dc4dc89db0b322db40109122805300641e8866e804b000400982630105004e00080250eca004c11a87a3143a2d8425c8018804b000c0028025022a003c05380b10946000c0128013046a00640838484804b004c11a80190092276c5b68090804344141b6401b9486017a009c01b154e000400780190042004c0128a1d16c212e2012c765003200943d286ef07a210340204013800a000405380b1031e04a401480130316034c38086351bc208dc3a98d188043006c007803108260082018c3d50031006e0028001001e029c00c801b006219f425686351ca2004e00281150162063c094818b00260a4a018c0d9001e00644ed8b6d07aa08fc014c005025e045405380b10115006e06c804913b62db4014801b0f3900a600c80d90092275c5ab82e10051006e00c80d903ba0122007c0010062012c00785f504ca005e002801d014604cc0748060801f00040028017046a00c4025801d00321bfc02887650f4a28745b08a17174628545ab8ae1128603a42d58677008a18f400d810904d2003c030cdcd1611007600281c50039005e0028019009600c4074801680a3001401880e900320f5400f404f8d020002025c001000a00c407480190dfe16ac32284790cfe048c4ed81e916da31ca018c001000a006437f85ab04c61a044ed8b6d065200c40b58c73025100c62098001003216ac131868113b62db4194803107aa001408480ba8063000400c85ab04c61a044ed8b6d13ae2d5c37f80d905c200a43ce401980020064025803104ca001400185d7009d00c6002804b0062006407480510092008a02fc00509310176137831f046210846ab405b800a03a40588c6880a30014001804b014e00c400c80e903b608d44eb89db12862db43d190011e221d943ab805101623ac2028c0050006175c0ed8051009d012e0028001006200640ed80cf143a2d8402582c1050201340eb80559372372a026c001000a09942fa80e91b9a37ac0b2804d0039012e000800503b600c40678a1d16c2285c5d18a1515c21c0c00c8235008a165c024804b0736043c01fc0e7023600fc108404b800600140ed8031019e28745b08049046a1c0c50a8ae1142e2e8c0228595003203a40588497009a012c31a829118d208b4099404d800a071429c80e91b9a18a40b2404b800200140ed8031019e28745b08049016208d43818a1515c2285c5d180450b42165c5098c3f16ae250c4228849080e012c3ae875705ce03cc1ac806b009a0ac4414823104ea02b48798a2701360d0a026c0010b42165c12f810b1d31012e000800503b6101c2d085971ca6013415883bf00ea012a026c4750461012e000800503b616842cb825f13722ee4514844d06ce04642844049a07a0002022c00120da19dc31b863d0036084407981b4806b001407480fd028e350c08d4031800a006407481092042007c6f5800501d2086c209801d800a000c0e08f9102963a1a00dc48309ea08c200cc0050002076c11a8263020e006400d80c3003a066c1d88a1509f6012a00ec0050002076c08380190036030c3ab823523b2000408383cd04c60c045a783e121e9006e0008005020e098c11a8703019e0ec41f68a150c6e18f42d08ac3128614dc126834b11ea2ce200cc001000a076c04e8011000a00040ed82350eca1e8c50a8ac301e900460028109022a02c407e8084800b0f4c002400f8002000c132884905c221142c487bd0f7626e4525892b05860d0c18d8a94800f14441ba8efa800b0f5c00180070076003c0088005029e19a400c80e5003602a407c811b012a1174172401b879e000c0008007000a19a4008800f007601144f78019046a00c41608281003a449c43585770ae6103400d401d800621fc01a401b8002006411a801d00362f0c4ac8a15143e285c475894307122e8c08e8061040d00c62068030808b000400e82650d02276c5b683cf081a006a01dc00301f62eb200cc001020e098c00e823507de1a041b28d78801f001c00780188063000400e868113b62db400dc3d90952030440c4019825e00140a78070801f00040088007025e39c4002814f003a098c340840d13b62db41ec83cf095220642468dd501520c5c03d82c90076079a003c0070022001401880fb003201e400780030035003e0008031003a099434089d713b62b845ab8989079e103425489591456003a00cc0010022001c00c863d0c6e00040838263003a1a044eb8ac300b639cc4dc8d688063000400e82350eca1e8c50e8b61079e12946b440198002000c00e8011000e006407d8005006201e433f89d713b62b845ab8989079e10345e189591442003c00dceff0035003e0018001110a0074132874510921edc00789d3145e11042ed83a90a7a2f9a018c001000e041c131801d0cf2275c561805b002200640028dc50241006600082352249001e00080190c7a18dc0088005000e00c201dc0a9025e07ec18a806706e500c60728166800f0004002801d04c61a0420689d715860f3c254800701790066001910d0002000c00e80110eca448c06c887f0cfe276c5b689ab04ba377c4eb812f000a0f3c206881907460104080890b0d961b442e581fb0a123e4435582bd05760acc13c882f0872) (ReplayFast.packedGroup 6 0x2052c00500062d8a051c005038d027e8a98000813743740004099800e000c4354097800a3a1a049d171000102460028fda811f00140d0408d800a001c0cf408b800e3342044c0050311021e0028007030d020e0028dea8103001c0018a0280fb00140b6407980062f2203bc00719ad01ce6a3800080e3000c43f406f80062212036c00318f101a6003845c80cf001c7e240638006001c3c84061800a000c401405f8006001c334405d800a001c0b0405b800e053a02bc00501190156002821280a7001410d4051800a029a026c0070a59012e003800318dd01263cc8000808b001408a4043800a0422020c00501d100fe00180c8807b001c05940398b56000201bc599000100d62d0800080670b04000402585020002011c597000100861328000803f098c00040198cfa000200bc0070a55003e00080050006001c005811503b6042401d8235001a041c027867d0b2a165c2d0821b10d606b42f4824d14fe074a006c0050212045400e8af88017104c004c0070006000400281db0166013c2ca8009022a19a41488077043a08d4005800d020e092433e89190ad6267c5b681d3042a033c2f48232801b000c00380050cd212ec049805a8017001c0018005022a30140ef80b30cd20a440848111200a086a004c0030002001c002804f0b2a1e4405981db0cfa18d431d8641001201dc005809d01d207bc296400b8002168402a4009800e000400281db021200ec04e80e9006a086a003c005000e00242098a4300150026002800901d2003400f400b800a001c0538009003a03a410d400780160f54003400d87aa002a003c00d0826001400383dd001e03ec084800901d2007458481e1164e0eaa003c001001a002400385f504ca104c00b4007800600340118019001e03ec003874518f1006e0018005021203a400d40078002008431e80068047001400780fb02120024074813b02aa082c00e8fb7023500860008003000a042400480e9000e191400d80050002001c31b8645001a003c07d8109001600840118a57133e00940028001001e03ec10580990012007400580e902ea22840f182850bb209aa011c003016d0086004801d0032002c4d2884914b6295c4a5899f034e01740a582f0800f000c002800d021200240748413000e006e6e681c8800f000400580190b5619dc4ed89ab13ae2d5c3a58849000e0372006c00300020014004800f01f61e0401b800b0b56008400d867713b626ac4eb8b57004603a400c800d0ad21124019803900520f74031403984de38042844037800a0444749811a80670014001800f0f0203ec084800901d2006458583f903ca2fa40a38d6d16120f245824029800614d442488450f7a291a006c001000a002c2d58021003619dc4eb8ae10046002407480250222071c09d840f00190096004803e803700040028003001e1e0407d80090bea099400b8b0b17d22d040c182390375003600080230042002c2d580190cee006c4eb89db05622b845ab89ab0a1608c428781d3089a112c13a844115ae380400640238006003c00c874514dd008600080090c6a1914021401b8002002c2d5867713b626ac4eb8b570036113428586cf0019006e0008005001616ac33b89e11246275c57080090032084407380f3020a04445ed8bb911f209f2005c01b00120084026800b004e009400280090042002c0748022804f00140018204804b000400c8745004a18dc31e802712862b8408e802902a613f40da82308053000400c80250c6e18f4013894316ae1d144248031081a00a2018c0030e8a463c3df87748053000400280190e8a009c4a1811d004a18f4043836312b2113416e88fb14be076402989e0804f00044eb840d14be117c4ac40258002000c00c87450cfa117c4eb89db12862d5c4d5811d108a10341b18b4f089a054c526850b06ea0ac4416400b80060014004801d0386006c007888501d2042407d902116120c547c881df096e0bda004c00907aa000c00280250032002c00780c908261192012c001001600244eb84b8801700241ea80010006003c00c810704c60324008874505c6002c4eb8ac315c22d5c1268ed1076a0dbc5b28a46801b000c0078a6e801300140008019004204540838263004e0024561824d035a2be2004c005001e008408a800d004e00a4004840d004900a60018005110a175c2e587dd043600e424f40258002003c0108009001a00941e6895913ae098c52f4027801210340008005014e003c0108009001a00941e68019020e098c4ac8bff004e2b0c01e81390499009e0008005001e0084004800d004a0f344ac88fb026602e40538019020e098c4eb8f8f03b200a41268913122e009c56982dd02a645d2014c005001e00840068115035a2f2c89d40258006001408a8885021203ec8198315006e3e4425b81df03c20bda006c0030002001400c800900420454007888504c611944eb840d0d0219f48fe845f0b2a18d431e895914be26e405388e9051e14f424e83091ebd002600180050042003c442801901b61e04058824f004a00a40a487ef0fd63e2c17a80ab0012003409b40298002000c00c87450042003c3c080db0162322c18c810704c6117c1a3894912363d4c35e4025800600143c080db0162322c08481111d260c5c0198c348043104c00dc003001e015a00cc005001e0064065816a800f)) (q (ReplayFast.packedGroup 5 0x2001c009000e0044001805b00be029c14940038826003c00680030016026c0af40038012000a008c0070081003e0198004801b0094002400980420012003c01f000b0024002800707aa0042002c009001a0014009800f000e0f540048005003600340038009000a004c1948a1516ae08d400e805f008a0124422881d00c20282009c05f00b601140558292801f01640154005801a0024003800f00e6013c00c80c1008e165401b80e7013217b42f48005046a02fa002c051000a1272007c9db16da0f4420681b6801b0024003800d07aa00ba006c00d00120114043805f00b6019c00b800700e6011c06b808b026d0036004805b000e276c4c4800d001e0144040808e801f001c004802f00be016c025844700721c14244806b00ba095c044400d93ae011404383d5017600fa004c007082600f40318009001601cc00c80510c6a0134034808f013a01fa005c9db16da004c194809d0336014402087010159002620980070012002c0068073007a036c028807b0016018c007400b81b600f40208085001601f2006c9d716ae2b0c004841301b6001c0838ed101260934036874506de2d94006400f816e144c09b400d8e8a275c5ab8ae10166074c048871b00510026209813f0029001e00389d713b62db4004800f001a1e2402380950169003e00389d713b62db4004805f158602a40838249043a02e2006c0a9001a033c0164009928602a4209800f0082002402887890162323a007c0a9013a03140fe4009807a010400480db01de0214005c0570235002601e8235019e028c0738158800f002c00480450152008c0218007001a003c11a81070f1208040298421035a1d2410a402380be02a40118789011a011c1cd8067016a035c03b4023815200ec11a80cf142a2b0c4a1811d0046009c083824919fa24dc3f38018804702a401d80cf143e08d450a8943023a101c49c8b5715c21c0c027803500462114424805500ca027c56d8031115e288416e80751e25019601a85ef105208c413a83cd168901562f580988077013c01a80230b2a017c054806f005a041c00c80990bd617b4124891b14b20dbc057402d80b6017c033806f009600b402b80bd00f100b602d805f012e0114047806501060152003c007007500160038005005900060008005000e031a03fc00700fd00be003802e8057001c002802a80b3001400380588007000c0039076808f00140038046818312f400040bd800611ba05dc00508c902e60038005040502de00381ce816b001c00285ac816710cc00040b1800a001c0f740af8006001c4e540ad800e07aa055c005205902a600281da814f00146e6409d813a) (ReplayFast.packedGroup 0 0x20014001801101490016001800900e1000600180050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700508 : (runProg 6 (evenMask 217) (s700508,get4 s700508 0) p700508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  intro h16 h24 h32 h40 h64 h94 h104 h109 h116 h118 h160
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u160 := negOk (f:=f) (i:=160) (fun eq => h160 ((endpointIff z 31 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u31 := (R (R (R u32 (R (R (R Z1630 u16 16) u24 24) u30 30) 32) u64 64) u160 160)
  have u28 := (R (R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64) u160 160)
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
  have u27 := (R u31 (R u28 (R u25 Z1342 25) 28) 31)
  have u92 := (R u28 Z1394 28)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s700508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3051 u121 121),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z580,Z3810,Z580,Z580⟩,(R u94 Z1546 94),Z2339⟩,⟨⟨Z158,Z3292,Z158,Z158⟩,⟨Z755,Z3911,Z755,Z755⟩,Z1838,(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨Z264,Z3434,Z264,Z264⟩,(R u28 Z1004 28),Z1994,Z2646⟩,⟨⟨Z351,Z3651,Z351,Z351⟩,(R Z1199 u95 95),(R u105 Z2198 105),Z2822⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3108,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z621,Z3842,Z621,Z621⟩,Z1712,Z2370⟩,⟨⟨Z182,Z3320,Z182,Z182⟩,Z812,Z1871,(R u49 Z2495 49)⟩,⟨⟨Z286,Z3462,Z286,Z286⟩,Z1051,Z2021,Z2705⟩,⟨⟨Z400,Z3677,Z400,Z400⟩,(R u25 Z1257 25),Z2234,(R (R Z2863 u24 24) u40 40)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3180 u30 30) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z689,Z3866,Z689,Z689⟩,(R Z1761 u97 97),Z2389⟩,⟨⟨(R u1 Z201 1),Z3341,(R u1 Z201 1),(R u1 Z201 1)⟩,Z902,Z1929,(R u49 Z2532 49)⟩,⟨⟨Z304,Z3525,Z304,Z304⟩,(R (R Z1116 u24 24) u30 30),(R u41 Z2119 41),Z2747⟩,⟨⟨Z496,Z3725,Z496,Z496⟩,(R u89 Z1322 89),Z2258,(R Z2970 u57 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u31 Z3227 31),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u94 Z711 94),Z3882,(R u94 Z711 94),(R u94 Z711 94)⟩,Z1800,Z2418⟩,⟨⟨(R u65 Z238 65),Z3393,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z957 u17 17) u27 27),Z1957,(R u113 Z2612 113)⟩,⟨⟨Z331,Z3585,Z331,Z331⟩,(R u31 Z1159 31),(R u105 Z2151 105),Z2795⟩,⟨⟨Z544,Z3764,Z544,Z544⟩,(R u31 (R u25 Z1459 25) 31),(R u41 Z2277 41),Z3005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z3068 28),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z593,Z3821,Z593,Z593⟩,(R (R u94 Z1550 94) u96 96),Z2343⟩,⟨⟨Z162,Z3298,Z162,Z162⟩,Z768,(R Z1843 u40 40),Z2471⟩,⟨⟨Z269,Z3443,Z269,Z269⟩,Z1016,(R Z1998 u40 40),Z2652⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3656,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,Z1231,(R u105 Z2208 105),Z2829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3115,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z643 u9 9),Z3848,(R Z643 u9 9),(R Z643 u9 9)⟩,(R Z1736 u33 33),Z2374⟩,⟨⟨Z186,Z3324,Z186,Z186⟩,Z821,Z1879,(R u113 Z2511 113)⟩,⟨⟨Z290,Z3493,Z290,Z290⟩,(R Z1067 u17 17),(R Z2026 u104 104),(R u113 Z2724 113)⟩,⟨⟨(R Z404 u104 104),Z3683,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u89 Z1277 89),Z2238,Z2875⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3184 u30 30) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z695 u16 16) u30 30),Z3870,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,Z1770,Z2396⟩,⟨⟨(R u1 Z211 1),Z3355,(R u1 Z211 1),(R u1 Z211 1)⟩,Z921,Z1933,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z308,Z3533,Z308,Z308⟩,(R Z1120 u30 30),(R u41 Z2123 41),Z2751⟩,⟨⟨Z500,Z3749,Z500,Z500⟩,(R u89 Z1383 89),Z2262,Z2985⟩⟩,⟨⟨⟨Z139,Z3243,Z139,Z139⟩,⟨(R u94 Z716 94),Z3886,(R u94 Z716 94),(R u94 Z716 94)⟩,Z1810,Z2428⟩,⟨⟨Z249,Z3399,Z249,Z249⟩,Z968,(R Z1972 u104 104),(R u113 Z2616 113)⟩,⟨⟨Z335,Z3610,Z335,Z335⟩,(R u31 Z1168 31),Z2170,Z2803⟩,⟨⟨Z548,Z3771,Z548,Z548⟩,(R u25 Z1466 25),(R u41 Z2287 41),(R (R Z3025 u27 27) u57 57)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3099 u116 116),Z35,Z35⟩,⟨(R Z612 u92 92),Z3825,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u32 (R u31 Z1557 31) 32),Z2347⟩,⟨⟨Z174,Z3307,Z174,Z174⟩,(R Z774 u95 95),Z1853,(R Z2482 u104 104)⟩,⟨⟨Z275,Z3449,Z275,Z275⟩,(R (R Z1037 u92 92) u116 116),(R Z2002 u40 40),(R u49 Z2687 49)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3665,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1239,(R u105 Z2212 105),Z2833⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3135,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z652,Z3854,Z652,Z652⟩,Z1751,(R Z2378 u109 109)⟩,⟨⟨Z190,Z3328,Z190,Z190⟩,(R Z828 u96 96),Z1900,(R u49 Z2524 49)⟩,⟨⟨Z294,Z3500,Z294,Z294⟩,Z1072,(R u41 Z2085 41),Z2736⟩,⟨⟨Z471,Z3697,Z471,Z471⟩,(R u28 (R u25 Z1291 25) 28),Z2243,(R (R Z2890 u104 104) u118 118)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u94 Z3194 94),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z702,Z3874,Z702,Z702⟩,Z1774,Z2402⟩,⟨⟨(R u65 Z221 65),Z3375,(R u65 Z221 65),(R u65 Z221 65)⟩,Z925,Z1944,(R u49 Z2578 49)⟩,⟨⟨Z318,Z3553,Z318,Z318⟩,(R u94 Z1126 94),(R u41 Z2127 41),Z2759⟩,⟨⟨(R Z510 u73 73),Z3755,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u32 (R u28 Z1407 28) 32),Z2266,Z2989⟩⟩,⟨⟨⟨Z148,Z3254,Z148,Z148⟩,⟨(R u31 Z736 31),Z3898,(R u31 Z736 31),(R u31 Z736 31)⟩,(R Z1817 u97 97),(R Z2434 u109 109)⟩,⟨⟨Z256,Z3417,Z256,Z256⟩,Z972,(R (R Z1976 u104 104) u118 118),Z2634⟩,⟨⟨Z342,Z3632,Z342,Z342⟩,Z1181,(R u41 Z2174 41),Z2813⟩,⟨⟨(R Z562 u73 73),Z3787,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1490 89),(R u41 Z2294 41),Z3033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3103 u92 92) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z616 u92 92),Z3829,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u31 Z1567 31),Z2366⟩,⟨⟨Z178,(R Z3316 u96 96),Z178,Z178⟩,Z805,(R (R Z1867 u104 104) u116 116),(R Z2486 u104 104)⟩,⟨⟨Z282,Z3455,Z282,Z282⟩,Z1042,Z2017,(R u49 Z2694 49)⟩,⟨⟨Z385,Z3671,Z385,Z385⟩,(R Z1248 u96 96),Z2229,Z2840⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3157 u109 109) u121 121),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z670 u73 73) u109 109),Z3860,(R (R Z670 u73 73) u109 109),(R (R Z670 u73 73) u109 109)⟩,Z1755,Z2385⟩,⟨⟨Z194,Z3335,Z194,Z194⟩,Z895,(R (R Z1918 u97 97) u109 109),(R u49 Z2528 49)⟩,⟨⟨Z299,Z3515,Z299,Z299⟩,Z1084,(R u105 Z2101 105),Z2743⟩,⟨⟨(R Z480 u9 9),Z3704,(R Z480 u9 9),(R Z480 u9 9)⟩,(R u25 Z1298 25),Z2254,Z2957⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3205 u118 118),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z706,Z3878,Z706,Z706⟩,Z1796,Z2414⟩,⟨⟨(R u65 Z231 65),Z3385,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z934 u81 81),(R Z1948 u40 40),(R u49 Z2588 49)⟩,⟨⟨Z326,Z3560,Z326,Z326⟩,(R u94 Z1135 94),(R u105 Z2147 105),Z2791⟩,⟨⟨(R (R Z535 u9 9) u27 27),Z3760,(R (R Z535 u9 9) u27 27),(R (R Z535 u9 9) u27 27)⟩,(R u28 Z1414 28),Z2270,(R Z2995 u121 121)⟩⟩,⟨⟨⟨Z153,(R Z3261 u95 95),Z153,Z153⟩,⟨Z742,Z3907,Z742,Z742⟩,Z1827,(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z260,Z3427,Z260,Z260⟩,Z989,Z1990,Z2640⟩,⟨⟨Z346,Z3642,Z346,Z346⟩,(R Z1195 u95 95),(R u41 Z2184 41),Z2818⟩,⟨⟨Z569,Z3799,Z569,Z569⟩,(R u94 Z1536 94),Z2332,Z3043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3052,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z581 28),Z3813,(R u28 Z581 28),(R u28 Z581 28)⟩,(R (R u94 Z1547 94) u96 96),Z2340⟩,⟨⟨Z159,Z3293,Z159,Z159⟩,⟨Z757,Z3914,Z757,Z757⟩,(R Z1839 u40 40),Z2464⟩,⟨⟨Z265,Z3436,Z265,Z265⟩,Z1005,Z1995,Z2647⟩,⟨⟨Z352,Z3652,Z352,Z352⟩,(R Z1200 u95 95),(R u105 Z2199 105),Z2823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3109,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z622,Z3843,Z622,Z622⟩,Z1723,Z2371⟩,⟨⟨Z183,Z3321,Z183,Z183⟩,Z814,Z1873,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z287,Z3467,Z287,Z287⟩,Z1052,Z2022,(R u113 Z2718 113)⟩,⟨⟨(R Z401 u104 104),Z3679,(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R (R u25 (R (R Z1271 u9 9) u17 17) 25) u27 27) u57 57),Z2235,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3181 u30 30) u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z3867,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R Z1762 u97 97),Z2390⟩,⟨⟨(R u1 Z205 1),Z3343,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z907 u17 17),Z1930,(R u113 Z2556 113)⟩,⟨⟨Z305,Z3528,Z305,Z305⟩,(R (R Z1117 u24 24) u30 30),(R u41 Z2120 41),Z2748⟩,⟨⟨Z497,Z3726,Z497,Z497⟩,(R u89 Z1323 89),Z2259,(R Z2971 u57 57)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u31 Z3231 31),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z712,Z3883,Z712,Z712⟩,Z1801,Z2425⟩,⟨⟨(R u65 Z239 65),Z3394,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z960 u17 17) u27 27),Z1959,(R u113 Z2613 113)⟩,⟨⟨Z332,Z3586,Z332,Z332⟩,(R u31 Z1162 31),(R u105 Z2152 105),Z2796⟩,⟨⟨Z545,Z3765,Z545,Z545⟩,(R u31 (R u25 Z1460 25) 31),(R u41 Z2281 41),Z3007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u28 Z3072 28),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z600,Z3822,Z600,Z600⟩,(R (R u94 Z1552 94) u96 96),Z2344⟩,⟨⟨Z165,Z3301,Z165,Z165⟩,(R Z771 u95 95),(R Z1844 u40 40),Z2473⟩,⟨⟨Z270,Z3445,Z270,Z270⟩,Z1018,(R Z1999 u40 40),Z2681⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3658,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1233,(R u105 Z2209 105),Z2830⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3130 u57 57),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z644 u9 9),Z3849,(R Z644 u9 9),(R Z644 u9 9)⟩,(R Z1737 u33 33),Z2375⟩,⟨⟨Z187,Z3325,Z187,Z187⟩,(R Z824 u96 96),Z1886,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z291,Z3495,Z291,Z291⟩,(R Z1068 u17 17),(R Z2027 u104 104),(R u113 Z2725 113)⟩,⟨⟨(R Z405 u104 104),Z3684,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z2240,(R (R (R Z2887 u104 104) u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3185,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z696 u30 30),Z3871,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1771,Z2397⟩,⟨⟨(R u1 Z212 1),Z3359,(R u1 Z212 1),(R u1 Z212 1)⟩,Z922,Z1934,Z2575⟩,⟨⟨Z309,Z3534,Z309,Z309⟩,(R (R Z1121 u24 24) u30 30),(R u41 Z2124 41),Z2752⟩,⟨⟨Z501,Z3752,Z501,Z501⟩,(R (R Z1392 u92 92) u95 95),Z2263,Z2986⟩⟩,⟨⟨⟨Z141,Z3245,Z141,Z141⟩,⟨Z719,Z3893,Z719,Z719⟩,(R Z1813 u97 97),(R Z2429 u109 109)⟩,⟨⟨Z250,Z3412,Z250,Z250⟩,Z969,(R (R Z1973 u104 104) u118 118),(R u113 Z2617 113)⟩,⟨⟨Z336,Z3611,Z336,Z336⟩,(R Z1171 u24 24),(R u41 Z2171 41),Z2804⟩,⟨⟨Z555,Z3773,Z555,Z555⟩,(R u94 (R u89 Z1478 89) 94),(R u41 Z2288 41),Z3030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3100 u92 92) u116 116),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z613,Z3826,Z613,Z613⟩,(R u32 (R u31 Z1561 31) 32),Z2348⟩,⟨⟨Z175,(R Z3312 u96 96),Z175,Z175⟩,(R Z775 u95 95),Z1859,(R Z2483 u104 104)⟩,⟨⟨Z276,Z3451,Z276,Z276⟩,(R (R Z1039 u92 92) u116 116),Z2014,(R u49 Z2688 49)⟩,⟨⟨Z381,Z3666,Z381,Z381⟩,Z1240,Z2221,Z2834⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3140,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z658,Z3855,Z658,Z658⟩,Z1752,(R Z2380 u109 109)⟩,⟨⟨Z191,Z3331,Z191,Z191⟩,(R Z829 u96 96),Z1901,(R u49 Z2525 49)⟩,⟨⟨Z295,Z3503,Z295,Z295⟩,Z1078,(R u41 Z2086 41),Z2737⟩,⟨⟨Z472,Z3699,Z472,Z472⟩,(R u28 (R u25 Z1292 25) 28),Z2245,(R (R Z2891 u104 104) u116 116)⟩⟩,⟨⟨⟨Z113,(R u94 Z3197 94),Z113,Z113⟩,⟨(R u94 Z703 94),Z3875,(R u94 Z703 94),(R u94 Z703 94)⟩,Z1775,Z2405⟩,⟨⟨(R u65 Z225 65),Z3378,(R u65 Z225 65),(R u65 Z225 65)⟩,Z928,(R Z1945 u40 40),(R u49 Z2579 49)⟩,⟨⟨Z319,Z3555,Z319,Z319⟩,Z1127,(R u105 Z2144 105),Z2787⟩,⟨⟨Z512,Z3756,Z512,Z512⟩,(R u32 (R u28 Z1411 28) 32),Z2267,Z2990⟩⟩,⟨⟨⟨Z150,Z3258,Z150,Z150⟩,⟨(R u31 Z738 31),Z3901,(R u31 Z738 31),(R u31 Z738 31)⟩,Z1818,Z2435⟩,⟨⟨Z257,Z3418,Z257,Z257⟩,(R Z983 u81 81),Z1977,Z2635⟩,⟨⟨Z343,Z3637,Z343,Z343⟩,Z1186,(R u41 Z2181 41),Z2815⟩,⟨⟨(R Z564 u73 73),Z3792,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1492 89),(R u41 Z2295 41),Z3034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z3104 u92 92) u116 116),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z617 u92 92),Z3830,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u31 Z1569 31),Z2367⟩,⟨⟨Z179,Z3317,Z179,Z179⟩,Z807,(R Z1868 u116 116),(R Z2487 u104 104)⟩,⟨⟨Z283,Z3456,Z283,Z283⟩,Z1044,Z2018,(R u49 Z2698 49)⟩,⟨⟨Z390,Z3672,Z390,Z390⟩,(R Z1249 u96 96),Z2230,Z2841⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3158,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z671,Z3861,Z671,Z671⟩,Z1756,Z2386⟩,⟨⟨(R u1 Z195 1),Z3337,(R u1 Z195 1),(R u1 Z195 1)⟩,Z896,(R (R Z1922 u97 97) u109 109),(R u49 Z2529 49)⟩,⟨⟨Z300,Z3521,Z300,Z300⟩,(R Z1093 u81 81),(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),Z2744⟩,⟨⟨(R Z481 u9 9),Z3706,(R Z481 u9 9),(R Z481 u9 9)⟩,(R u94 (R u89 Z1319 89) 94),Z2255,Z2958⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3211,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z707 94),Z3879,(R u94 Z707 94),(R u94 Z707 94)⟩,Z1797,Z2415⟩,⟨⟨(R u65 Z232 65),Z3388,(R u65 Z232 65),(R u65 Z232 65)⟩,Z936,Z1949,(R u49 Z2589 49)⟩,⟨⟨Z328,Z3561,Z328,Z328⟩,(R u94 Z1138 94),(R u105 Z2148 105),Z2792⟩,⟨⟨(R (R Z536 u9 9) u27 27),Z3761,(R (R Z536 u9 9) u27 27),(R (R Z536 u9 9) u27 27)⟩,(R u28 (R Z1418 u27 27) 28),Z2271,(R Z2997 u121 121)⟩⟩,⟨⟨⟨Z154,(R Z3262 u95 95),Z154,Z154⟩,⟨(R u31 Z744 31),Z3908,(R u31 Z744 31),(R u31 Z744 31)⟩,Z1832,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z261,Z3428,Z261,Z261⟩,(R u28 Z997 28),Z1991,Z2641⟩,⟨⟨Z347,Z3644,Z347,Z347⟩,(R Z1196 u95 95),(R u41 Z2185 41),Z2819⟩,⟨⟨Z574,Z3800,Z574,Z574⟩,(R u94 Z1543 94),Z2333,Z3044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3066,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u28 Z585 28),Z3814,(R u28 Z585 28),(R u28 Z585 28)⟩,(R (R u94 Z1548 94) u96 96),Z2341⟩,⟨⟨Z160,Z3295,Z160,Z160⟩,⟨Z761,Z3915,Z761,Z761⟩,(R Z1840 u40 40),Z2465⟩,⟨⟨Z266,Z3439,Z266,Z266⟩,(R u28 Z1009 28),Z1996,Z2648⟩,⟨⟨Z353,Z3653,Z353,Z353⟩,Z1228,(R u105 Z2200 105),Z2827⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3113,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z627,Z3845,Z627,Z627⟩,Z1724,Z2372⟩,⟨⟨Z184,Z3322,Z184,Z184⟩,Z816,Z1874,(R u113 Z2506 113)⟩,⟨⟨Z288,Z3488,Z288,Z288⟩,Z1056,(R Z2024 u104 104),(R u113 Z2719 113)⟩,⟨⟨(R Z402 u104 104),Z3680,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u89 Z1272 89),Z2236,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3182 u30 30) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z693 u16 16),Z3868,(R Z693 u16 16),(R Z693 u16 16)⟩,(R Z1763 u97 97),Z2391⟩,⟨⟨(R u1 Z206 1),Z3349,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z908 u17 17),Z1931,(R u113 Z2557 113)⟩,⟨⟨Z306,Z3530,Z306,Z306⟩,(R Z1118 u24 24),(R u41 Z2121 41),Z2749⟩,⟨⟨Z498,Z3732,Z498,Z498⟩,(R u89 Z1381 89),Z2260,Z2983⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3232 u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z714 94),Z3884,(R u94 Z714 94),(R u94 Z714 94)⟩,Z1808,Z2426⟩,⟨⟨Z244,Z3395,Z244,Z244⟩,(R (R Z962 u17 17) u27 27),Z1968,(R u113 Z2614 113)⟩,⟨⟨Z333,Z3587,Z333,Z333⟩,(R u31 Z1163 31),(R u105 Z2153 105),Z2797⟩,⟨⟨Z546,Z3767,Z546,Z546⟩,(R u25 Z1464 25),(R u41 Z2282 41),(R (R Z3021 u27 27) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3073 u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z604,Z3823,Z604,Z604⟩,(R u32 (R u31 Z1555 31) 32),Z2345⟩,⟨⟨Z172,Z3302,Z172,Z172⟩,Z772,Z1846,Z2474⟩,⟨⟨Z272,Z3446,Z272,Z272⟩,Z1021,(R Z2000 u40 40),(R u49 Z2682 49)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3660,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,Z1234,(R u105 Z2210 105),Z2831⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3131 u57 57),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z646,Z3850,Z646,Z646⟩,Z1749,(R Z2376 u109 109)⟩,⟨⟨Z188,Z3326,Z188,Z188⟩,(R Z826 u96 96),(R Z1896 u33 33),Z2522⟩,⟨⟨Z292,Z3496,Z292,Z292⟩,Z1070,(R Z2028 u104 104),(R u113 Z2726 113)⟩,⟨⟨Z459,Z3686,Z459,Z459⟩,Z1288,Z2241,(R (R Z2888 u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u94 Z3188 94),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z3872,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1772,Z2399⟩,⟨⟨(R u1 Z213 1),Z3363,(R u1 Z213 1),(R u1 Z213 1)⟩,Z923,Z1941,(R u49 Z2576 49)⟩,⟨⟨Z310,Z3536,Z310,Z310⟩,(R u94 Z1123 94),(R u41 Z2125 41),Z2753⟩,⟨⟨Z503,Z3753,Z503,Z503⟩,(R u32 (R u28 Z1405 28) 32),Z2264,Z2987⟩⟩,⟨⟨⟨Z146,Z3248,Z146,Z146⟩,⟨Z724,Z3896,Z724,Z724⟩,(R Z1814 u97 97),(R Z2430 u109 109)⟩,⟨⟨Z251,Z3413,Z251,Z251⟩,Z970,(R (R Z1974 u104 104) u118 118),(R Z2626 u116 116)⟩,⟨⟨Z340,Z3613,Z340,Z340⟩,Z1175,(R u41 Z2172 41),Z2806⟩,⟨⟨Z556,Z3774,Z556,Z556⟩,(R u94 (R u89 Z1479 89) 94),(R u41 Z2289 41),Z3031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3101 u92 92),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z614 u92 92),Z3827,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u32 (R u31 Z1562 31) 32),Z2349⟩,⟨⟨Z176,(R Z3313 u96 96),Z176,Z176⟩,(R Z776 u95 95),(R (R Z1865 u104 104) u116 116),Z2484⟩,⟨⟨Z277,Z3452,Z277,Z277⟩,(R (R Z1040 u92 92) u116 116),Z2015,(R u49 Z2692 49)⟩,⟨⟨Z382,Z3668,Z382,Z382⟩,Z1243,Z2223,Z2835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3146,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z666 u73 73) u109 109),Z3856,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,Z1753,Z2382⟩,⟨⟨Z192,Z3332,Z192,Z192⟩,Z883,Z1907,(R u49 Z2526 49)⟩,⟨⟨Z297,Z3505,Z297,Z297⟩,Z1082,(R u41 Z2090 41),Z2738⟩,⟨⟨Z476,Z3701,Z476,Z476⟩,(R u25 Z1296 25),Z2246,(R (R (R Z2892 u104 104) u116 116) u118 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u94 Z3200 94),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z704,Z3876,Z704,Z704⟩,(R Z1789 u33 33),Z2408⟩,⟨⟨(R u65 Z226 65),Z3380,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z930 u81 81),(R Z1946 u40 40),(R u49 Z2586 49)⟩,⟨⟨Z320,Z3557,Z320,Z320⟩,(R u94 Z1129 94),(R u105 Z2145 105),Z2789⟩,⟨⟨Z519,Z3758,Z519,Z519⟩,(R u32 (R u28 Z1412 28) 32),Z2268,Z2991⟩⟩,⟨⟨⟨Z151,(R Z3259 u95 95),Z151,Z151⟩,⟨Z739,Z3902,Z739,Z739⟩,Z1820,Z2436⟩,⟨⟨Z258,Z3420,Z258,Z258⟩,(R Z986 u81 81),Z1988,Z2636⟩,⟨⟨Z344,Z3639,Z344,Z344⟩,Z1187,(R u41 Z2182 41),Z2816⟩,⟨⟨Z565,Z3793,Z565,Z565⟩,(R u94 Z1534 94),Z2329,Z3035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3105,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z618,Z3831,Z618,Z618⟩,(R u31 Z1573 31),Z2368⟩,⟨⟨Z180,Z3318,Z180,Z180⟩,Z808,(R (R Z1869 u104 104) u116 116),(R u49 Z2490 49)⟩,⟨⟨Z284,Z3458,Z284,Z284⟩,Z1045,Z2019,(R u49 Z2699 49)⟩,⟨⟨Z391,Z3674,Z391,Z391⟩,(R Z1251 u96 96),Z2231,(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨⟨Z87,Z3166,Z87,Z87⟩,⟨Z676,Z3862,Z676,Z676⟩,Z1757,Z2387⟩,⟨⟨(R u1 Z199 1),Z3339,(R u1 Z199 1),(R u1 Z199 1)⟩,Z900,(R (R Z1923 u97 97) u109 109),(R u49 Z2530 49)⟩,⟨⟨Z302,Z3522,Z302,Z302⟩,(R Z1094 u81 81),Z2117,Z2745⟩,⟨⟨(R Z483 u9 9),Z3716,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u94 (R u89 Z1320 89) 94),Z2256,Z2959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3225,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z708,Z3880,Z708,Z708⟩,Z1798,Z2416⟩,⟨⟨(R u65 Z233 65),Z3390,(R u65 Z233 65),(R u65 Z233 65)⟩,Z942,(R Z1950 u40 40),(R u49 Z2591 49)⟩,⟨⟨Z329,Z3581,Z329,Z329⟩,(R Z1144 u118 118),(R u105 Z2149 105),Z2793⟩,⟨⟨(R (R Z538 u9 9) u27 27),Z3762,(R (R Z538 u9 9) u27 27),(R (R Z538 u9 9) u27 27)⟩,Z1447,Z2272,Z2999⟩⟩,⟨⟨⟨Z156,(R Z3263 u95 95),Z156,Z156⟩,⟨(R Z746 u16 16),Z3909,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1833,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z262,Z3430,Z262,Z262⟩,Z999,Z1992,Z2642⟩,⟨⟨Z348,Z3647,Z348,Z348⟩,Z1197,Z2195,Z2820⟩,⟨⟨(R u28 Z575 28),Z3801,(R u28 Z575 28),(R u28 Z575 28)⟩,(R u94 Z1544 94),Z2337,(R Z3046 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u28 Z3067 28),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z587 u16 16),Z3820,(R Z587 u16 16),(R Z587 u16 16)⟩,(R (R u94 Z1549 94) u96 96),Z2342⟩,⟨⟨Z161,Z3296,Z161,Z161⟩,⟨Z763,Z3916,Z763,Z763⟩,(R Z1841 u40 40),Z2467⟩,⟨⟨Z267,Z3441,Z267,Z267⟩,(R Z1012 u24 24),Z1997,Z2650⟩,⟨⟨Z354,Z3654,Z354,Z354⟩,Z1230,(R u105 Z2207 105),Z2828⟩⟩,⟨⟨⟨Z61,Z3114,Z61,Z61⟩,⟨(R Z641 u9 9),Z3847,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1725,Z2373⟩,⟨⟨Z185,Z3323,Z185,Z185⟩,Z818,Z1875,(R u113 Z2507 113)⟩,⟨⟨Z289,Z3491,Z289,Z289⟩,(R Z1063 u17 17),(R Z2025 u104 104),(R u113 Z2720 113)⟩,⟨⟨(R Z403 u104 104),Z3682,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u89 Z1273 89),Z2237,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3183 u30 30),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z694 u16 16) u30 30),Z3869,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,Z1765,Z2392⟩,⟨⟨(R u1 Z207 1),Z3351,(R u1 Z207 1),(R u1 Z207 1)⟩,Z920,Z1932,(R u113 Z2558 113)⟩,⟨⟨Z307,Z3531,Z307,Z307⟩,(R (R Z1119 u24 24) u30 30),(R u41 Z2122 41),Z2750⟩,⟨⟨Z499,Z3745,Z499,Z499⟩,(R u89 Z1382 89),Z2261,Z2984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3242,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z715,Z3885,Z715,Z715⟩,Z1809,Z2427⟩,⟨⟨Z247,Z3397,Z247,Z247⟩,Z967,(R (R Z1971 u104 104) u118 118),(R u113 Z2615 113)⟩,⟨⟨Z334,Z3608,Z334,Z334⟩,(R u31 Z1165 31),Z2169,Z2801⟩,⟨⟨Z547,Z3769,Z547,Z547⟩,(R u25 Z1465 25),(R u41 Z2283 41),(R (R Z3023 u27 27) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3090,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z606,Z3824,Z606,Z606⟩,(R u32 (R u31 Z1556 31) 32),Z2346⟩,⟨⟨Z173,Z3304,Z173,Z173⟩,(R Z773 u95 95),Z1848,Z2477⟩,⟨⟨Z273,Z3447,Z273,Z273⟩,(R Z1036 u92 92),(R Z2001 u40 40),(R u49 Z2686 49)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3661,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1237,(R u105 Z2211 105),Z2832⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3133,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z647,Z3852,Z647,Z647⟩,Z1750,(R Z2377 u109 109)⟩,⟨⟨Z189,Z3327,Z189,Z189⟩,(R Z827 u96 96),(R Z1897 u33 33),(R u49 Z2523 49)⟩,⟨⟨Z293,Z3498,Z293,Z293⟩,Z1071,Z2029,(R Z2731 u118 118)⟩,⟨⟨Z470,Z3688,Z470,Z470⟩,(R u28 (R u25 Z1290 25) 28),Z2242,(R (R (R Z2889 u104 104) u116 116) u118 118)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 Z3191 94),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 Z700 94),Z3873,(R u94 Z700 94),(R u94 Z700 94)⟩,Z1773,Z2400⟩,⟨⟨Z218,Z3372,Z218,Z218⟩,Z924,Z1943,(R u49 Z2577 49)⟩,⟨⟨Z316,Z3543,Z316,Z316⟩,Z1124,(R u41 Z2126 41),Z2754⟩,⟨⟨(R Z508 u73 73),Z3754,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u32 (R u28 Z1406 28) 32),Z2265,Z2988⟩⟩,⟨⟨⟨Z147,Z3251,Z147,Z147⟩,⟨Z735,Z3897,Z735,Z735⟩,(R Z1815 u97 97),(R Z2431 u109 109)⟩,⟨⟨Z255,Z3415,Z255,Z255⟩,Z971,(R Z1975 u118 118),Z2633⟩,⟨⟨Z341,Z3620,Z341,Z341⟩,Z1180,(R u41 Z2173 41),Z2807⟩,⟨⟨Z557,Z3784,Z557,Z557⟩,(R u94 (R u89 Z1480 89) 94),(R u41 Z2293 41),Z3032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3102 u92 92) u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z615 u92 92),Z3828,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u32 (R u31 Z1563 31) 32),Z2354⟩,⟨⟨Z177,(R Z3314 u96 96),Z177,Z177⟩,Z804,(R Z1866 u104 104),(R Z2485 u104 104)⟩,⟨⟨Z281,Z3454,Z281,Z281⟩,(R (R Z1041 u92 92) u116 116),Z2016,(R u49 Z2693 49)⟩,⟨⟨Z384,Z3670,Z384,Z384⟩,Z1246,Z2228,Z2839⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3156 u109 109) u121 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z669 u73 73) u109 109),Z3857,(R (R Z669 u73 73) u109 109),(R (R Z669 u73 73) u109 109)⟩,Z1754,Z2384⟩,⟨⟨Z193,Z3333,Z193,Z193⟩,Z894,Z1913,(R u49 Z2527 49)⟩,⟨⟨Z298,Z3510,Z298,Z298⟩,Z1083,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),Z2742⟩,⟨⟨Z478,Z3703,Z478,Z478⟩,(R u25 Z1297 25),Z2247,Z2946⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u94 Z3203 94),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 Z705 94),Z3877,(R u94 Z705 94),(R u94 Z705 94)⟩,(R Z1791 u33 33),Z2413⟩,⟨⟨(R u65 Z227 65),Z3384,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z933 u81 81),(R Z1947 u40 40),(R u49 Z2587 49)⟩,⟨⟨Z321,Z3559,Z321,Z321⟩,(R u94 Z1132 94),(R u105 Z2146 105),Z2790⟩,⟨⟨(R (R Z533 u9 9) u27 27),Z3759,(R (R Z533 u9 9) u27 27),(R (R Z533 u9 9) u27 27)⟩,(R u32 (R u28 Z1413 28) 32),Z2269,(R Z2994 u121 121)⟩⟩,⟨⟨⟨Z152,(R Z3260 u95 95),Z152,Z152⟩,⟨(R u31 Z740 31),Z3903,(R u31 Z740 31),(R u31 Z740 31)⟩,Z1822,(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z259,Z3424,Z259,Z259⟩,(R Z988 u81 81),Z1989,Z2639⟩,⟨⟨Z345,Z3641,Z345,Z345⟩,Z1193,(R u41 Z2183 41),Z2817⟩,⟨⟨(R u28 Z568 28),Z3794,(R u28 Z568 28),(R u28 Z568 28)⟩,(R u94 Z1535 94),Z2331,Z3042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3107,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z620,Z3832,Z620,Z620⟩,(R u31 (R Z1579 u27 27) 31),Z2369⟩,⟨⟨Z181,Z3319,Z181,Z181⟩,Z810,(R (R Z1870 u104 104) u116 116),(R u49 Z2491 49)⟩,⟨⟨Z285,Z3460,Z285,Z285⟩,Z1046,Z2020,(R u49 Z2700 49)⟩,⟨⟨Z393,Z3675,Z393,Z393⟩,(R Z1253 u96 96),Z2232,(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨⟨Z88,(R Z3179 u64 64),Z88,Z88⟩,⟨Z680,Z3864,Z680,Z680⟩,(R Z1760 u97 97),Z2388⟩,⟨⟨(R u1 Z200 1),Z3340,(R u1 Z200 1),(R u1 Z200 1)⟩,Z901,Z1924,(R u49 Z2531 49)⟩,⟨⟨Z303,Z3524,Z303,Z303⟩,Z1095,(R u41 Z2118 41),Z2746⟩,⟨⟨(R Z484 u9 9),Z3719,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u94 (R u89 Z1321 89) 94),Z2257,Z2965⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u31 Z3226 31),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u94 Z709 94),Z3881,(R u94 Z709 94),(R u94 Z709 94)⟩,Z1799,Z2417⟩,⟨⟨(R u65 Z237 65),Z3392,(R u65 Z237 65),(R u65 Z237 65)⟩,Z946,Z1955,Z2600⟩,⟨⟨Z330,Z3582,Z330,Z330⟩,Z1148,(R u105 Z2150 105),Z2794⟩,⟨⟨Z543,Z3763,Z543,Z543⟩,(R u31 (R u25 Z1458 25) 31),Z2273,Z3004⟩⟩,⟨⟨⟨Z157,Z3291,Z157,Z157⟩,⟨Z754,Z3910,Z754,Z754⟩,Z1834,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z263,Z3433,Z263,Z263⟩,(R u28 Z1003 28),Z1993,Z2645⟩,⟨⟨Z349,Z3649,Z349,Z349⟩,(R Z1198 u95 95),(R u105 Z2197 105),Z2821⟩,⟨⟨(R u28 Z579 28),Z3803,(R u28 Z579 28),(R u28 Z579 28)⟩,(R u94 Z1545 94),Z2338,(R Z3049 u121 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700508 ok700508)

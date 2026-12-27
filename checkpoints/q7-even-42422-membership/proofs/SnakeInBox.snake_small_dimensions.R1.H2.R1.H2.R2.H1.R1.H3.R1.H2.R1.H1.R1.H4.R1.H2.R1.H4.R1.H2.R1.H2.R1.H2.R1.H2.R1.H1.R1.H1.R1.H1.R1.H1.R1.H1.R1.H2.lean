import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s700049 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 876647) (lf 90117) (lf 90117)) (node (lf 963870386017198214) (lf 3277079) (lf 963870386017198214) (lf 963870386017198214)) (lf 132503030833321) (lf 120410282221707)) (node (node (lf 22541666230281) (lf 16980517099) (lf 22541666230281) (lf 22541666230281)) (node (lf 121508719730843) (lf 3350935) (lf 121508719730843) (lf 121508719730843)) (lf 31339772715033) (lf 8781650092566125297806)) (node (node (lf 42333143932933) (lf 68727329300533) (lf 42333143932933) (lf 42333143932933)) (node (lf 56628003282983) (lf 3424615) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 16577667287)) (node (node (lf 7600842263877932630150) (lf 1126035162746568894) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 164929764409380) (lf 47834058006599) (lf 16846119067))) (node (node (node (lf 4630683653) (lf 1876133) (lf 4630683653) (lf 4630683653)) (node (lf 101715094462613) (lf 3490077) (lf 101715094462613) (lf 101715094462613)) (lf 168229171806260) (lf 14027432139)) (node (node (lf 92919001325701) (lf 1135039063198040268) (lf 92919001325701) (lf 92919001325701)) (node (lf 34636696838159) (lf 3408201) (lf 34636696838159) (lf 34636696838159)) (lf 136902151184567) (lf 123709085556881)) (node (node (lf 95118293082253) (lf 1684411688424226870) (lf 95118293082253) (lf 95118293082253)) (node (lf 31338833174565) (lf 3539313) (lf 31338833174565) (lf 31338833174565)) (lf 11732412989545260630046) (lf 53332287332425)) (node (node (lf 792713258540826760) (lf 16712081601) (lf 792713258540826760) (lf 792713258540826760)) (lf 11611185293) (lf 118210990497927) (lf 9298167940976811344076))) (node (node (node (lf 2617319431) (lf 1108016365720617126) (lf 2617319431) (lf 2617319431)) (node (lf 50029859676187) (lf 3424553) (lf 50029859676187) (lf 50029859676187)) (lf 12685058213) (lf 8117504253868195217548)) (node (node (lf 1812062219) (lf 132507192090831) (lf 1812062219) (lf 1812062219)) (node (lf 999886538786652302) (lf 3539279) (lf 999886538786652302) (lf 999886538786652302)) (lf 9150449853405433594008) (lf 14631485652)) (node (node (lf 17043571204103) (lf 13872496543863466164280) (lf 17043571204103) (lf 17043571204103)) (node (lf 101716705222823) (lf 3539321) (lf 101716705222823) (lf 101716705222823)) (lf 12819226783) (lf 136903762043033)) (node (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (lf 11142328850567594819598) (lf 12101532535098123534404) (lf 123710025195679))) (node (node (node (lf 13355901063) (lf 66527500509225) (lf 13355901063) (lf 13355901063)) (node (lf 981871590655615114) (lf 3506479) (lf 981871590655615114) (lf 981871590655615114)) (lf 7986405399) (lf 114912858300559)) (node (node (lf 13624500363) (lf 202317723713640) (lf 13624500363) (lf 13624500363)) (node (lf 10773348927599370608644) (lf 3318163) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16845856939) (lf 14295802005)) (node (node (lf 113809185431691) (lf 2072701) (lf 113809185431691) (lf 113809185431691)) (node (lf 10994736881380184383498) (lf 1245208) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 42336097181701) (lf 6376087627)) (node (node (lf 47830433718279) (lf 3326221) (lf 47830433718279) (lf 47830433718279)) (lf 8781505959783715651750) (lf 972891882211819656) (lf 193520556818520)))) (node (node (node (node (lf 1138821) (lf 1925351) (lf 1138821) (lf 1138821)) (node (lf 48929945346069) (lf 3473689) (lf 48929945346069) (lf 48929945346069)) (lf 106114751733905) (lf 1053962173398221003)) (node (node (lf 79790579942186610048679940) (lf 16980467885) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 990878240020267148) (lf 3473729) (lf 990878240020267148) (lf 990878240020267148)) (lf 35737953542169) (lf 123709085573325)) (node (node (lf 81000833945388945089052676) (lf 136905641205973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912192706764806) (lf 3391851) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 9298010295745849426076) (lf 14967038103)) (node (node (lf 1224988445433233416) (lf 2072769) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 164929764360204) (lf 47833655336967) (lf 139103053766861))) (node (node (node (lf 11074084997) (lf 7449944167) (lf 11074084997) (lf 11074084997)) (node (lf 119309428007063) (lf 3473695) (lf 119309428007063) (lf 119309428007063)) (lf 12483739828) (lf 14832738507)) (node (node (lf 110511187435657) (lf 1135039062795190444) (lf 110511187435657) (lf 110511187435657)) (node (lf 10551816850382935736334) (lf 3539273) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115288703145) (lf 132506252353681)) (node (node (lf 112710479093893) (lf 136905775440087) (lf 112710479093893) (lf 112710479093893)) (node (lf 31338833158153) (lf 3342709) (lf 31338833158153) (lf 31338833158153)) (lf 106115691372719) (lf 48933972287513)) (node (node (lf 936845489248256136) (lf 3162371) (lf 936845489248256136) (lf 936845489248256136)) (lf 61026049810471) (lf 127007486173319) (lf 1826911))) (node (node (node (lf 4764852231) (lf 66527500755017) (lf 4764852231) (lf 4764852231)) (node (lf 10404369013426366930954) (lf 3244331) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 16443154597) (lf 61029271330891)) (node (node (lf 5033385995) (lf 132507192058031) (lf 5033385995) (lf 5033385995)) (node (lf 8191210140077751713934) (lf 3277139) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8254906427) (lf 5973385237)) (node (node (lf 43432789811215) (lf 16712130745) (lf 43432789811215) (lf 43432789811215)) (node (lf 6789194545579406164104) (lf 3244411) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 175926223028280) (lf 136903762026697)) (node (node (lf 117108257235077) (lf 3547567) (lf 117108257235077) (lf 117108257235077)) (lf 105015240155303) (lf 12101532535098123517960) (lf 15101321423))) (node (node (node (lf 13745036271623) (lf 7449960523) (lf 13745036271623) (lf 13745036271623)) (node (lf 1286173) (lf 3227955) (lf 1286173) (lf 1286173)) (lf 12416639127) (lf 131405666967695)) (node (node (lf 24740152582155) (lf 202317723713640) (lf 24740152582155) (lf 24740152582155)) (node (lf 99517145063557) (lf 3473761) (lf 99517145063557) (lf 99517145063557)) (lf 106115557187741) (lf 6376071255)) (node (node (lf 96217938927759) (lf 25502392442) (lf 96217938927759) (lf 96217938927759)) (node (lf 129204361732267) (lf 1409068) (lf 129204361732267) (lf 129204361732267)) (lf 11953940565911115702276) (lf 6107521051)) (node (node (lf 10256777044238889312262) (lf 3408145) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 8781505959233624260750) (lf 58829174317131) (lf 193520556818520)))) (node (node (node (node (lf 872488965) (lf 7047258181) (lf 872488965) (lf 872488965)) (node (lf 48932092846101) (lf 3195163) (lf 48932092846101) (lf 48932092846101)) (lf 8855301943827497320616) (lf 1679437)) (node (node (lf 92918464454791) (lf 16175112365) (lf 92918464454791) (lf 92918464454791)) (node (lf 990895282651824268) (lf 3178821) (lf 990895282651824268) (lf 990895282651824268)) (lf 66524279119897) (lf 132505178595529)) (node (node (lf 95117487743115) (lf 1135043461982748884) (lf 95117487743115) (lf 95117487743115)) (node (lf 100616656707719) (lf 3309935) (lf 100616656707719) (lf 100616656707719)) (lf 35738356244511) (lf 9076798002144061472918)) (node (node (lf 149534722326536) (lf 1974497) (lf 149534722326536) (lf 149534722326536)) (lf 95119232770189) (lf 56630151012359) (lf 123709890928797))) (node (node (node (lf 13221601413) (lf 7449927719) (lf 13221601413) (lf 13221601413)) (node (lf 972861642219094152) (lf 3260709) (lf 972861642219094152) (lf 972861642219094152)) (lf 7852204085) (lf 114912724033677)) (node (node (lf 7379382255801213173892) (lf 62129856897103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10551960982613777367054) (lf 3342667) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 136901614280873) (lf 8855446076609772716176)) (node (node (lf 7527046280383705464964) (lf 1117028512710705334) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920724715757726105608) (lf 3277175) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953575599) (lf 66526963769369)) (node (node (lf 29139004497941) (lf 3227907) (lf 29139004497941) (lf 29139004497941)) (lf 34637770711055) (lf 1646665) (lf 53332690001951))) (node (node (node (lf 9597689991) (lf 62129454227529) (lf 9597689991) (lf 9597689991)) (node (lf 120407194837147) (lf 3375405) (lf 120407194837147) (lf 120407194837147)) (lf 3825655847) (lf 61029271330831)) (node (node (lf 10403029131) (lf 16040943823) (lf 10403029131) (lf 10403029131)) (node (lf 55528357437477) (lf 3211609) (lf 55528357437477) (lf 55528357437477)) (lf 12819341499) (lf 14832836821)) (node (node (lf 25840603750407) (lf 68727732002907) (lf 25840603750407) (lf 25840603750407)) (node (lf 828759099802173576) (lf 3391869) (lf 828759099802173576) (lf 828759099802173576)) (lf 12953575613) (lf 123709622395033)) (node (node (lf 954862087519273109) (lf 3178761) (lf 954862087519273109) (lf 954862087519273109)) (lf 131403519221903) (lf 114912455614601) (lf 122610245034143))) (node (node (node (lf 40133852209159) (lf 7181262891) (lf 40133852209159) (lf 40133852209159)) (node (lf 156132597514260) (lf 3522869) (lf 156132597514260) (lf 156132597514260)) (lf 12282290327) (lf 122609439694991)) (node (node (lf 42334217674763) (lf 16175194321) (lf 42334217674763) (lf 42334217674763)) (node (lf 125905692565637) (lf 3162467) (lf 125905692565637) (lf 125905692565637)) (lf 139100906021021) (lf 7986733143)) (node (node (lf 113810124955787) (lf 2056415) (lf 113810124955787) (lf 113810124955787)) (node (lf 129205167055019) (lf 1671244) (lf 129205167055019) (lf 129205167055019)) (lf 125908377215173) (lf 14832853195)) (node (node (lf 118208171548823) (lf 3522833) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 58829040082955) (lf 15101321425)))) (node (node (node (node (lf 1409392645) (lf 6778560549) (lf 1409392645) (lf 1409392645)) (node (lf 84628054252196339615170568) (lf 3326235) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8855301943827363070096) (lf 1495237412451287052)) (node (node (lf 110512261111943) (lf 16980418765) (lf 110512261111943) (lf 110512261111943)) (node (lf 52228882915351) (lf 3342661) (lf 52228882915351) (lf 52228882915351)) (lf 66524279021593) (lf 132505178595473)) (node (node (lf 112711552835723) (lf 66528440279127) (lf 112711552835723) (lf 112711552835723)) (node (lf 1035923583082487942) (lf 3441009) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 34638576082975) (lf 53332287348761)) (node (node (lf 114908697059465) (lf 16980582593) (lf 114908697059465) (lf 114908697059465)) (lf 11879686309) (lf 118211393167559) (lf 139103053717709))) (node (node (node (lf 7231862348606289805445) (lf 16040911015) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 972878684850651272) (lf 3211559) (lf 972878684850651272) (lf 972878684850651272)) (lf 11363716797751741415444) (lf 14832738501)) (node (node (lf 1006739467) (lf 61029808201775) (lf 1006739467) (lf 1006739467)) (node (lf 105014032031887) (lf 3539277) (lf 105014032031887) (lf 105014032031887)) (lf 136902151184537) (lf 185823505596500)) (node (node (lf 1171471) (lf 66528306077753) (lf 1171471) (lf 1171471)) (node (lf 10920940896786378424328) (lf 3424633) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 12819325087) (lf 136904298930391)) (node (node (lf 10182836931263069331460) (lf 3293443) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 11142112669538808283150) (lf 57730333745221) (lf 12913153249393756520526))) (node (node (node (lf 10134610055) (lf 57731139051561) (lf 10134610055) (lf 10134610055)) (node (lf 102815008776331) (lf 3506477) (lf 102815008776331) (lf 102815008776331)) (lf 4228309015) (lf 12322920488879339945998)) (node (node (lf 11476787339) (lf 16040911023) (lf 11476787339) (lf 11476787339)) (node (lf 55528357404677) (lf 3391835) (lf 55528357404677) (lf 55528357404677)) (lf 12819325099) (lf 14832804037)) (node (node (lf 81605370651179753903570950) (lf 16980598971) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 25841543503883) (lf 3506557) (lf 25841543503883) (lf 25841543503883)) (lf 869299194305118384) (lf 8265118743802991411352)) (node (node (lf 17044108140551) (lf 3490059) (lf 17044108140551) (lf 17044108140551)) (lf 105015105872015) (lf 972891882211819716) (lf 14967038111))) (node (node (node (lf 40133315338245) (lf 1925323) (lf 40133315338245) (lf 40133315338245)) (node (lf 86322065875085) (lf 3211583) (lf 86322065875085) (lf 86322065875085)) (lf 1515577) (lf 131405532684431)) (node (node (lf 24740957921293) (lf 68727597867109) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026919682631049348) (lf 3309923) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557073053) (lf 7986667543)) (node (node (lf 113811198697607) (lf 2023615) (lf 113811198697607) (lf 113811198697607)) (node (lf 1053944578930204810) (lf 2031736) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 117111747289221) (lf 16846151899)) (node (node (lf 100615985488007) (lf 3293461) (lf 100615985488007) (lf 100615985488007)) (lf 106114751783057) (lf 12175328519692063694858) (lf 15101272273))))) (node (node (node (node (node (lf 90119) (lf 194620672491620) (lf 90119) (lf 90119)) (node (lf 963870386419851398) (lf 3293463) (lf 963870386419851398) (lf 963870386419851398)) (lf 106114751766673) (lf 129207314800843)) (node (node (lf 40133852274697) (lf 16175161549) (lf 40133852274697) (lf 40133852274697)) (node (lf 103914386137229) (lf 3375425) (lf 103914386137229) (lf 103914386137229)) (lf 66524279136297) (lf 8781650092566125265038)) (node (node (lf 42334217674757) (lf 68727329169461) (lf 42334217674757) (lf 42334217674757)) (node (lf 56627600613383) (lf 3211625) (lf 56627600613383) (lf 56627600613383)) (lf 139100905906333) (lf 14564384919)) (node (node (lf 1187857) (lf 2072825) (lf 1187857) (lf 1187857)) (lf 1351104630041640972) (lf 56630151028807) (lf 9224371956933029609626))) (node (node (node (lf 4630814725) (lf 16443547813) (lf 4630814725) (lf 4630814725)) (node (lf 119307280507029) (lf 3522845) (lf 119307280507029) (lf 119307280507029)) (lf 1499317) (lf 121509793849541)) (node (node (lf 110511187370117) (lf 1135039063198040236) (lf 110511187370117) (lf 110511187370117)) (node (lf 52228882882575) (lf 3424585) (lf 52228882882575) (lf 52228882882575)) (lf 101717107875993) (lf 132505178579089)) (node (node (lf 112710479126669) (lf 16712130791) (lf 112710479126669) (lf 112710479126669)) (node (lf 22542605918217) (lf 3178869) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 66526963769429)) (node (node (lf 936828446616682632) (lf 16711950529) (lf 936828446616682632) (lf 936828446616682632)) (lf 6936768500368374268044) (lf 127007083520135) (lf 9298167940976811278492))) (node (node (node (lf 4764803079) (lf 66528037642343) (lf 4764803079) (lf 4764803079)) (node (lf 50031738740763) (lf 3457321) (lf 50031738740763) (lf 50031738740763)) (lf 12685058197) (lf 1695823)) (node (node (lf 2885804043) (lf 132507192090799) (lf 2885804043) (lf 2885804043)) (node (lf 999903581552459926) (lf 3162451) (lf 999903581552459926) (lf 999903581552459926)) (lf 1531963) (lf 1744981)) (node (node (lf 25839664226311) (lf 13872496543863466033208) (lf 25839664226311) (lf 25839664226311)) (node (lf 97318121824393) (lf 3162491) (lf 97318121824393) (lf 97318121824393)) (lf 1581121) (lf 123709622493385)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 91277957943849737030778894) (lf 12101532526851584983048) (lf 123710025162959))) (node (node (node (lf 13356032135) (lf 108807751456828358694338600) (lf 13356032135) (lf 13356032135)) (node (lf 981886983952629915) (lf 3522863) (lf 981886983952629915) (lf 981886983952629915)) (lf 93696104730989123407757334) (lf 131405666967751)) (node (node (lf 7453250302387237781643) (lf 202317723713640) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517413531813) (lf 3375457) (lf 99517413531813) (lf 99517413531813)) (lf 16845856923) (lf 16443416725)) (node (node (lf 87420906365063) (lf 208915598884980) (lf 87420906365063) (lf 87420906365063)) (node (lf 10994736881380318601226) (lf 1277980) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 55530505150469) (lf 8255168603)) (node (node (lf 30238650327047) (lf 3211535) (lf 30238650327047) (lf 30238650327047)) (lf 8781442908838841073806) (lf 972891882211803272) (lf 193520556818520)))) (node (node (node (node (lf 1138823) (lf 15705358564) (lf 1138823) (lf 1138823)) (node (lf 48932092846103) (lf 3490073) (lf 48932092846103) (lf 48932092846103)) (lf 132504104607913) (lf 1053955576194228362)) (node (node (lf 79791760605864921497911300) (lf 15772262573) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 990895282651873428) (lf 3506497) (lf 990895282651873428) (lf 990895282651873428)) (lf 66524816023605) (lf 132505178595533)) (node (node (lf 81000834017446539126980612) (lf 136905641205941) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617059377319) (lf 3211631) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 16577650887)) (node (node (lf 1224988445433233416) (lf 2040049) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 103915728511147) (lf 56629748359175) (lf 121510733389981))) (node (node (node (lf 13221568645) (lf 7986815079) (lf 13221568645) (lf 13221568645)) (node (lf 119307280490633) (lf 3490079) (lf 119307280490633) (lf 119307280490633)) (lf 1482805) (lf 121509793849485)) (node (node (lf 110512261177481) (lf 1957999) (lf 110512261177481) (lf 110512261177481)) (node (lf 10551960965571011592206) (lf 3244363) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 106115288703129) (lf 8855446076609906966728)) (node (node (lf 112711552835717) (lf 16577781975) (lf 112711552835717) (lf 112711552835717)) (node (lf 57728185999397) (lf 3211639) (lf 57728185999397) (lf 57728185999397)) (lf 106115691372703) (lf 66526426865689)) (node (node (lf 936845489248239752) (lf 3187075) (lf 936845489248239752) (lf 936845489248239752)) (lf 34637770743823) (lf 963883583378350214) (lf 53332690034767))) (node (node (node (lf 2617434119) (lf 66527500754985) (lf 2617434119) (lf 2617434119)) (node (lf 10404369013426501148682) (lf 3260715) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 9002857885867424645268) (lf 52232104534031)) (node (node (lf 5033517067) (lf 16175194319) (lf 5033517067) (lf 5033517067)) (node (lf 1351717) (lf 3293523) (lf 1351717) (lf 1351717)) (lf 3959775259) (lf 7852433477)) (node (node (lf 43433863553039) (lf 16711884985) (lf 43433863553039) (lf 43433863553039)) (node (lf 828759099802173604) (lf 3277179) (lf 828759099802173604) (lf 828759099802173604)) (lf 21475369022) (lf 119311307448473)) (node (node (lf 117110136316053) (lf 3358983) (lf 117110136316053) (lf 117110136316053)) (lf 97318524477583) (lf 114912455614661) (lf 123710025097375))) (node (node (node (lf 22541129293831) (lf 7449960491) (lf 22541129293831) (lf 22541129293831)) (node (lf 15944730714125) (lf 3277107) (lf 15944730714125) (lf 15944730714125)) (lf 16577405111) (lf 122609439695047)) (node (node (lf 42332338626571) (lf 24696987752) (lf 42332338626571) (lf 42332338626571)) (node (lf 125906229469349) (lf 3490145) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 5973401671)) (node (node (lf 113810124972175) (lf 25502392436) (lf 113810124972175) (lf 113810124972175)) (node (lf 102815948431499) (lf 1425454) (lf 102815948431499) (lf 102815948431499)) (lf 117111747322053) (lf 8255135771)) (node (node (lf 10256777044239291965446) (lf 3440913) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 97318524526761) (lf 43435877294091) (lf 23623114840)))) (node (node (node (node (lf 1409359877) (lf 7047258149) (lf 1409359877) (lf 1409359877)) (node (lf 48932092846089) (lf 3244315) (lf 48932092846089) (lf 48932092846089)) (lf 8855234388183685070992) (lf 42336231399437)) (node (node (lf 110510650499207) (lf 16980517069) (lf 110510650499207) (lf 110510650499207)) (node (lf 1302559) (lf 3227973) (lf 1302559) (lf 1302559)) (lf 35737953443865) (lf 114912858284177)) (node (node (lf 112709673787531) (lf 1135043461982748852) (lf 112709673787531) (lf 112709673787531)) (node (lf 127004935774343) (lf 3342703) (lf 127004935774343) (lf 127004935774343)) (lf 35738356211759) (lf 1777753)) (node (node (lf 97316511015053) (lf 1974465) (lf 97316511015053) (lf 97316511015053)) (lf 11611234469) (lf 12027736550504854519879) (lf 139103322218701))) (node (node (node (lf 11074183301) (lf 6912794663) (lf 11074183301) (lf 11074183301)) (node (lf 972878684850667668) (lf 3309861) (lf 972878684850667668) (lf 972878684850667668)) (lf 3557072917) (lf 14832771277)) (node (node (lf 7379454313395251101828) (lf 62129856897071) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 87421577519247) (lf 3391821) (lf 87421577519247) (lf 87421577519247)) (lf 136901614280857) (lf 712789)) (node (node (lf 7527046286980976582794) (lf 2039929) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10920940896786378440740) (lf 3309943) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 12953575583) (lf 66526426767385)) (node (node (lf 46731190542357) (lf 3252619) (lf 46731190542357) (lf 46731190542357)) (lf 61027123585063) (lf 48933166964805) (lf 53332689936415))) (node (node (node (lf 10134560903) (lf 62129454227497) (lf 10134560903) (lf 10134560903)) (node (lf 102814874558603) (lf 3391789) (lf 102814874558603) (lf 102814874558603)) (lf 3825655831) (lf 12322920488879339946054)) (node (node (lf 11476770955) (lf 16040943791) (lf 11476770955) (lf 11476770955)) (node (lf 29139809902597) (lf 3293529) (lf 29139809902597) (lf 29139809902597)) (lf 12685107371) (lf 14564368581)) (node (node (lf 43432789794823) (lf 68727732002875) (lf 43432789794823) (lf 43432789794823)) (node (lf 828759099802157192) (lf 3416479) (lf 828759099802157192) (lf 828759099802157192)) (lf 12953559225) (lf 136904298930329)) (node (node (lf 954862087250813060) (lf 3260681) (lf 954862087250813060) (lf 954862087250813060)) (lf 105015105904807) (lf 119310502125705) (lf 14967070879))) (node (node (node (lf 40134925950983) (lf 13355992209000575352874) (lf 40134925950983) (lf 40134925950983)) (node (lf 156132597514252) (lf 3522871) (lf 156132597514252) (lf 156132597514252)) (lf 16577388711) (lf 131405532717199)) (node (node (lf 15944059559941) (lf 1974481) (lf 15944059559941) (lf 15944059559941)) (node (lf 1026919682631073957) (lf 3195235) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 106115557138605) (lf 6376054807)) (node (node (lf 113811198697611) (lf 2056383) (lf 113811198697611) (lf 113811198697611)) (node (lf 129204361715851) (lf 1687630) (lf 129204361715851) (lf 129204361715851)) (lf 117111478853765) (lf 16846135515)) (node (node (lf 100615582834823) (lf 3178773) (lf 100615582834823) (lf 100615582834823)) (lf 106114751783081) (lf 50033081278475) (lf 123709890961617)))) (node (node (node (node (lf 2483134469) (lf 13134604255219358924836) (lf 2483134469) (lf 2483134469)) (node (lf 10330573028832560988168) (lf 3375389) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 450613) (lf 182524098199564)) (node (node (lf 84122371432581) (lf 16980418733) (lf 84122371432581) (lf 84122371432581)) (node (lf 34636696870927) (lf 3211591) (lf 34636696870927) (lf 34636696870927)) (lf 94300641405253634983526424) (lf 123709085556937)) (node (node (lf 86321394720901) (lf 66528440279095) (lf 86321394720901) (lf 86321394720901)) (node (lf 1035927981128999046) (lf 3457393) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 34638307647519) (lf 66526426882121)) (node (node (lf 114910844559503) (lf 16980517089) (lf 114910844559503) (lf 114910844559503)) (lf 12685025453) (lf 127007486189767) (lf 121510330736797))) (node (node (node (lf 1105927) (lf 16577781959) (lf 1105927) (lf 1105927)) (node (lf 1269787) (lf 3260711) (lf 1269787) (lf 1269787)) (lf 12685090997) (lf 121509793800333)) (node (node (lf 1812045835) (lf 13503521126143666995246) (lf 1812045835) (lf 1812045835)) (node (lf 105014031999119) (lf 3359055) (lf 105014031999119) (lf 105014031999119)) (lf 136901614182553) (lf 1761493)) (node (node (lf 17043571204107) (lf 66528305946681) (lf 17043571204107) (lf 17043571204107)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (lf 105015642808479) (lf 123709622509721)) (node (node (lf 10182981046451145187332) (lf 3318163) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 11142328850567594852390) (lf 48933166948361) (lf 12913148743045081579550))) (node (node (node (lf 11208351879) (lf 66528037642313) (lf 11208351879) (lf 11208351879)) (node (lf 120407194820747) (lf 3522861) (lf 120407194820747) (lf 120407194820747)) (lf 7986470967) (lf 12322920488879339913230)) (node (node (lf 13624270987) (lf 131407143362735) (lf 13624270987) (lf 13624270987)) (node (lf 10773132750418941878276) (lf 3244383) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 12819325083) (lf 16443482325)) (node (node (lf 81605370723245044522893318) (lf 16846250171) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 58827026571307) (lf 3539325) (lf 58827026571307) (lf 58827026571307)) (lf 1613893) (lf 9150593986187843240088)) (node (node (lf 30238650343447) (lf 3178765) (lf 30238650343447) (lf 30238650343447)) (lf 131404458746023) (lf 7969930299079227113608) (lf 14966972575))) (node (node (node (lf 22541666164741) (lf 1925291) (lf 22541666164741) (lf 22541666164741)) (node (lf 103914386186389) (lf 3244351) (lf 103914386186389) (lf 103914386186389)) (lf 35737953558569) (lf 8781650092566125297862)) (node (node (lf 42333143965709) (lf 68727597867093) (lf 42333143965709) (lf 42333143965709)) (node (lf 1368103) (lf 3342691) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 103367511432038939215052822)) (node (node (lf 113811198828687) (lf 1958111) (lf 113811198828687) (lf 113811198828687)) (node (lf 1053944579064422538) (lf 2064508) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125907840311429) (lf 14967070875)) (node (node (lf 118208171532423) (lf 3326229) (lf 118208171532423) (lf 118208171532423)) (lf 132503030849681) (lf 120410416455883) (lf 1013431976714764496))))) (node (node (node (node (node (lf 141837671120900) (lf 1892581) (lf 141837671120900) (lf 141837671120900)) (node (lf 1253401) (lf 3408153) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 120410416439435)) (node (node (lf 40134926016521) (lf 16175161517) (lf 40134926016521) (lf 40134926016521)) (node (lf 121508719730837) (lf 3408193) (lf 121508719730837) (lf 121508719730837)) (lf 66524279136281) (lf 8781650092016033906830)) (node (node (lf 42334217805837) (lf 13724918087123332661300) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239724199943) (lf 3309929) (lf 30239724199943) (lf 30239724199943)) (lf 9298023808194401697964) (lf 14967038151)) (node (node (lf 9346855575561) (lf 2072817) (lf 9346855575561) (lf 9346855575561)) (lf 164929764409356) (lf 43435608825863) (lf 123709890977997))) (node (node (node (lf 9463472261) (lf 15369543845) (lf 9463472261) (lf 9463472261)) (node (lf 101715094462601) (lf 3359007) (lf 101715094462601) (lf 101715094462601)) (lf 1532085) (lf 13758980293)) (node (node (lf 110512261111941) (lf 1135039063197843628) (lf 110512261111941) (lf 110512261111941)) (node (lf 52231030431767) (lf 3457353) (lf 52231030431767) (lf 52231030431767)) (lf 136901614297257) (lf 123709085524113)) (node (node (lf 112711552868493) (lf 16712130775) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727112241189) (lf 3277173) (lf 57727112241189) (lf 57727112241189)) (lf 106115691405471) (lf 53332287332377)) (node (node (lf 7674638247921714299016) (lf 16175079617) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1433647) (lf 127008023109831) (lf 9298154428528259072156))) (node (node (node (lf 1543626759) (lf 62129454243913) (lf 1543626759) (lf 1543626759)) (node (lf 10404224882845128286218) (lf 3506473) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 16443220149) (lf 52232104534087)) (node (node (lf 5033287691) (lf 16175194343) (lf 5033287691) (lf 5033287691)) (node (lf 999903581552459918) (lf 3195219) (lf 999903581552459918) (lf 999903581552459918)) (lf 4228341803) (lf 5973385285)) (node (node (lf 43431850270727) (lf 13872496543862660726840) (lf 43431850270727) (lf 43431850270727)) (node (lf 101716705222821) (lf 3187075) (lf 101716705222821) (lf 101716705222821)) (lf 175926223028280) (lf 136904298930389)) (node (node (lf 117108525703317) (lf 3482023) (lf 117108525703317) (lf 117108525703317)) (lf 97318524510375) (lf 99135754527523827993837576) (lf 15101321431))) (node (node (node (lf 7305658333200028598407) (lf 1925227) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 981886983818403978) (lf 3162419) (lf 981886983818403978) (lf 981886983818403978)) (lf 12819308727) (lf 114912858267791)) (node (node (lf 1155085) (lf 202317723713640) (lf 1155085) (lf 1155085)) (node (lf 95119098552453) (lf 3408225) (lf 95119098552453) (lf 95119098552453)) (lf 9224227824150619963546) (lf 9003002018649834291348)) (node (node (lf 96216999387271) (lf 208915598884980) (lf 96216999387271) (lf 96216999387271)) (node (lf 102816082665643) (lf 1294366) (lf 102816082665643) (lf 102816082665643)) (lf 11953868503918762827780) (lf 6376087579)) (node (node (lf 47830836371463) (lf 3244303) (lf 47830836371463) (lf 47830836371463)) (lf 8781505959783715651726) (lf 1663051) (lf 193520556818520)))) (node (node (node (node (lf 9262121092) (lf 1876069) (lf 9262121092) (lf 9262121092)) (node (lf 31337759285257) (lf 3522841) (lf 31337759285257) (lf 31337759285257)) (lf 132503030800529) (lf 1053962173263995018)) (node (node (lf 79791760605869319544422404) (lf 16980517093) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 990895282651873420) (lf 3522881) (lf 990895282651873420) (lf 990895282651873420)) (lf 31339638497305) (lf 114912858316945)) (node (node (lf 81000834017453136196747268) (lf 136905641074869) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96218610196615) (lf 3244399) (lf 96218610196615) (lf 96218610196615)) (lf 1564735) (lf 14430036119)) (node (node (lf 149534722342924) (lf 2040033) (lf 149534722342924) (lf 149534722342924)) (lf 11879686315) (lf 56630687948871) (lf 139103053766813))) (node (node (node (lf 10000375941) (lf 7047274567) (lf 10000375941) (lf 10000375941)) (node (lf 119309428007061) (lf 3522847) (lf 119309428007061) (lf 119309428007061)) (lf 3825639461) (lf 13758980237)) (node (node (lf 110512261243017) (lf 62129856929871) (lf 110512261243017) (lf 110512261243017)) (node (lf 10551960982613777399830) (lf 3260747) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 136902151184565) (lf 8855378520966094717072)) (node (node (lf 112711552966797) (lf 16577781943) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112224777) (lf 3228023) (lf 57727112224777) (lf 57727112224777)) (lf 12953575607) (lf 66526963769417)) (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (lf 61027123585067) (lf 1035945575462789254) (lf 53332690034719))) (node (node (node (lf 4765048839) (lf 57731273269289) (lf 4765048839) (lf 4765048839)) (node (lf 87421711769739) (lf 3309867) (lf 87421711769739) (lf 87421711769739)) (lf 1499191) (lf 61028197556239)) (node (node (lf 80396297311661228071944203) (lf 16175194287) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 29140078370853) (lf 3342675) (lf 29140078370853) (lf 29140078370853)) (lf 8254873643) (lf 5704818709)) (node (node (lf 43432789794827) (lf 1121531563521802424) (lf 43432789794827) (lf 43432789794827)) (node (lf 792726454291169416) (lf 3309947) (lf 792726454291169416) (lf 792726454291169416)) (lf 175926223028280) (lf 136903762026649)) (node (node (lf 99516339626117) (lf 3457287) (lf 99516339626117) (lf 99516339626117)) (lf 131403519221927) (lf 119310502125765) (lf 15101321375))) (node (node (node (lf 40133315338247) (lf 8255266891) (lf 40133315338247) (lf 40133315338247)) (node (lf 1279038238836817932) (lf 3309875) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12819292327) (lf 131405532717255)) (node (node (lf 24740957888523) (lf 1974511) (lf 24740957888523) (lf 24740957888523)) (node (lf 125905424130181) (lf 3514795) (lf 125905424130181) (lf 125905424130181)) (lf 103916399599773) (lf 5973401623)) (node (node (lf 113811198713999) (lf 2072797) (lf 113811198713999) (lf 113811198713999)) (node (lf 129205167038635) (lf 1572928) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 12765696389844702937114)) (node (node (lf 87421443301511) (lf 3457297) (lf 87421443301511) (lf 87421443301511)) (lf 106114751783085) (lf 58829979623499) (lf 15101321437)))) (node (node (node (node (lf 2483101701) (lf 7852564549) (lf 2483101701) (lf 2483101701)) (node (lf 10330573011789929414664) (lf 3277083) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8855301943827497320592) (lf 182524098199620)) (node (node (lf 92919001325703) (lf 16980517037) (lf 92919001325703) (lf 92919001325703)) (node (lf 17044242358287) (lf 3260741) (lf 17044242358287) (lf 17044242358287)) (lf 66524816023593) (lf 132506252353743)) (node (node (lf 95118293049483) (lf 1135041811574325428) (lf 95118293049483) (lf 95118293049483)) (node (lf 127005875364007) (lf 3375473) (lf 127005875364007) (lf 127005875364007)) (lf 35738356211743) (lf 53332287348809)) (node (node (lf 114908697059469) (lf 1843393) (lf 114908697059469) (lf 114908697059469)) (lf 12684992683) (lf 12027736550504451858438) (lf 123709890863261))) (node (node (node (lf 13221666949) (lf 108203214782563847118569510) (lf 13221666949) (lf 13221666949)) (node (lf 7969822186296669536392) (lf 3326245) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7852171301) (lf 121510062301325)) (node (node (lf 7379454317793297612932) (lf 62129856700463) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105014032031895) (lf 3457357) (lf 105014032031895) (lf 105014032031895)) (lf 106115288604825) (lf 745557)) (node (node (lf 7527046286980775231620) (lf 66528440393785) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10920940888539839889416) (lf 3342711) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 105015911243935) (lf 103972048106303450790821912)) (node (node (lf 46732801155093) (lf 3260675) (lf 46732801155093) (lf 46732801155093)) (lf 61026049777679) (lf 57729259987013) (lf 52232909873183))) (node (node (node (lf 11208302727) (lf 66527500738633) (lf 11208302727) (lf 11208302727)) (node (lf 120407060603019) (lf 3440941) (lf 120407060603019) (lf 120407060603019)) (lf 7986421815) (lf 12322848423038629232654)) (node (node (lf 13624254603) (lf 131407411798191) (lf 13624254603) (lf 13624254603)) (node (lf 29140078338053) (lf 3342681) (lf 29140078338053) (lf 29140078338053)) (lf 12685107355) (lf 16443449557)) (node (node (lf 43433863536647) (lf 68727731871803) (lf 43433863536647) (lf 43433863536647)) (node (lf 1400875) (lf 3441021) (lf 1400875) (lf 1400875)) (lf 12953559217) (lf 136903761928345)) (node (node (lf 954862087519248516) (lf 3293449) (lf 954862087519248516) (lf 954862087519248516)) (lf 96218744414351) (lf 119310502109321) (lf 14967038159))) (node (node (node (lf 13745036271621) (lf 1958123) (lf 13745036271621) (lf 13745036271621)) (node (lf 1279038238836817932) (lf 3178809) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 16577388695) (lf 131406606491847)) (node (node (lf 24740152582149) (lf 1974449) (lf 24740152582149) (lf 24740152582149)) (node (lf 1026915284316102788) (lf 3228003) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115557138589) (lf 7986667591)) (node (node (lf 96217938911367) (lf 2023663) (lf 96217938911367) (lf 96217938911367)) (node (lf 1053944579064430763) (lf 1835104) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571875973) (lf 14832853147)) (node (node (lf 118207768879239) (lf 3227925) (lf 118207768879239) (lf 118207768879239)) (lf 97318524493969) (lf 12175328519692063703115) (lf 15101305049)))) (node (node (node (node (lf 4630618117) (lf 2007269) (lf 4630618117) (lf 4630618117)) (node (lf 10330573028832560971784) (lf 3391773) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 483381) (lf 1495237412451287052)) (node (node (lf 92918464454789) (lf 15369609389) (lf 92918464454789) (lf 92918464454789)) (node (lf 52228882915343) (lf 3293511) (lf 52228882915343) (lf 52228882915343)) (lf 106115288719529) (lf 132505178579145)) (node (node (lf 95117487743109) (lf 66528440148023) (lf 95117487743109) (lf 95117487743109)) (node (lf 1035927981531652230) (lf 3482023) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 11732417495893935570990) (lf 48934106505241)) (node (node (lf 114908697043081) (lf 16980517057) (lf 114908697043081) (lf 114908697043081)) (lf 11879686285) (lf 113812943986823) (lf 139103053717661))) (node (node (node (lf 1006706695) (lf 16577781927) (lf 1006706695) (lf 1006706695)) (node (lf 17044376608779) (lf 3326247) (lf 17044376608779) (lf 17044376608779)) (lf 12416622757) (lf 13758931085)) (node (node (lf 2885787659) (lf 13503516619794991923246) (lf 2885787659) (lf 2885787659)) (node (lf 122606218043535) (lf 3457359) (lf 122606218043535) (lf 122606218043535)) (lf 7084382990303170461848) (lf 1794261)) (node (node (lf 25839664226315) (lf 66527500640313) (lf 25839664226315) (lf 25839664226315)) (node (lf 101716168335525) (lf 3473785) (lf 101716168335525) (lf 101716168335525)) (lf 12819292335) (lf 136903762043081)) (node (node (lf 10182981059645284720644) (lf 3326211) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 11142328842320922066958) (lf 57729259970569) (lf 123710025195727))) (node (node (node (lf 13355835527) (lf 66528037642281) (lf 13355835527) (lf 13355835527)) (node (lf 120409073901723) (lf 3359023) (lf 120409073901723) (lf 120409073901723)) (lf 3691307031) (lf 100949364644899552838074382)) (node (node (lf 11476885643) (lf 16040714415) (lf 11476885643) (lf 11476885643)) (node (lf 10773348923201055662084) (lf 3277151) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 16845889723) (lf 14832803989)) (node (node (lf 87420906365067) (lf 16846119099) (lf 87420906365067) (lf 87420906365067)) (node (lf 32438613270539) (lf 3383707) (lf 32438613270539) (lf 32438613270539)) (lf 46734412161093) (lf 9150562459341049888920)) (node (node (lf 47830836387863) (lf 3244301) (lf 47830836387863) (lf 47830836387863)) (lf 131403384938639) (lf 936859236700815496) (lf 8265145767599913156766))) (node (node (node (lf 40133852209157) (lf 16040943819) (lf 40133852209157) (lf 40133852209157)) (node (lf 121506572230805) (lf 3277119) (lf 121506572230805) (lf 121506572230805)) (lf 35737953558553) (lf 8191291231262545068174)) (node (node (lf 42334217707533) (lf 68727597867061) (lf 42334217707533) (lf 42334217707533)) (node (lf 30239724216359) (lf 3391845) (lf 30239724216359) (lf 30239724216359)) (lf 103915996946589) (lf 14967054551)) (node (node (lf 6420178585566483398790) (lf 1958079) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1417261) (lf 1026937276964839556) (lf 16846119115)) (node (node (lf 118209782210711) (lf 3211543) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766697) (lf 129206509478091) (lf 843877))))) (node (node (node (node (node (lf 1106053) (lf 1925349) (lf 1106053) (lf 1106053)) (node (lf 31337759301653) (lf 3424537) (lf 31337759301653) (lf 31337759301653)) (lf 132503030833297) (lf 129206509461643)) (node (node (lf 40134926082057) (lf 16980467917) (lf 40134926082057) (lf 40134926082057)) (node (lf 846763051944411276) (lf 3440961) (lf 846763051944411276) (lf 846763051944411276)) (lf 35737953542185) (lf 114912858317001)) (node (node (lf 80999653353768227677749252) (lf 13724936101521842143284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 3342697) (lf 56628540203047) (lf 56628540203047)) (lf 9298023808194401632412) (lf 16577716439)) (node (node (lf 1224988445433233416) (lf 2072801) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1351104630041640972) (lf 56630687899719) (lf 123709890977949))) (node (node (node (lf 10000343173) (lf 1892455) (lf 10000343173) (lf 10000343173)) (node (lf 119307280507017) (lf 3408159) (lf 119307280507017) (lf 119307280507017)) (lf 1532087) (lf 112713566560397)) (node (node (lf 92919001391241) (lf 1135035764260307116) (lf 92919001391241) (lf 92919001391241)) (node (lf 52231030431759) (lf 3490121) (lf 52231030431759) (lf 52231030431759)) (lf 136901614297241) (lf 132505178546321)) (node (node (lf 95118293049477) (lf 16712130743) (lf 95118293049477) (lf 95118293049477)) (node (lf 31338833174537) (lf 3309941) (lf 31338833174537) (lf 31338833174537)) (lf 12953575611) (lf 66526426865737)) (node (node (lf 936845489248256140) (lf 1135043461647171776) (lf 936845489248256140) (lf 936845489248256140)) (lf 34637770743847) (lf 118211393151111) (lf 9298167940976408625308))) (node (node (node (lf 2617368583) (lf 62129454243881) (lf 2617368583) (lf 2617368583)) (node (lf 10404368998033204142090) (lf 3522857) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 12148056213) (lf 43435743043599)) (node (node (lf 2885902347) (lf 132507192058063) (lf 2885902347) (lf 2885902347)) (node (lf 999903581552427150) (lf 3227987) (lf 999903581552427150) (lf 999903581552427150)) (lf 4228341787) (lf 7852466261)) (node (node (lf 25840603766799) (lf 13872496542763149099064) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318121808009) (lf 3219847) (lf 97318121808009) (lf 97318121808009)) (lf 175926223028280) (lf 123709622493337)) (node (node (lf 99516071190661) (lf 3514795) (lf 99516071190661) (lf 99516071190661)) (lf 97318524510351) (lf 12101532535098123534344) (lf 123710025162911))) (node (node (node (lf 1122313) (lf 8255299691) (lf 1122313) (lf 1122313)) (node (lf 981886983952621706) (lf 3195187) (lf 981886983952621706) (lf 981886983952621706)) (lf 12416639143) (lf 122609573945487)) (node (node (lf 15944059559947) (lf 24696987758) (lf 15944059559947) (lf 15944059559947)) (node (lf 125905692598437) (lf 3440993) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187757) (lf 1761367)) (node (node (lf 113809185431687) (lf 208915598884980) (lf 113809185431687) (lf 113809185431687)) (node (lf 96218878664843) (lf 1376296) (lf 96218878664843) (lf 96218878664843)) (lf 11953940565910847266820) (lf 8255135819)) (node (node (lf 47832447049751) (lf 3375377) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715618958) (lf 50033081294923) (lf 23623114846)))) (node (node (node (node (lf 1089541) (lf 7852597349) (lf 1089541) (lf 1089541)) (node (lf 48929945329673) (lf 3162395) (lf 48929945329673) (lf 48929945329673)) (lf 132504104607889) (lf 1053962173398212746)) (node (node (lf 84122371432583) (lf 16175112397) (lf 84122371432583) (lf 84122371432583)) (node (lf 8117414155484147122316) (lf 3547567) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 66524279119913) (lf 123709085573321)) (node (node (lf 86321394720907) (lf 139104664330421) (lf 86321394720907) (lf 86321394720907)) (node (lf 127005338443943) (lf 3285391) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 16577650839)) (node (node (lf 149534722342920) (lf 2040001) (lf 149534722342920) (lf 149534722342920)) (lf 103915460059301) (lf 47834057990151) (lf 123709890928845))) (node (node (node (lf 11074117765) (lf 7986864231) (lf 11074117765) (lf 11074117765)) (node (lf 828746454143238280) (lf 3178789) (lf 828746454143238280) (lf 828746454143238280)) (lf 3825639445) (lf 14027432133)) (node (node (lf 6198790635083801870468) (lf 62129856929839) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10551960982613777399822) (lf 3293515) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 101716973658265) (lf 8855446076609906966672)) (node (node (lf 6346382602072256233604) (lf 16577650871) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 57728185999369) (lf 3252619) (lf 57728185999369) (lf 57728185999369)) (lf 106115691307167) (lf 53332287234073)) (node (node (lf 15944596496389) (lf 3219847) (lf 15944596496389) (lf 15944596496389)) (lf 61026049810447) (lf 1035945575865442438) (lf 53332690001999))) (node (node (node (lf 79187223900077411688054791) (lf 66528037642341) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 102815008792731) (lf 3326251) (lf 102815008792731) (lf 102815008792731)) (lf 4228325431) (lf 61029271330887)) (node (node (lf 9597722763) (lf 132507191861423) (lf 9597722763) (lf 9597722763)) (node (lf 24741763391493) (lf 3359063) (lf 24741763391493) (lf 24741763391493)) (lf 8254873627) (lf 7852433429)) (node (node (lf 43433863536651) (lf 2056315) (lf 43433863536651) (lf 43433863536651)) (node (lf 828755251310133384) (lf 3342715) (lf 828755251310133384) (lf 828755251310133384)) (lf 21475369016) (lf 136904298930377)) (node (node (lf 117108525670533) (lf 3490055) (lf 117108525670533) (lf 117108525670533)) (lf 131404458762415) (lf 110514274869385) (lf 14967070927))) (node (node (node (lf 22541666164743) (lf 8255266859) (lf 22541666164743) (lf 22541666164743)) (node (lf 1279038238836817932) (lf 3326259) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 12819292311) (lf 113813078204559)) (node (node (lf 42333143932939) (lf 16175194289) (lf 42333143932939) (lf 42333143932939)) (node (lf 99517413499013) (lf 3539297) (lf 99517413499013) (lf 99517413499013)) (lf 139100906021037) (lf 6376054855)) (node (node (lf 96217938911371) (lf 16980353213) (lf 96217938911371) (lf 96217938911371)) (node (lf 102816082649227) (lf 1638472) (lf 102816082649227) (lf 102816082649227)) (lf 112713432342661) (lf 14967087323)) (node (node (lf 100615985504407) (lf 3490065) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526737) (lf 50032947060747) (lf 15101321433)))) (node (node (node (node (lf 4630585349) (lf 7852564517) (lf 4630585349) (lf 4630585349)) (node (lf 10330573028832560988180) (lf 3293467) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 8855301943827497287824) (lf 1495237412451287052)) (node (node (lf 110511187370119) (lf 16174915757) (lf 110511187370119) (lf 110511187370119)) (node (lf 34636696870935) (lf 3293509) (lf 34636696870935) (lf 34636696870935)) (lf 66524816023577) (lf 123709085573265)) (node (node (lf 112710479093899) (lf 2023543) (lf 112710479093899) (lf 112710479093899)) (node (lf 127005338427527) (lf 3408241) (lf 127005338427527) (lf 127005338427527)) (lf 35738356146207) (lf 66526963769431)) (node (node (lf 97316511015049) (lf 16980582641) (lf 97316511015049) (lf 97316511015049)) (lf 97318390243469) (lf 12027736550504854511622) (lf 139103322218653))) (node (node (node (lf 13221798021) (lf 16040911047) (lf 13221798021) (lf 13221798021)) (node (lf 972878684850667656) (lf 3162407) (lf 972878684850667656) (lf 972878684850667656)) (lf 7852171285) (lf 14027432077)) (node (node (lf 1138699) (lf 61030076637231) (lf 1138699) (lf 1138699)) (node (lf 122606218076311) (lf 3490125) (lf 122606218076311) (lf 122606218076311)) (lf 136902151184553) (lf 745559)) (node (node (lf 7527046286980976582788) (lf 66528306077785) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 10920940896786378440712) (lf 3408249) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 12819325103) (lf 123709622509769)) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (lf 61027123585039) (lf 48933166964745) (lf 52232641437727))) (node (node (node (lf 13355786375) (lf 66527500738601) (lf 13355786375) (lf 13355786375)) (node (lf 120409073885339) (lf 3457325) (lf 120409073885339) (lf 120409073885339)) (lf 4228309031) (lf 12322920480632667160590)) (node (node (lf 10403045515) (lf 16040911055) (lf 10403045515) (lf 10403045515)) (node (lf 55528894341157) (lf 3359067) (lf 55528894341157) (lf 55528894341157)) (lf 16845873339) (lf 14564368533)) (node (node (lf 43433863667727) (lf 1702428286225432634) (lf 43433863667727) (lf 43433863667727)) (node (lf 32438747504683) (lf 3473789) (lf 32438747504683) (lf 32438747504683)) (lf 12953526449) (lf 9150593986187843240136)) (node (node (lf 1237015) (lf 3457291) (lf 1237015) (lf 1237015)) (lf 131403384971431) (lf 119311039013001) (lf 122609976598687))) (node (node (node (lf 22541129293829) (lf 2056427) (lf 22541129293829) (lf 22541129293829)) (node (lf 156132597465100) (lf 3309881) (lf 156132597465100) (lf 156132597465100)) (lf 9076653869361651826838) (lf 122609439662223)) (node (node (lf 42332338626565) (lf 2007157) (lf 42332338626565) (lf 42332338626565)) (node (lf 1026919682362613892) (lf 3260771) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 139101174472885) (lf 5839052823)) (node (node (lf 113810124955783) (lf 2023647) (lf 113810124955783) (lf 113810124955783)) (node (lf 1053937981860438154) (lf 1966192) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 125908377247941) (lf 14967070923)) (node (node (lf 118209782161559) (lf 3277077) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849705) (lf 12175328519691929477130) (lf 15101305041)))) (node (node (node (node (lf 2483200005) (lf 1876165) (lf 2483200005) (lf 2483200005)) (node (lf 84122774184073) (lf 3473693) (lf 84122774184073) (lf 84122774184073)) (lf 483383) (lf 182524098150412)) (node (node (lf 110510650499205) (lf 16980222125) (lf 110510650499205) (lf 110510650499205)) (node (lf 52231030431771) (lf 3342663) (lf 52231030431771) (lf 52231030431771)) (lf 106115288719513) (lf 114912724066449)) (node (node (lf 112709673787525) (lf 1684412239321022550) (lf 112709673787525) (lf 112709673787525)) (node (lf 1384489) (lf 3506545) (lf 1384489) (lf 1384489)) (lf 11732417495893935570974) (lf 66526426882073)) (node (node (lf 114910844559497) (lf 16712081633) (lf 114910844559497) (lf 114910844559497)) (lf 12684992677) (lf 127008023060679) (lf 139103053652125))) (node (node (node (lf 1543577607) (lf 15503777959) (lf 1543577607) (lf 1543577607)) (node (lf 32437673631771) (lf 3408169) (lf 32437673631771) (lf 32437673631771)) (lf 12416622741) (lf 14832738445)) (node (node (lf 5033271307) (lf 16175194347) (lf 5033271307) (lf 5033271307)) (node (lf 855771350710796430) (lf 3490127) (lf 855771350710796430) (lf 855771350710796430)) (lf 9150449853405433594024) (lf 1794263)) (node (node (lf 43431850270731) (lf 13872496543863466164312) (lf 43431850270731) (lf 43431850270731)) (node (lf 92919941079177) (lf 3506553) (lf 92919941079177) (lf 92919941079177)) (lf 12819292319) (lf 119311441666201)) (node (node (lf 10182981059645553156100) (lf 3350935) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 11142328850567594852366) (lf 57730333745161) (lf 15101321435))) (node (node (node (lf 11208417415) (lf 62129453998121) (lf 11208417415) (lf 11208417415)) (node (lf 837756402579759242) (lf 3408175) (lf 837756402579759242) (lf 837756402579759242)) (lf 7986405415) (lf 131405666967755)) (node (node (lf 13624369291) (lf 1974385) (lf 13624369291) (lf 13624369291)) (node (lf 10773348927599102173188) (lf 3293535) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12550758555) (lf 16443416773)) (node (node (lf 96216999387275) (lf 1135045110511911098) (lf 96216999387275) (lf 96216999387275)) (node (lf 58826892337163) (lf 1179664) (lf 58826892337163) (lf 58826892337163)) (lf 55530505183301) (lf 1794139)) (node (node (lf 30238247673863) (lf 3293453) (lf 30238247673863) (lf 30238247673863)) (lf 7010555477762724118670) (lf 972888033719779464) (lf 1843297))) (node (node (node (lf 40134925950981) (lf 16846250155) (lf 40134925950981) (lf 40134925950981)) (node (lf 103914386186381) (lf 3309887) (lf 103914386186381) (lf 103914386186381)) (lf 66524816023607) (lf 8781587041621250719886)) (node (node (lf 24740957888517) (lf 68727329300565) (lf 24740957888517) (lf 24740957888517)) (node (lf 25841275035655) (lf 3359079) (lf 25841275035655) (lf 25841275035655)) (lf 139100905971885) (lf 14564384967)) (node (node (lf 7600770206283894702214) (lf 1827007) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1351104630041640972) (lf 1630279) (lf 14698504347)) (node (node (lf 963857191877664902) (lf 3227927) (lf 963857191877664902) (lf 963857191877664902)) (lf 97318390276241) (lf 113813212455051) (lf 876645))))))
set_option maxRecDepth 524288 in
private def p700049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10840df84cf0e4a1b3c4b38c69973a1faa62bc41d085e09242a487ad10572a343f389c915dd06d65b681ad01ca09ac5b1823b050e2dd42788c67036a10ec28284d1105606b4072826b16c608ec14384f118ce10ec28284c308f22dec5b680bb0032302428a829f18ae27045a8896912d61dac21b824918bf108462dca13165e29a262bcae50fcd30262a48c5f150a27045a8896918ae25aa415c1ad01ca09ac5b1823b050e13c45bd8b5f051202ec00c8bf9021220ac30882051812304635d86bf0f4106d65b681ad01ca09ac5b1823b050e13c45bd82890176006462d81b50d761afc3d086110212276c4d58a0f14ca2fe460884c70a2a0924210876b085e10dc622cc6912cd304605d801904d62d8c0d680e518dd2fe64ee89b313ea276c4d58a0f048a091c20e86b5037d06d61358b63035a039411d828716ea13c45bd8b5f051202ec00c8c45040a302463884c70a2a0a7c5fc86c10ebe092450989b314d22b1c2108437036a25ac35c8b510e3230425fcc6c30fce2b944e08b5112d225ac3b5843717f131e63b588fd17f131de3f38c75982623aa639cb1d163531c60d68b6318df08ec14384f116f6317c62c4c6d899e25a2632cb7311962dda604cb6318ce2da42788b7b04762d94632876f0d821b0c60484c7048a283c4d589f3037e10bc21b8c6b92d631a65a889c1150a153a633c4fd09da10a2632c2c3058a058c1004c0998be3022622cb75035a03941358b6304760a1c2788b7b051202ec00c8b61183a20ac1498c5d0e261b44360875f188a131c14f82490fca283c57289ab138227cc5a88c638372318621b896a988b311462fc42f086e1524601cc0312d53176119823900a6080a62dc019017609ac0d680e516c608ec1438b6d09e22dec28684d1085210ac62cc54b150a27045a8896912d6133c62bc76b17f5315657589c71516152a629c54918a32a2c627c9c715d61faa626c54918971f94624ca8b188f2bb45754c45837227cc4d58a0f0492133c61acc3512d1310e4758c418a9630fe58d8c3d963a2a2261dc21b18732a1c61bcb3b140d30d65a889c118672a142a54c0996ea2d8c0d686c30f3606fc5b889f31356283c6048245048e133c3b2896916a227045428ae50a9208443f24a479392291a618c52d085130ae39d8232984f06b45b1823b05120a1c27d84f509d210a4308849f184e08cc11786d101521e8435f898f0ead309e0d68b6304760a2414384fb09ea13a42148b750a5a184424f81f708ea263c5bc8c23184e30ac11c81ab0da21d5c3d086a70fc21dbc3b98b7715d22604617c9c5115630b658d88e6985702a40538b6f16ce1f844c98ae916ee30a64e28b1b17e5309e207840916ee2d9c612c85d1829308e389872d047202a45b74c21962e307e5a98b50983b276c4ee89ab1366283c4fa81b90376107435a824898371e1c3c886c103fa1f1c1614c1995ca27045a8896912d6133c47e8bf797ee091204fc09f16dd305e3d48c1591d61f84609cb1b163a2ba25cecb9d16a130464e08ae50fc1303e29581ef093e0b0c1198c0d8ede1b4437e86c094af07bc52b808f02c608c437e82c094af07bc52b86fd05860b04232815d045e302e04d800c94af07bc119823108ca026c15f815d0019262e23c849517fa08ba415cb5f16ca25842a181ad01ca09ac5b1823b050e0a2405d80190212041c308837d181226ac4f981b90376106c20e842b085e10dc21986b30d861b24122850512d61e8450884d116a22d5c3b789af138227141628b2b150a2c5c59b8a5702d22dac1c08547075a239c5bb898b16f2251c4a1882b124130261be861116c22dd44b08543141e091412384c3099e1d7c3b2850512d21e8421d8b510da208e44e080a9014e2b9458b8b6f16ce1f845f9872d180f2ddc4c58b78980b27045a8896a98072d445a98a84980327045a8896897ff11942144bfd814e2d9a5fdc6cf17f309245fbc1bf17eb283c5a289f297e7217c4754bf18ade178a25ec425084e12f25f7c7c911ba05b434b868297db0e8c5b44beb962e239a5f3c53717cd2fa65bf860f01c20fa244dc89b16d113c628084f108511d161178b608e731ce43a24be78a7a10a25f2c5110a892f8e0d781b317512f8612a828897bf15842ae8ba9800a2ea435c47458e8a1b025eec16502be0032440c88d1102202a5edc8d311b2202a5ecc01507112f5e47c894697ab0e145e9ca1f17a32c7452b4bcf8bc617842b6856f1016168c0064bcd92d6251c5e5cb5116a62cda5e4c03900192f1e43a85e30bc2207c41b880a8a6314c45b54bc58fc62f0e30f8bc195ca2efe5a98ab2977b05b40d24bbb94422ee65768b5891272dec4498b70976f0d541c24bb58f661f8a5d9caf910052ec61ab83be975f1e143604bad902e0e225d5c005137626e25d4cac9174f2c3c4da488796e2221c5bd4ba590ea0d4c1a888211072202a5d1c49d095210a25d0c271173f2e643f54b9d96a62b925cdc8c316d52e665728b9796a628725cac4b1094a10a25c9c85b128d2e4642e8946971f1cdc3a186c0971b223c5b84b8b905e118437c86b9158a26bc5958920971311d40f88930970f216c396893e861f2d9c1878b6a970b1a1c2b7867b0bfe00325c1c479092a0d3e1a78b669703216c39685c08ae316642b886c096ff036c3074b7d8cf61a0c06d860c88ab251c49f84551241) (q (ReplayFast.packedGroup 6 0x92463889b0997b26c401d800491832304463880a992332443f44cbb89d213d42144a19937e286264cc1db0562113c10d4c63965e2b1a532c1e10435283e2638515141e26ac4f98c62941f283c532824919321082659c4cf1366259a655c8cd17ce0f8264fc38f0695326e2638248992b32cc0df488f911e202a45fc8c5117d31c65978a1296872d145a14a0793b604224fac76b12d1270e64f87e68d4f1a9c5b74895912a2da2123ca65084106e65ce896a820f2dd408381b9048d26ce21b86cf037e27cc4d58a651586108412186b88373006405d826b035a03945b1823b05120a1c65584f916d213a427a842901fa2dc44fa8b6516f62d8c3cd878b0d8206e4373844d131e2de439887eb15ca2b9c57489c1138627145a88a0713da31c40348005135226c44da89ab136626dc4f98a131592326c35a86cf03760922638c18f02820a54002821b135226d421789ab136e27cc5358c948377133c4b341b98dce06b45b0849f03ee08bc11980670e821cfc3808b7916de06ec5738ae91386271452089ed16c2127c0c78141028e00145b589a90a5226ac23b89f305f60c2c0dc8b670866218419a49f584d62d8c0d680e504760a2414384f916d203f45b8879b0f161b0427484f5085214ac0fe89f498bf27dc515cba70009232e4e38a2a91931f54465867a848f2dd40838b6d048e232463887eb15d6271c545854f0a96083414d8c5e98e30844107854f18be2a2c14e8c709193091c5ba8b6d04d62d8c0d680e504760a2405d801911922dc43cd878b0d8231e43738a8b138e2bac0dd4cb98a2a078c15841bb8fd61f9c36487ad037632de35c89f3168a2b0a464c24716ea2db41358b63035a039411d8287020e02ec00c80fd16d2319c5b081ad18f22a2c4e38aeb0fd61f9c389829d119232d61188469047131e663c854f0a961ad4121842f089e06ec659c42113e632c65a28a649193019c62f48c39192230c4054c798a9e152c21784c718f102b60568b6698bf063c4f689c515122ba42a5829f0fcd091e5ba8b6d04d62d8c0d680e504760a24143810719562dec1238019017632c462882458a9e152c23e8489098e317c1224cb18e4a08442a78a8513822d44659841d086e09144b38a130ed626cc5638cb0996706fc4f989ab141e31b41224cb18e321c9435c4caf983a152a656c54f09f730fc475424789f6091a655c5030f3e2da407e8b709953125c653c731192d32860eb821a992f1fac644caeb138e2fe6545854e848f006405d826b17f22d945b68107035a03945b1823b050e0a245ba8b611942091c23c843b192e2dc4086878b06fa1b04282854f03e2322264bc61101fa1e845b4876f18ce07bc64b424796ea041c6508b6104d62d940d680e516c608ec144824716e21e2c36081f1046608bc37e806705860b042868139194b152c651cc1d031d091e5ba810719422d845b281ad01ca09ac5b1823b05120a1c05d80190c2203f43d08b690d7e1d7c3b78c67048e07bc5078a13046608bc16189ab13661c4c3ab80670a7627cc4d887eb015a2dac0dc800515ce2d9c217843313860bfc520833099432d845b281ad01ca09ac5b1823b050e0a2405d80190d861b443cd81bb16e227cc07e89ab16d2283c6338245048e07bc263876504661f9c23c8c9f95de32765dc854899371ae40df8c998ed610dc4b34c9788ca0b0a64ac421037e133c367896699271fac648c18f191f2ba4646cb1d13d9322e0c78c3d8a9e307661e89ec89f7006405d826b17f22d945b68107035a03945b1823b050e0a245ba8b6109f630745b8810d0f160df436081f10e8208cc23c843b0a9e1414644ca8b09a2271c1618aeb184f1ea43f34c1d81ca0a2414384fb16ea184407e87a116d21dbc63384a703de0b0c119850d0e26306662a87ea97f7152c5dcc9c9151913ee368879b16e203f45b48c67094e07bc119410784d62d8c0d680e504760a1c08384e909ea10a422684fb16f62d7c1448b75017600645dc8c2717f61afc3d086110212276c60e89ab14ca3062643c06f05fe086c611c3371412290e58e8a4297f7309c5b181ad04760a1c27d8b7b16ea1b043af8553131e2de461187310fd62b944e08b5112d225ac26788fd17f5308e4c78b79035a2d8461187eb15ca27045a8896912d6133c47e8c7984922fd40dc4c2796c606b411d828709f62dec5ba86c3184e263c5bc87310fd62b944e08b5112d225ac2678c78990b1cc4641c85d190331d43f54c2796c606b411d82890f362dc43618b7516c206ec61389f30f5a1ec463fc9ab15861ae25dcc0e504d6041c05d801917f204240d68b6304760a1c27d8b7b0c220a2427484f508522d946078b61089a2dd45dc87a10ebe091c50989b314d230664c78b790e621fac57289c116a225a44b584cf11fa10825dcc1ad16c608ec14384fb16f60a2427484f508522d946078b6116ea1b0c4c78b790e6230643f5496f973a1f9a0dacaeb177225a2083c1ad01ca09ac5b1823b050e0a245ba81b50846109c226810712de2dea63ec8e718f7304c3f348bf917e202a638c9c715d61f9a62bcb6503fa14fc4fac7d9058527765ae8a5c820f2db40d680e504d62d8c11d8287017600644b0850506fa041c4ed89dd183a2fe44d589b3141e29944fa8c5698df02740064c5798ae131c14f824908421f9c3b5843715d62ee44b34c5798ae) (ReplayFast.packedGroup 6 0xc541f083e701b20de26d3c38507120d5c1ad82cd05a234526d2c4950a99368e67681909a63127c6984245848a2d926d0c50d0a2e367e15f8b648f4713b427787a29b3b14346c34d9b85c6112a6ccc16f04b214d41624d519aa22daa122cc0b02220912506c9c91419365e11f823d174d36560ee89b495932b2435c4d93887a0bda160c2c116c936461618b649383270411d8a1d04e502b60568b609b1f077438f821a9b1b036c0064d8b848a2d926c4c8f70dc9361e65781909b0b09041394d838272061a6bdc0091af52a9e55a8b1d16ad271e4e38aa698b7108462d824a8f9b1f345b24d8196f2248c420490992122de26bfc5831092171a6bec55f0c3d35ee00580b0936b1ae45648b0f03b226d40024aa18abe28f430f8bbf1541354e32c8d530cb535e623c854e9aef01440bf4d75892a153a6b9c0fb032135c641b85d89adf03540064d6d87ce2daa6b5c9a90009297652e83be9ad3002400580b49acf30740c34d658012002c0594d1996d614d468c4d63894e12cc2144d61939227c229dc53b16d5357e0a58c8a9abb029404c800c8b57015c2d543e387c62daa43ec67d0d0621f43064d5b843a356661c854c87d30fa45b54af791f225aa4dbc9b715ed355e0f58d558d7227f45a38ac49373200c4dc8004947b1ccc42a85c8937f26fc51e4d538b0234f26a8c36507bd353e28b82ae9a9b344459e4d4b8b66194a1f8c3f116ed352661e81909a8f2a242a74233846608e40298d45804a00326a1c479092a125c5b38b610472350604a80a1001934fe1198b608f971f2c3fd4d3d8bce17a4689c6b91006344c5644d3b86b20efa69cc4e709e610a269bc5e70bd62f7c30f4af795ee200a57acaf5100534d63e58b729a67160432d4d31895610a2697c2fb108134b60d381ab02ba306a3ccc8e711d625ac4b4882910ce203c66647898f321e2436049f9812e028c00649bb937627e254dc597000a2a6c5a389ac94df02140c749ed94de1ae44df8acc938b27144f649af8842299c4d78d2b94f21482535ca6b084134a6002815b135a2d1c4f14cb19962338a5d3cba708412ef61fa8bbc99b7336c2ff85fd0e7a2f3a693c54b1a4b30b45444cdf800a337c0df4d2384b21392633c15d18cd28b64e48a2c9a4329741e049bd800a26fc4de4d1f915633524e2c9c51a3b2ba43f54d1b935e2a6a68cc53b0851345e45a88e69a2b10844018a6b1a272c3c57b4cdb8bfe17f42fd8bcf0e921b02604cc090841297666d8a5c981329bc60489049a2327145524ccd920a200c6668b229a1f15043ed82c6974f00145d38a6a87cb0f945b5447588ea0802686c24d051130b64e28c2c9a1722d447440a7814e34261fa8ac295f31a3468349b993722b8457c4c2998522ba255ecb1d1579341e0b581a2958705a40d04aa396762a8a4d5c1bd13e626ac5614d058ec625a2117c4d5049a09446058239045e07b40f881ef001a1b0421486d3088200e2681c3eb07ce0f9418583650851340645588e699ff216c67ec72d190133ee42d88ea99f301b467bc145031d33d628788cd16d51a2e3458b7299e717242e386cd0b0a317a561cac312d21d8c35c4cb18d921faa53ac49b084232c453a4cf180da171c024818e913f227c5b44cef831e33b664787e699d7211c474489796e2225c5b44c5f98be06f266fccdf13e533a6264896899cf10844df8a6e8d670ab41578045000a26a44d689ab135e27cc4fe81bd0d6607a266ec6c90e2e338a3d3ccdd05511e8e3d386bd0f453396261842899c732dc0de4ce18cb22b8c55dcb5d1575276e00289db19bf2d144d44cdd98b2152a66dcb5d1505225e44b8b7699b3217c6404cd7916a33563f58cd39826239a668c85f199f23a458dcc130fd5142e4e28b1b11d50916122808f0355141e28584250a0d0da61b48b6a87470b8c48583a310f6202a666cb4515e13326286854a98df145c60c4c5d8cfa2dca605c08f18152d465a88c5c94af295c5b04c6782c6003260dc09118dd2d4636886c094af1d040f88232941f0f04473879794ba2d7458a4245834e06ac0ae8c0a820f041c4ca824484d721744714245835a08ec1358b63020e2db41228cc916f2333400c80e505120a1c3c387970f2a1e445bd8b710d8203f43738b6918ce113452b826b16c606b4072823b050e091408382890f2a2dc407e8b6918ce1e5c5bd8b6d19922de466680bb00322d9460d850d0a922a144e08b51141d33360728479092e2d8414482870f0e1e543c887f516e21b0411980fd03ee332e6338b68999326340834cc790660c22447c883111d2cfe59f8a0b95da282a659cae1142d30264df8b2897ef253c4b447ed8292063a122cb6d020e09ac05d801901ca1fb412281ad16c608ec14487910f0e1b04373879716f626345bc84971812145452bc9b318d509161358b63020e06b4072823b05121e5c5bd80bb0032283c5a889c1150a0912507c96b12d210dc36784cf17ed1fb60d680e504d62d8c11d810716be0a243f687910f0e1b043cb8b7b050e2d8452b8b65003202ec1358a0e94af295c0f88c2b058610ec63cc4d108512ffe21d84d117fd30262a48a8513822d446598c0898b32a0c512cb5d1449283e63c8a8513822d444b58437141e3162662c47719872d9c1858b6a99830bfc1dc49b19362001265fcc1d0a8930c62938c309967107c6594c71800a))) (q (ReplayFast.packedGroup 6 0xf145b5430d96d60c345b3431b863e0c6a19dc33b16cd0f2e1e58b6a862f0c5c5b543cd879a2daa189c31316cd0f261e48b6a863b0e9418e431186222d9a18cc3a5063e0c621a1c34316cd0d061a08b66926324cc49842038526080a100c20504010746102826903a11426134896106fa14225f3cbe716d5141e4b0854304d20df428344c1926608142a184c0897f24cc18f8543097d13be5bd84ef16d1139e5b484e716d90d965b5836516d113ae5bd84eb16d9095e12b8b6284bb09745b2452d8a5a2db229bc53716d5149e2938b6c87b30f645b5452396d6148c5b6452996da14a45b542bb85762d9215cc2b916c915065b2854116d514ee29d8b648a7314e45b2453596ca14d45b5453396da14cc5b245318a622db2297cb6d16ca14bc5b5452b96da14ac5b2452596da14945b2467b8cf62dca341c68316e51a163428b7297d32dd45af8b6b17de2dca2bdc57b16e115b65b8856d16dd18f631e8b70970b2dc45b98b8516dd15de2bb8b708b97172c5b7456b96e215ac5b745798af22dc2318c63116e115ce2b98b6e8adf2dc42b78b6e8aeb15d45b7435386a62d9a11cc23916c108d611a8b60846f08dc5b045598ab22db24a6c94d16f1177e2ef8b6e8bbb17745b745e38bc62dba2f0c5e116dd17662ec8b6e9137226c5bd40b5840a16c418f80b48d5b190c46f85b10c22060c35646ab8fbe190c30888df0b621aaa358c7df11be16c430881830d61173e2e78b6e81332dbc04c8b6681572dbc5af80ab16cd06760ce8b5e833306645af40a396de028c5b04227844e2d82054cb6f16be02a45b0409f813e2d7a04dcb5f01362d82052cb6f014a2d9a050cb6701422d821a3c34716cd02b60568b6e813b2d9c04e8b5e81232d7c0488b66833f067c5af40af863e08140c180ae8163060c10285b10161104e1d288df03060c7c1be841288230c7c2a183a506fa237c20842f7863e0bda17ac31f06fa0bd2311c62316e1189e3138b708cc319845b946078c0e2dca305c6430c22182a306c6110c192e363218be916d5183e321860e8c0318045b846258c4a2dc2302c60516e518b63168b708c13190c30886088bff2dc42ff8b728c4318845b840b3830616c418f80b283ff081414981fe826b0df41348611026904be134837d030604ba098c37d0c22060c098417f8c86060c149817e82fb0e94149818302f906061d28643030606020d0c1a116bd0b161628b6485930b245b242c7858e2d920d1c1a316bd06a60d48b5e8d031a045b9457d8c2215f20eac26903a9074e10281d28e7b2dbc39e8b7883f707ec5b241fd83fa2d920f8cb6503e22d8244fcb71113e2dea1cbc39716d10e561ca8b6889f32db45b484f916c513f65b184fd16d1140e5b18b690a062dea1c5c38b16d1049e5b4812716c504860908b62824b2dc45af812516d10ffe5b48b6707fe2d7a1f5cb6b16d20fac5b3440596d22db42028b7688072db45af840316d10fb65b48b6d07da2daa095cb6902562dc208ecb5f023a2da21f7cb6916be0fbc5b54415874a237c2a1818306fa105220bc3a5063e060c46f8543082d069e0d38b5e834b06945af41ab83562d7a319c63316e104a65b8812916c51a365b88b5f0d1a2dca344cb7116ea1a245b9462f8c5e2dc231bc63716e104665b8811916d1044e5b8811316bd047e5b8811f16bd268e5c68b768d3f2dbc5af869f16e11a865b88b750d422d7a449c89316ed1a765bb8b6f0d3a2dc2351cb7716be1a8c5b8473996f21ce45ba463f8c7e2dc23cfc79f16c518a63148b708c5718ac5b8463b8c762dc231cc63916e11e765bd879d16c51fce3f98b748f0b2dc43c28b748f372dc43cd8b628f1f2dc43c78b7492db25b45bd47f78fee2dd231ac63516e11e4e5b88b750f262dea3c6cb7b0f1a2d8a3c5cb710f162d8a3cacb7116c61e545ba47a192c21f7c30887a08fab1f545b947c396e61f0c5ba47c58f8a2dd23ecc7d916c91efe3df8b748fbb1f7c14986430fb91f465b287d116e51f5e5b287d716e51f6e5b987db16c91f4e3e98b64857b0af45b247cd8f9a2dd24c7cb751a6a2d923e3cb650f8e2dd23e0cb650f822dd23fdc7fb16e91e964b082690c221e92282c54312c20df428243f387e62db21fccb6d16be0fe45b5490f96f2263c5b648d596da2de44d18b7488172db45bb840b16cd103e5bb8b5f081e2db2280c8d511b6202a090cb5f02422da2118c5010386109435e879d121e0a2c14886e501a215cc4fc800d04ce07b41184ddd928a376e5738b3996762ce23cfcb7b0f3e2dc2161c2c3046e0b1c06b89f887e72d9c1f98b6a9bb31d1c39d86c09baf02140408b6f0ea31d445b04dd5810606426e9c433037937460a4818c894312b425084289b9f12bc0e18238967f23ec0d9872b043a2cfc4a34a6386020bfc4dc467d8bfe19f24e4c9c914c5373631d811f0226003404985a10bb5222e4458b689b9717f433e4dc98b3219f26e3c18704ee02046e2c1ad1b8708c45b04dc191d236fe0c68dbd963e27be57689ee9b7709cc13880f301ce06c45d34db991f623f44f64d45819e35125d7c78f175d0afe6d9805f057d36de0d5811f18ce06a24f6c9ed084136d639887e89b670afc1628709040136c61b2852307c10c2e18584231a060f846d7c05101b200326d6c06706a136ae1a8834b00520be26d4c08107cf1cc464843159012) (q (ReplayFast.packedGroup 6 0x24945bc48dd96e623745b5495992b22dea29fc53f16c914f629e8b6a893f2db424f8b60896b2d845b684b516cd12965bc84a516cd129e5bc84a716c112c65bc84b116cd12ae5b084ab16d912be5b084af16cd12ce5bc84b316c112ee5bc8b6709762d82112c22516c112b65bc84ad16d908861108b60845308a45b044b996f22d8425c8b6c89ff2dec27f8b6889e72da42798b6c89ef2dec27b8b6c89e32d8c2788b7a85030a045b144ed96c613b45b444e996c613a45b6475596de2de43aa8b6085e30bc45b442e796d20b9c5b342ed85da2d9a175c2eb16cd0e3e1c78b6885df0bbc5b44345868a2d9a2edc5db16dd0d2e1a58b66869b0d345b3434986922d9a171cb6705c62da2172cb6905ca2d9a1a8c35116cd0ba61748b6689532d9c2548b6c893b2db424e8b6697472d9c5d18b6c972b2de45ca8b6697bb2d845fe8b5e896f2de45b384b716d907ce0f98b608b4316845b741f583ea2d822d1c5a316dd16a62d48b7281272dbc0498b5e812f2dbc04b8b60812b2d8404a8b66811f2d840478b5e84a7094c5b1425984b22d9212dc25b16c909365b1824d16c90f461e88b6a8cdf19bc5b946778cee2dca0afcb6b02be2d7a0b2cb6b02ca2d7a0b3cb7302ce2d7a0b0cb7302c22d7a334c66916e505e65b9817916d505ce5b5817316e505765af815d16c905be5b5816f16c905d65b5817516c9058e5af816316c905de5b9817716c905c65b2817116e505a65b28b6b02d22d7a3c8cb750f222d8a3a5cb6f0e962d823a6cb790e9a2d823a3cb610e8e2dd23e4cb750f922dca2cccb730b322dba301c60316e517f65b985fd16e119b63368b728cd719ac5b946718ce22dca339c67316e5197e32f8b728ae32dcc2b88b6e8b3b2dbc2ce8b728b4f169c5b9416d96e62dac0b68b5e918f2dcc4638b76919f2dcc5bb88cf16d505ee5b98b6b02f62d920b5cb7316be05ac5b248cd96d623345bb419b83362d7a1e7c3cf16d5065e0cb8b5e87eb2dac5b383f516bd101e5b48b5f080e2dda1fecb6916da0ff45b343f196d20fc45b543f796d62ddc1fb8b66881b2ddc5b3840d16bd0fee5b58b7707f62d7a204cb6d16be10245b3440196d22ddc2008b668aaf155c5b645558aaa2db23c3cb750f0e2d8a2fdcb710bf62dca3e7c7cf16e51ef65b987bd16e9095612a8b62978f2f845b146418c822dc2116c22d16c108ae1158b608ea32dbc3a88b748447088c5b0473f96c21cfc5b7474196c21d045bc473b96ea1cec5b0473796ea1cdc5b74b8f96de2e3c5ba45d78bae2dba2eac5d516dd174e2e98b6e8ea72de45ba875316c11d265bc874916dd17362e68b6e8e872dd43a18b6e8e9f2dbc5ba874f16f11d663ef82050b621d623adc2050fbe24cc3ad47578fbe16c449987569297252c5bc489996e222645bd489d96d222745b8488b91162dc25d2cbc716dd0e6e1cd8b6891132da44448b7a91df2e945b3439387262da21cfc39f16d10e661cc8b6891072ddc4418b70911b2ddc4468b7a91bf23bc5bb489196ee22445b4488596ee22145b4412d96c62dc40968b6882472d8c5b8812316bd06560ca8b5e87230e445b4428385062d8a13fc27f16c50e861d08b68873b0e745b4411596d204545b1411196d204445af427984f22d8a08dcb6302362d7a0c9c19316bd043e5b1810f16bd045e5b8811716c522565bb889516f519963328b728d272dbc5af869316e51a3e5ba8b730d1e2dba2e8c5d116dd199e3338b728d0f2dc45b7868716e51a6e5b88b750d362dba352cb7516de1a945af469196ee2dbc3488b728d172ddc3458b708d2b2ddc5ba869516e51aa65bb8b750d522d7a34bcb7516e61a5c5af46a796ee1a9c5af469996ee2d7c34c8b728d5f1f7c0c186110c86237c35747ef8fde2dd2476c8ed16ed15462a88b6c8fe31fc45ba47f98ff22dd2479c8f316ed23c64788b768feb1fd45ba45538aa62db24c6cb79131a2dd24c3cb75130e2dea4d0cb7916ee26845b6499f96ee2de44cf8b74932f2ddc5bc899716f5260e5bc898316f526665bc8b7b13322db24c4cb6d13122dea4c2cb77130a2dea4a4c94916f126765bb8b7b133a2db24c9cb7713262db24c8cb7713222dd24cdcb7716ea266c5bd49a596da2dd44d28b76932b2db44ca8b7491eb23d45bb491392c224cc489491192c224cc488475d926616c4102875c934f24cc4b088df0a861f7c4d342f986fa0be209bc37d04d2060c308813697b72dac5ee8b5e88330df418f818311be150c20c413384d20df43088183026516b62d885ac8b5f190c2d7488196ee22045bd4bcf97b62daa454c37d12c2237c30888a89143258446f86111141229e4b0837d0c22229a451c96106fa237c451491592c22452179c31f06fa0bca33fc67f16e50f861f08b6a85230a445b14b7f96de2f3c5b84b7d8c222df45b9495f92c2257a452c64316fd0e964b0861106fa237c452426584d20992131c2690526098a130c29304d20982147c28f16c50a2e1458b62850f0a1c5b1428985122d8a146c28d16c50dc61b88b6a86f30df41bc4375874a0df41ba436d86da2da21b4c36916d10e361c68b68878f0f1c5b5436796d20d9c5b5436f86de2daa1b9c37316d50dae1b58b6886ef0e941be837686f70e941bd43dd87ba2daa1edc3db16d50f561ea8b6a87af0f5c5b543d387a62daa19ec33d16cd0cfe19f8b66878b) (ReplayFast.packedGroup 6 0x3642742c76f0ef60a2a741c1c31a7d3a062cc85d89cff03f40c84ab3836206cc4824aa595ca2ba45a98b1d15662a942e385830b022dba123cb45048d35ae5a28d6a943b28745a989e9031939f65b186c11cf715ac2ec4e798c4a17ec73bcb630bb139d63d987b118c717e435c8c63155539ce60289e89ce3051c0c64e0787820d6c7034e6f9a7e0754736c237004e34fa735c1710d0139a63de86c09ccb14947324e678c361f8c2f287a90cf5399629584289cc7077410d4e61859a0e2272fc08103110dd643f84e106e939765438a4196762902412c5e10bc620dc412880a9cb709ec6c84e5986a211c411a4e5580ce020c25183509c9f0e4c1b28e4e90471ddc33f44498892208c17c45238a46395272bc6830cfe1ddc3064e558a5210a2729c643069939462988d6c89b30f8c6b684d906f10dee43f84e106f5393e5d1834a9c7b009c5b44127822a049c0064aeb95d638f44704d5d858e35746cf4d4580a235126aacd5503d136be1f08daf1ad9393602984769c970d2c6a882e3072610a429483e09c931d542f04e478a820fa2722c2e3095e0d3a721c0130d92317a720c839063538fe0c88dbd11d138f65768b1e9c77124c6564e398b3a327c2f08c5d0fa22d8a71bc59d0bc1325e2498c969c6b20544b54e3399121f9a718c7311c5f1fac716caef151b2a3c5468d749c57167433f4e298bba1784369857c9c4f179430d4e258e623882711cc650d0538865ca83529c3f189c2ee4e1d98ca386e3ed86829bdf2b945a98a531bdd386624b854e9c2f1f6c3404cbd965e32f270ac7130fd5384e2fe8e118b52202a707cae51c1b2d4c5294e0b910e202a704c2cb01ca37d2703c35914c53816389872d0bc5380e3e08b6c9c0307c46c84dff83e20b0a6fec129001927c654789f1031937ee3968731015937e61658df78a9637d65428df396a6294c1c44df1852203441454def85960e226f6c24d051532be657818c84631d2c1184deb829606326f4cc8d0319379e02a831c9bcb1e743c686c096fb1afc37e8b7c9bc71c4c39685e09bc323dc2254ddf821e046c0064dd9887611041a44dd788820d4a6e7c5170a9537363968c969b972a3c546854e9b931f4c1324db7895e36ce0e187449b631b5c1484dad849a0b126d5c497192d366e24b8c529b330d3421e83509b27192430a4d8b823a2f6a6bdc36702222fb26bbc64306a535c62ce868296df187c2ae8b6e9ad32384434861a9ac7287c55acb1d156935763bd8264991f323c0c44b7b823a306c5bcc00d061a0d325bbc0e503412dd605b800c94cf2d1c533842096e71fac5cc827696e30bac1a94b6f8c3e186c2af8d3c96d70b8c5b2c30f06952d8e39e87490d812d864e281908a032dcc2808b6a84632dbc5b18b6104622dea161cb6f16c20b0c5b24b6d96c237645ba4b679bae2dd2250cb7909422db25afcb6316c2373c5b3467d96e219f45b948c396be2dc46e68b6e863f0c7c6c948c196ee230c5b5487d96c2358c5bc464396de35745b3461196e637245b745b196e623045bb45ab96e6184443e42058c8616c42d54183840a060c2d88d7a917f22fc5bb423384662d826b2c2051b662d9215fc205057e2d9268ccd1916c92da65b38d9b16d1348e6918b649aa32dac5b68db116d135066a88b6886172d9c5b5830b16d134e65b68d3916d10df66d68b66848b2d7c5b0824516d10c565b5837d062934d65b58d9916c927e65b789f916c134c61be8dab16cd34b65b28b711b6e2d7a687cb611a622db2686cb611a822d9a3e5cb7516ca1f2c5b94d0996e2372c5b94baf9ae22dba3efcb71175e2dd23d1c7df0c221e8c5b44d07863e16c41028d689a070c7c2d881831ac90a4e0c182930c8635da117cb6116ca2d7c1178b6287472de45b483a316cd2d465b0829316a133d65b48b6b1a062d9a66dcb7316d6343c5b24c1b96be306c5b34c0b96be302c5b04ccb96ca34345b14cbb96be2d9c6968b64996b33d45bb4cab96c2362c5af4c9f96f22dc45b78cdb16e511d61028474977b2dcc5b38b5f177a2daa053cb6116d62d9c5af80a716c9319e5af8b651a0e2dca618cb6716d62d7c6848b6495872d7c5b58ac316c92be65b88b7316be2be45b24a5796f2295c5b2478996e21e245bd4c2b96be319c5b248c996ee23245b9488f96ee223c5b84c0f96ca2d846078b6c98232da464f8b6697e32dc45f88b6e97fb30c45b64bef96c632ec5b64be1996a2d825cdcccb16c5150e5b08c2b16e912f618f82050a8612f25c4cb7719562daa4b0c7df0c222584608498b96c2262c5af48d791ae2dca46dcb7311b62daa46cc8d916d523164628b7691a323445b948d391a62daa494cb9b16ed09ee13d8b62850b0a145b1427d84fa2d8a0e6c1cd16c5073e0e78b62924f24a45bc492392462de2127cb63049e2d92128cb6304a22d92485c90b16f10ace1598b64856f0adc5b242b5856a2d921efc3df16d524364938b7883f307e45b244f5921a2de2134cb6d09ea2d8a12fc2690526097a133c29304cd07260e48b6083832d840e08b62838b2d840e28b6283872d8c0e18b608397072c5b041c7838e2d820fbc1f716c124ce5b08b6512662e220f6cb6103da2d9210fc21f16c107be5b081ef16c9128e5b384a316c119e633c8b728ceb19d45b946638cc62dca2cfc59f16dd166e5b7859b16e516962d28b72924b)))) (q (q (ReplayFast.packedGroup 6 0x216c42f84b706a52cee47c89628c4f19fc2fd8627165f2c742ed4119823204ac0064b2d80b60d42584c66f0ce22c245c285dc963b1d2c39f86c09613016c2ce8b09161f15b42ee4b098bf617f440585e10bba21042b58b018e021b0257fc56b0e96176a57ec72f0fd62b945748b97183e31cc13b896b03622bee367879895eb173c33f4af39836003442f809e95c32b8407c819115e327a464689ef183e2ba4576cb1f12d61fac49b88ea95c303e40c889e9191a27bc5cb8c1f15d22c7c13b896b0fd61b2421b879889e70f941b28cf5174613cc2ac490b85d6242c2254adf8e9239ea56cc73110ba12644758b21163e28346b08ad7988e086c0c782a30fd12b4e1878daf06a12b3e41b8e4e95031a1c71c427f82222dea117c27f045d278654089e093f72a044fd4a35950228d2527ca81149d2b2e5708aca959b2b8456f4ac795c22b4a557cae1155d2a765708a9c952f2b8454b49df95c2277a4eacae113a9280e5708a02955b2c3c5564a31961e28c24e9cb0f13a5292e5878a4a94772c3c51d4ac5965e2bd24ebcb2f13ad1086597842093632cbc4d84a93965e2cb2547cb2f152529c65a38a70939f2d1c4e74005968e0012508cb47142129a65a28a68946f2d1451b4463951e118a21cca8f0871288e5478a22819b2bb4066404f95da013a55bcaed156d2afe5768abe94432bb451049cd963a27324e5cb1d139520d659d883490e72d4c439481b96a6206a3b6cb530ed929ce5ae8a7293b32d744ec46fb96ba1bea4d6cb5d135921ce5848872906b2c0441a4a7395fe20d240dcafd1035200e57d880294e32bcc4014a6995e2200a3b6cad90ed9276656b876c8df72b3c37d46b9959a1ae24ebcac70d71273e56286b888c729cc231443994e210e2210ca69084103364ec80cc939b275c066404f939e013a4e5c9cd009d26b64e5804e800b26b40024ee5900a3c2a727cf070b3538e60bb8e389b371cc46cd4445871a393a1d1c44507453046473869487170e2c6084b7b87ea2dea185c3eb061508be13d822e8baf175c7874ab1818a2ac275acee51dc139d61f58eb496d70fac5b54e558ec239d264fc0851ca92dde3438c9e918703f45bb46358c6a230a5b2c3f516c9353e0a38d4e862b109c18a4cdd8e6233724c5c49713152e4624a8b909dc70ffc7714ed387fe3b4a721c20f1c853db60918af899b705ec66d4d5187da35426bdc3ef1af53dae0878cca9ba7007c6e944758e1e11d27b4c52f07c93d666558113181514ae24f852b1eb13d9e7aa8f65849e38063ec8e009ec727e45bf4f6182ea00327afc73f0bb13d760bb800c9e8b18f47a285dc9bfb045c6fe4f5b838a1b027acc1ef08ed3d5e07c8f0c9eab1e6c3c586c08b5316a433f4f5383820a227a8c1ef058d3d3e297817b1ad93d362b7800c9e970a4414681c1049a00327a4c17100193d1e70783849e8b18b46a2867e9e8718b43404f418bfe19fa79fc55b1c093cf617e833694a72d4c52983849e631d2c39f8f2e919318944648f30936b363c4da821a9e770be41a64f3983ae0ac279bc465051a0a4426d843f08513cd637386c09e67159c4ab8b43152113de37f85dc89d713dc27584289e6319ec797c7cf0d813cb611d82729e5716641014f2984e60abc5128a1a9e4f208417c4f25835e09da791c5850b8d3c863d98db49e3f086c10e81db03b206c40d78ba69a6f34dc30d4f1d966e251a78dcf17023e044c5ed8f19981606a278bc1ab034e057c6054f15859600e2789c7df0c813c4631e85dc9e1f024c04f85d5001a044c3204f0d8e5a2d82776c6391dda1762785c30f06960d4469882e91b5d3bb63cd86291dd9376611c87451bb21c0c18682029e0305243d98f009e1305243d98efa93ff2cbc4ff4f07907e168c6b683e101b205fa782c4d306f13c0e39687ea9e031cb46484eff812a0c341a84efd8d7a1d5a77dcead0fcd3be62b785dc9def0d6c1c24d1b9006165468d8af29deb0c0417e8d149de715fc2ee4ef18a620f8254acb0f15292ac60a48141156217e2777c809100a229a697c9171a5d3bb633d8eeb8dfa1d6a774c4e904cd3b9e4798245848a3b8274ac7c11d293b860d48ee103553b96049809f1856003408881a69dc732ec7698ee1823a30aa76bcedd181606a476b81aa9dbf04740064edd822205840d34acb95961ae276dc8fd12d53b663e486829daf04740b3800c9dab186c2f585e913713b4e0d481a70222306a768c1db04353b3e6dc896a9d9b0b8c5f64ecb83820a1a764c7e70fd61ecc39686909d8f2db4116878705153b1625a83509d87168c2ee4b51850e25843ba8b509d83255c4b14ebf931e05dc3414ebd90ae2f5a75dc7c90cf53ae604081909353086c6c7821d03b6076400289a9135a2d145a389f3165624844a188fd11f606fa1bec08106f93ade171835299bf1b3466f4eb597460c3c6a84eb38c36187c2f485eb0abe15844dc4eb185c63882757c7b319dd3ab64f88aee9d570d941f24ea9972e27a250bca1715c22932753c72f1d4b020c5b0451d94f21472751c72f01063a863d9814919213a7e55c8a5b951e296a74ec3851d3738344f44e9986020cda703ce07077d3a5e4ab89689d2b1f1c3604e938d9a00840df4e918ed21d841554e8f86ae0e12746c359070929b653684209d1717642f180570b5d2ac64de8ab09d1333b473f4e8784a2) (q (ReplayFast.packedGroup 6 0x153281cc7d9058d40de29c853f0851276e1718348821b276c0864ff1928a3fc42e34fe786123f9c0f45035946a2a62449c00d1a1a1a2e17283528aa713e42a9855885ab0b54345872d09b2264c44987b31d5a3a843f480e901ea01b45778a2b17723c02819c47f1eaf14542a64f018a9e152c245847f1b9b144453548939326224c24b8dcc9127224c78084d913260b54345872d1eae01b403c903301d228ac3f58ae515de307c5dc854b0a9e122c23f8ce914d540ce7818ae515de38345dc8d610a96153c0c6848b08fe04fc515903114d53d5e3968f571e1a03a407a90330fd232445728aef028a307c5dc8bab0a96153c245847f19d229b2819c7a90f5e1eac2a08c930272051416282c7137a09440f886b90d861b02818c4c507093c0626c899305aa1a2c396902f00da01e43f58aef1772401c7808ffea05f052c649502d851a13c429f81ef1b2140ae5658ffea05308e43a287030405409e6618d6ca04b03e4811448f91fa123a811c14b138a0632756c7b302923ab43f4448f891e251a810c1f10fae0b1a80fc57b001940760f6800ca0371f443eb86c08aa711e42a98ba3043a093c0d68286a0331b6c48842d585aa264a80bce0f0fd540561268d0ca0271b5c3ab501186b60ef2807c8151f05403668885c685ab3eec16a500b95de3c0a804ca951591401e5dc8d611ffe063409e8baa918b0c340ba8d6c85ab231416a5005849e10a2800c2c709b60b02780c0e917550b5616a889697f309f43a2431594d628c416f42d589b22fe444788831346209c16a830f1fde15046b683e1062a3b946d7816f06f2028421284c085ab400478080f50322361c4f485130a1e38341c2838906b60b5416c8d149e03400474e872d1e02400e0a18c92a0033a7403680791e013a7609e8e9c9e032eac7808ffe9d3b03a41ac8e9d03193ffe2a5854f089e143c7fec48b14d93fee0028a389ff30d942724ff7838610a25fccbf913253fce77f800c9f9f04e40c64f7581d20632780cf7515152fe626c872d1e02020c24b8f8517f13c064d184d91126225c44788271f9e23043968ff3061e3fbc0338d0d014236bc4bf8f0102e63fd62ff86809fe7218404284951aea2a1c54589ef14822a8c59c8f73066e171c4a28b3108be3fc637a89209fdf0c3c6cc834d1a622e24165847906aa153c1c08fed97a22a227e7c72d028e145c6e78a8515062a2c60f89dd188e3f3a7f5cc4b0a9d3fa66968093013e3e4c61581a69fcf28ec5004fe581fe3c927f1c35305ca30aa7f0c4df06f13d667ac8d2c95a32b4439a4fdf97e22f6a7eec1ab034e3f6e04f8bda9f5f3ebc11b4fd9829a08f41574fd78efe0a227eac08f03513f4e0d982769fa306bc03e821c9f9b0d6407683849f8b23ec4b54f3b952e2c9a761c23d17c535c663f89f31ba60e22351c1b1043916a660581aa89b31a8c26c8ec30b5118fe63287db1ae116a635184d9132216a46558c070c7e223c44181a7185605ac0ae856f013e2fc432085dd1e76183a462c8c5111d16a626c86a30b523b0e7c98093111e18f476145a9912e1a8c2d481a69f7f0b3c1c445a98b521ecc09c86a313261364603888f104e06ac03380ab0152027c24a8d750e622f6c5428a83150e145c7068a25186e0abc64c821d020e369a79dc59f0d7a1d6a697cd991e7516a626c86a31e1513664c886a3180e264c26c8fc51b9913664c885a9111e231444b89930d46301c441872d0f661fa45778bb91aea373c1878d2f023e044c5ed84d89a5f1cb43d98fbe8b53223c46286a30b5234bc4c845a98c5a047c7c98f8b0b5134be44788c50c7e264c3518c071f9a1cb40b68dcf150e2ce45208d2f03553f3e4b4896b0fca23ec47c87ad0f622b244db886710de0efa697c16100ce3c7460d864110c2125433783371a5e25127e6c6a3034d3f2e54e8b329f83144428a8ce7166a24827dbc5171b49329e17e8fb68c7f264c3518c071f823f1431f8991194e32aa7e4c16b1c2d3f1e11d82c09f8b125c24a8bdd1a593f064c986a3180e18fc7e0863913223c2c3d98fc31f7f1f945778bb91aea3efa7e1c731015238127e0c63f13261a8c60389910e5a3eec3f58aef17723efe6e78fb49f7b25fc6d74fbb8e5a38ba7dcc86712d13ede18089209f6b06ac0d3815f18353ece5dc8dce9f630b3c19c4faf9b8612ac0ea4fad8d7e1d5a7d5ca9514d53ea63df86c09f4f2abc5264fa58a622f3c1f24fa38a622f3c6b64fa181061ccc7cd4f9f80b6016423b4e4d80aa39327cec30f06993e6e42d85c89e3b014478e4f99916622bc5d9462782f2025c343859d0c4d3e0603380ad1f0206427cbc007001604ba7cac007001604bc3468167012206a27c9c11f022600327c8c179061a35b27c7c8d711a2202a7c6c2af056208f411f81db174d3e2e0b3816100193e2657587e69f0f22f45628b0c9f0b282c4f78c470436063c1518db495b3020456c4f838d9615a27c0c85b1eff27bc7becb1f11d52c26343867b0d0617fc3218b089ef7214442289b69ef322bc4734f77963e3dd66238f029ee706440c780e901ea05045154f7184a610a2774c2911dd20a227b7c7bd0bf6317278ec02b00193c3e3b78c5c9e17069c0d5816702c23c1e04f800c9c9f1cbc6674e39834e06ac0b08c1a96f723a45aecdbd031d2d4e47c884f10363c725a3c00d10161c0c41c8064968b) (ReplayFast.packedGroup 6 0x156c2f151538da21d6a8a8c127050d453e5f785589e4b03cc792514d81da452e11e8272a29316645c250dd9dee3a3c1c2835921b9451e02c800ca28b09445c75143907e0d3a8a0cc1f172e361489fc277227625aa89ec6290d013d260bb8f489f97068c0e08f8a8b2f165c7e58920a2771b3c21b8ce2a27335840c751378042317a89ac0a1069d44ce28982fd078144b63d787ab22593abe0a48eaea26321f469f510789ae441a897c0e9137944b63908acaa257121c2878a6ca25307b46c8512791f61152892c0a90eaa178a891c8b9136d13de27b85e2a24330ac88fc0a90345447607389bd0d39446e24b8c891b6944663608b1d222f15ac2f1504593f2370a62bc1f118ae36445cd9045206d44565af9113a06e3642776cabb1dd944464af8980a21f06d43f5510d82aa0bfc1e0510ba1e6068a884c1c304d20a42883c24f051944160368143031d378e6fd8de2a20707c4605901f849a0b02783c0931e0d38465578bb28aef407c36085790aee3844006510182f20032806d00d15d143fe0e08dc2a1fb07b41448d3f0522135443e4927924e210287dcb9b050d3d060b98f40a1f3019c57c50f781f232ba80fc5a50b4e407c40550f5985607b416050f397e230aa878c7310152378a877c1fb058d206e47c881aa1db0ce419b90eb85fe41926ffc73f1bfd43a658e8f62a1cf08fc28c82aea1cb26dc59850e380f22eaa870c0871e3d437e24b8d48a1bb2eac5a68bb321b7255c59d4e8b8f8a1efc5c78e8aa1b3050c09e8a2aa02f1c4c80b50d783f6019281cc1ed02ea40e40f681752182367c36082790e9a08ca86acbb707d1434e4a3894310922482868c74d0d81433e3e986c09f1b0ac40ec8f8c9e7b120c79e50cd98fe16246b550cb819e05f2864c24f0515431e3a6874120361b0412882c0a18b1f6436050c3812e3922860c7d304a23a1c02c82c4a17f370c5f08202a17b1f4c74350bb858e367c3e98279163a370a85cc0cf03010b5647a82d49acf359c6ba50b791f61c9c4a350b59a32367a84cd0990bc5429e8538a6ca16707b46e1481b90ae0b4440d50b183da2a7e34082c1058e17ec54f50af80f228aa856ca2f05bd42ae28682c6a1530b441c450a786b22eaa852c751015a1782851c495214302146a450938fde424a84fc0611b85119623284c0a13b1d94139509b838a370c15b8288a1331d442b588c8a12342443e54f5f8b3215b47af50978f2a2db484b825102de05d40068dfd1ea5425e3ca87ef16da0944160822303da42566fe8288a1271a04848c5fb16d90b5616a899083bf26f40ef8ce697af21545eb508f8b0a28aa846c00d1a1a0bb41a950858272051c4c78680a0f7108c2825025869a0d4c233831c9ff723242b581c50bc6025c4fc8fbd9bfa332a7a2c5d50c021902776c57f0cad39a6033834c934726c465c842091933a543fd48979ff60c22447c56b0c4a19ec3e1c7c31cd10b5616a8896910735d45448a8b191a311c26c87e70f5e1a768448fbc89b30be47a2806b00ee26f217cc0e9027e063216ac2d50d3a264c26c88c905f2301c447888313463bb46ba8a891516323462387eb0e261c5c3918fbd1e8a019c035807716fe3fbe05b89bc9f7b1f9c3d586b89e8b06440c780e901ea05144de4eed919a0c3c7f780a500ce37ec6d78ea10a81232644b82f9119a0b5434e8993180e136444788c90b361774776830f161202947de4eeda10a422c24b85dd00ce1cc42a78a87186e08740d6821b1516311c5448c8d1e8a41ec8128eed0c820a2414885fb09aa099a845c17b1c3540960eb80f9030e1f941518cda9e571c4c2ed8dc317c23caa7ebc17b1c2d3e1609c81471c2d0be626c82d50d3a264c60388ed112e223c4d18f8519523a74845814b1fae18f42b78639015a409423c84af0a9e0be4544834d191a20fc189818d0bc2003407c8b1d045a2f1a812c0ad06a20d4c41f831305f217846f1800d0882111c58e902504aa0a3a845c4951aea357c545806b00ee311c51587e70f5e1eac56490898e461faa7ebd089015a38142ee85e3204a168c41f8b1d0f1637f41a88641045a3f5a844c4951aea357c5458067188e38143f54f85911e264c34e859b119217742ec908500ce1c4c24b854f15122a2c6468f85031e1f6c09c8e2283c331fc0f08d6aa10f1eec56dc9d715b52326447859b0d3a15ac46450858bba17644fc8b1d0bfe420e3e7867aa1030f8c1f2846d88da0c6a83fc3e500b60f8283ec4c704e541ee004800b015d41e62498dcaa0ef124c0408d48a0eb2b945778b971772358413b854f041a0642255c2690956070c225507385820b1c54fc4db04c9165654f8594a0e302b4762506f86720cdc1688a62a0db091c4f981bca0d71c5c834c7231591419e47d8ac8a0cb0b3c1668ba6999b03e41c2838904ee25ac1ad8435102e1b3c66650638fae1842830c73116c1417e287854aa0bb346467a504ba0960a4282dc72f192d41660798baaa0af1ea434050559bfa3d2a829c0f91a91414660e8f72a09f0b4419a46a3891a1a8a826c0850296063c6468a891abe152c243847b0a1e339c67787af0f561ae43908c92a083144c820504b94ae3d52824cd1902de0f92823c7210d7141160e18286a087343400681c10471410613b87e70fd61b2421786e90f5627b216acc0705aa225a81fc391069940f623f903b8a26))) (q (ReplayFast.packedGroup 6 0x2214448880a9aab264c60384950a9e2a1460f89691326301c24a854f1516311c3f58e2d23861ecc3d887ad0f52264c60384950a9e2a2c6238ec9150a307c57b8a8714822a0c5128bbf24521cc4391872d01522b2c63f8b4d152225ac79f9237126e255c20f92351aa948de396872313260b5479f89570a22133c15481390d02179430a861b003a159a79fc2d510da3cfc30a4e2d932638b46035235807e012c19b5233847e48c65658b4d12ad48be7308bad120948ae53690651756040c1c451fd880e47f2914cc071326125416a92290f5a1ec491582a70a9a2a245458c8d188e48943f591b920d148ae16a899324562bbc3f587230d7235d45448c8d031a063c075806b245b48944de522b951a264a914c9931c5b38b43f3522781d62eaa912c07701ee0642911ccc306a1488604091fe9da31204768521f866e0cc440982cd1a29487650081e8a4371f8c90cc6c50c3d46e60a091b895a3273c56852178ac2172290ac06d0311484e22381d486db0db4272514b8002000c8a551bf819646fa8a5d14b137948463d987e6a41f08fc139520d84822b2a905c1b3159548261b483e4a40f01c478f5147847208dc067802d228d48160d481a70126377a901cf0b1bbe024c0b381a89e33069c0878f189bbb1cc46ee8db4a403358c13b51ff828e063a197c96122d105660ac832f132547f634c8ed6a3a705ac0d4432f865e05648e98cfd99fa243a8fdcd39023a04448f081f3001947e62988558a3ef05ac7c58167038e40a28fac8991f1d47ce5d58f9896a314cc5fe81c316a244228f8c8b50f663e228f5c71319014796218896aa3c31d1411b86d7088600b40ea8282a3ab429c1c048e59a7215623cbc8e50f2e0f02690c1051a42342a8e9c1591329474607281a2a38b003413081eca38307c4360519b91d6186c8cccab7163d232646481f10fbd05660ac8495131937ce12a825723a534866f98b1682b311e4033808700fe01cc23d848702b212548e091d70d821d7c8ea91e5065e32025d0c7d316eb40dc1624329a38a09b2193ce0d162e23aa0accba1090e11ec039807f010e019c23c919b02b22e5c57287e70fd61d9438987150e42478411b82391592071c0f68b751455056603f807308f6121c8cd91e517421254197832706520214043806708f246640ac4af987de2b0a0acc23b02b209dc0d68a5704721d14389874d03da1fac3608ae515de1d7c5dc854b0a1a131c5368c5b137602dc064800d23d6047457c91f107de47a20acd1d101ca02ec5d5800514da278c2638d210a960fbc54189dd07760ee445a8158a333474411d919901ca03b45d58a6d098e34842a58411151615040b48c27988e309c162519984ee0dfc0d6919914b1466e8f2832f010e019c8cd51f1916a2bac896519b88f247c48cd8270a3e3142c50f51ef973e09ca76fc1111dbd348656181a10a1e04e40b5854b116a34828f6c1ed0566003408e81a0a25b1f9c89687eaa3d72e5c5df82770c2e15740de51e982d22b0c6cf8111023a40728f3c16b0589479624a8c0698ab31543f351e38e8a08dc36b87410d81478638987150e4208dc56581ef19ca29b28efc28703de2e6a816c2510fa640b48eecddf023643d2853c357214d476e2c08654a3b314442a54ba188f2019c043807f00e611ec24a8487065e2e848e091d70d821d7c6038c7523b1475638a91d4a3b3471c8ea87eaa3af07143a68238a3ab1c4c390823704721ae40e181c1137a339c05b84c323a700340f98428a3a3132c0638ba6a39f38341c051cd8a2e055c1574e9f9d3e0e0a8e5cbd116ad47063a08237047207d40fb91c097432e8460351c9820a185a5d0cd9723922e848e6851114da09c45cb8ae5239547366cb8c32a3971fac3f386e90f5a2b2a5d0cd970e422e828e4cc750fd61f9c37487210f5a338a8e3c7b10e2a1fa28e2ca21151530ce1388b971865470e3d98c64996314442a58a8515162e5c6238cb104e147060e181c10852003426180b7174d440e605815d0246470481b81c319963d543ec9102a38309341628d9f0fb2087c7aa8ccaa1df1f6487751bf90e217e47d38362a37b37b411951bb9ac22ee40c8818d1e0201b403c91b9827628aa7d9cfb3164146de70182c0a36b40dc6cf51b3987a06328d8c8e9235f372c59051ad91d60d548d5ca53162d46a6445889d1015469e09c91a581f6468e6df88eaa343217c472519f849e0a2c8cec1c104423d846cf519b91d606b458f91998472311c70a519781a200b400651959efe06426c1cd83058d464e0409060a323214c475518f8e4a1faa8c6c9ef163e2fca8c5c7a905891c1e383870f058d43163e990c4a31306cc2b35049884e1094005816f06de412472083dea30f06340c8803d02b601d48c2c9b113c9460e2ce800ca3032c7c473517f95d236d28bec06900ea2eaa8bdc5af0bbd45e61ef8e411ed13f8606e8fe0a2ef2c644754d7790b635da8bacf7f1d7145ce4f78e7ea2e332345448fb6a2df11e425a8861128945b63b8860c97f334345fc516b89f23644894822122a145a63688756a2cf01dc5d351658e462ea27b0c16f1ec1458e09c82c4a03f05c480f5161819e42e40038130a2bf307c4b14c0f97de0a146074ddb8fc2376c75e515d9e7a43b28adce8f14d5118e17e846286470c8c1de51598b3a455e04c85e0a2ab03f473f861f00ce) (q (ReplayFast.packedGroup 6 0x45242ed52698d7e17ec10180610cf5499e366802119c5499624a84930ea52bae57587e8a4c71bc44178d12a4c31ecc46e51c1858a0b1c12891c0a4bf1c5c3f051838d021a0c3039182a4bb406c34086830c061664360525b843e0a1a92cc5990401495e3419255a4a2406a72bc00b0b3a395a929c3851fda153a928c5e10da61772927c0a923a545566ef81a69b1b23b46aa8d8d006e1a4416a8993180e1f6c31f800d1aea39ac5428a890c0a03545df8c8d19522c748aa91209b1b00dc3488c651322355444287db0c7e166c7118d8d0cf549367548272a49700344fc8e36a48f03ec6c3463f82ee18fa6d6c1711b59477e10f91dea3ef1ef43c387fa9c5f0b948124749856643ea2bac57505e200e201bc7490b3600dc4424ab18cea19e423740378d222dcc55880371c5d405e24b854c88df0b0423782c49d730b04162846f040138be003809f1bbe319a01bc03713220b5400780fd1c5e405c0408eb90e4a1c6474489e91c1a2efc30f861b0ec22b2454a8aad0ace1ffc16885f901960e0a80bce2f0e260b5407e8ab10e92166c2cc80090d2227e480b4e2f91ea00dc16a80fd13222ac45b987490b3616640048691081627e471790178bc615cc80d90169c5f0b5407e840b0eaa2c743e891f71d0e08a40f78e2f229d47de16a80fd08161d542868993210731446d24c5585660a1a205c9c51d7100de4c887490b36002400386910c86420c2f18713006e233c2d882ed204a102c20640378012190c34890830bc61c4c4c882d515622dcc3a4859b000e31543d4803701ca377c017840b204a05ec34085e50c362efc57287ea806f002432186912106178c389899115622e0c20580370fd5102e16a80fd07ee102c3f58ae515de38346b08bb9070a06348e4c3ab0a95420e16a8ab10e92166c2cc86910ae600c480d8b8301fa405a62ac0090c86264416a8ab116e61d242cd80070d22178c389908301ca377c01787e115ca2bbc5df8d610c36179462a90251fad420e00486430d22178c389899105aa2ac45c180fd0fc22b945778bbf1ac2186c2f2803718ab0fdc7c2818c806f1a4416a899115622e0c07e8ae5177e186c2f287490b363f5c07e80090c86001c01b90249707103465d4ab193221d242cd8599001e002434882d5210627e45c180fd180e261462a85e31c0a2c743f5875f15ca2bbc7068bbf183e35841c2861b12d206344378ab098ab15cc797901697072dcc84181c1001227e43a48599000e1a446ef92370b5242fc20685cd007220841798423087a47da5bec517028e32ba027c1d900de0bfc0a8804e96e726443a4859b0d220b540828b73013e2e0c5be899323920fec2068517092615145428881172e383460f920f1b0a3f4c77b896918aa255c3d8913f95962d326f0cfcd1d1e092a5bec99117062dcc04f87490b361664004869118ca301c7e48b7d0eb61b042f186030aea202a5bec2d50d7a2df25c1cb73013e0b5408287490b36001c3488993248e0fec2068319227e05ac6338031005e00b42f1912517062c742a787d1150a2e5c60f827304760b041148ba1130a141c6f0896aa27f2dcc92383fb1322264c16a81050e92166c00785171102373c62a8a850f5a1ec45cb8c1f227d491e4c8869116e6027c3a4859b23a6472600381a9035605b40178d5520492dce4c882d50012420c4fc8133020a1d242cd8599000e1a445b985cd0ae600d480b90bf2035420e841899096e700dc5b950178d220b542ad85750ae6187c2d8880b0d822ae43018d611f9e1a025b9c5e300721c4c0d68b72806f0b2c01b8389202e178a841c9931952301a6b3cd670ff61e1c3604f3193f21d442f14e67887e0d4a6b3c7910ff527c63c388c784a20a223a4c0090d2200ac46387490e9e2e3c3de8c65104619ec301880b134a15d42ee80670c86027c09c82d5112203f46b347498d2200ac38980090e9216c42ba85dd00ce028c321809f13e2399c09c8c929ccf0b5438980090b561afc35e875b192e26824f8c7a905aa3a24448474993e21a4400482d50e9219fc4118b7d90f218324f8c8c70d22027c4f885dd16fa19ea3a4c691118e00ac38987490cf63cc42ee806705aa21e44058e6711213cc634887490cf6231c5bec57510f2202a4f8c69100561bf404f89f10bb91d26348802b1e6204e43d48691005600245be85dd0c86355480d8da90e912df637e89f18ae63cba463c6910056002416a8809118e491c2ee855b0ae600d40188b7d0d824724411908302720b5440485e522da1dfc14482d501f6185c4f88ab89047208c34151c98d22491c2ee80310356301c34892470bba00c4015857305aa20244638b7d18ce264c36080350ab6002420383fb081a3edc54287cf177e19ec2f2916d0efe4724144524987ee3e72923c8c710121a44015871300120b5403380a30c86027c0138025248e1d3c5c784990f7a1a0c33d813922da1dfc4d2828901f630f40c35247992e264a922c4930a9d399e73f80fd13d232345df8ae91ccd00ae2f0802b0bb1490e2cd8682a4832ce45434c5598aa264a91fc4870a9148f60038ddf1ea548ee0c6818f01d601ac5155239838200240038c0b1bbe40a41488287084e1dd413352379bbe068a91acd7f1fe148a60398f22a3870d9c3064d559aaa26127e5d0f11e7f02a42ce8599217e377c7e54ec99f16068a716c59b110b) (ReplayFast.packedGroup 6 0x4ce642d808323292bb657091f90fce4c643f5872315922bb40c691b9053a005499bc273266b2f4c1c44aed93d227bc60f8aeca6634c6499887eaa5c71afc3e792e2a667140467a53318e464c82997c363265b293c401532b89ca0d541a782cb07054ca60178640a64f21d467a4afb95f625aa666cccd1166239a868c74121a1154648789950aa2264c992ce71191a27bc5748b1f26324224991d1f926432b2c98d531f908623a298dc8e711d6213c7cc53198e2e1ec43f451f98f5a1f9a647cdfb06a51546487931b014202b40339319132a1cb48fc8d390aa20c2c3f59279191d47e625a83f323f14c6e98c9299896a0fcc7628cc31a724a641a94ec587e63b1298cd3191325376621184431bb14c6698d8e0d162e29644f783f3096a06340c8813900ce239c45583511dfe330c98c85230852156426983e4a6370fcc25a931b121d4c765cb8276a6370e241658f8106a54c661a9844720512ede05683528a530fcc2948cc3176e0f7a98bc1390292317218fc3ed09f2442414885230382156425a8d0f253e208418f53158ece258a989c0f700ee062a988c68f0b321782987c4f907da1562986c7870f221b02985c1ad04ed4c264238bb2a60f217427d8da4a60b1b2c2b34e119c2217e2981c55f0c314c065d58a4ca5ff2f8c00992daa5fb1d4405690a5244316742cc92fc997f48842498cbe83eb08dc11c81c503821b040fa800c910f221c44c880aa5fb47dc97dcf5b217d4be60e28238a5ef214c5d952f58ace185a979ca711606218a978c56b0ade15b431292f10f86228c2f08ba510ee16742cc8681001a1b0406b8782a5e315ac2b686250b9e1f0c45192ef90ea19ea976c8e72332187a975c0e50c354ba60a3818d002247fa973c4df01ba099a970c1d30d822db497052e593922b02971c93113014b860fb8236a5bf245c4c052d78efe099a967c36507c14a262589288a587152c8c8854f0a2214544db848714d54ab6544926d98e6238a75dc4890a9d328e1a88399069d2b3e936898d01f60b54956926d01e603e407392c30d36328c3a892d715124b3c639806723523aec47388eb116a21741f5830f0bc22b3c7228be6a5bb38442fb52db9ad6274404652d997ce0f82967c0fb01ce03e4079926d255a328c96b8a89191a4b0c9678b210fda3aee3a8869b05aa222c8d4859b254a4b6400685ff254e02b442e88e311563aea96cc7510d36002c7b152d7a586153c34d84950a96143428b83eb23522b3c85252d585ce202a967c7510d3635845dc87ed0a9e125405692cda4d21782651d2ad092e46bc95680fb24da039c07c80f325860b54651806700d226f496692cf115a22c4969c80325a3213c47552cf91ce0b52966c2d524d23404447c69b111e1772651d2ad01f6039c07c80f324da328a965c84f11c54ad6288851514d5328e96182d525922174421884f1946239c16a88ab115a4ad2964c8eb05a9328e5d989b717563c040a08ca2a58f2c8447552c385aa216c961806d145613ec78052c385aa216c9618a89258b3c048dc9274a5870b54960c85b0a1508d61018234925b2f9c5e78cf507d641fc1b48365101610a449684a31f3d4afe28b8c42a11f423c2e152bd90b641c273ac85b11c1392e73a8e4aa57728845ac8966a57312142488a6c9f0723ec8048f82a56f293c35c52b58f9249a458452b3985a2d5a958c85b1a154abe2b78640a55b49b44ca52ab8a162d5a954c5fb0c814a9e34d85e0a54b15bc05185daa547170c2e386c50ad14a86177800ca53f0fb494ec36517d94a0e5348a63145e4a0a94dc89d0a014a661f684b505c6148c2ac5297962a239a94ac3b9078221ac1b0526d81f203ec936889ea4fb148c6d7526d81f60b5493e926d0fce2ba46398ae5183e23ac407896aa4fb03ec16a926d0fce2ba46398aef145a35845728c1f01e6039c93e814721ce063c4738f99115e22cc5d589b7007e2d2c15582411d2d49fe2b68f8e905b20b402189b8a4fb49fc93e528d913a2f3a93fd27f01f203ec93688ab251a14c41f591a91cea0c3c77883950ab14a4e1f58d6d25230c3c8d4528f855e1164155528d8fce2bbc5dc8ae5183e152c2a785150a224a2c3f38ae5183e3ee44db8827235143a62fd85ff0bfa43a2945d1e514d54a265b591a8a4ff49b407d80f301ce1f9c5748c7324fe0b54487928790ba23aa942c85d121d4a0e19b8335085a0b8293fc7e715de2ee42a5854f0a2a14442438a6d14d62eac8dc927ea503121c2a7527f80d633ba93ec0fb05aa49b463e527b89de10a293cc149028e2372936c0fb01f21ecc936927791ae46a293acf7f031d49ce7cc88e69537115c1844a959066013454d458b85aa216c5648acb152a28ac59985690b16205422a46218d0a188434152718e5a243a937cae70fd549b607d80f915b203cc0738e77121e1ec43d6926d0fd61c845648acb237228ac036818f194a27a464685150a220a7c5cb8a8914da09c4217854ea4db2b945778b971ac22ee42a5854f0a2a1444153829f031e09c4036842f174d39de67f82d495b31ecc3d4868724d617ec2ff85fd15b243a25c2c6870d06176c0bc8b8495b31ecc3d4926b0bfe17ec34382d524da2c243418ad916ee3c7473b526d8f6649a2935c6870cf649a62cd91a8965f1a1c445889d1016166c33d85fb0c4a2cba8a4c687044649a4360859903ea))))) (q (q (q (ReplayFast.packedGroup 6 0x151422883c0a07711ec81d535f85fe272a9abc5af00ba018416452c184ee09cc1258c5b142606dc4eb50eba1d60ef2820ca591c1a28846238a850a9641042a752a980de12046cb520d8e5e3062889cf7b14d5421623e8a6aa00f334c2a64ec78e5e3052713c8b50b021ebc32d4c2385fa12046118ed0939b0d64076823d139a287c13743a9876a0ea41d983811f1a232c52c4d898a9e334e42f84fa8eb31afc35e875898971ecc6258dce98f322d434accd30fd1082e10582b086bb06c41048a6d241a0aaa15cc083010a019c1ae823b057212d44d2865f187e1af412e87750efe10a40f782370e8a1d4c0d681d5006a00b442d936b01f623ac58b8b9704e90ae61ae808300ce1a5432f82b9130d30fe32f936116da1b0411c8237039207bc8e2899b84b210a232fd36104a24be215cc35d132208ec15c868901f609cc50f8ab518e6187c2de88ea8573019c041865f06ba1a544c89361131e266c3ef90910f961a0433d8b6d02ee0ae42d68781182320ec4c0499b8476020c03380fb133609cc3a992c1143d266e9b082390ff6359c36e87750f491a561ae865f131e020c04284a30852093c12e8b6d18220b5434a8c3f0ff61b743d2899a9823020c0428b75897611e4334c85b1959198654484dd98e64c6a1aec98f09ba0d74889866102722dd2330c083010a12d423c935f187a30421aec35d0106019c334823886bb0d744c8865f131e020c04280670ea62db488981ef045210a481b82c51e9226544ae898125c620f41a8834f082a0b9226ec99106ba263c041808500ce401c986866116da13746c88f5d094631e476344dd83de07b4114822308520a2c14484dd09d22e6c0068415005e0d4a330c0670106401c98689910cbe263c0428d671c4e07bc2148661058a13449ae82210cd119860f681711e920aec3309043038211e425d828b0512216c26b803119f626043c18b19122e1b0459c8d891281401e4c781f10e76389e16090ff1e9130fe16a80fb0d2a0d7404180671b8608e44d284790a9e4d7c5429085177e389a608c68901f60632334c98f0106019c9b08669261a4be47ae81c103de07b400684dd085119a6033808326c2263c3348b6d0e8e088c0ea8d91058200d4016850d1cca04e465780fb0d121f7c954466980ce020c9b081ad0cbe263c042823703de07b421486690d8207540198c110ff61dc433d91430b5930464c7868901f6304416286610fee25743c14c11a6ce287698e8a848cd3263c0e48f4916e9197e4c7808300ce22ac9ab93610cbe2db436082370472072436e81ef03da3d243e58429001a09641628c11187e4d9a32fc067010602149ab865f26c222ac1ae898f00da01e435e9363047609743ba877f085207bc3a28237035a07543a98007006a00b49b2936b01f628743348695058e216c4748e65200e2c8250ecc5d02722874138536b8d1219029b1c98f22261af40338083010a4d5c32f936304720754042808300ce08e401981ed03de0d7441c9369863a0d3a9b3c50d0a96149241cc839069d4d8e3fa9362a6cb20dc2d65363810607bc214898f12ba1e0c3398ba089bb05c430284dd0589197e9b0898f261a4be41288f5d03de07b4214936326ba088c128898f0f96410c32f8dad09bb13743c14f5d8e8a407c16081c11eb94be65b692f90d814d8e26b84d10f0619cc162536183e21cec11b53579156263c042808300ce11e425184b5097610a49ab81390ce619a47a4935f26c206b40e0854f150a2a245cb8c7304ee03ec73a82d4a6c3370c39d8b6d04ba364428684dd09a21e0c9ae87df01f632ba9afc479131e07c411487cb1ace1f7c07d91b2a6af263c0419001045208840418085096a22ac4c780671b864d5c29c82c4a6bb4c34145535783e211e411d824f0a9e2a145448b9718e630443e587df01f609ca3f9c8e9187e15321aec98f01060214033817b06ba346481082c7058a07bc0f684291a6a137c12e800d16da1b040e4823908f212d425d83cf1156233c42d91b0879f0f941a083e886bb05ec4c78083010a019c257835d0e8a36cc16082c7035a08ec2868c330a5d0d764c7817b0106019c04281f103da0d749ae8747095e1fcc00682e9079e47049ab8c5d0d121a14280822326b604cc40f80388fe7020c0338085131e07c40f6835d26ba088c5b684af02f601b403c80b704b6001416289e30a1a14bc0ad83cf05c6110417585010d021fcc87b828a879f4d5c1e78684a6bb12bc0bd823926b2111c0e593570d821a1412d83cf05890d7604181f1010a12bc033835d04724d640e586050d810d762f2808303da07c404284af085605ec4c780670ea62db430285fb0efe003416282e90a1a14bc9ab83cf0d061a541ae935b87d60d4a1aec08500da01e467d80fd162e2c847068bbf17724c0c2a38385071211fc16f8a2f1ad60d7412343cf87b60f3c1a45359847208dc0e3901ca6af16b4187834ea00b346416382c503de40129aad0af01ea28aa857c18d032200f485753538386071468c9351a03647029a7ca2d1ac205040c7803f05614d3603b8baaa69700541c1534996121a042ce8dfd26794d1e3b4826ea68b21d44504261a5c609842725343828201a40c4534187e641fc1f0800d061e330c06b880b1a7210a443b84e4a6670b8c173852326654cfe0c6819100ea46e299ec68702e619bc99dd2af0019) (q (ReplayFast.packedGroup 6 0x3b451382a92726076c0ec8a5f1c1a4752513ca2714522e5c13886cf17c63654037935ea72b145c487443f8ade17742cd880b10ca13dc5f886d10d821d7c7aa878922a61c4c00781ad00660744211842b087e0c741a793910f624aa45908b5b12d625a42fa8271172e2a1487253938552076c0ec8d95214e2eac47f8f99077d17d616a823f139a255c47f8b490bea33ac56252a9944628341388299042e4aa410a53918fca4e3e5779233977243966e7890e9e271a34872938f24663e2c08f856f09ee3c4a919c68d21ca4e3c33f859d0b323e4c3ef9232a71f17ec3128b8f0bc548ce34086410ad61f0a872c68d013e024c7838f8b1f2617fc33f85990b9e3c4a715c68d023e3e4c3158f8b1c55321e0ec8c8685e70bcc0e8803887534394490420991960e0410482711436287c5128c7311c60ebc9c742098362082458f8a4511c60ea4199820d066908260d88c47009e1f948ea851b04110d7652c8e0d1442311c58b82710fca238c38c8209076e0d72465c2cf01fe4cd47f2435d9442232c6238271251e0d743f249cd848248ca2fac2d5116615bc0078f99136e2abc54e8b4b164a164c9c88ab312ae17d42678271139a287c5d58a6303b201bc4e553918ebe1ad45b189050bb610ac2cc82f30d821b7401c538f875a0aba88fc1b1042d208e14e829f0532208c7034f1199ce2ca2505c29d053e0a641e08823842e282c53042098422082410781af055a41bc5218a288ef7208c340859d0b361dec006880b10f6038a22ac68d1e22115488f4f1181521a347c9859d1e21188e2b586230d82166433f50eb9f26068a22ac0a90d1a3e2c2b785dd1f1602a43468455163a2fc222ac5991f16047c2b7868d0cde19043ef82d50f1205ac7aa816d0cee02a433c8b2f0afe003c0b081390ebe1dcc22a85a894e744ec619823f12ae2d244eb88ff158911560548455081244946e78a85183e25a4539886711664e32539cdcf150a2a246398a8313ba145c47183bf10860d6c9c644558822243c42e8e0508aa22bc1ad88e327122c5c59085190a3638344e48fcd21d60e0222ac85d08aa22cc18088e327122c5428692df14e511569c68ae5166e1f9424787b1224e2bdc75e88f905a22d6c241845514b62cac1c0835714cd449e5d989b715962cc4893538d972e307c4b58fc512d22bdc47e8bb3136e26ec5a581bd12ae4e2e2678270a71321744718b171642307c4e48af71c0d4e1e874867e87330e6401c538582421ecc9c283ff260e4dd43aa869303463e2c0b381c117c242fc5cd896105214e1609087b3035606843498f8b02ce07049ba82e52706128c2578b9b08520a1c26f8beca7071d1481484710691411e82387eaa7030fbc0b681a0a6ff1ecc04d8bdd0152302c7c58bf316422ee42a5850d0a2e0fbc1b3926107c94df63a08f54a6f721145d950c397e61674861537987ea4dde5ee81a091132224405537590be310a7f9c111023a3fca9b9c3ff03494dc61ff81aaa5cb2194405523f88f6339a90fc6b90e421f8290dc0e50272068a8f0c69f221b217c7c44aeb8f522baa820c87106b217da764c68d1d913ce64758b17163e2e5c62382770fce039408287b31e531a340d141f3945a3ce20cec559033a47848a781f31bbd383e02f83509a43217c5754d15863620244504c49838a070c81b91c0978b2b2c59346f7892e253218ac32b085a0c52192c105064a09dc50f8b97156a2f446398a850c3e186c1c4838511ce23ac2a5854f103221c421684c51052145468a4325820a0c9420f85150dee152c5428a89172e38345df8c7304e60e241c2861f0c36239c120823d10d620648df8a518bf22abc7cc4325820a0c9455c8bbf1446296c58b920f07120e1447388eb086621ac40988291a290c96082861f0c361b3401083250a96153c288842f19ce41b424986ed0712383458b88e711d621a4408882910050c965428a8715122e5c7068a4118e6483c1c4838511d61bb44388325065a211c195921e8def041420d85150a962a145418a89172e38345df8a2518e609cc1c4861f0c36239c11e801f0d9a19243268f8d1972317a376c0210866206418a458d97722ae20f3c1570f6604140f3851b0a2e14644c988b514a22aec32c85e70b1a0a5e5e28277143e2e5c55a8ae52435079e14b810518921ecc0ab8f29047a08fc0f382ff20ca1bdc376899283cf312408287b302ae3ca4120823f25ca079c69082771436287c4ee8bd1078222e46d34d218f6604145e2c6c90d9a2f12624c6f7132604143d981571e52090411f82fd20764b945428a8315162e5c5128c4704ee0ac43f186c903cd1bde08287b302ae3ca411e8241047e22d437b82fd0782297c5308b97177e232c13b861f05621b349b846f7916a055c0828a51144a277455d82b1221a0f049b6865b20ca0c0437b8d2110be214c68d458d82ae1ecc082851b0a2e264c45a8a511576196432d8c490dd616343f18e0f1b4d312635c8ce7059a348442988471a7929465288b151b4e211c685429782ae1ecc1588a2515c61f9a0f3c1570f66041414b9371078222e445a899303ce0b44376d0410711079e4db88031592079c3768ce70fc6312491f5371820a297c5308b971c1a311c13b87e30dda08246b8536f8bce186a972c35b26da4b941dc536d8bd222dc32c4e5d859a153c72e8330a6cf31ec5f953638a26) (ReplayFast.packedGroup 6 0x2742ff82d515e6302c4558e4f009d08264ca82d5013a17fc5798c1b181622ac53040b5a0f22c8204ecf9300ce013c34682d506ba289c04e8bdd016a1f7c4ca898d10be22ac46e897d20424ab47db40b5809e0b5442f868d1f2622ac0d380b50e261cb41048c5d0f524432104c2d50b5a1c2c43a91a910162074104841111b9027604e804f0e5e347c16a40b591d22c6458f8aa3188e171c3f0857f0f52317204eca270d1a3e4c1ae88ab009e1e3c3ef87c318ba1c3452f89951f26069c16a809d016a0fd49568a2894bf297c16a409d85aa0274530d2ad2489289e455804f05aa3e2c0b0809b013a2bcc72782d511c62c845dc92451329208e028805718b9188e41186230bf622ac027868d05aa289c048805100ae217c7b78c5d0e5e2baa513c8230c4617ec35f88ab009e1a3416a8f9326ca0d743ef876f0e5e31743f58f8b15d2027463991a09047188c2fd86bf009e1a3404d8c0b011e3e2c08993651e1e0d72311c6231046047c7c581231f2617ec35e86bf1156013c34688dd0f9e31740308a2714c23ebc3ab890e94c30b546928a28944f3e4c08f8f8b0bf61a343e78c5d00c22374455804f05aa29844ca48238c46047c7c58f930d7a22ac027868d05aa208c7b787c300c2289c46e8a6194522a2463988e314bf216c4c64a298a96373c8554a278d7e1f7c35e87c3009e1a343fd875d11a9286e4108a0a9047208c3114a0b87ea0d324e3c8e90cea1702411c8ab009e048c0728f8f05aa226433cce4f10b62bf233ac9c7163d188e2fd86bf1156013c34682d506ba1f7c794816b0c4605b2339c0ed0fbd188e473845596422c7c5dc8c471e0643921aec64110ea207c40540ed99aa0b52027c35d0d1a03b42ce8f93009e19e40d142f3986e07fe0eb8216809f0d742ce8f930b3616640ff80ed08aa1a3403380ab0b9e19043ef8f5510ea46a4405880d1196013c39281b30bea0bcc311866d8932243a311c8ab043a281461b8b9715ce09c43f2882324c117d624992450baf30e410e404f88aa02ac16a80ed1156013c17984ad9a4a4912179c35d0b3a3e4c34681ff0b9e03b405582d50b3219043ef845500ce19d433c88ab0a66243c163885d09323f0c0eb88e304362834590404f88aa0d742cd859d1f261a340ff85cf235216643208f550f121f7c05582d5119603b443a8f07016e174c2bf804f11ba202c40682f2809f22ac93087b10f5a2b245658a2b169a0bfc0a8804f14c22d641e083bd12d21464246c86f12ad0d760ff868d091a3e2c1ae92511cf61b442eb448d813e3be21aec1ff0d1a31741ae8f2e887f211c74c435d83fe1a343ea8c5c8533238c16a41ff81da1a342fd85fd0ce617fc3368f070bba2dfc928856f0ada2d1c36040ed88aa1a3478980ed03fe17f42ff829906ba3c1c3418b7f24a23baa0ffc1ff01da1a3433f859d0b323e4c320856f0ada15ac3bd86c086bb16747c9859b0b321a342fd85fd0bfe1b0440585771e0e003441085e30dae00e214cc5ff1e0e2dda0ffc0ed1e26115434682990ede188c1ae85d90cd607fc7e442098aae25320ffc68d01da0a643b7862308aa3c4c1ae85e301560b542ec859b1c5619ac8d485990d821b6c36e86c30f123d5478380b70126027c03387a903fe082421f836f06e6202c4068821091a3f0c42e84990fca3fac57783f90a62291c6d782fb066d12361aa88cb091a17d421484ad0896141c48744ad885611e42568feb0a9e1c645428a83183e28944b58969120a2c8c6b58c7f03b209044aa82ad0a2a091a2fac44d121a14f423b847909423fac2a78719150a383460f838112d625a41668905164631fc4aa8246891b0f140d3443f81c6098c26d842706360fa21aec76f0dfa454c5b1420985aa3c4c22a868d01da0a643b786230f5238ac2bf85990b3619ac3c486c10d861b442f18f07016e0bcc3ff880d10a60b44405887b01c608ec131820909860d72179c5e31e0e02dc03388cb05e64e4438c843f24662d6a21fc8cb12d625a4183843f120a2c8c6b58c7f03b2054412089cb14520aaa21fc48d059a06c41988a3f172e3834138838106b62732183c2ff14c626f44a886b885e73f0c42e84990fca321c5748bab18e63e64471429981da1a3434186810b3217ec2fe85ff0d823c1c3688b7e81db3c4c22a868d05aa04e40b58f8b02da059c04f811f0ade2fc42ee84f70e2615fc2cd86770cde49ac3208f550f121b448a986c10ebe4e541798307053200e4165882101d90a662b784f717e2454c36886c1272a1d7c7aa878905aa17742bf8713001e06b40e8843f085620349c892a916b625ac4b48299229a09c411f895716922b1421089b1108e01bc61142999436287c51289dd17a2381c7e68f9914c64e4c5d5829900de26b2183c00f0ffe2194457835b1016381c4108a5f14c2277401c8b971c1a311c58a81ad04e20e043f288e30656208a179d395001e0c1c0e882f300722194410880a860f108c17484b126d10bce9c887b1121e373c5428a83172e307c51289dd12d60bcc619914d03624e4a179c96912d60bcc48189cc85e708fc4b58969139a255c0d988ff16922b1421088b3060e1134505831d08f211f4204835081db0b542b7800f05e610ac9c887b1272a03b45138b2116b625ac2fa8968944f296c9548107071103b699b80ed144e25ac5ad8b592552013c5f14a27a66e))) (q (ReplayFast.packedGroup 6 0x1e9a14cc7290019099e084868d03ca1e543e487fb132a49943898123009e099c0d681c1004e021c0d18cd11ab5099e34681e50f2a1f244ca8afd0246042416a829104ce1bfc38e816d053206ac208839a8dff1a340f287950f921fec091809d02d627c434186ff0d81099e0f281230f2a0a4414484d5000e1a343e487fb15fa261c04e804f05aa1aec35e86d304ce4dac0b591550bfa1a0c1cd8c870b591e9e7c5800d1d921ca602b868285331e5478e802705324daa38ecafd03ca1e54091809d0d1a068c340802705311716013800c85330a4414484d525ad07963468aeb03ca0a640d18c0b0f922bf214cc68d013a079414c878f0f8644f22c4c7290366087214cc5890212013c043899509260b5442f8987248a2a1c520833706722a246398b39154630dc5428c1f172e0a64346809d03ca3b642bf88e30e3a26343998ebd128e17147e88f828e3b20c4120896912d63ee41388955086e205c5628ef5161a22f22c4c995021249145438c37009e021c249868d013a079461c898f15fa1fec839871319410a66346809d03ca30e44ca8aeb02121b9c3ef8299131e43e40d18afd0ff6302c839871324ca49140eb8c3a8533265437387df03ca261c16a8aeb02120274027868d0532162478b81a307de302c04785ff1e824dac2d6881f1012228a2c4c493010e491438e81dd18750a664ca86e70fbe04240278dcf150e30dc14c8493010e1c7473142998d1a02740f28c3916da1f243fd41e5930e265416a804f0212217c09c816b1f1605b46688dcf001e2a145418a89183e28946398ccf05321adc0f28589047e08f44de8b4f1d2d162657987a683cb01cc17f81e50b12272a14cc2d502da0424027885f130e26540b58f8b19a2373c5428a8918e60a644598ccf150e30dc60f800f1b2a08f4120823f12d625a44e68a730e52124c8704d9582da261c4ca813902d633446e78a851506289460f82af186625ac4b486cf0ec61c2a667c8af11c5321e40288a295e71bcc1574aeb8d1a027408f8f8b0f923d0a084c68d021210245758ccf0cf23e547c94aeb82121a34091867883c720248124109809e1a3416a810903c6306c0898afd1c720fd457587da83c7078c084809d009e1a3416a889715d605ac0d18f9302262a7e3ed8a9f0d05078e0f18ccf0212013c34681231c720fd464381a31eda3b240b38af30976070491c9029084e108c2828982990f1a340918e3907ea0424027809d17ba306c2ff8af31f9113ee27d901683c7027434681e30a96153c668849717ba225c0d18dcf1f26044c09187db2161078e0278a5f05a90426667804f0d1a0b543e4898d15fa216c60d8987112e078c09187951eda068c76487fb0a2e059c00787131b2a384c2a38c87150a2a1c54488f91c1a2ce4639894511c620bc457810910060d6451a89df85be0e02084c2d5115e22cc7cc880313be28d408482df0711384e23c8497247248f40e08b6d04ae41ec8144d95891623f4643c54724822e4a0f1c68d0f922bf460d8897199e078c6434ccf8d1a04941ff8e38990f0274346816b190e43aa44bc16d07ea06a20f1c7c915fa306c4c382d51b2a152c5438b39186e2a0c4ee8a25150a307c7068b97199e26340278fcd115e22cc70981391f16003c74c8ebf03c611fc24588971dd60d5c5358af7136d3bae2a58a8313ba289454283b900960ac43d387652719225e85388970771078e45988af0a962a147068fcd150e2ce45eb81e313713afe60f8fc50e3625a49c689cd0ec60aba0f1c8b3115e152c5428c1f1f8a2a1c59c8a83144a383442d8b93128a2f5c47e8803136e28d416f838106ae29ac65c81e324c609043d34e998e66125c5eb8f99175601c4715c1d90435384e16a8ccf11661a343e48987131a027402781a30d0203947c9862b1b0a00ec3fd90dd0e26424c24b8fd09b2b1f2457e8c1b013a1a3466881a303523e4c1fa8517190d33460b5851702d9333e16a868d0f922634027885b013a238c5148b171642143460f8bb90a9e11e424b8ccf0ff6424c0b58dcf02d9333e4c387df0fea25a411b894f0e1e2602643cebf131e2a7e0308a9e987317ec3de8680984702743468afd0d021a0c709800c97c721449bd4b47907e0d3257ec09d0d1a05847fa4af38a2e4832575cdcf15122a2c6398c47238e3de43f587e70e421eb45648adb9ef623aa52fc85b09f5289e7bd8ac88e7304949b9409d91ae027233cc4091c71188e2018ed6813b02745138f6d14be1ce402782d502d6188c455868d034603947c9811315d607b433c8adb13052bae0b587db20e51ce604e8a271eda05ac311868d131e068c089907314be0274513868d02d6068c7c9898f0c4622ac02782d503da07ec3ef87fb0e722b6e42d84972361297e4ca868d013a289c0b581a31f26188c0278a5f14c71cb439784b903da478a52fc04f05aa02745138f6d14be2b6a513ca63009e289c39682d510b622ac6674a27944e265256dc68d081206ac7c98f950249298e513890e94bf22ac6684a2791ba145c5134a29988223a2513c8ab1a4e0b524bec6cf04ed08260b683ef0349027604e8209131e25f204ec09d012208240478a27009e0b5442f88ab14be28a446e4a5f841226524bec09d00a2014c4be82c69453145c3f94a278926126446a470b95b61ee2104c2d5009e22ac04e808f0e5e3344048409d8412) (q (ReplayFast.packedGroup 6 0x2a145448a8b183e31cc623899b8fce20de354919111d625a4423876312ae26dc5a546a99f72239a01ac235006a243c4c686a91306272c41b8a7316422c7c5dc8c470a96153c8fc87eb0fce144428a84870d8e266a539c90f106e23ac8c8885f108e4b0c5d98a8b158e311c3f587e70d8e1ec439a49cb806a1aa44c68235121e260c539885f1396239c45688af0d26430c76f820893972c5c5908b1f183e2ee4623896b12d2152c2a791f913961faa539cc8111d62c5c5908b1f183e2ee4623896b12d2152c2a791f913971f9c36389530a2a121c4cdc7b113d91b8e42386e2906f25ac5ad8b57177231cc961884711d51b8e45888e88d53263401a8d550469111e28b81570561072e2118202806b26343548235006a30ac41b81cb139607b40f881ef001a10a4088825906d62be40d181a101c6101c45a899b17421ea486886c104721b84886869f0c1220248bd41cb906e00d461586e3047208dc9ac84470886072c0f881111af61b040d087d304b6101c20182c5116a143469346e3806a30ac3548a730e8a07b4006811103421b8c2034a73a1a21f4c0d68223058e0b042868533047630ca41bc03518561aa43ed8a73046e1d141608713035a08ec41b81a30dc61a62539c6a9006a30ac3ed899b03da07c40068111034229cc12d8605071a038a539d0d1139b1b044d6c1cb0471266e81b89cb058a07b40f7899b001920de0728b9f04dd1e8e3ed90371ea2182e81b842909aa0b1201ac60b073600d23bac8b5234244341bd8b1f0f561ebc0aa814f188e26f4823460b921e04740d0816b027206ac603803515f2002411a837b0eaa1a7c11c823726b207240f881ef23da0af4360842912ba1e8c3c188790c150dee45a91a116422c7c4e48bb9188e44cc2a5854f225a44aa01acc07023a2be44d681a102d608d400480070d521b8c11c823726b206b40e48035006607c40f782bd057610a45f686c106f61dd42ef85af107620dc4c049ad8d52047457c823500121b8c11c823726b206b40e4803503e207bc21486c10eea09745d0819b22491dd63af84c319b21c5439086b91596286437f8a1f18e646447cc91a08dff09dc13880bb04951b8e11a875510be47aa354c1210d52100c1f786e3038208e43a2871321a21d4c63781ef04a243ea371c6a90736048437f81a30d52101c4d686e30eea3d2c14681ed04a2478a3bad1d7139a43443aa8c0d0eea1e2c3558f5d04460a1a4e6c239046e070c13e81ed03e207bc00686c108521dc41b580e2935b475c3a98237135a1fdc14649ad8472070c6f981f525c23dc2371c6a908060fbc28b81210dfe068c20382350dc6013c3498bf3163e311c4c193850fcd22266728ce68dc7145c45a81570dc51bfe35483ef0806101c09c8c2b1f16145c45a898d0dc71ecc0f9c69511ce1c4c59081f3046d1aa63548121034208d40e082390e8a1c4c3a987550dc62e6c0f78cd91aa91b8e0e0923918a91aa609081a1185608d45ed8f8b03561aa445a88e7163e311c908898c8d533554354423587fe2f7437f8235024223cc0d5423587fe2f7425d835305c60b9411a8c2b0342272c088901c846b2f7425d83ff0dfe0d4444486bb0e9a27344d6894d0dc6396411a49cd897627341a8488997ba12ec1ff86ff06a20d4c17282e305ce07544448744939b0c4c44249ad907a2212444c05f08e2080c3878741129a24544cb445588aa23aa37fc6ff02422224088800d09762f741ff89ad1c1e272e3a282370e9a07524d6c4bb1d6d1bfe48788890dfe12ec5ee83ff06a20bec0d0813918563e2c28b88b5141d222625d8bdd07fe1a2a37fc4bb17ba0ffc37f81a10d162f6a37fc4bb07fe3fca346c1ef1a72156475b8e648903226c44444639d1e2f4c907429980de05440ec82ff1359099e46590a90acd07960d882768213146c24081db08c502763ea8f2e809f02743d4804f03ca1bfc938829902110276133811f1f1602743468f428dff079413381230dfe042416a8125023e3e2c0898f93009e217c04e868d0e3a302c4e587130e521a0c0308dc51e71272e16a804f0212079442f8c1704ce0b54084868d009e027408f8f8b139a125423c81130e3a302c7c986810d0617ec03091e28f4f1ea4341471d99a6491237fc2670246047c7c581131f2602743468a9e84cf013c16a81e50212217c04e868d04ce1e9c0b590f913961cbc16a871d0f521bfa38ec71d0afe386a4e5c09b18cd1e9e53981e50f4e0424133800f009e121c249847b15e6272c57591f9238e1c845658a6d047e32c2579c2670f4e0424249809b08f20b5400480070d1a16a491c9237073610440b64aeb83ca272c3f54a738f4e273602782d51b1204223d3c1e5009e49c416a8cd90211169e00481c10136243c1488ee917de1afc35e875717c1099e0f2804f0b4e1cb416a810910be3b2460b82668b4f243c7c5809d0d1a1e9c4e68c230d021a0c133880d0bf6169c36086c31396226416a81e50212013c42f868d1e061fac38a8c6723f22b2c59388eb162e2c8460f8bb912d6153c2438904939b1e9c00581e51f16013c34687a913961fa43978c0b0345272e08482d51852013a3d3c2d503ca0424027885f001a2bf4394c7a918ee0b5238ed00d0fd11bfe341857f0b8e2a8c8bb429985aa217c60a42679f1602743468afd0531079604e868d03ca048c3e48afd04ce) (ReplayFast.packedGroup 6 0x12d42138d91225208a459788b502de0d941f0800d063620fc2b785de880b04e40c680fb031e01dc035806714de21744748f89163e1ea46238d910fd608a4374911d1e921a1c5f8438d871a25641cc838d0a4a3fa46c882c5027210141f683fd1fea22d44ae900d10be3dfc537500d83e21b047a48b1d014615cc4894ff5871a10144a788e71fe7300458b4faf83e23d547d74fe987fa10149428405182e0fb2737c1271d950e3627383990a4a0e3427249138bc619942ef4399884a093c12c825d0732244c2ab8a63963a27e47e88e6f046e1b040e491c492271094292824f04ba137c26a839904b227e42ac84b50972244c11d8273143e2e5c6468c7315ca06440c687e700d601dc09c87a9058e07b43ba813d17564c6c4c94913963a039407c80fb15fa2fb416a889f113a15bc019885d1226370c64081f10d821b943198e048733093c26a85250732156425a84b9010a218439687eb15de2ba46b08c73032203ec9644399849e097412c823b0a4a109c2128557073234347d88a6301f247ba7ebcb9704e50e661278259010a3fcc7f48fd707fa217c1f6824f04ba096429284250aae305c1cc8a638e26298c7378239001a07243604399810a1fac6498aef0272052c6b082c7204206448e286c101ca03ec1cc4fd780ce27e46868fd71fe502ce0598051058d3fce16a89a1080a03f47864fe995c226227ebc85f19f90e662bc81c907313f464fc8b1d04713f0e02881809cdf1aec0f88e6e984330844b54fb5a6020d8a7d8c3fd11c926b63608b6d135930fe214825904ba343461f4faf83de07b45f790548d1b12d41fe868c9f2b21747d84f859b220b1c06b82649f07085c10e803f03d53dc61ab850f077d3dbe0f881ef03da37942788ddf1e953db62f4861a9aa7354c3db87b5159537d6243854f059a37d250eca1d0a9d3d4620386a71d693d0e3d587e69e731b1c4b54f3789da093c0e28dc3050e07b40934de786960d4c2398de6976f330c21448a989762eda2d9c36507262e541a5413788562f9a099c133001204da1d2c8a9100e0e92130c42704c1162e2d9858a9e5f1ca43e44f29a5e20b522a9c3fd0aa53c4e10f9148986705c46194f0f8d0e4d22785c00b20712bb607c8aec9cbb121c72e4eeba62648ea596c05116593b9e02e933c997f145c65f488fa4d2223a764c8151f05315e3ec8c569cf31a1c73c4e8b9d161f22279c3fd09e50cd645a83349d7f22d48d046f788f21bda74cc0fd23a139a642e92bc9ccb1e348164e63810239a272cc72d21e135de42e8d769c73052c7c24e1b8d124242709c72d1f8537465678dd0862b204c18a4e0f82f64d4a61cc68918713716273929e9b2b35148a34d8b8d26480a6adc693249d349629a9048981f001c87a42818502303a672c8dd1fad333e46e908a921712c4485463f8d2218fa658c6891edd32861fa8fb4990f1a4c7854c238d3e3fa2586cbff1e6d0ec606f92d6846b00cc909419f8abe21642e44035806a067c586823486f709348ef8d9e833f00d42038ee6832f23341f24035931a00d40cb8199033e02a411a885f1816019c1bd8c23121e1ecc4758c1516422c7c38a8721148e27245dc8c47076247e4565854b0a1a145428b851107be29b417d8487066d308e0cb8035015226341bd823510be243c611850d1885308e0cc819f0152217c6058c3b11d22c845dc854b0a9e11ec2438c22987722ac45a8c2986ce0f92611c0a90d5606640cf885f1816023c47491e1163e1ea46238c23225a0374536850f0ee90dee4c1898d006a065c0cc80a9181608d4027837b121e2fcc58f8c4716422ee458b8c1f172e1f6c611823b049a153c2a587eb04e209cc4b4847b090e1324390810120d90dee1bd898c984733241624c178f523e2445a87da8eeb0b1c1f283df03de390219ac8ab06690ec61aa8367116a145c0ab83be832f065c4c642d39a7e0a1c1448b9b03ee4c320cbc19705a600d4605811101360dec615824d0762477c8638d3f0582071480d43b1832e00d4605837b049a026c615811107621ea41628c490a7e43ea1d8c035015208d40cb8c0b0222151445a91a1163e311c1bd824d013630ac16987e10e260ec43ba82870386087c8da477597360a140f78d3e876300d4605824d013630ac088808f1e96332c5cd821f0a7e367a1bdc035121e08d4054937f26cd0cd65f383e4832f243c01a80a9046a302c088808f00ce151460b819718462634614885f016e33649ba87150a1a144c61988b50eea0dec8d08f8907622c5c59087ab172e291c960801b066930ce81087db058a037c70b936518b930a628793749847243c01a8c0b0222151405482351f662fca60bc1110a8a3b5c12288b50a2e31048d04bd390be333c8c891a1116626da2a2c3ef1e2d0bde3d489c285a700d41698407046a02a425c84791b110b4e25c8235006a026c605808f10fa12cc25382f706d6130c1128479022202dc054806715fa2ffc26a8ba10a2e15145438a89148231cc603885f232246846678339066e22cc77a82d325052e866158d9e85ef0dac1f78bdb17422ffc17b8d7a9743350472083e4973f11e47194035806a301a586cd55133d00d601a898c95fb2fb417bc82105ed2bce1f78f171b1606a201ac03513052bae692854c958f1a4c6334a9f8a2e15324e5c7b31c6500d601a84b9046a21f426184790a9e)))) (q (q (ReplayFast.packedGroup 6 0x2e5c7068c1f13922aec6238fcd15ee25a47e282290fc21d8c3d7830715960ef45a6867186b6255a12ec3270a4a016c26186710812100c42e88eb162e2c5458f8b971c1a2efc60f8abb188e09741aa84df070a0b146cf80ff020a1ea40f8804f24be1f8445a87d684bb1494275805b0ce2100c193840910ba23ac58b8c1f12d2253c4b588fd1f8a2bdc58f8c471c1a2c64261842509ca348c12e8c0b0aae298c39687e10f521d8c16381f1238a1b040e482390da61abc1ad8ef512ae2d244eb8ac508422474377876f916620d2357c3850702039478a4671864e1494275805b0986156423c84b510ba23ac58b8b21163e2e5c7068bbf183e291c62386710ede2bdc7e686af12d625a47e2915d06b623f44a780671dea13940d083330476039413a83771ba600ec03989f31f26356c5a1936f12ad1dbe4b5896911fa253c2728d230476302c8f681a1058e039409287a90fb609d49b7861f24be499a357cfcd070a45740728067034119c61aa84df1b3e19c40f681a11dbe03941c243278a4a13ac02d816907f2156425a84b910ba34946058ac301ca1abc1aa8365064e0e12357c525084e3da41ef897b1c8207b416344eb80b61494261842709aa34e427584d3121e264c35781ed0ede05a41fc8f6907be0b147208c168edf264c21384eb121e34e426a805b0a4a130c3b782c50fb6149426a84c300b6109c69c84eb121e264c3b782c50f521abc0f888b511ce2c5c58a8b1f172e38345df8c1f1576311c92f87e10fae03fc1c482cb059e12d42048c8e8faf1cb40548af712d23f147e6822902aa28ac4de8ac915321d7c3b385670d82194c30a857f0d3e2bfa3b7c139185605ac00788b511ce2c5c5908b15163e2e5c7068c1f13922aec6238fcd1f8a25ac4b482290fc21ebc3d58db915961ae45a689bd12ae0c14808422992d623f47e2871704521eac4eb8cdd14261bfa114c96b11fa25a47e28fcd0cb221b43b38cdd04511abe5d08d911b3e003c3d4813902d205ac45a88e7162e2c5458f8b971c1a307c55d8c471f9a3f144b589690cb2497c3f088fd10da1d9c67182288ce3026c1128ba0871b24244a643778712398413a82cf18bd08a64ab8b4916962d344eb8aad19661bac125865304ea04142fb405b871a016c1bb822905aa2624487885d15e223ac64084d9163e1c5c623869c873307047b043359c021f4c7aa8f5b0d81016e19a8399096a109c5f782291f5e14946cf8671038a0b541bb914f07e622d46c8838d11ce2c5c70686af046e303437e828d0d8203946fe877900b64caa357cd0d01b225c2338c2871a8a1d1219ac4b506ee08a416a838d084a2624570833500ce06b43388238866b03e413b8a1f191a2f446398deb031a0e1447383f302720d5419a4671871a03e41bb822905aa1c4c33887550d5e37ac4f489ef172e383460f8b1f199a2662357c3f319021fac6f78b448ce30e3407c837704520b541cc85250ce237ac0c68139182e0b12338caf11311199e11c85e317e215ac0ea43c78e2608e21bbc525073225641c68525073208a41bb80f905aa04e40bd818d13d227bc5cb8e0d183e2c7c4c48af119990dde7d78d911b3e1f5c80d86710cce05dc7a48f550af237f43204229871a0e6429284270ede2fbc35782c51b2244a40f883c702f636b47a481c1050e0a2c6a28031005e0ddc47a84b90452264c09c80fd10ba23ac5908d610316021448948f591ea15621bbc42717de12d482186d10d821dcc272837710124da21e3c3990a4a1abc6c881f122520b14213876f17de0e341e384b50ab20fcc8b08181051a0a1c06c81c509ca1dcc36043c78732149435791291b220b14213876f17de0e341e381c1044200342ac816f11eb104c47a43c7873214943578d9103e244a416284270ede2fbc143828b2172403411486d10ab21b041e390298ee61392806c76f0732109c5f78287071a149435782c50272365425c899301fa21748d14ff9a1b229aa7fad1cb12d51abe3ed84270ede2fbc1cc8525071a26242738ff51ff20a2c74286c10db230343d4900d026208cc01284b50972264c357885d1c0a3052806c52507321dbc2138bef1312139c069897192e213927fcc1c503821b04098877901a613927fac4e703e21bf43eb89611b3e0a2c8b0919d1b293fa61628d9103e23794145828d0382033c0984f5b838a0a2a3b7c76f13113cde4f48c8d13de2efc5748b1f0c361f9c3f5931b0ec2309e38b872315951dbe3b7890e852f1f9c14b8ae515d22e5c7068c1f18e609dc1c484330f311dbe1c6899301fa0e64292876f15e2063409c82c5182e37ac3ed4c17896a14941f9855909a62f0e4bd8f6892b31f6c162476f81fa25640c6876f0272309c52c495993d232345cb8e0d183e2ba413b8273071225ac3f587e70eca0b3c38b913a8edf03f41c482d1059e0e140c8818d00d6021409c80c3058a26f43d48a990fce0a5c2b38bc2871b0e344c944e7851a0a1c3b789611eb510162f385eb17510e3629284e7071a156425c84b507322174700840522d625c43ed87d309ca1b041b281c50296342c143828b164203946068d610316019c79b44058a4a139c1c68559097212d442e8399182e0b1429284e7071a15641cc84b50972217460b8d91044a04e48d28fe912b223a46de84049fd302143968c92982f25c460b8ff892b322ac29284e70ab2) (q (ReplayFast.packedGroup 6 0x62c0618384857b008c15e43199a0a1f8217ac58b219a1bd4548900f170d0af607a838884f7380c7438b6c84672db439d825126b90096299805b1a1e1b4c0598993003a08cc0f881ef03da3ebc10f842917de453c13d8025001209346f882c3050e1b6c15e80d309560d1c20982f5100a0c6c4bd83e8804b02cc00e8025001a3d2c01486d08587093414380cf058909ee36082511d0a0a1c8e080cf004908ce02d8d0f1a7e07143698051219e016c6878e6d022a00341268e00822b1b4c005823280a334fc1638d911b2a014413d827d1e9502ce00e805b1a1e13e4299855907fa0c641cb86d3022a03fc69f8e6d038a3a5405982c281ff07c40f680fe872f380c5b6873b1d0e0944111935c8633243c27c805b1a1e14cc4c483190da604541cb8f4b0e0e00341268e0123be36442738f548e0f016c6878533022a13e47a586d31cde39b4014825103e207bc36084290da31b6c25543978da6002c0f68233a18201443834115822a049c6ca823303da09e46cf4319932613e402d8d0f0a6615641fe885d0e260e5c21481ef217a0c64093852b11d61b0458f86d7188e1d143f08d450f52349218cc53309f2016c6878397085207bc85e8b1d063214ac8b48db10d8114ae4978f9f21dd0c6629984f900b6343c4c48397085207bc85e8b1d0ab20ff4987801d1e9630348b48d251b2224bc126852b12b20c6440488d722210e5e27c853303860e5c58e90c104a245421cbc4f90a66016c6878989072e34940e1855907fa007460b8db31a8a01446818291001a1b4419782ef095622744884c1783e207b48b48c16872f1f4c1cb4d25858e47040f686d1182f049c7a5439789f2016c68785330ab21f6460686c122121b541cb84aa978707b415a915097031b5c13d8e010ead2d1685e8b1c9587050c90a4a8f972e2efc60f82770c3e3f144b58437226d1dbe0c6922521b11b4e11c82370386161e0f7842889071afc77e4307977e307c30d8d7d12c621b470842818e261d4c3aa808516c100ce8278904803b243c4ca801d01521cb44c989711901007600e8989132a264c299805b1a1e00cc2ac840908060fe442e88eb162e2c6458f8e0d177e307c6238281020a3f144b48af71d1e3bdc73083890c3e186c77a82cf0ece255c5a48a8f13ae2b142b3925f0b0e1bc43b74281932a14cc02d8d0f00660ddc0f881ef03da10a46ef81c3221208e4143916904a22c72019c55500b6343c4c480330a660a04284844304721c4c3a281ed0882108c00e810513260c1c0b4835310ba46b48bc4307888210ac1a9810510ba23ac58b8b19172e38345df8c1f16723f347478ef70712186c7e28969059e1d9c369895709062d244a2891d13ad00ce00e8989132a264c299805b1a1e100c1228d3923f613e422681ef03422b0c3a2823702720574615816b035a00cc3898d77001e1aac45a8b1d11c20d4c3af87d3162e2c8458f8d91172e307c4e48c4704763f1457b896912d61f8413a87af01de36e418384c9099a0f0a369cc5b20da09d207fd30d1e9500764ca853300b6343c00e8faf01fe0dde3a281c50382305c61586c103371f648e040ff81362d14605401d809e14cc4c9805b022603fc033809b0152302c5ee897118561cb405b819b03e207bc214842b11d62c5c58c8b1f172e2a8c59c8c471f36171c3f085810f521eac16292670476096c36086c30b16007413a419b8e5a367c16380dd0f521f845748c731d7e0fe45e1411382263e4c0f681631ab903fe07f81a11856003c09c8c230e5a264c42d853300b6343c2ac8ac31312013c4758b17162a2c6458f8e0d183e2aec5518c471c4e1f843d487ab033634e40f78745046e3e1436b8fac83371cb47e6896b1f8a3b245648f9b1702010c51540ff9312013c29989930812100c1fc885d116a238458b8b2116322c7c5cb8e0d183e27245518c471f9a25a457b8fc501fe068c09c8c2b001e1b4c2648e0681ff013c0cd869f0e5a1f8491487a90ec61ebc1628ac9047628ac07f83769a47339c90f4cdd97ba0d4c3a28237199b1b5c11a428180b6343c2ac914f050208bc0f7923d1741323e0628d3a982f07041288ba0968b09345d04b0195d221749364a93805e12aa4e6cb1d1399298e59088e692e3217442d80ac92b306047e18db30e8a08dc21481c516023e7a47acf4902ee04a47a547079a7e08dc73681c50386003436084290e0e393241ac139047649340c647d79a7e08dc0d680670f8f09dc75481908ef31e043bc8d90804b009409843758c0a038c1ba87828a4b3434113825b0581147e00381d489d7186c2f58a2b1db629aa095c12b00662fb222bc4b51f61109e3ef86a10ff50c9e42e91a480b7016c4ca42299d2a1f1c0e2935c80b71494213805b04522fbc127832718562e8416281ed1ede377c2738fae864f046c7654229932608a448743019856003412c82c4845308a44c4425d9ad62742114c3270a4a13ac02d84c304ba04e4615816b001e22d4369855908f212d442e88eb16422c644e48b3904520efc1de84570602147c53c8a7b14ce2a4c47e848f12821c5c490422990ba23ac58f8c4716322ce458a8abb1642291c58b8c1f1c1a2e5c0078355045204745f682cb066625ac4b488fd11f221bc77a422990ba22d49c4822912d625a43f089450ec61ebc22d8db88da722d4204840311ce2c5c5908b15163e) (ReplayFast.packedGroup 6 0x1e2c1464203932a002c4c9890f0ebe080c42e8c8311d61c8c38b85251641080e1018531001626544c9890f0aa20fcc07280fd229e1e2c6618e690a56161c273871309061552295c13924f235b2101c00b132a264c487875f028e080c0c78c8d13de2ba458f93308407243c005899513261b4442d884f0ebe1a342a880fd0f1603d407480e5028e161c96d803b007e080c389852b0fd21a545778f99145a4d3c659858a8da3002c4ca89930ebe243c346855101fa1e2c07a80e901ca051c2c388eb16422c7c6b08c4723fe422498c8ac9145600ec03682030e2615562958c1484071afc00582372086080c12a8471051a1554838468d828e217464188eb0e461c5c59086b91ac247fc0c692e90ceb01ac897458b8a320924155458780ce25c493a452b8f521ecc2fd86870c8217342b68f8f161114966b086b915923dcc03b806b23723dd44de451f9ada03641f044e787e612d45af85230957488c8a744138ad61902197ce7b0f850bd607e9194844f02148c6819081672b14524920f229a0d8a005c00b1329016e11b9361082607bc0b78429135a096c3e082c4804b05145d4401d87da2392005c2f524e202cc0048025003a0cbc07980e705ea264c113800b00b604e47a488b518fa243c37487ab10ba1c8c5648d0b14562c84035913880b7016c6878533003a264c0128227065e039c079800b095637fc05980fb01f20b1c16281ef0476096c06f84290d8210ac4e6890f0d86019c42e84e711d22c5c5908b971ac2063c0a18c5f04e1139e45588b524d512ae3d487db07a322d463e400b8a6602cc005801d004a0cbc07c822707da0d9c0b78f6912f61dd2059c2f500b6343c059841324e227e2197c01d0166016c687832f07a202dc20989f91e1a243a209c23726b2161a1e8c989004a0074197819113d2307c5cb827318da0bd400e832f0322323457487e70dd21d941258a1313ae1c8c487432f804a0074059805b1a1e019c11c81ad065e06341a3d31d13d10cbe00e822700d601dc03380b300b6343c11b81ef08524d6405b89bd047206b40128989132609dc50f8a2118e62d648c886a9058633ac40142f5804a0074059805b1a1e1fac5728aef172e358417a819100ce0c66985823885eb264c00e8227004a1fac5748c732322039c07982f506323e645d5806b20050c6600e802501f20bd429980f301ce26244c982270fd62ba4639919115ca307c059805b1a1e0fb42ac8d390d5207bc11b8cdb00ce324c0a282c285eb33544c94227921e089c15ec99312e226546fd8c80844f089c059805b1a1e1a3411b4227844e02cc02d8d0f05ea08e40d6801d004a03e44c98277143e32345e88c7305790bd600e802513260bd44c44227816600944c9801d1312016c687852f07e615641138509088608e417ac06715c22652113c3f30a5e02cc02d8d0f1f6207bc6618227046d0b0e00289bd1756278c4018f991162056a059c993121e02cc42e871319022652098c6750b8d02ce02d8d0f0a6602cc1f981311f62330c76282279a1a05bc1b383de8263243c4c9813110b614cc02d8d0f01660fcc2ac89890e26009428488eb163e311c3f58e0316da375c1138d0d0a4a035c6c841318a66016c68780b307e615644c98989121e007438980250ea202b43f5929915ca03e45708af10a122e5c60f8fc5031a09cc13b842b007a03040098c5e816714cc00e8713004a264c0598751163a02b43f58ae515de2ba45cb8e0d1ac231cc09880f9057b239c1c283af031904c6012805b1a1e1a343a287d3035a364411d82708167264c487871310b63204487899310b614cc4c4801d0e26009402d8d0f1c062db43a380b325622c5c5908b191c1a307c6b08aa3057a10a422b842b01f23f341c48ac3026235ac5178af705bd0af621181ef1b220b1c12d8fc30302147c3a240b38e8e009402d8d0f01660af41fe868d0e8a08d41a942bd96da1d7c487899310b6262400e8713004a03e44758b1716422c645cb8e0d183e358455183891f9a3f145618131136228ac50989f71bc2374c13a413180f2008c2e440b396da380c68681710a4901560739058804b015429980250166264c00e898900b6343c15e81ef03da088c113842917de453c48782f5163a1d2c12887d305160a1c8e082c30ee604c401784ab12222014499898107a2104c9b442f58a66016c6878989003a264c059802500aa0af40f78bef121e088c119842903da07c419787571e9637b436a8a9302610af607e871304f642f48688b1d10b623ac58b8b21163e2efc6b08c470c36187c18c87e10aba1ea43b083471b050156299801d004a1c4c4c980b31312016c6878faf04f642f48688b1d10b623ac58f8c47057a156402a87e10f521eac1638d911b5a336c47a841317f1015685e90d1163a216c4758b211ac20c6458b8c1f1f8a42f48688b1d10b623ac58c8b3915462c846b08b171c1a09ec38983470b92015417a85c680ab42f4007802301ea0e0c0c583550272367c163824d0dfa1f6c4bd800d0d82052c72386d700aa1d121a3cb1d00ce01e40368745137a1b5c79a86b8863342f458e80b701d20c640c58067010a36dc3a2842903821b5c006852b0d810c6609e813f19b50af613d90bd21a22c7442d88eb163e311c58c8b3915462c846b08b17183e38343898b810e8a019c2e385c906323f1415e82f501d2))) (q (ReplayFast.packedGroup 6 0x23e43d9801d1a7a210c45888e116422c5458f8a471576311c32d87e10b2220cc389893b080a139c167833288af262400581f7121e115c2aa88b502ae239c58b8b15163e307c55d8c47123a1a7c35287b30dea1f8432d865924be179c4b588f91a7a146c49b88e48a37146c28c8db8925f1edc699491d923a49c44ca491d8016155445a88e7163e311c5da89948aab115c0fb86930c4633f434b4457932a115c2aa86231901239645988330f2d188e0fb890f10ba216c2048d8a8aab26540fb800b121e1c4c9388fca88af265400581f7121e22d40ab87b311ce2c5455d865b0afe396463c431f90da1d9c689401d803a07dc18f8623116a002c4ca87b30fce2ba4639845701522f749388d2088af00740fb831f0c4622d422b88e0863f0c7c22b81f7132a002c4878c75093d115e0fb8403121e217473484b506a60b8c5fe855908ae13e42388cdc863f07dc4ca890f015225c467e401d83ee100c4ca853111ca007404d80a918162f6c0888c3b1e2e1aac497401d8aaa07dc20189950016243c18f8edf02ca06a400e88e11826127a472c53111ba239218fc1f7080606ac18f81a08aab243c42e89712531127e3f38f030f661a4a18fc01d03ee2654005890f033205b43d987e716024a62178c8090635007600e853103ee100c4ca89891156239435580a925320c7c2aa81211a1e127c0d08dc51aa205945ed82f11a290c7e0fb8403132a007429888ab11ca1aac054800b0f660c7c3f381390c9a2b940d08bbf25d523960fb840302da0f941b283671a1e302c2ac91fb27010c7e4ca89890fce2b9460f890f116222b457b800b132a26243f38aef145a2b9460f89b716960c7c120823f1d2d206e48e8944863f2624005890f251e24ca00ec1f7080626544c4800b121e013c36887b310b649c440d88e515de2ba45738a2d157a2ce418f892f116222b400e84791a1e12d475e84c3091e26dc4ac928f14d500760fb804f125e22b4458800b132a26244728aef145a2b9460f881b121e1ecc298801d089a24ca4accbb3155e08f412085f723b6449a499c96b12d223f447c89b714d608fc26482ae925f23945748c7303ee243c2018e750da10c7e0fb81250c660c7a472c1f70806265400586d124e22ed4027481b83ee100c09281390342302c1b3889d1f491e2e78b8af30222302a3bac0cb06c11d5e017802d27051cee0fb83f91e2e3c640b28dde8e13157c40d470783ee0fe478d46f58e461f820e3c1f717ba243c3a28237038e404c29184290e02331236dceff1f251b565278b4e8da31a7c78d43bb83ee103c005890f081221741fc840319021c8c38b86d1020a31dc23183d111d61eb458b8b211596275c35c8b971c1a2efc4e48aab2296398430d85f914da0d6c45782fd0a360eea368d1f1009d1a365678ae515de2ba45df8d6118e606340c8919100ee0af4473868d0c3623ac43493088d1b2ba46398acf15de35840c6819111ce22ac0428067027237445728e0d0d0e2ddc33f86810b3646a4797832d071119d64758b21163e35842c3cc470aa30a04292452d9a8a176a295c7e723f21fac8c888e70f623e6490c8aca89730d6c45783be850306340c88077237107de00581f7159e26544c98551097206340c8807723720a0442e8c750a4b4c643f387eb0f5a41a225cc00b132607dc567855105020c6642e8f7e85030a044cc42bd828204ec5d54281801607dc5678551057a2b945778b971ac20644033852509720a0418c45258016264c0fb8acf0aa20af4574832798e64a1a15ec99503ee0af40058acf0aa2264c3f387eb0a621ea43d992610e2614941f6890f0e5a14ac687849f06ca35441f2907f027205cc18d832713f2166c5c2452b932a002c4c981f70fd60af4292890f0e5a0fb438987e724c21ecc3d48531159e154400e87d708e2147c29589f9064e2cba292c00b132a264c0fb8aed121d0af600581f7057a2652241cacf138a39c215ecacf13264c9448741f783ee243a12bc06723ad080e343867c83ef2654005899303ee080c298855507da11e468784b506ca21744758b21148e095c07281271e12237483f42579b8a0b2c4108333179e0bec6a8420383ee13e400589951326262410184b50aa20ff42ac80e50a5a2ff45a881c316d2442444e90188407051c42e88eb16422c7c6b08c4714de4c648fc82030fd63bac83442038a4a1f9a0fbc9950016264c0fb885d04061c8c38b88eb16422c7c6b08c4723f21ae456482572372120c7b9420383ee2654641899283ef26544c98203057a07dc389858b163907de005855101fa12d44ca89930406139c11c8237038a1b040fb87090e1a0f4467f85868b17216c64043d18f660f422c3c6871e2649fc2ed45578bfe1902293c6871e8200340bc9386890719d40c6425790ba320c475872316422b2403b8d611ee5080e487800b0406343c24f852712ba095c09c8147029249e43e7898125c6201441e85571f45095e1018d0f09d2095c4ca8993121e12d442e8483051a03948d1448390ba1d7c3c58c8111d61c8c38b8b21159235847754203932a002c4c4820309f215540a384830aa20ff407285590a5a2ff45a8878b22111556298930e890713e4487800b132a264c42e88eb0b0e2c8458f8d61188e4c6424187ea8a4b1ecc93b8ad889070634072875f0e261c8c11c82371592070c0e08eeb1be6) (q (ReplayFast.packedGroup 6 0x3d541ae86410ada15ac2b7880b0d82003443b82550ef619dc3c140af809e2ddc2fd85ff0bfa019c321849320a602ba149c61d0e5e1a1c3898adf0bb2189434385d90ada3e3c34385e100ce013c33f813905263d0428b8ca495bf1cbc398871300571a1c2ec802b15be3d2480d862518b92bce3978af30ad646a4312809c9603406c62e409d8d0e166c46b809d0cf52bce39786870e2649a42ec46318c62177a383ca9715961c1c2b34aed91362f3a562c0bf0bed2afe07d8da295572ddc2fd85fd1cf202be02785990b3616742e78f550d82202c057881d153b009c3724a93a322295647389cd916222b45d949ad908e4bda4ccc73b24e525c607981908d1b1a343f3495d8a5e4c3a4acc59b1cf219fa149c2931e3a1a1c2ec452387fa1554055835306a20b8c172830f0a462f6c993880a926b1a1c966491f85ce0b9417185230a024ccc1ea9340923b1b544a648ff822e17fc7aa8640804b2c8458f8d61188e06440c78f4301ea0092472c6f501d203d4465d0d90eaf28ac034818e8deb06440c6807521b106e60dc87e68c3b1cc448745a99bd627bc58f8d168b271d84843452b9a324b3c21442d1828a062a14bc06d21c5099e24590af14d504262d484e71326002c207804f020a04244878297162e2e5c7068bbf183e3614907914d070a3f144b491bf10de18741b18267152e293214bd28709cd04262d484e7081e002c027899311960414231810914aa29647068bd11482288455b8c47162e2d5c8a6852b11aa126442e8af722ba238c03791f2821316a42738993081e013c00582d1132a32140828109052e33543d6873a85a3264c20784e70b52013c082838905a23bdc5d98b4d1f32211c082846311c62c5c5cb8c1f1b0a3a5a084c10914b22f446238b5723f21fac39d86f4821322cc45781090eae2d5c5ac8c73188e46443f582998e762eca084c8b3115e1adc8fc8aef15d22b8c6399191136e2ecc5988a9d123e164c0848299107a39848ad483d820603c45d54757916622bc37a8aaf0e761fac6408ae510a62efc4db8b4b164a25ac33889050d96187c30a80f10bf119c620e86708e771c9438c8aca8deb22bc7cc896b232223fc40a8b17163e2efc623861f0c2a1f9c0788e548ce30b344b48671070119e63ed8dac881f243c4ca84e71b16103c42e86f50015139e20480ab0d2619e42734707835e4d1a36ac473107a0c7233cc6930daa00bc33c46f58e62320236ac007015610243498c87112e00c4311d0250b3617722d4c4030a11169e43d8bec8aab02ac17383528a3709044ab4519956609c2284cc870d263b7408e8f0709cf3e2c0d444e198ba418c25ac59d040112ae42388531005127e1e084c50779115e8d788e683ef2afc58f41c7932a0f444c9419d82461a7c0d541618a322ec200ec5e70f6a1962005c9930016058400e88b5132a1ecc63e401d83ee0fe40b0819d13120074005890f038e115c475885b0da21a9422a8ae5093d115e58b8b1f188e115424f86a088ab307c5df8e0d020a11520e3c161131200740ce890f0e0e04140e3885b11d62c5c7068bbf183e11561c2861b1eda25a406584cd0bce255c1ddc6d506c5071e0fb83f91e2e1c1c0b0819d003a2624005890f015206a40b28bdb001e00bc01681c7096a4e0a0e3c10510ba23ac58b8e0d177e307c85483850c36187c7b689691f8a13342f38f3282c300740ce81f7121e013c08281c710ba05841fc853111ba05b48d683e482c306740b083bb13290b3e4ab85f9155e2d320b0c00b03ee243c16781c710ba05840d480a908aa26520b0c00b03ee243c16781c710ba3e2c0b38161013616a40168031132a320422a8f2a838f002c0fb890f096a10245ee81c7059e19e40d48f8b02ce1d5a167c6930d2e216c22a41c783ee2f7420484b5033a00744c4800b0a6223740b683e50ab237642698508833b12ac2708457132a1cec0ce86ab0a35067600581f7121e071c42e801d08ae1cec4758b1f188e2c845238b17177e12ac167814d02a60fe44ca87b3027214c405486d103421bd4072819d24be1ae430f8479137a005c7ca44ab88ae07dc1fc89951312002c487875f0f5a139c0e3885d11d62c5c58f8bbf188e1f84389927101521b449b780e5034205945ed815f25f607044b08ee8838f115c4ca873b0a6212ac35581c689cf07dc22b899500161eb439d86930c46139a167c2cf09c307dc22b816d07f2237472882fb132a002c39d869324e214c41f289890c46007448788eb162e2c8458c8b1f183e291c59c8c470fc21ea43d8855511f61ae42d384b509c245ba2d3c1f708ae0fe44ca89890e761a4c9388b1f188e1f843d48b17183e05b446e8e510a62453c239859192d2253c4c044e1922e24d44c0833710fe1384039807f1fde0de22aac963170e253c96f42cf88ae1cec4ca85311312243c167851b0d5612ac42e8c2111d5146e00581f708ae0fe44ca87b30a35139e9388c14838f07dc09183f90da2071c00542cf801626543d982cf0aa9071e25a8bdd09ce4de42ac8bdb09d2169c0e387031ea915560fb845707f2265428dc6d124e2243c42d8c14859f002c487898911f623e422b89950f661cec298801d0d5612ac42e88eb162e2c7c5df8c4724be31fc1678a910c3618540818566895707dc05483f9096a12aa167c1f708ae265439d86ab01522624005890f11f6) (ReplayFast.packedGroup 6 0xc2e09380d520ae2afa17bc72f0b361c4c17b85e3076615f432180670c3a027c56f831f06161ea43f38cef15de2ba45dc8c7311ce152c28683b718510c2e1078adf0e5e166c38982f70bc60ecc2be80a50c86019c2cc861d013e0c7c39887250d02460c06a860501c2202c36082e712122fb4312854f1a922a1454480fb183e31cc5cd896b0d521e6423481370615189630e871308f21bdc6f3897907c915f6397864300ce027c56f831f0e6204e40b9818f13d227bc60f8b1f1ef212b424043b3863e0e86240831795be18743988725248a2a145448a8b183e31cc62387990c7a1f9a17bc2f70e5e166c40f880b10ca166430e809f016a083c392871910f621d443c83a1062e00340b99080862f156c2b986c10ebe41dc92280eb150a318c18b43a1813e020430e849315be1cbc65f83b30e761d7c34086c10ae63d2217bc72f0b9e1c4c5d2872f0b9e166c05a8731103e202c43b887b05ee40941a984b117ce0f3c33b894913010bde397859b103e202c43c887b10ee219418f84810b9e156c05a820f0e621c4c17182e5073e0e84006857d0db21b7c370862505ee25e44bb84e501ae460a17bc0b5063e0b9400687310e26253423c833d05ee05cc1f142f7816a0034107861d013e2b7c17b8f4901ae145c54f828f13862a2407d84e1191a4d0a17bce170d02145c17b4625972a10a41a8847312990c5e5df8614816b1cbc389859d016a1a446c69156816b1cbc2ce803b013e0c7c3898731041e1c9438c80b50132177c2ad8571062e3de42f8cb17163e2efc623821184221f9a2b8c3eb02f20c341a8834d172a0b9c1b2850107c50c5e18b87130e5e1cc405a859d0132177c2ad803b1306138604f87310e5e083c392871904222efc55a8b57162e12b64b5846991ce23ac459880f25e5084630f861501ee03ac10843178e261cbc39880b50b3a02642ef855b0c3a027c01d831f041e1c9438c87e715ca2ba45df8c1f18e60c5c4c188e711d6187c30a88b301ee03ac5d589bd17661ae44079314862f0fac0bc830d06a211e45ca89c30a1a350205ac7310e5e00ec05a859d063e11a425684e110ca239c4558867062e202c44d81b50fcd0c5e18b8d8089c3027c30e820f010202d424984e115de1f9a270d1911ac2291c0c89225097a03ac4dc44ad841e027c05a919101023de41c688030fce33bc577813d1ac248b2234c20f0e5e187404f803b016a464404084930e4a1c642348a85150e2a245df8a41191a12b425e818f244a28ac00289bd1592278c40187ad1ef2056a256d191000203ac0c889eb148212f425685f10c3512f64238337106223a2256c9b714d22b24548876125e911a6922861c871b211c45988e884b73de440140b5816a187204fc7130e5e1a4c2b8831f0e5e1c4c25e8d8d0e261cbc18f84bd1dbe1a4c04f820918ce18742498517153e270c54487ad18e6189204fc72f0c3a0c7c3898731097a124c349809f1e0e3e2c256873b04b61a0c34091830b32166c06f86050d82202c484880d071a11a428b8a9f13862a243d68c73133111a630e84930e760b021c6c475040211a44a6425b8c3a1c4c398872f063e12f424984ad0e76027c7c58f070d260e3428b825a871b22ac30e849315d5096e28682c7058a3e3c23a80df04b6184427086c108d20e3239dc7a91386145c3ed44ad8e5e027c7c58f070c3a0c7c38984bd0d260fbc1b3924515122a2c6398c470fce1ea468083e507c61a0c41f846c87671cec30e84930c4a2c845238bb9095a15341d98f99066e204c198462591d6214c4cc44bd9dbe1a4c1ff80ab177a17840d2859b1c5e3e2a1a3c949097a444218fc7130e5e187410787250e320c7c0728adf068e1a4c3128ddf064a05ac3bd8a8515ca2c5c92287e711ce2cbc3d488ab006235bc340477b972e38345df82731fca0e2430f861b1032159c3b490088c4b1cbc1a386930e2615c60498e36868f0d1c1078adf063e03943128e7e863f15c4107861d0e5e1cc43898adf063e156c57986930ef62cbe05585e2863f083c56f857115e62b7c597820f0c3a1cbc39287190e621c4c34980ab063e2ef42448b4d162e2c8458f8c1f1772311c4c189691b9e1f9c3b19086969b239c45589830f322d6c5ab8bb9156a373c30a85e51f912cbe30e87310ef7124c3bd4af39cfe03f43124adf8e62301a41bc5171c3916c60818fbe8ae3084c033820f0c3a1cbc38985710b3a16c407e85df0ab6153c2c6c58d0c3d16c639785710b3a019c38986930bc115c610980670c3a1cbc39287190e260d1c3498837006e17842f18f8b001a166c0d280b7081a01bc03d89bd0d721d7c2b885b11016460c50ec7a91c6520de397821300ce083c30e87250e321cc4389831e8ef7260c30e87250e6238cc9228a851512307c63987990c7b107441b431f8d26178c2ad89830a9e2a145448bbf183e31cc30a896b12d223ac473880f10520c7a1a3c213041e1874392871900d201d41a34625991a2ba43f389ef163e27a45df88eb0c3e186c47388110ec221a414cc82905310d1e07e854f150a2a245458bbf191a311c0c687e70c360a4e06282118ec22ea2107c61d0e5e1cc4389804f15e60a4c05783470bb203e4108820f042628721a3c72f05261674579804f0d0e1c4c0728dfd0422019c31242118c3a414c0c88211068d189631e85e28bb3166c2cc859d0d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ac8e0490190a6122c60348cb85ca003243ac0fd1fea0e22429c00b09222354005809f0fd62e748f2481381fa1dee1c48e9b03191da62458ce68eaf34648cf473b972e2efc13986170ed2092a398c47b0a991cbe348803724951c9609c818d02d91c6603e92168e0f2aec94b46df82962d74685409f8e62027c4c1466f8d3e02ac1fa8b2f17e206942b68f93061a34ba335c123034519962148b952445198e07b9226813f1cc404f8c068c7b0c3404c83508c4b2214303c4b116d5180e45688e68be3122423e8ce68bdb4a2482e457385323aec67341b599862e6a04fc61d013e1c9439881b50f661f9c5728aef15d2307c5dc8c730a9e12243cc429988fa3d5a0dac1b5013e0a6445a88e70c3a027c392871916422c7c5dc8c470a9e152c7a1848908fa13244f64475983e31cc3cc4299836a187404f87250e620c7c5428a891516307c6398c470f3225ac35488eb11ce3d0c480829887230b947ce431f8a9e152c244847d099226ba18bd34511de0b9c94e8b9484273b7c13f830d07220f7a0dac61d013e1cbc3928719062e06d42708f430fce1ae43d9831f042625a45ad8b5714b62ee4639854f0a9623ac244847d1026339c262838084271c4c23a85730426063c4b48651256515ce7f988eb101e311223ac475092646bc8c844758d3e02ac879873887670d1c0c8818d00ea04fc5d543318d3e0fbc75a401b8022006c198439d900622c447342c9801e00440c7869f015630ac39c410b93c2042c1a389bc836b027c3928719036a3d0c1648ac8862f027c3928719036a3d0c56482c9062e25a21a3c06919ed0c5e5ab8b59156a31cc62388e711d61f9c4088d92859325a45ab820f98e6033647380b5916222b44db409f8e4a1c64107809f15be0e741a380b515920b240668317063f30044f443178e621cbc107809f15be0e7416488e711d620a41a380b50e321c945648b11160a082c45e87ff062e218a164c7190e4a02d4564820f013e2c8458f8d61188e1f9c843933f01ee03ac8dc8756819b2c4447588e71052219c45e8bb30416203c73940b5868e2c14107839d15be1cc439780b50ec61d9c4a887e715ca2ba45df8c730c2a23ac4738811105226b443140b5873a06d43af8347041e0e7456f80cd0c3a02d418f87130e621cbc3f391f90f521d8423a8a911fe62c4447588e710520b2445e89ad076629a223ac20f073a1c4c398872f0c3a027c3f387a9068e2c4456f80cd016a0c7c3928573162e23ac4738829059222f44d684748ae72efc2b94347841e0e7456f809f0e5e1c9438c8a9715960d1c4738b17163e2efc62387e70ec21d8c2b9c61b0c2a17b42f843478e4a1c64565875f152e083c1ce80cd15be02d404f831f0e261cc4397861d115615cc3f391f90f521d843b182c9068e11d42a0817b07d60f943428369238511d6107839d15be1cc439784750bda2c5c47583b388d220441d945ed977e307c30a881512c511d61078adf013e1cc439787250e32181431e8b1700d201d45df8624868f0c5c1ce42c991562194457854102f61a1430680df06ce0b2472383e508ea11c41f5898104020c6c1a3895f0d7620144a68425122915ce5728aef15d22efc60f8d61177231cc475857d0ae617b430d86150be303dc2b3457d9022203c98a86148ae720a45388b031616218c45e80810a960edc0c744e195ca2ba460f8c7312c6203c47544ad861e12021cec7311305073e44d8500819b0c7c397859b09020c5c0e786630e5e1744332831f019a0fac1ce83a197ce33d21cec42505c63892066cadf0e621cbc06682f7950a2a2460f8c731ef212b2066c61d05ee152c398872f0c3a083c04f8adf0e321c94109863d0dbe239c23e84890a1e29b46738a6b019a2b2a17bc54f0c39082e37a80f701d6232a066c20f15be1cbc04f87310e4a1c6445788b3076e0eb4401820b0ec61d843b280cd031e1b7c4f4846922bd0336107809f15be082c03480751456138407580cd10223df2105c7e719de2bbc03480751ac228ac075818c839f187404f8adf063e1c4c397820f0e4a1c6417b83a107d6073c033821300d2178c2ad839d041622bc2708e32873b0c7c397859b0901082e2f888e6839f0e7418f82f707420fac39787310b36166430e809f15be083c39287190afa18f43ff880d10161b7c47588e7102222ac38389e913ce32345df8a2515122ba439d81cf0ae61ea43ed8a9f0a2e082a2b9c0b5013e083c39287190d0215cc360875f0c0605f484387e68c071d7c05b8c630c2915ce397861d0e2615cc2f186431b9e05c22b9c0b50e5e1b642b986e1001a035c14441cf8b3219bc33586030c0e460c0e786c08e7722ac43c8e388e0f063c8ff81391c7249743ed86072306073e32182e50ae6073c01c46df962e2c8458f8bbf183e3584623818f032204f40a180f7137a1ae43f382110ec620544b189828c7b181458b8b21163e2efc6b08c47031e064409e814301ee26f454c86258ace0842302cf7911d6239c45992f28afb027c56f872f041e1c9438c80fb032246544f489ef172e2efc58f857c873b0c7c1ce82f68afb187c30d88e710221c1c7cc43a18e5e0c7c2cd83a0876718545538962808f011c19b42f785ee1c4c397859b0c3a2b7c39883b31156239c58b8b21183e2ee44b5854f11ee11e44ba894c87670c7c24042f78e5e166c18f82f70901) (q (ReplayFast.packedGroup 6 0xc7e0a5868716ee178c93f8e3885b72c846108bb90a96153c82f8513086229b2002c0051925077e0ef82db013e443a16dc1df0d6a1adc07d82d501e6002c16d842f037a269c4fd89bb15aa29dc4b48b5b16ae2d645dc8c73188e152c3f5844f0e6a2fcc24d42db959e1f1c3f188891385077e3b187e715de2ee40ef81b1085e153c00541df81f61d8c3f38aef177228346b08ae5172e255408386b501ce03e456780f31202027c18f866d03be36ec0348c93008a086a0efc09f05aa1d8c3f38ae918e625544a886b503be01a40418bab137a243c5198a9905b615945a988031236210c6ee41df813e1f9c5738b3915de283410d81df08c2243c4a188f91bba210c401466d813e0834649866d17564ae4487466d868e050c46e83ed1e9e19b4948431f813e25540838aef17722b945cb8acf0a96153c18f844f041a400c6dd4901801641b42a5844f0a9d22263b1910f013e30d400547e38a9e2a2c62387eb0fce1ba404f8a8918e632345428c1f172e1f8c13882730d9203cc07d82d50d5234144eb8ce322762d2420e8ec08fc71ba414f8765098e1f8c44448bf9206275a444c18d01824b023f1c0fb020e0b5437f86a9142628644eb8b4f0d8e3b023e3c41f0836153c5458c470fd61f9c374809f150a307c5cb87c704e209cc36480f313551f1e5448c8d0f8e039c060818c8f8f2a2c62387e70eca1fac3748a85183e1f1c125445384e2114c20f844f0a962a2c62387eb0fce1ba43b286ff0f8f284c79c89d688a709dc13880e723ca0a8e636829593ea316a002c26f000a002c3f58ae515de2e5c60f8bb904ee09c40798acf01ce152c2a784c7089e0a5486c82a2852b285414a8a6a854709c413b8acf01ce131c2278d2b1422299c14ac24b08621dac4b3426f986e49ba002c215000a0a8c1378b990fc5001610a8045043a114c3e380f301ce26c40028a130fd627f457281eb172e307c35b827118da1bfa137cacf052a09ba16dc2db23220b82366ce930d9a32da3dcc51718a51a8e0408acf030d0abe15782a903ba1ee2271c6a31da2339a1dacd910ef2138c7c2401ba322239c7cc88b5001602044ca861d117e14cc3ed890102720ed444482c703ae267c10d8a09191a290c00d8304933f19b40054901801618740408c92917f002c04081470016187464948899f3222bc15e813d02860b0a12dd191071a096a327c64f05fb2ee494082fc8c9f2bbc5908b5b0fd61f9c3548d0b071a464437489b717662b7418289e9191a2e5c54482731b9e1d943dd4305831a064409e814326990bf66b08bb9031a064481d905f027a050c8b3425d950e2a245458aa318e6311c2e388e90c9e1fa2045c2fd08fa0c1410d8217002609740454875836212246ac821690a704145cb8e0d183e09dc139838912d225ac3b586cf1bc22fd46e948379d1e3fb482f40c78996031c62d47d185aa1f444f48c8d183e2ba44b587eb1276301a3e8c1b913263a7437a80fd1cfe06340a18c07092a1f443f58f0312764b6c00a88748fa32b945778e0d177247241c241b98372264c37ac09f026e11f43f58aef1ac22ee482f8a6d14d61bd407b866321b21d4e0348c928e9b009c36acf4918911646868874d218e1f448e0822317851346882866308e706340c8813d052d06e60058137037213443f587e70dd21ea423c8c07092a11fc78187231bf624ec200835106a60b9417182e7206e22fc2c8854b150a307c4b3894f0ec6260435c8473111116462878ce70d3a1a447a48e2d106d1346005813708f22b945778ae9183e35845dc8abd0a961434287851314da29ac603849515ee1004268818f031a019c07b80eb01f62eac01d804306a20d4c36a82e505ce003445f86790b221ea49b691230cb5134620084790272052c09e90d90fb6319400780f7215e02b4348925723060d4c2cd92d48373301c6e78a851516307c62387eb127625aa09bc43110a60b4c09b8c031b9d04de23c88530912121c218842d09a21d4c43a82d3091606e409b8c0691270fac77f88928d171a2c0064137886210b4429875310ea121c21591e5026e2d5c6178cf483730fac77f890103723432480c3eb06a60b9400681b982e61ecc0dc475390a60b4c268848709161224216803523ca2d6c5ab8b5914b62ee46398c471b9e0fd46038dcf11ce1f9c09b83810a9622ac3d9835519a20f922decbdb26f11346429848b13190b4e429848b12020b4c4cf4301a66a09da169c9010f9a10ac429848905a6122c480875308f2121c5ee823703de10a401a8239133210b4180838917a22d5c8f2430181ca041407f81c109a20c02169c85308f21224243848b12021d4c4cc842b0b7a039407d80fd20862b7c126897505a627b445a8171189116f62de89e313d12b7e48087cc8b7b214c243848b086216f44f6c8e7162e278e60f91e4933302540f6823692eb401448ac175133116f64b592ab105225ac5ab8ab50c3e186c408886914e22c0c43185bd032124064298487091612242168431085611e4480896b16b62d5c5ac8d6114b62ee455a8c73188e245443a88e711d6152c3f587e70f5225d40c681910c3e186c06285bf007a278600b92da92eb1c4c28688ab01d603ec07b897507d6231482e899982de410a4bac7130a1a22d41db8dad031e410c2df803b25b524565ee80350712239c0728105014e475c45a901b206e) (ReplayFast.packedGroup 6 0x440461c471d8f2a386c4c7822b16da09443c189730ef24304111909486430a447a581c5038605d474a9004804b0c84027802505aa1c344c6885f0f6623ac60a8b21163e1c545dc8c470a9e152c1e391f9090e144469143c78a2a1cc2190c98d0e1a00941908b21163e35845dc8c4714de0c8e2a582a70fcd0c865f982d4804b0094386871d05a905660e290c4829f01fc47a81c520363122012c025130501fe148828b1bfa094412781ed21a244c2012c2d50e1a217c012803511d62c845dc897105b61c3416a804f116a217c4758b2113922c5c706807f06b2053c1c083bd0642372a03fc2d50e1a01fc091841110be23ac5908bb92076013c45a8b19154627245238b171c1a440c0d0813918563dc400781c121da275c23c83c7245101fe091870d05aa217c4758b21177240ec208804f116a272458b8e0d00ce0564039807f0342151c09c850f13ae0d64191838093af41946b58a07071125c64c682d50e1a217c01288eb163e311c5908bb9162e307c0278969225a153c2a584c914fe11ec290496fa382401425991d68187249c32c80b9818602e41c24927817e032c1c2422b8d121f2a012c98d010a0b54386885f004a1b7c493822b11d646545908dcb01ea35845dc847b090e063c82f8ff8845704b43ed80470e8243447aa8251051208ac111822d1eb9249e012808505aa1c3442f82db0c9e2a1454480e701e6307c6468c730d52063c88291a123220b0a023c12d008e21f4276824f0f47315c7aa828c808f04b40238f491cda07040efc1f105663d541444047825a1f6c624904b09fa1e8a012c08505aa217c02381df190223ac8ca87150e4203a401241df808e021416a870d10be077c12e8579000a1fac9408c930dca2ba409f8d611a2225c467945798a8204b42bc874121a224967aa8251217a088c14441df808e021416a870d0e261c5439085790dca35845dc818f19f2152c2a78d61032203cc23d848703be03042638ba68dcb2bbc590912d152515e62a08579096621f42768f670ead15e62a085790f363d5486281f100a208da2bcc12d0af243140e28289056e34fa2bcc12d0a8212f42768b9b0da607bc02844bda0963d2c0ba8c48808f0b5442f8c810fb605ec2a0808505aa217c389804715c246546248679124e40148e080e521fa003427a85790dc9011e04282d50e1a217c492896f0a9e35243e38a87097a039c07987e3148226f40238ca492df249438687210e2a021423d848712de2bbc5ad87e71a0a421a4b7cd6114462ee40ef818f0322152c06081070546126c4b741df9ac2288c0c8827101e6077c6714925825a383c49289270512270612890d0924b2494493c17b0f36383c7aa901b14ae12cc8024925825a383c14490fd19960a44127800d173621f40f78e6c9223160c4db470d8e1a26523c9c0e9027e062a3c7c24f057e3502386c00b0c3a336416a46338c66270237bc6f713190ed64ca89d7076a18ce3ef87950f261f1431c86290c661e1456782d50dce263437b8b6d0f1e153c6ba84791f0208dc38685db0faf216c8dd92c68f1f2b3c3738a8515122e5c7068c1f191a483c6c2827304ee25ac11e913b124e004c8d481870fda169498b46f7959e125c2a78a8515122e5c646934312490ed64ca879513ae1e4c31486330f1e1f7c74a8ce50a821f5c8d4889d11b224ac4c087f5131a253c1da891112d207c45ad86f71b95275e4ca863313830b54650898d135735d4193c327151120d66c88835058d12f65448c73150e29045428c1f0d52464425e88028faf1e4c3ef87850fae1e524cfcb971c1a307c139838512d21dac06347d781f20b54373899f0fae26ac2a78497131926ae07c8a8515122e5c60f8c8d04e609dc4b482f9068e06446ea876b25fd1f5e5b681f10fae11e4257854f1a322a144e08e00933f03e483b8b6d03e21f5c23c854f1a922a14544806700d601dc5cb8e0d183e32346398dc721521aa417c82c311cd25de783856f17b60692334c4970cd1249e1c2896912d621bc36792b706c5249613982771b0a3b0a1aec68711ae0d72491c6870fbe1cdc74045578eaa1a1c403856d0aae3d8a48dc687014627e429385ff0b9e1902480c09f0322063c10a80e9008a056a444c80b061e249c40547bb924624942d646b189661f543e786c121a213d44bb894c861700d40058889012a3434056898d11ba0fac1b383e50a8214341f1830f00ce0e8417184230f76202c44e88910d620c2c5f6924717351eee17183eb0f762b3c6c3488991ba0e84171842507d638823ddc1270e6b13f42d346b590a23202336c54f04ee10bc721456594ce29e45108b5914da2e5c57287eb0fce148404f86e9159a339c50f8c730aca1eec12d876314ea24ec4b3456594ce29e46738b9715ca287c639869d0a42096c53a449b84ee09c405d84c70eca316a14ac44f172e0a542638270852b2e5c60f827704e202ec14a42db8a9e263424d8431085e301416a8ae5162e1fac3f387210e2a159456582db11d515963b1876512ce2eec138449b85aa153c82f8dcf0a96144c4c68a6d14d629d45668bd3162e2c8458f8d61188e1fac3f3912d0e2a013c3dd845303be0c1216dc2d50a9e417c2a5851314da10c416d88511f32118661088e685b71c4c2a7905f0a96144c5368487091210ac23c80ad0cce0b5416d8d170d0d114e5cb8c1f08a5))) (q (ReplayFast.packedGroup 6 0x16c3898b6d0ebe2cec7e286b90ad216042e046898a821a240bd8ce520421f7c70d479f9ef23dea3c9c2d50e9a2a2482f854b0a9e0b6c28984890be229b423989ef163e23ac42889ed11cd1d366468c7308e61d064758f7917c511ce882805508e51c766c389e913de383458f866d889e239c4758385071221ac262842d2225182e12e898c8ab312ec190d2910641097616a825d0ab2175e005861d0b151566487825d9cee097223ac8dd02f60e8212ec98305aa011c67f847504ba152c82f854f05b6144c2448083013e15945358c931e4a436212eca8515122a2c60f8c8d18e6311c35491050fd609740c78191027a03cc5d58be311d511d602382d5004a09a42748083013e00163f5800515ca2ba40d981b108e913a644e8bcf09d114ee187853a89d312ec944905d02de224a134cae101f201b413485bf0fd62b945748b97183e31cc25bc27718c22bea134c0f915c232044758b1716422e5c6b08bb904e60634060866c84bb16fc475404784ba011c4ca425d808e002c30e82d5029f162c487407f87e614bc00584b70ab225748a784e904d2330c69886650696201c0c182ed06f202c40ba83de808f01fc02384bd05a901fe023807f004a053c02884f083fb1d84562414f80fe07f40238795004a1c743e68051029e12bc5ff8a150c1613546c88059044242520a7c2d500a22e6c20a87cd0f2a053c61f90370a0a182c7008d9109ae2cb40c08dfd01b6097466540518f9a128c0f7853f1b2209ec028865e84bb087c3c192f8808f011c4fa81fc808f0b5467f807f004a12ec023823309e1011e01284bb05aa07f403f8047029622d41198b9b11ce2c5c5908c1f1ac227245dc89fd26c63dc4945854e846707bc29f90bd23c6434469f815900a1011e03f802509760a140fe82d50fb6011c20a825d1b5a34348eb91c102ee3d246fe82332085097625d8285206e053e0e1814f1bad011e5cd804703de14fc85e90d083fb01fc16a802503fa097433481fd131914ee1f5834a86430fac1a8425d8f2a097484b8999208637f46658443038a3a544ba426f8f9a312212ec795095e2ffc50a84d5233a0a246fe81ed142107f616a8321010609bc0fe885b092e09720fec26f0642027c04182d500fe07f464088510bad07f6012812d07d62e6c27e8cc30a761294486928d08ee0e8446283e10a3e0acc0fe800d071e3d541448027069109be19082d50cd20c8403f80250e8209bc4c1474189fa2b52190ce7700fe009425d8321050b3d541428a5686430c843a080951a1a37f41268ccb0886087c85a47418976475c2a090c512dd0c8625d817502de37f4821800d046743440e088c6829f02547de8d0c80ff053c03f898305aa216c24b854f151207d663992c880ff07d416a814f0f3e009482a809503da36dc11980e500fe216c81b89730623052c45a8dc080ff0b540fa814f046604b420a80e50f3e41540f6802500fe12ec4f18279165a052c6d08cae846700943cf905503da02546db8a21051a0a44251831104a207144eb86c10e0240dc23b41f585aa053c3cf802503ea19a44c141f5a0aa0c340ba809503da01946db8a11200a09441278705142a1b4c36086d70e89053e16a814f097a0b540fa8321082a053c3ca802504661e8c82a814b116a039404a81ed11ce2c5c5908e0d13922ee41c482cb0e8214341cb87cd11ea44523a0c3c10a8e0bec23c83488643053c16a8025064212f6334898c86431e5482a809503da36dc190414f85aa12f467f89f505aa07d425e8025029e052c45a88e7162e2c8460f89c917723dc42a7936323ca29d20a7c4bb0fb6053c7aa874114ae1d344cc82371bfa3d2c0f88f54897b0b5467f81f505aa12f4041809f1902214413785d78fd62bbc5748d6118e633e40c781910f26180c47380f5058509be04f808304de175c3f582d515ca2bbc5748c1f177231cc2a7848915f5175e04f87eb013e08545728aef1c1a35840c781911202011405c80f5230909be04f826e897b009425d8541097a3c2c6fe44bd8976412c0e281c3218a12f49be897483eb009409681f50f2a0a440d687a30106263439984970bae153a3d1c28d049a343453c41f585aa1e8c4fa8cff03e92b7e7bb88e893eb020c04f89f519260b541db8add813e33524fac09f18311e8e16a8add0cd20b5442d8cad08f21e8c12689f495bb00941f5812d2512346494683a1118a05bc00691a905ca0c3c2d98bec95ab05ec94d905c81bb068416280dd18352a4e005826f0aa504ae0968365051a0a1c095879b03a5156629783f30ab129be0ba830d07d629bc77f4a79851a2884251865e864307b41908d1914220e5c47ac2791b8508ce3ca822b11ea2db4119822304a246da53bcd41142929be2578a151a323502510c28d0522093c7fb4a15894612bc2144a119a3205d46cf41f5804a12ec3d1824d04a2343486881f48f4704b43d149e38976278a503c09f0a26314a4feccf905f24d524fac025112527b645788b31005278e3cf89d700fe23d411190c693af1e7c4cc90548e1b05ec46e928907411b560e281c120361b521d3c333074e0e02012c70d004a12546c482d492e71f6c3cf88f5058e31240f68dfd05210976396825d0a9d25c64b589690ece36e23f9c9ab05a91de628b88b50fe51cc639687b3182909563ca8291051a07140e087950d121f0c3fd8b6d04aa) (q (ReplayFast.packedGroup 6 0x20c39992c7071f125c6b08a0d1772063c10d82a1202d095616a80bb008e09541c7804702920b5405d885b0fae23ac58b8b21162a2c646b08bb915762ce467c818f2066152c2a780790a22122c08680bf017a0ee440088ad10e624bc32b89511f8216dc6dc893e8773011c16a80bb10b623ac5908bb92066152c2888b17183e2bdc023814905aa02ec42d8f010a9e2ab44db848b1162160c53688e916422c546b091bb1576063c32b82970be62b1212ac02505aa02ec02383b9077e152c2a7850d08f209541c7cacf0fad095646e83eb1f2204641c78254877f0b5452f80ba87730b5467f80ba871f23741f584fd17360e84661817307c234341c7834884a7216c39840bb808e094c28b814705aa02ec2a58ca515062a241e289dd18e623ac25c8be28177227c02382530a2e051c05d8083194902ee02382530a2e051c16a80250f262df42a58ca5131a2a0c0368079144a277408680bd01760efc1dc8d4f055222cc3d8845d1fcd094e1298982883b027c75643c580f20a5c15e80e9195d0cee4018315a3b215ca129c25313190a661f584bb113a224c0049289179e2f9c56991a884a70b5402380250a76094c041809f1d4232044288427062a21ac1e280f50676107424482990a9e08745428433239d0cee19d85150a22091c5358a2f1ee60b7c8e789e8862b1a544738b211ac22ee40c782a70a950a665028c371c1a2a1c1c08299062a153a2accc690d5111de2588d9906a60c3c175c2eb1015109e42288511f0e3352129c2d5008e14ec012842d11d6239c4288253139a3abc2df829701d23ab2129c2d50a760094023842d11d6211442888e7097609a446e8f8710ca21ac1e280e501ea094c03380951a1a05cc2ff8427068611dc215833b0a2a144453a8a6b20a2153a23bcbe707d23f841b785050852243492d8476884f05cc46e84bb05da109421586b10d0a1eec19d850d1dca26042d686bf12bd0cee2a58ca5150a0af47068a3313bd0bb65f383e51ada0dbc5db42538a760b540238025085a23ac4738851108a3e1c43583c501ca219425d82690ab2109c2bd825302e60f2c006834f05da228a129c0250ab2237425d82530d62070c2d286850bfe0cea2d2c4250f7626044af87810d7e1dcc2d6828f0882450a2bdc50d0792152c1a78a850596473a129c55911ba12ec5f3825306770cec006442791ce21ac186834f05960e045e88b570d510cee25d81c106760fa41a78fe11e0a0bb4147880b1eaa1694444433b861e0cec2bd4253801217fc1298426878b0e1452c8e0d13de311c5428191031a152c2df82a70fd1094e66183c50852094c071455991ba12ec77f835106a60c3c40582eb211a05cc25d8351061e3bfc5f3866507ca0dbc1b8908d101510b658b8b21163e383460f8bb9188e153c2a591f90a2a144453a842d08620e041c48965091a03a41ddc86f077514ee0238559013e14ec5678ea48a77011c2ac8083013e3a8401283eb025a2374305832125122f9c7c880b123520b9429d460b91ba0fac2588b95074213b41b2817902e6232c5f64559808e1b6c012889d07d63e3c30585588db705243d9855900ce33ba2acc0250ab1182e686817306ce46a42ebc30f07c515a625d830b02e6224a12ecfc50d71011e16a8025008e0974204860b0bae243c12ec25d130e0b5436d86690ad11b6e16a8047009e15a442d86db116a2b7a36dc2d50ad2216c012804717ba0fd40538f9302460c340f68cad08f2262c4cc8ccd069115a612e8982884f3c9c1a7425d808e013c01282d504ba216c36d86a10c163b8c1fa88eb162e2c8458c8e0d17722a8c59c903d084e1ccc24b874d050a151c5eb850f14d6339c5188b350ad201f491a456985be4752213c6db05aa097402387cd004a2f7442d88eb16422ee42a7856908f21d7c9b08b6d084d23d67b8921b1d1d231e02083c08ad3009402386db05aa0974305885b07ea23ac58b8c1f0f9a3f1458c8b21177240f44638aa3009e22d47ff8a97159616042e389c7002e2bdc2b448c7804a011c5ee860b05aa216c1fa88eb162a2aec58b8c1f009e22d4389871b084e07c49b08a1512d625a426190011b7225c409c87630cb11d360388f228db739dc12e428591fa122c5c94089807a005c044425d931a011c02782d504ba22d44738b1f188e0a1416dc09f0fd50a1616a825d008e013c45a88e716422ee40128bdd09760b6c09191d70db640dc0e18db320960ad414282888db743140918377238207c41598c2b1eaa3d4a323c3ff1fc6068212ec047004a0fd412e860b8d4234b465d80911f25097616a825d013e182c3f58ae515de2ba460f8bb918e625a4354854f0a963dec23e8489099229aa305c09f08e7320416a425d804a011c1fa80a709761b6a023c04704ba2652023c04705aa182c42d84730c8d1a2642d84738e9a2a247ff8f7f08e5191e12e898705aa182c334825d0c8e15043e680470d122c5c5908b971ac2063409c8f2d05891a2616a8cfb0c1515ee01c857b1015191e12e868905aa182c42d804701ce03cc46392c9162e2c8458c8c1f1ac22ee45518cf9031e152c2a780551ad611fc53f8a910a4213242628b3b139a4a8c2c1864710e62eca463c04701e6039c12e86890a820b54305885b00ce01b414b8d6b137a29fc54888eb162e2c8458c8c1f17722a8c2a5854f08f211fc29084c30992) (ReplayFast.packedGroup 6 0x12ec4548bf106a2112448e433d804a02645404005800a26320cec3f9004a1a7c9028fdb033904ae1668904800b243c00280250256013c34f833d04aa2bbc5dc92450a9e0fd465084790c7a3e4a19ec2d5067a04ac0278005073a260c3d987e718fa2ba44568c7314e50e7601280a90eaa1a7c7ef866e867b0094095869f024a0fbc7ee41bb804a1a7c650412b800a06ec0958acf0643027c83a87ea825706ec16a8005073a09545778d610256137c4c1412b8376001404f839d1d420204033841d01ca0fac944866506ca13b40958bed09b64a34190833d07c10e760dd809f000a0e74922849301022a1c5448a8b186e323456b439d873a06ec01288dd08621ea458485991eaa1474787443185aa00140dd809f004a1fa434a8c1515de20a45dc8315160e2c4c43187ff11790e760dd809f000a00941ce808111ba2b646488139004a1a1c4ac91a8873b04b430580250d0e22747c791a90642166c7a08642853333b46e841bb93060a6400281bb0f660b54218839d0fcd10c600281bb0f6610c214cc00503760a643d982d518fa1ecc41582d50f66132405a8c7b232113261e3854b250237320ddc2d5000a009434381bb09922b3c46e898315c20c040338b7703961a343d487b10d0245044f487248397009434387550976392411b86670b3216740e544c991ba009426484d98c4e37f2264c0250eaa13242cc85d91eaa246c5bb44c9804a1a1c95285268663009434380ad16ee176472441bb91ba00943438755111646a47b1859b1e81044e012869b0f2a3fea00cd2451512323400c4005931a0014005861d05aa347c089401998e60cc2002c11311560b5401280050d3e2f3c2b688e7224a2c7c04f8c4e800b0b540dd81131156001401284e90032260c25084c911ce2c845dc854f2502152c23d84c5135d06ee9468113822606ec1fc8294837706ec16a81131312002c30e84e100090e765778ae91ac231cc26c839c822706ec089809f09d231440b480250d3e49142a580ab07ea14344628f93034913a604f82d5000a260c270c9c509bf027c17c834703be2eac1c8cc810fd62b945748c1f18e625ac473880f1399077e03a80f50321044e0dd80250eaa077c2a080190d3e05a405481a31f26047c08981ed174210946e184df03aa391c0318afe80330e444c180f9003237d4542899f08f61f1a1c8c983004a1d54002839105aa009407c8ae1060210644f48c8d13de2e5c60f8a89163e09dc2a7842f15f5106617c818d028a4b6a180c013002a0c021c8c1690cdd077e01287550376001416a839113061504250841909920d5483f83e51bfa05bc4fc800d0382077c87f44c989c213644f48c8d13de38345448b1f099113861ce8b171642307c5dc92810a9e152c23d8ce9135d0e768c88603073913261c0854f065623aa250c755015a12ec5af91d7218a25d21c8c0250d3e02a40918169034506ee0dd890e8663020430186e323220d1c0c8805517650a560128c2283770a5409c817502de05a400681bb066202040c78c1d24890cc601283eb2352190c1c841bb837615e214ac3310376027c3f58aef177249142f641bb93060b5400284e900322a145448a8b172e307c6398c470d521b8c8c8839d1e861fac3f389b714321ebc56486c90d8e09c40dd86fe80330b544c180050a96153c940844f135e131c26484a115ca2ba42708b97183e0a5463982730d52259c00c839d0d9e27ec0de44a18fd600947a187e70f5e2b4436486c72576126a198c2d5000a00942bc83310bda124604f8493010249145438a89186e3234639821d068e063c0c891910c060e7400c813f137903b687f81c103de1d22057c4fd038612cc8254005804a05ec002874f131e02bc280856d124608aa057c0250e9e1a1c61c86810d0617f45bb85ff0b32166c2ce85770fbe1b04405800d12122a72002c0250d0e013c16a80af001626240028ce50bf62ddc2ff8b6300ce190c5708aaa800b0014057800b0c3a03b2002c0af07da002c248861d0a5e0b544c4804f02f622ac1f28365094200144ae40af804a1a1c6678ce50b3617ec5bb85ff16c627e405791a88a3b17ec5b180ae8923013c040870c877f05940d4414f97562732012c2d5004a2654005861d029d0cee99c800a84a71afc35e875d23ed02ee09c9274808f002c242849114ce1472012c2d5067602ec0278047004a094c35083bf07ea19a478d43bf85aa0efc19d885b11d62c5455d8b211772272458b8e0d0176013c023802502ae145c45a87970972058481e8547091629ac51d8aad0ae6160c2c283088b4b049465043bf81761694092802505aa0cec42d8047257e0efa2d2c0bb0676013c023825305a915ee1ff8479092e2f742de800705ca07049c1433b93060cec4c64573808e196c32b87b5124e17da19dc2d50176013c02387b30ae63b1c04f825510a2211434a8aef115a2ee419d45738176013c02387b3004a10c63f38ae515de307c5dc896b0a96153c21885150a2229d229dc123077d117628b8d26877f1a8465042558f66027c3f440bb808e095428b82d50176216c621425584aa02ec023845d164235845dc91bb1e0203d407483be88bb0b5467d80ba857b0af40c644338106437a12ac255113d0f1625789da84ab0b5405d885b008e0ee412a87d711d603d40748b211ac22ee478083bf945601b47b943b990b6)))) (q (q (ReplayFast.packedGroup 6 0x2f42bc865b0ec202fc96d8041077a127c43887751f4e2b1205ec01100864b6c04680bd13a20ef451b8cc68127009405683eb23520c3c1a88e45094614aa02ec05905aa0004012857f0392179402e85650d3e07dc3d9859f1b6a2ba455e86530caa22d409c83ef034a3c1c04980e118760f8c29e883f0635167e02c800105aa217400584950ef21516012869f0a8907de2b2800105aa017442e81c90bca15fc02c81f70b3e22d44748b21177249142d6c4030529167e2b283ef052907de012869f00020b5442e805901522be40d188b5027207dc474456580020b5402e885d039217942bf8059046616b444f888b235220fc2cf852f0aca2e322d6c2d500ba000442e81c90bca15fc02c802515b2052432a8abb162a23aa2b2c6bf0eee1dfc3be898110764d5a119c8b5029608ca02ec1c9004a159434f80ab07fe1ce402e80db001a0b945a391a88acb07242f2857f00b20b548d4883f0aca46a444f83eb1c96167e00089a705a91656005800105aa269c44f457985aa01642b2c8b502961c1c32b45578916153a28ecd8f1241072600082d5039213869438b1f188e0b6c1f6449ba50e2c84229cbb91aea002a1f6c0010fe6002a0cdcf550f36066a116d24507d9072600080250392222c8d4859f107e168c2298643001a2dfc651856f05ca00e432091530459114e8d4883f00b20b54229809f0fd62ba46398d1700020fac1b3851f1de214346cd4453804a016416a80ad1c8a328c23c84531429072616a8001004a17440e4889f235220fc2d1849b001a0b941a689a707f9126e04f805905aa335c110c3eb06ce36641ce41c9804a172c2e8869f00b20b5400591a9107e168c7228ca308f22854229800d05ca00e41a681c1039208841f5831f218a0604800445380160dac1ce8449916a115a1cec3eb25b102ee45a814b0cb502762518b9a80b349dc00082d5013a21740278025089217ec1ce8059163a020422987db01761882229c09d0002009402c804f0e260b5442e8ad918290166224839d0bfe17ec2fe800105aa027442e804f004a1a1c02c85db00ce27e404f9275182a04e43d34059804a1a1c2b5856f0ada1b04006880b0faa24ac34180590e21112600082d5013a2174012872924d5104e01286870ad615bc80d8f490d050e760129268813b0094343809d01ca046404c859d067a0834198cb0f1f1d0836012859d0132013c3438001161219fc3d487db0f9e1f540bc8e710d8232348bf8afe813b49dc012809d041a17fc1988004841b0094343926b0f9e1f54606820c867b00943438e1e86271c0c006880b0626019204ec0252352166c343802b1cf60272198c64324d20cb6012868700022c2492887d50eb5096e3e787d51eaa083620986c0815f009449a402b804a1a1c2fe85ff0c862dfa002c0250d0e43a2000c90f131a00ac04f82d5000a000466b804e80570b540028001009e22d422e8001006a009434f800509c20b52000c0010056263400283d105a900064c1898d00020b54002802b029622d401288e7164235845dc8deb09be063c2a780e501f21d54033847923ae1b4c11b8239218a093c0f881ed18923d543608181220e18043c14001800200ac00280af1306027c3f58c1904b62b9428987e3041a114a057c001013e0014015902305aa0014015825b00d201d40a588b5004a02bc05e80bf0546143c1968b21162a27245dc8abb077a153c32b86590be21bbc4198594865b001468b82d4854729742a5425b813e40ba119cd0b03ef07dc32b40af813e1d4c08640018466000409680af03963d54214824f18ad08ce119800193060cb416a80050056052c45a8c7d0f5e1eac1988deb195e0bf44f485130fc6096c5ad8b97090e00041518272866300ac00282d5116a31f43d587af004a03cc12d854b18322a145688c1f1e71096e289850f0fc6121c2b28ce70936096c89d8c20865b0b54002802b029622d419685130a1e1f8c53a842f08a62faa196cca5195e004407380250a96329454192db13ba231a119c12d03962e6c51041cb894e08ca015c005005626340e581eb813e31ba0e5c1eb05aa001401581470a2e373c5be8ca51d3a2a2407280f518e6072c12d806b13790c7e5678b7c839700ac01280ad03960cc20f5c0250d0e0e748d487cf0faa166c73e402b931a00940f5844900560c7c7aa85ad0ea90c7e4c1844903d60cf416a8005004a00ac7aa80f915c2193c033832d063e1dea224c33d089210c604f8c9683d70cf4002851d0862027c2498081248a281c5438a89151630dc6468c47043623940c787e9008a1bcc50081ea8863260c28e833d05aa001421880e505fa20dc5778b2116b6266a218c0250d0e10c43ed898305aa155c7c788a30bfa39ac99d451d8fb60e7601291a90b36235c73c926a867b0094343800505aa0cf4015851d1eaa15e420a839d0b5b03e419045798fb615dc8d4451d8fb615dc012833d05aa1a1c00291a9082a0e7404f8d1f004a1a1c19e87db0aee46a41ce80051612147470b8e6b1e9215bc32193290c451476012851c8aef00942cd88d7161115ce0eb8fc6889300943aa84488057009439e85990055149e09284e9804a1a7c055937089c33d64208802501561a7c3aa84bb17e226647c9912089b7166c7054449804a46a42cd802a886300940bb80970b3a2ddc57f8b00873b00940028755015a) (q (ReplayFast.packedGroup 6 0x2bd2116c0250d0e45645f885e30bc200347a4856b0b32093480d8f5506ea1b02074c0c1004a03a42fe85ff005608b432181d4845b00942b5856d0b9a406c2808b0883ab0094343800109ee17743ad859b0b3a1b5c405800d104200e2074c0250d0e3392060c00b004a02b4074869f1eb208b406080e5023e3e4c0c981ed03aa2c743e98c0f20020b1c11d8a150a1a1d142a581ad065107560f68025015a26646e184af222e0752060c0c105aa03a402788b5004a1a7c0569121034615bc09c8299057613dc33942bb804a15bc16a804f116a1a7c32085e511ce2c5477685dc853300942b7869f1c260002116c02501d21a7c7ac80ad024619ac890856f038200e41a28bf10e8a0aec11640e981820a6407280e9000a004414c83351f2e0b54060800b082a009405684530e26347c3ed8577004a1a1c70b8f4908e700bc81244538fb615dc012868705aa03040058011082a02b422988d10839114e00280250d0e02b470b8bf11e910cd601280ad1bfa07b46db903721822c746e1827905060cd488a40e981d2408a14cc0c105aa0a6445a8cd505320304074c2d5001600040748deb0622323449e8d4681d30b5445a800b000203a449e845681d3004407480f500021c8c38b814b05aa22d400580250dbe342c96d8b21162a010c5dc8abb1ffe196c3d58aca853303040088025015a000434380050fb60a6407c83ed082622ac7c7856d09ee3814339441d904a45648124413802203e4012868705aa00045848e390b320634201caf10f110fb63ed80250d0e0d74320820d1cd63d3214cc7db000a0094343820f06ba3e3c7af8f54841f00943438b090d0216647a48f55255d049601286870c8215b426d84128183009405680c105320fb43f58125000224f42014125804a066c06080e5024a0044005854f041e3522201c0010e461c5c01280ad0336030414c83ed01ca0494008800b0fce1eac5648403150a2a245cb8c8d04ee0644009841888070b5400080250a9e152c23f848b135e131c262841d016a23a471f8dc1162e04fc0a28b970805107600882d5000246ac96842998a8200946fe81ed02ea42ea060c19b01820a643f583ed8022066c07c8125001600040128ae515de2e5c6b08bb9032210642a7854b002611fc24583ed135d0a660cd80c10a8208b46288298845b009439f89251639066e01283f51845030600082d50182213c09280110016009438987170e4624f40cd80f920a6153c107ca8515123834646822c83370b540cd82990f562a241078ac8818303042394403a5fe09b2060c12500220b540058001018223a45908d6105f22ee458b8b970e260a6407c854f0a9606340c8847f091626bc0a28e4307db131c1364299804a02b4005819b0f520a62060c0c108e50f9e5af897486fb2854127919d0511030609282d50022002c01280ad00021c4c38b872301821ea43d58651159202d49688b211ac22ee40c680f905332d7c6bc897481830004389812505aa22b40088025033603e406092d1162e2c848ca8e0d1ac208b65ec84188337002c01280ad16be066c0b78175173e410a0cdc5410336401484d90c4824b0094343800519c9030616a87e715ca2bbc5cb8d6104ee09cc0c681910026030401e82c280bb323402cc4951a8d004616a800100220394092805910ba45d42ca405980220494096805900ba024e3d9829880bb0b54008812501ca01642d48119004a026418683eb02ea36641f58d19207e0f7a008c01100ba127c005401185aa000400888ab03ea024a0fbca8d1641024e274801111560b54000809303eb217405ec4952361024e16a80111156016404987b303ea298a049c01100b20b5402e88ab03ee02f202ed28d0023016404987b305aa000402e800b0c3a3094008410d9da21472008c05d0022100c012869f015606aa02ec05901261ecc008805d05aa0004086809f092e313428b8c2507de009434f80ab0e72057c4bb85dc821b024c02c82d50002043442e84950ef200442a2410d8022009434f80a926e1024e00885ad0126004402c82d50002043442e822d116a2982116c011004a1a7c1f781690a8206941f283671e0d0436012869f1dc5024e01280110d3e01740548ef92241004602c82d5000200940498ad90292004442e8da9001607d49634011804a024c56c822d05aa000402c825515d22af45778d61013e0fb41fe8149083a0f9c6e883470022043405f8659116a4a446a88ba306f908b6049802515b2002c11683ed8fd207d4577422d804a02b402e80010e26378c31785de83eb0b5402c8001177207243f38ae918e607d43018843109e200a0e4d0330aae4764673409380b20b54000809310ba072445a814b1a162dec590808108a5072616a8093000221741f68541258e0204000849905aa21746b08a471772063c19b813905f608b46b640938126072424fc05905aa0c6e45a8adc8593125c6e541f78002125c02c844905a907261f580250a8246a418783e10a3e0e4c729409380b20b5404988b5017b072405e8a6283930b5402c88b50af2298c00082d50392213c4218059029622d40128d61139237ac0c782c9017e4b6c02083bd093e21c49968774817b0b5445a800b000200945dc903d029635844e48deb017a063a0e4c05902960b5445a800b0002009436f8d0b16422c546b089c917722aec6f5903d0022) (ReplayFast.packedGroup 6 0x3a408f804f000a1e54012835d018208b2003c0f5000a14ec0038009029f0b5400084970a9e2a246468c7303be0d1c17c92d1029d00260028025001203a62fd8b8f005500260028795004a0d74074400783f208cc0028795001200943a18007171d00260128005171e1a6c7a28642800f0fac002853b023e03d43ca825b05760a6444e8bcf001205fc003907f03a60e5414840098012074c5e342bb87d600143ca82e309fa399c1484299a51a0e8212dc3eb000a1e545f38b0d1d6d08ce002853b03f2047c0a480f50002125c10680671915083e4758a6b1086213c4db420d804a001434d888b23522364187822116fd07e601291a90b36236c584411f823e06760028994823f067408f80f503ab0b5445a82d50002125c22b419d81ea00143e6819b8002125c01280050d361e543fd8713171e09440cd8dfd02ea1504162419b84a227c414681ad0886153c68c8a8705e63a1a0bec0050f99047e0028795004a1a6c115898f171e17ec08f8dfd025f16740bb8c5c823f0094002879504562e3c2fd898f06ba083a08bc061004a00143a887950d361fec3e287bf0d824bec0e2909f15fd044e3e287bf03a903d601280ad000a1d443ca869b0ff642942f187050ad63ea2030c025000a1d44089400585aa001427080008023027c640400580c20b54002804f0f66004445a80f50016187434a40f5809e0b5445a845c80230184002804f0f66009405583f50022045c07a811f1f262f6c1868a1b1f4503d601280050d3e0fd40308011015603d40d1815f12ee04e402787b304aa2ba46398abd15de28b45728c1f013e04bc0be85e51de619520bec0250c8213dc3c4412f85aa000496887b319aa180c45880b5221e24cc5a5841f0a364a3a08bd11b000103d6000804f0f66446c0ce4011800a0fd401286d0800b01840088005028e045c3d983750016145c87b80f4822f0014030812f013e120c0128687022e08342ff802b0c8605f40cd85dc82fb00942ff8643005615b42e68f8f0659045e04f802505aa335445581f900c2004408b80c1804a1a1c16a80c116121a042cc859d1eaa05f432080d70ad615b436088a310ee1e0a097c061000a002c0978c6e841b08b40728dfd23ea0832097c061000a04bc005422d818222642bb8e0a825f0004391871705aa373c5448a8b18e6311c991400580c2001409787b306e904be0308001000a027c0978acf045a262424b854f22362a1454487b10f5a2e5c6468fd3267e2b22116c2d500023354640910f1086213c4338f86825f2374012812f03f317fc0158643065a17340cdc2bb0b3a37f2097c8dd004a03a4060811781ca08346fe400580220184000800b000a052408b8acf1ba243dc75689e9191a145428887170e462e5c5448d850a9e2b2c7fe411780c200143d980f58fce01840a487b300160b540088001004a2bbc5748d61145a2af463982f9031a063c96880f525b6010c01f934f0cb619541558511139a3a446598248819b2bbc5748bb918e600b678092d101990016005801100c2000408b8acf033600140678725025e32340168a8915d2153c70a8d42800b237400280250d0e02b434087cf0faa44620ead1170d81066e00288dd041a009434380ad00c20b54000819b0d022c24392859908063b9a0cdc0250d0e1f3c3ea8b1d0d8242fc2b586dd0c81045e002802511ba03a426c80c081d33c3c58485991ea90306012868704b50186060800100c2045c24b804f05aa1124074411788120a52074c19b00c30304008806101f2045c0ea80c100c203a404f87db0aee18b400880f905aa00040fc8139031a2bc444341f9804a1a1c16a8d1f1c2d045e008806101f2030400081f901d20094343862d19c903a6008806101f20304074811703ab0dd46f587af0f5632341de8ae9231d045e074801100c203e40608001004a1a1c0ea87db07da104c8308f8f00ce15b408b85e283ab00940ea40e98022018407c80c1000203a40fcc3750f5e1eac0fc8989092e414c2a7807500d22a145448b97191a3f4c17c8ba883f3004400082d515e2137a0eac5ff0056190c08bc0250d0e0304000829903aa13dc8a9406185aa00440608001004a08b40728dfd0076018408b8375116a052c6f583110f5e1eac4f389ef1086213c4ee8b1f1ef22ecc68d8a71155e08cc51c85f720820ca46474117804a0264343859d02ee0cf2030c025045a37f404c811701820004186817508a60dd43d48541066a0b1c03081f9093e136c3ad863724a1136e012863116fd127e2a0880911a624c4723887f13010cd604c85a10669114e0ba802501321a1c2ce833d867a495462e43bd85aa00440008ac9264236f4472437585aa004404f80011b6a305434a8aef1086213c4568d611766077c17c834717550d1643c864086532a6c1de422d865208b219ac30d02ea435a194c0c105aa004404f800119021fac4278aef15d2358463981df05f20d1c0a7c14f11cd08ce0a582d5116a004400082330cae210c4278ac11576358458a81df05f20d1c7bc89b886270c3418785ae845b0094343822d0626029432185d51e9217fc83188fe8627030414c82bb804a1a1c27b8f5503a90a660128687018200042b5856f0ada173480d875b1e92342433e831283ab009434386410bfa17fc0ea422d81d200943438011005608b405286431e92418c7aa88ff06ba))) (q (ReplayFast.packedGroup 6 0x30dc0028713171e3c7c3af804115920c240ee808a81b70094002869b0ea2044c3fd40cf80aa149a060c02500aa02ac002869b01821f7c3fa86352215030602a80050a4e0a543e68007004a02ac00c82d50002002445a869b01761fec3898751171e1cdc3af854f150a2a1c5448b971c1a307c61b8c7311c6210c06780e51f26064c01d80c1035e4372067c0050012009434d82d5034630ac0b1856f068a177445188050b5d030610b857304d902ee01280550156001434d800108f2125c3a882370ff6075c3d49099003200242238c591b9d015600080bb092a015205dc007001200640a582d5000222d42a78d5f15062a2455d8c8d18e637ac68592cb0c0603cc0738843105a2ecc05d8657155e07f202ac00500aa1f34012869b000211e424b8751015a08e411b87fb0dba232200cc00500322652057c2fb07d1029605a92b4803300643f980008033000400c8009004a001434d80ab07ea029405788d9179e15b42f184f70bba1d442d78063092e05941a6854f1c120692057c0a500320fd40008025000a1a6c05780e51f2605941868fd507c6125c1aa9252815f00640dd40a580320094002869b0b4900660028019132a01560038acf001200146e889e9191a27bc5cb8c1f15122c7c4c3800105aa00240038d850392152c3018f01169e14444ab8b3b016a4c7c4014019800a265400480a5029e0004052849705aa001c004854f1512323463983470c06006496588e91086015200cc2d50012001c05280190a8222ac458929305aa00240008007014a125c2a78a8918e6180c64681391ec2063400780e702164b4a052c007000a1f342a080250d361d443fd87df03e220d407283b481333c1c1df4061957a287a02acbb300aa0eca027cd5117460fac1a8834b014a0b8c93e400980120672015c23f047a3ed2004c0050f92000401584950012013c0038005004a01843898751171e2d9c3af92450bea2a1c54481b3035e30dc64689b502761a8a030c02b000e013c0048acf0002009400280e90fbe1b9c2cc8d750dee4a9c544806713f232340c38139040500ae004804f000e001401282d500562e3c3de878501b602647cb8061082a432c08b406185aa013c0008007004a00140158751092e02642a78a851c1a00245678b8f0f0a1a6c3de8987070a0d541c48c1f1f8a141c2bb8a89191a2a1c59c80db0bf61d7c38988dd0d0204e4067818700ea02bc4a78965167623f416f8061145e210c63f8919128902be2fd80050f0a1ef400387830182097a04cc02b000a00945c787bd0f0a036c08c809924ee223a015c0050f9202bc0158025000a1a6c07487df0c761664296861081d3009400280f48183237400380010a6e0982057c00905aa013c0038025000a1a6c06080af01f21f7c31986e70b32105437b8b0901d215dc056841c81f30304057802b004a001434d86411e52261a057c009009e001c01280050d3602bc3ef86e70b321bdc85240af80560094002869b06ba190405785cf1611002616a804f000e00040028025131e00243898751171e125c3af878501b603942a78a87151230dc5208b39191a03e442e8b670bea061c4a2821b066e06cc22f80450df2355a07cc009000a263c0128b8f0f0a036c2fd80f90232013c34d82d50aee339420a81171e9235142394117800a00945c785fb0d361a0462e8f8f0b9a174c410862280c301d403482df145e35ac1af8a6880130094002869b001201843ef862b0b32418c6a292a681f300144c780250d3604ba004c005131e0b54027800700020094004885d092a01843ef8599254e35d40338a85150e383452083b5087e3cf408b80f91b4d045e00280250fbe166434d86290c7246a45d7867a81d30094002869b0bfa4bba030c0050455002600280250d3600ac03087df0012418a030c005131e15dc01580250d360d7432081251e5246a2004c1711e92190c5f84007800a265408b8005000e018408f87ef03aa066a003c001000e12540748123022e0394004411f800a1e54012869b0f9a1fea08bc005132a00940748dfd0b3a04a409180e5000e001400081170ea22e3c65881391e9205e48b88e5e822f03a40128dfd0b3a001434d832f000a00940748dfd0b3a4a9c34d862d104503a607480050f2a009434d82d5022e1f143df89870d8215ac1a288a3100a3a2a08bc005022e047c0748795004a1a6c3e287bf0d8215ac1a286410c1e229406f920507360a3208bc12d023e052400382d50002217493a80670102045a096c17d01d1047e06080e9800a26540008007092a0b54074885d000a009408f87130ea22e3c3af89871aea2a1c5448c37167231cc5c88945091e3af447188fb016a2e2c4fb82170436004c0df411f800a1e5401280f58d361fea074c0050f2a009434d87fb01b70094002869b171e17ec1ae86410b9a19ea003c005132a03d4012800701b6048c0968dfd0132053c01280050d361ef43e1859d171e15ac2ed40db800e03d408f800105aa036c28b9017151231cc68b80c081b7001c07a80050a7603040a780050f2a001c012869b07d61f143df8b8f0d8208342b586430c820d9c06d91a911b2175a060c0050f91001e08f80f5000a009434d800701ca048c6fe8099018216741988b088183000424b8009829246ca003c0f5023e000416a80070a2e405c5448c731a2e001401285772352) (q (ReplayFast.packedGroup 6 0x216c0128c411a1501fe1278a1480a3014407f8b9b00fe1e8c81b930d0386150a045c1f11ace022c5b641198002157c2ae8d1281ff07bc5cd80fe822f263c80f8d0d0cbe3d72085c2e30e69015602a8a1500a201fe02a8b9b085203fc1cb8e8280ab13b412780ff009308a46c840258002015407e80250016020c024898902162b8499c807e82170004024800b01fa030699c88d4809326844ce80010016020c07e8733134a1fac5508ae515de2ba45df8c1f1ac22834688861f0c3606242b080c50182051402480450b8e086c4248939262a0c1a060c0010c3603144d889e502b635fc76a408b844627c2012c02507ee01540458983000203f467d8b17164238346b08bb9031a152c2a78385017213142278266811700941fb808b16ea01540608cff04d2042c2a0800102261ea486282571d11044e162901512dd042e000813901f20b2c40940c18a8203044c640f5931e05ec16240c18002015401283f701162dd407e8cfb10b62c5c5cb8e0d183e0e241c282cb06aa03e408980c102160f341a7826f01e9044e00080fd234a09dc7e282f5007a02e40098c6118bd042e3e68e47058a0d0c32f40f99ec20f2c89a40e99f02063432f916281831e443c38e9523822db448a408b80aa009407983f6804b009404580c119fe260a060c025130d02c6127919d050d022e4c2802580aa009404580b11dfe030446088cf125223bc4068821211a019c1a580b702de330c1eb83db01f210a4215810a8183000407e80c10a1a37e41a5835307a6044a060c00101820b2c41088a710f604641f240c1800203f41a9806702260d541c2917314b102c6000805501fa285429a8d79150a2a247068c8d070a0d540cb800100aa03f47e7408b8002015407e808b13d238341c482cb01820d2c1a9830d000203f404589e91c1a0e145df808301d2361c169844f098a10840588a490ffe4c0c073c92706c50306000805501fa11e407440258002015407e80251156239c58b8b211c1a35845dc8389059635e408b40258002015407980fd0182039c089835305960e247068a85004a047e00082cb023304e4409411380ce34340b78d9d07c903ce00080fd0106022c38e80e881cf000402a80fd08f203cc074853509760f9467d81391b7d0306000805501fa0d541c28a591c1a27bc5428b17011633ec25d8eff0232044c661830f067e030421482e901ce11da089c00102260d4208cc0010976045e1a9811380ce39fa085c0011182203446780fd1a9239fc6c3844f13d232d45358e0d177e292c518838507120d8c16f85e90ac2186207cc001098602c4686825901c6182435e87770efa470428384e48163000403380fd0162022c0748d87001e27a4169844f1c1a091c856838881eb332c68640f388f22854074c0831a91039e1b9800c81830dc41b7880b1af24232045c001010639fa02ac00700aa120418780db13120fac04580c081b70b8c06d40c197da0d2c2778b950cd22852045c05509020c3c44d800707d60e541c985b30696216c0608bcf0115036e17382e51ec22f3c82e4055800e0154067c00107d6036c9a282e71b8a2e8c1a58cc307ae033a06dc52f07d6231405d8f6907c23d8466182e5019f34e45f640bb80020fac1b3836906ca0e542228393001a22845d18cc3103a0d4c71e842880ab000400383eb00aa22ac9a288e705ce2c8458c8d61141a2ee45518b39019e2fb41b283d706960d342d98479142a019c42d93390e663e8407580f701f60a1405d40cf80020fac6bc88ef0696019c6618d7317350156000800707d6015406780db20ba0b8c2588bed0b4e0d4c1a5836711420c342e2890a81b70fac7b082e517da0f542d940cf8002001c02a83eb10b6022c1718bed0b4e0d9c450881d01820d4c1a5844b061a1712060c0010856216c4758b1915462c845068d6108f212bc04193390e663e8407580f701f602ee10e8cf119bd022e00383eb20ba04e47b082e517da0d941ea8429193e49d202ac00107d60e7c1ca8055011610ac25884fd06a603ec033819113d227bc5cb8c1f163e2bec13b408b80020fac68c905d07c204e46618b9b01f606344f489ef172e307c58f84b680ab0fac42d866911d62c845dc8d79112605bc012ccc907c9001e0038894803337145d1400787d6001c44288ed061e16cc1f086071a31001e000899107d61cb47818ae515de2b9c60f8a0d1672224444288c1104e0c3c2a088c50a3e0f846b6800d072a0e4c09c817b001e49241a58067004e343423c80070012086c10e80eb01f6041c630829112c208144208917128623ec0df89f314d207842f487ab12a21db2003c0070311002600087330abe2f5c6a68a3c800f00044f489eb177e30dc5b78a651d65001692488848003067400087f3000a261c00c82d50002002445a80050182055c28b8dcf150a2a0c5448c1f144a27746398007004a1f7c37380cf145212e49658fc51086344a012c0c105aa00646e78a83144a001c5448c73157627745428c1f001222d40ab80010a2e0a8c01280550156001434d80cf145212e41ac92cb1f8a210c4db808b0bc215fc96e8ac90f6e1972003c0070032002412087b52399022e01280550156006416a80070182145c00488b5019e28a406d8dcf151231cc00092cb10862a0c4ee81570972200c4df89b7150a307c7e282a306b2058405d83c1150e) (ReplayFast.packedGroup 6 0x6b40ff42938d1e263c07a91450ff507de623852481273a344de405d883e024c24a8c3d0126261c20f849500ba104c035807703ea03ec0c6813f1456153c5428a8b172e311c13987eb0fce1d9483541f581f6153c5428a8915162e5c6468c4704e606343f587e70eca1c5c391829d210d017620f809310ba01740fb8b21232223a41c681f483ef125407d8d6117720cf41f641f5892a03ec4578f99136e0c1460e83ec80bb024c42e8987083e03ec0fa81f700ba1b8c4588b21163e3e2471f8d61188e1ebc3d5807700d606343f5813f22c907de42e9191232a320458b807700d61c5c3918bbf066a064a02ec85d01f6017403b806b03ee27344748b17177e099a0fbca97175604fc0ea818d13d232345df8ae9032e1fac391856680bb03ec02e819083eb024c42e8987083e125407d919500ee01ac18c818d03ea1ff40fb8a3f148a29045218bbf188e2c645438b3d0fd61f9c47485570e2e1c8c41782931282065c4838f3b0acd07de049841f092a21748d880fb0126261c20f842f092a21748ca807700d60c640c681f510021ff4418882f05860ccc06281f7088a2cda0fbc0fb0126261c20f842f092a21748ca807703ea1ff44a289410e4610d44838b27164a2a5c518856705c20e5c20241f590ba07d422181f7232111165df819288873e1c4348298885f217407d8674883f03ec04989872326002a20ec0b514d5104e829889487b71a3c1ed44038fd61f9c38b87230f5640aa19fc691006e2204446859b05d1024e4c28987012603ec1de833f0322063409e814308062a145448b97177e31cc13b814f263600845d544039ffe152c5d583b7002e0e521dec00b0c3a41843f5807500d22bbc5748d6118e606347bc813d175623ac06dc843109e2eca049c98701f626240498403077a104c1f584ad01b60d32209c0fb080a2a145448bbf191a31cc0c9818d0c9a239a1dec0931312261c07d83bd080a2a145458b971c1a2efc6238273070a064c3f38765099646fa202c5570a96153c23f89af098e13145ea8272877b073c1de440380ce418405643bd87d6024c0bd8989130e0ef482e80ad0799024e4c380931312261c18383eb11ba0ef40568403079a2f9a201c3eb1f2212b4200c51f001a0b941cf43bd87d603ec04f8d9b0fd614345778d6107790fb681e85570a9a143c53543db8ea21f2a107cf79041d0f3e64689ef15122c7c01643cd895a0f121e5c4ff24f50efe17184ad06990ef639284ad1ad90ed623c854f150a2a247068c8d070a1c941aa83ce874b21c41b1439f8a3e394a000c85300010e6e2be8000872f16340004395a5da000209bc13700010dd655f800086e71bd400041b983720002108c21100010dc6331800086df20f40004317862e00021b4c73b00010d7e384800086bb1154000401d803a00021a2c71900010bd617a8000868716c4000433f9e6e00020cfc19f00010cf63b78000866b101400043319aa60002197ca8f00010cb67b68000865313ac000413382660002192d1a500010c467f4800086130e940004307864a000217cd36f00010bce9b6800085d338a400041e783ce000216ace5700010b4e91580008577489400042b99d320002151ceeb00010a668cd8000852b45b4000428da34e0002141caa5000109be73f800084db34dc00042699dde0002133ced500010986759800084bf3a24000425b8c1a000212cc8c3000104d609a800084af35a4000423d8d5a0002119c6ab000108b6304800084571e8400042298f4a0002111c9610001087e5b78000841b2284000420b914e0002102c5ab0001080e69e800083fb184c00040fb81f6000207ec0fd000107e62ae800083c3179c00040f181e20002077c0ef0001077e2f7800083ab17ac00040eb81d600020e9c55f000106ee2f480008207040c0004101820200020d7c563000103de07b8000833b15840004105820a00020cdc6150001065e30c80008327186c000418b97be00020c3c2e3095e0d4a0b7c47902de05f6187888482e3100482e83e5095e0d9c449416f88020d42024c27b1b860a0c13c80488183400450a402580aa002c01280c10c3a05bc0458d1c82df01544c940c180020154005816f01f6030402a89a482df015446a8001004a01544d2808b1412002c041885b0e660bd42998552824b152c2a782770a26143c2178a7480ab009402a816f1306049408a416f90b6048c9634161800203ec2a79053150a2a24545806d00f22efc646812d988e04b40c6415b912a000407d81b90f8e153c3f18d49150a2a2c657806d00f22efc623812c829f187c000412f886a0e2202ac055180d04b600087eb0fce1c5439085bb0526185a02ac055004a04a6091900a80ab01544c641258a1e144c000808b1512153c1698a75024a4212045c08b00010496000820b13de2c7c3cf88ea822b00042a58a890117323463984d10e8101564c880250d1200044c8802510b623ac5908d61162e383408a85130a1a022c334805501fa0e1456183ab031601e415c842b214d048e0008bb91ac213447ff411593220094344808b1322216c01288eb162e2c847068bb9202e00042a38479022e07c407f930d01fa10541c482cb06a6343410f8cca811700044c8885b004a1ab409281230a1a1f3404580830dbd022e04582c71b2209ec06b824f0302285408a4125800203ec18841239322))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec0c68caf13d232345cb8a8904e6155c2a784c708fe26ba03bc0fb092a35d43e38d4915161f8c0358077188e32bc4e190891e8604fc3d78ba8837303ec0dc87c70a9e1f8c5428a8b195e270c5cb8c47029609cc3f590890eca1c5c84340599326264402e805901fa025c46683cd04de063403381390802052434882a707ee00dc13482eb0a1a2f9c4bf8d9b095e2dc48c1820a85d73e441da83e5001a0d4c43d82eb05d90a9e07e83cd031a12541c182a71c65100602c80fd00ba0f340c6813904de019c04b88cd0a820fb434887db0d0217940a081930e26027c55c9005177235d45af43ed81fa0f340c6813911060fdc1f28355070a296455b8c470326192c3f343cd93d2323460f8a8915d225ac2a7893b0fd5025e07e87d10a9e2a145448bbf191a064c6f5818d0bca1a446328e3880b3016446683f1012e08c46aa8393806e22140b8830f0b3636bc4bc884084631a447168cce812f016402e809702921ecc3f38aef15ce35845068bb9167235d4442882702e2019c05686431bf6062424b80b701ee26a20b8c885061e0fc44668d9924920e4c1ce409780b20fc44668541012e2314442830f080100160b880ad1ec20b94002409780b238c42a083f1119a025c1e2888511e60fb43a58231218a0f321f6c3c50bc2168c41f851f1ada03b400643cd973607bc72d83aa812f15040938175012e07b485d43c5814627e47b0837a80b301740dc8059028e145c54f89c315122a2c3d98c8d188e1a443f58525054638b46f1405980b21a4463287db006e3d249218884875707bc5a28be080b301740dc814b00b20eac6cd89c30a9a02b43d78a8315122a2c4ee8c8d188e37ac0c787eb079a1a7407580f70e2629344de82a90082130c94a43ab80ba06e4289850f0a9e2a145458c1f188e1fac7a187171d9d01660a580591386153484187af0f562a243918c8d075501660a585130a1e016464682a314d623f46018d7487570a8c56443a59e920b1c6d6901c870736945448a8b191a161a154ca150da5017602e8984839f027c10d408d83c2066a02ec989011a2c845dc805d0a95032e0a382a91ce247fc974803f01d64b6a02ec989130e032c0468b2117722c7c6238d61162e383402e850d0a2e0e0c70c8403039d0e0e07e818d07560e12046c0cb130e262402e931b0706366c1e28a8515122a2c7068c8d188e0f341db87db0daa023428181cf074a2f0c3c6901f163a4112046d31b13aa03f4137818d11ce4c1c01e808d075e4d2a1e2c9890706152a1dbd3190fd61c8c8fc8aca8707032c4c3898900ba143428b8ca91a2e073c07e838311ce2a241db8de8839f140c0e743838a1e144c96888e70a9e1da44f641cf8cf227e436a83a50f1a379458e815983e2370a09dca89151631cc1f640cb80ba26244c3813b01960f140e78b21177235d40ac41cf8a82073c1c18a8b07db311c18c83cd9e86309c3f542c985922c821e2c987013e36ac4c443a59bda0a2c14889f904a2049c58e90b287074a1c0acc503046202b42a78479047205641f342318a821d2c58e836304a243047378f60830b106c29040cb8276017407e80cb150a2a245df8c8d18e606340c888eb11ce21742a08185039e10643268017032d06160658a8918e6239c07e8987191a06345458c47150a383409d8db50ca202e48c340cb9312152c07e813b00ba14340c280cb031a064409c806706c61d2c3ce8231038a370c5f0900509e20adc1454363a18a4702065c50d13d227bc7068bbf163e4b4447588e71086073c45690311006293c1c2819301960d8a0e7c7db02f647041189004830b38644c441418fd62f040c9413b930e04ec07b8141237206140fb8a8a830b05040a48139070604ec07e81851312369405681ce82830e0c09d80fd030a26241d2818f260e019c0a043a5870604ec07e8185131232345448da5015a05061f5889b179e0e945f3814107b20f121c1c13b01ee261c1e68a8b188e0e0c8dc852487070f345448c73130e061409d80fd070614340c78067250e0e921e6c989027603dc1e683e1a3723c021e6c989130e061409d80fd070614340c780671aea0e961f5841f079a104a1c1c50d191a27bc5748b1f07d90c6647588e7109e273209dc18513120c640c6819102720524033838302760e946d281cf839e05021d2c989130e061418c818d03220e0c09d806702722a2c62392790aa205061f583cd074104ee09d8141260e4b6c00a8df6870726244c38319031a06440c2850d24f20e0c1f0885d0ce90e0e1538511070620ac7804383827646e400b8015149610bc58b8e0d177e0e0c1d28196885f4b4447588e7108626dc434886b1d3e065a18cc989191a2a2418c854a883f23741f04319930e26246468ae913de2c7c0c2850d06320fb690883ec8827226c1f58bcf125a33d40bf8481061e147a1f6c8dd250e0f8605683eb09020c3c651838f87c20d9450a4319991a2a244f78b1f13d2383496888eb11ce210c18c89b71e010c664358384830b261c4c48497013e0e5c62980fd01d6027c18c8185054e0e3c57787e88633144428a850d053a0c640c7917d113629b45e7842b19ea0fb43d9911a87db0fac7c88173001a1204172830f1cc50e5e14e818d013e125c62982a722350e3628b9017151232346398e7123fe03ac19ed17d26350c6642e808124e90a7624b8c3c83ff) (q (ReplayFast.packedGroup 6 0x2c845cb8bbf183e2ee413b8273032625a42a5854f18c20324267876b00d1042e473807580ea23aa05dc08d00160c7c05d80cf16422d6c47388eb23221aa441489b71f0e132460e8dd0819f35845dc8281099102ee00280bb0292374419289ef00ea460205dc08d00160c7c00280cf00ea23ac14680bb162d01d6028882900e9014643480511f71033e0568755072a239c2ad8b17122602ee01e830a811b001403b8321131901de002890e80eb0174979814f101e0862034c44f18b5017640892f280a32d5c55a8192809f05cc614402d955e2eac0c981d91d2217e2002c07700d2014401681f500ba001403a80e501d603f407d83fd09f2265416d8aef15d2358463988e711560234298804f1f22247c05d8bec811b0cf48ff407580ee01a40168005132a027c16d81c920c23204577807501b6358415e407780ee03ec002802d00d201dc654838d03ea03f41f580e500a20a74046813902e605e40c7800d05ca398c062c3eb19860f545cd8bec811b1f2434783eb11ba1a0434183a10b32167421282e309fa4c341d88bed051e0d9c0e6800c80ef0144016800500d20e3446e83970d1e1f2403b81390d02179470c8445150901de016800500d20e34028818d13de2c7c47588e71086213c0ba8f8680d301a407d80fd01d6039401681f5000a017403b80cf0a66265404f82db15262ba48be84dc80ef00b403480fb01fa039402881f5011a031403b818f027206e409e854105260fac23a867902160a5209ec0c5000a01dc0c7806902860dc4330813c80ef0144046868f0fb600b424b806901f603f4075800500ce45f409e8a87151230dc639931b02f601dc02c413d9c3200b2062c29d00590236654802c80d30174002802d011a01a40288145132a063404f83bd028203148c34069892e153c6a48a85151201d40348b97177e307c6468c7304e6064c57b818d11ce1aa406482c2811b014401681f5000a1f6c09e8533132a027c16d83bd02822b941f9817b11ba023466d85e51c1a3e4429492590d0904f6105817f000a213c4218051005a125c1008c3d031a06448be813d018a3e1c0c9919911cd08060168497000a0144100420b80a200b400288eb162e2c8458f8bbf1ac2311c0c9818d05b6179409c81b882ff0144016800501b605fc24b820182ea04e40e481b90bca08020e4c09f05b605045748869185905fe01681f500ba00144ca83bd019e027c16d814115ca21c45294175831a27a44f78bbf163e064c43488e682b33c843d98ce0819f02340ba8127019d023629783f312ba2e8c24e878e80a30144016800502b22c7c623808c82b30c640218145991a2ba4046c2db132901460168497000a0144164802c80a30c6461e8043868e0dc41d9402d80a20174002800b03ea00b41808043063e03ec3478751015a1f2446e808d05320a3406cc5e50d010236421884f0bc6156c1ca814f1f0e2ad45ab8fb880871a3c97e402d80a2001400581f5015a01740a480cd079e00b40c6818f2422374407580f70ea22d7c96d803b008600fc16880d911d62c5c5908bbf183e28b45dc81c915320bac4b588f911f6159c04686b881b30f3c0a4818d01fa03946e88843109e200c0e48a8918e6239c45588b507420fac5f3817f01ae03641108cc3061e2e6c2148bed09ca0b9c4ad880a80a300140fa80ad00ba014418087510d1e0f6c0a285e301f6156c36c814f072a08a455c88ab0ee235847e78e16828b263c36a81591acd014600281f5046223ac58b8bbf00a203ec1929195029e04fc0a289e080a307d405683010ea20aa4002820b08f226649b092f920861f0469a85a901ca03f402842318416001402e893904621182105c0050016115c1808005001607d402e88b504d203ec2a7820b150a04fc15342698a821d44056826884630c043a881f5015a001445a8541046209a61548f6504d108c600288b50016017407d82310c9a082a180c301000a002c02e8c810fd62b945778c1f177225ac49c854e8603001402e800b060223ac58b8b21183e2ee44b5893b0a9d0c06005893d126e31aa175cb4f05a21adc3db865b056222c428890db10050b4645681bb0cad00b65608abb17722c5401642a7828a0cba134d30d015a0aa429a824f16be1f341f390050eae0df47b084d70062177c9ab88d9182108c60c98219956a2d5c4b542018326372c55c41f580ba001442e88eb16422c645068a47167207d424c808106720cdc100848f1d7a251c47d9195009703ac07b80fd01f60b845178a331ad626ec02581bf043106e64c7868f20c6359c8a281b8840300140fa809f135626520ffc8fd05c107d624d800480d701ac16841b98d020b0462e8ab1096906263218b7881731d449104077971e01dc128846f1735025e35f820080ef1c4c5c7873704a20b040ff935c80b3263c2f085991acd00164c98005132100f65cb8e0d183e36148a6920f070a25a41dd848c800b016402e80fb000a025c1e6818d03220c0401e83e1080900f601e8a8515162e5c7068c1f188e09dc05c87eb18c2390a002c05901f600145be88cd07e201dc1c980fb16fa05243d981890fcd01de07d84951e1207d2002c05900ba06e446683f10a8208c403b8005027205f46b6400580ba01640dc823100ee03ec002809f0fd606265778d610312019c0b8400580ba01640dc8541119a08c403b80048417) (ReplayFast.packedGroup 6 0x2ea067c0b1000a428c05d80051e1a0024033816f000a02ec39687eb15de2ee42a780b0819726bc5cb907c80d707f42e1404b8096002400280bb0252264a025c0050096002c03580f70196021424a80bb0a9e322c54591b903ed032e004806b01fa0fc407d804b01962e6c27e84a319860e2c5c440cb919a03f41f880e5110a0c3c0b880a11a1a36bc1b38ecd17cd030605b889280d7012c00580bb000a3c0c8dd8aee8097002402580fd017622540048993092e03ec07b80eb000a1ccc04182db15de2b9c5068bb916722f944d4884900d502ee0048990816300244c9404b8012012c4c9406b800a1ccc0418c371672086c4a381db11fa091c4f9806a80d3145c08a404d8182045a004c00519fe00244c3404b88660012021c76103250026002885b016202ec4758b211632291c5518b3900d2039407b80fd00aa021424a83370672002421f8f3d05fe0dc45198b331fe21c6c490894111f207fa004c0bb008601a407280fb01fa02c400480ff000a216c4758b191672015424a90b71642291c0428339066e03dc0758aa3162a2aec58b8c1f177e1f342a08cdb04f60b1c11e81391ace1b9c02581d3009a3b6c170404d800a28bc51a8d6b0b0a0c0c1688802809700142e1819b009a0cd2004c00510b602ec4758b19167202c403480e500aa125485b8b21148e021419c8337141a1ccc0048285009502b612782a880d3001442d80bb11d62c8409180bb000a216c4758b211ac2063409c9195010a02b4058806900861f342a09005095e03a205dc0b1000a216c00580830e6602ec072802509322fcc0048b21163228345238b39066e0ce424790b7009502ee19d80048163001442d80b1001623ac5908bb9017603ac07b92c5000a01b45158f00817702c400587d7000902c600283b900862652056d3390009028e47e8a6a80ef03940bf406b800a1ccc0418c3715462ce410e8345216e06fa021ccff000901065df836903aa065a00dc2ab19360ac2002c00513060014603806b01f603f407280050086010405d801b082e01dc05181cb1736288405686d5038207140e1827d15fa4314115903708520b141b590c1030102b61438251049a093c43e8fd08147010c05d8041003601dc002814701462bbc5ad91f90fce1fac3d88f3915a101de04f8c510195006e005801b0c3a2c6a020c04300d603ec07e80f701d6039400280bb00ee02b40a588b511ce2c846b089c91772063c02080cb00ce4b6c3aa84bb03960aa401d91d720862e6c5108539049e0dac814822a815b010c05d807700d603ec00282f70162032c3aa84bb015a050a065c3730a9d02c602180bb00ee02040a3851700d603dc075800520be2a7c09b8a7508a2283c45780cb1ac202c496d818e81972c845ad8ab90c0a23ac23488110736066c16789628163051c07d80fd01d628b44e4934f01964a543d68a170491020604f83730f7101060a585170fda417c1e0854d008204dc2288ba6808701ac07d80fd01ca001402180810176243c067854109221d5405883c523ae08e41cc8362819f05249088aef014735845dc81b88103010c03580fb01ee03ac002898d121e033c05184930102027c3f581451925033e002806b0086263448780f7019e04fc0ba81b913d232344f78bbf15d22c7c06b41b9854613220bad1b9099104fe5428a8915162efc6398c4701af464447388eb23f21fac3f388290dd23e1c56888690d8a066a067c4930102027c6298c930fd60a8409f404380d603ec07e80e5000a02ec06780d70942027c3f58aef1ac2010c1c840d7800a01ac07280fd01f6033c05d83eb02921ecc9088cef15de2ba40338bb918e605d4473863d06a20d4c4558cc3061e0b9c17182e51736202c5f383a10cca00344ad80d706d9033e1f588dd0c1618f40678be705c613f40bfcbed07a60d2a0bacd79121d02c625384b310fa2e6c68c80b0828b34a4022813f95de28340e740cf87d6013c321800d019e0b94258839f018a33d2035c00500d6260a09eccd518fa0e543d787ab0215033e2b883eb0d1501d668c83eb095a3502035c005180e01ac002807700ea02ec2d48f09019e04fc2a08755028a06340c8813900ce0d8c8eb81c508f204f20a2c9e9191a27bc5df8ae9163e064c3f3864911cd04f650e8144819f01d405d8f090b5201ac002813d013e128203ac06b000a01d405d813f0eaa033c3ed86d5028a27a46468bbf15d2053c0c987eb0fce1b143748592828b06340c8813900ce08e4259887d206e093c16240a38fb605ec2a083a5014625ba067c07700ea02ec09f8005019e2ae4577814f0fd61f9c8fc86c50f622b4209fc09f081501d60358005017604f4389809f097602b403a813f02871b5411c413f813e0014738814713d23bec5df87b10f5a053c085c6c515a101d605d813d013e02b4389800500ee01ac25080750ab6244c185842d021501d60a78395177e2c5c03a413d800a1fac640814115ca2ba45df8c73029e239c4088869019320a497940bb800a263202cc68f015a4bf402c406b800a01ac603408d8b660f8a035c00501760234064800b00d2239c475919100a2211c4d689b7169604f47c38143031a0aec035813f0585050e4f48c8d172e307c544827725022bea09ec30505fa323455c8b5b1512064c4b4905f0ece255a064d077121d023605d8005011a002c0858069962e))) (q (ReplayFast.packedGroup 6 0x6960028af8834700148f441a1800a47720ccc00523f906560028f8a83230014650418f800a3f220c6c0051fa9060e0028edc8303001476b417f800a3c5a0bdc0051dc105e6002824482ef00147694175800a3b8a0b3c00502cd0596002816482e70014633416b800a05aa0b1c00502c505be0028c2a811f0014047411b800a046a0b6c00518150486002812082d300141ff4161800a0fba0afc0050811024600280908153001405440ab800a02aa0aec0051bbd056e0028696829700143524149800a1a4a0a3c0050d4d05160028698828700140cc413f800a2fa209bc0051975029e00280a682670014655412d800a2ef2094c00517b9049e0028c1a824700141fa411f800a103208ec0050345045e00281a6822b00145ed4113800a0fea088c005080d043e0028d7a81ff00145b240fd800a09fa07dc00507f103e6002816c81ef00140b440f3800a08ba075c0051ed5035e002898a819f00140af40cb800a0572062c00503290306002811081770014087409b800a026a050c0050341026600281a8812b001408e408b800a0692042c0050355020e002812107de06845ed82e5018a282a03ec07d00e22eaa03cc0051dbe044460d857080db00140548ac680d300147a84055892e027c626404b800a04845f6828705221e1c973402f800a0fbc01740438efe0b02017c0050d4a009408880991dbd00a60778baa804f00140b68697034d009600286a51fb9001e00286a51d6900160148083004e001c034804303960014278804a800b009c012854100090096014802f004a03f406b8deb0b5232343e88d46800b00bc003800500f2301a002c06d004a00140138055010600a406b80671a1a351412f80d1231501b60138083008601a4014800723ae0d8c08f80f906a5010e0178025005203f406b8027000a04cc0b08055090e0214021847b04de361c06589e88097012c0e281c3218a40dc214824f062101a6012802901fa020c003800508f2428425d402f800e00a401780fd0182301a025c0270106001c52b8de500da0a42017c007010612ec013804b004a00a407e86d5005e361c2a58067151608e46238094805f020c013804b000e1f6c03484bb004a001402a80290a1a0e94050802f06a61054603406d851627048de4069804e05ec0258083000e1f6c2a08112809700a40128005004e04cc03680548087035c012904d000900a6021804b000a00a4042814b031e27bc58f8ebf00d1010e0038983009601b40418027000e072c5cd80bb0daa035c02180e5050e0a44128824d049e08ac43e842909ea34fc22581ed2541010e04580d7009600140428027032227a46468bbf15d21fac38a87210086421a045c0d70052001400387e715d2022c60340bb804e020c00390d10b2209447a481771cdd00a60038c070052012c03cc00510be021406b86e501fe32046b08b17163e1c54390919519f22efc623821101d63d0c0c540298106009c003817b00f2383c05d8b9b0a821f6c66d83a506c625bc8028225005213d422540bb804e020c00381ef094e431c69f4079809601b6002808501ae009c07d8375032227a46468b9715d21fac38a8721213a421a025c02500960014013805501ca001c04184bb00f237ac6468ae900da049c4cc80958e2603ca03cc007010612ec0128005004e01540368127012a05dc004406d8096035c0138025000a056c012804b000a009c02a80e5000e020c0458a1f15120492025c007000a033c6038025004e0154072804b01ae00140c880bb191a27bc5748b1f225a2952025c007000a301c013802500aa0394041804b11d6001403c806d01ae2c5c5908b1f177e358409640cf8106033a079c7eb01ad020e041802501ae416c0024083804e035c04f80050106009402a80e516c103a62128eb0808301040ce81f920d9039e289805195b629aa013c025004e03f45be80d7004e03f40288f0901ce38345df8c1f070a064c4b48767099a46fa073c0d7004a009c07e89e9150a2b94191818c80a32614013800500a2021442f82f480a3001c4c180e701ae009401380fd000e0014784842d11d6239c428884500a23e1a073c005004e03cc0124081870a064c19680e680ef0cb44ab4069800e301a013c007180e03a407b8027000a217c042802501fe49d45908bb902e9009e06b802700ee1ecc0a4921100d233bc574804b0a1501de7518004804f03a407d80e5000e009c03b8069804a01a4002407789760fac185817902e6003468682e5018a0d22013c027000e260a013c0d7013e0014041802501d203ec07280070102320446e860b084e324c432813907420fac07d80e5000e001427e82e316d611dc1d18b6900ee060c0138f91001903a606080e881ff2fcc00240e981d2035c0028f09019e39c404589e913de2ba45df8b1f0fd6053c2dc88ea81d3035c753800481af001c4c640cf800e15a2060c2270009012e00384bb0182012a05dc00510a24652058c3eb069606d45f6404b87d60014033829706a60d445f182e7061e4b92012c90f000f02c406b80bb000e012c002802501ca3c32003c0bb000a020c0058129000d00260f689990e8a09e436b901b0581001e00489850162001c07e80bb000a1cb402580090fd63c3457283cd028201b403c8e0d031a23342a0892707da34a2003c0b1000a012c00480cf01ca001c06bc0051f76) (q (ReplayFast.packedGroup 6 0x484050806702da0ce419b836705960bec5f683df09fa2f9a002c23f059226444c38995053a020411f829d059226444c38005132908fe1b68995130e26441ac885b11c22c5c5908b19177e2ee4551803d1aea08fc3e4815b01f204fc46e8681030215fc2f287330b8e064c03380e502590d664c3899106e60d621bcc0f70a82049c145815d02420c3446283df11a60de21a4c85d1c75061e094818702ee0dfc5f38383022a0314172837d15da0e3c1a4438397ce0284114830d14ee0d421bfc12702862bb4176437d822a0b9466183d507962fb21bbcbe706ea04541728353069a330c26043758426028213ac85b0e660d143a68285174d02460ad8090818f04144b4839512d60a64747838507121bb447e8767018e09d218cc9950f9a150407b82cf01ea0b1442d88e7162e2c8458c8e0d06ba2ee459c8049049a125c39981270a8e0a144a2825908b640c44d742a58e662cfc2a4814d150a2a1c08080ef183e30dc4b48f1f12aa26d205ec861017908c64b5896911f648c20b2cdcf020a2a142318b971c1a307c13b8d851dee0e244b48af718c2007c16f8957168628ba0a6c4970e6615245428a87172e2efc61b8b39241e0cf414f894481133764282408190b6238458c8aa3162a2aec5908bb9162e307c5df8e0d1452155c33490331e0214445368a4b13a602244b580811b720dbc0a9801c8113216c38d8581125e02244e34005824200140a6809d824204a410c832104620594172804b013a4e0a0a6c85b11c22c845dc8be516322ce485b8aa3162a2aec50687330e9a0a141a2814d0a910a7e130891904d9053628a92b514da28ac4dd814d037e0a9410b423f932a216c4708b1915462c5455d8b21177228b45068b17183e2efc5cb8fc512d625a447e8319053e152423f8375047e483c4aa8271020203bc67187b70d650dd647e8ce7169e0ca40728219027224bc00e8db8853f144428a92b519ce2d3c19480e5020203bc10c906d145604e41388585053e196a194cd8500ed0c664b588fd10b6125c399854917ca0cf41a28515063203bc1944373932a0dc66ba8a8918e609ac4c8403d820a00f21b6c99508ba2642067c0ab019e0b8c6cc80fd06a6022c21d83d517d90dae055814b027e0d1c096435982960c0c055802f0456239c153c35d162d092e082827704e6374c1bf835706b2092a104c1390141081609081a483f335c413b41839b8603ac0b6417b971e1fbc12882c480af07e40a740538296047408d82ba80871c9c4be8946804f058407b898f02b6060c013817b0452015c029882300860812059c1050165025607c8209045202541534319863229b213cc12908f2035c11b81c1202605bc37e827d04f206820ffc11f03fe02640b1815c83eb051c0fa4369835a035a1a0c14b03e9049601a800b020a0492032c12902d606e4036800902ba0d042ce8064810b048404240898112171a0c0c15b03010d1e2ce8228867b000c903433b9a3203dc6618429049e0afa0e1c12303863bfc0ae823083cb076410b4191820a07920bbc1770322059411443258702040c16f414d83aa0532191c4ff05c6043c0938123077d0c860e08230863f29bc11480a6863301f478f8a091a221d341a28baa819f02ac0918311022a033c1728d770402119c26043118156048c04582290426119431e40f58246009c0ad80f504560344093430b815211e424a8755047208dc0e081ed02de057408e80a10822051a182c849136d0bae1a18e611f56053c5d69304825f04bc1c4814f102e1b2c01182ea809304a4053815d03da36dc68c80488607048c0c880bb02ba049c0b2809885eb25ac08282f51c6a053a167c12301ee0b3a180c12302961d440bf8d95059d0bf60788e8c83eb07d4065816f039a046c04242f7820a3f9413b8273032610dc11d81d518b6092c2268a13197a359217ac105156609da175c2df206a159a167c14b015602620a6c14d0cb10b260a5802503ea046c08a402ba29a09dc139906d18be00ac0a88cb880570d5408980f9119e00ac99783e507c600ec413846c836b0514089817f036a02ec0b642c382d605240e784111c1e02a40e4859d03da370c032874b07924d42160c5990ba6359a15ec15119810aee0ca815b023a0574153c59d05aa201c17442a3848a1782150c145023e0242004c00902b902460b582a1012207da150c0850132059c0ae429d82b6048c013822b0122057214bc15f204e453a0bec121022d03a607486251a3103a607b8111042603a4093836702fa0f7a074c0f7022203a404588f120b902fe05f819a852b339c62d8b290a310a4e0ad85e1023a166433b8d66851f05a40c1812701090a3627e810e800b00142bd4089800a0222145c00518610a0600288f484ff001432340dd800a037213ec00526ed09ee00291e682130014084426f800a2cba134c00509cd097e0028554842700141094249800a1e2a123c0050a4509160028f3e847b00142074231800a16f2117c0050a1108ae00288968453001476f4035800a00d2113c005174108960028376844300147b74219800a4de2108c005270108260028208841700146684201800a282a0ffc005170507f6002923c83ef00148aa41f5800a48120e7c0051b1507360028f068393001491b41c3800a48e20dcc0051ab506d600291d28357001489041a9800a39920d3c00523d9) (ReplayFast.packedGroup 6 0x2c67d8b17183e11e4245847f0386012c26180b314d5012e09481230112002a017c511136e4ad41668e61070203c49974025803e002c001898d004a261c01e8a850a9e35d423c8300804b26340018cfb029a2c5a001c987003e00d400581610006027424a802f10b60604124800517e62c845238081022a050c02587130049012e0e08035001608e45f084bf17360bbc025402597e62c6459c8b211772125403e85468007007c017800317e62c845dc800b1aea00d2001c161003e061c00f8129025e002c0028161030222c44568035005e216c12488ab004a11e42518a15095e14dc1b28383073a04e408a80c5061e003c5f684d70fe21fe44c0891712621b9c3878dc3035a000c049872700c223e457b8bcb128101865d9820317562b2c2c287b50482195403082708127216c4a28b37168201c660f8bb9005b03042a44025825204bc9ad401f932a007c00288ab004a22d40ad816b1db215fc4c6802d012e01c40e7859d08220574055811c80e3216c3998cfb162e2c647068aa30b82171c1a281d300e227b47cc836f0125025e01680051156007c01288b502d6056c76c87cd0242047416080051156007c01288b502d6056c0168121023a26340ba818f04a6341c43c825a805b007c0028025116a263424b88ab02b6063c2f2816b1db21f3401686690a9e2a145cb8bbf183e261c7f2805f820a3f140cb8af70ace2a5c7cc402d8afe05ac0ba802d0b321674114811d039a037c75c402d90ba00b2012c01f0f9a00144558541131a125c02f802510b61ccc67d8b171632307c59c8945122e26045fb898680bf007c4c684970f9a03dc2a082c50476017c082854f1fae2a1202fc01f0f9a150407b82c7058a0014455802702c230ec1f28d6d06ca11c402f809704c9007e00f8994805b1ccc043813119f5007e00f9245003e0c9c4c6401f819e263428b9017151231cc00f88ea800f001c16f40239376040c1b781bf03c9007e00280cf116a008c4c6815b01b219a40558517202e2a1470682fd150e30dc5418a25177e22bc24b88ab01b6007c15d8acd052604740078713171e04e45d5875f005a07641578107042d0366090828e819f263401181230cd20b22060c0a501672bdc05a40a59db64ad203ecbd7050a0292011c995131a0d240114029820200a2011c99500fa056c3e4898d000a125c05988af0a2e405c5428a83150e38345df8a251672033c08282fd070a0e241d7802301822eb440c82d705b2251c7c6871f0e561c2c3b081968183263405980cf0a2e405c5428e0d020a0e2474782fd150e30dc5cb8497000a27b47cc8a3501821c7c3958d851595008e45580db005a003c011819501b2065a067c07d0166033c0b4822e819f263428b80ce8167263424b807d0166153c542814d807a261a059c66906d501f64c6800500fa265408288b1115a22d424b854f150a2a245cb8e0d18e60e1496880b280fb265400288b5025e01f425e80ab029712041878200819f216c27d407d931a125c00288b5024622c403e814b019e053447c8af7179a2d6c5aa871f0e56288c5dc8b390a92250428a8fc1124206c459582710482273a0a6c07d0156125c45a8123116222b44e680b514d22a5c5a58a2f029a4ad42a48a8515062e5c5df8c1f144a3f144b481e3241e0ca20f1c0e50202022c2b38139033619247c6414d892e10ac47e81b1062225ac08a8b5b001e0b7421c407d892e216c3998bcd11f223f44e680b5256a0a940a680ef00f9020e091812f0106049c0a1828d05d9068612082f902f7358c1394167824e0d4a002c0051319058e46992088007000c07782771ac6098209bc96b18c23c44559412f85ca0b9c1718115179e0e82070c21504ee09c40ec81011b2d031e09180f911ba013c03c8127011502e63e6815b017205b40478c32815f1a04063806702da0cdc07080ae818f072415c806321a90016002898681833c7c00a8bab05be076443a40b982d605cc16381ed045102b60a580a90ea247dc0b3931125f50246054814b017204fa012c7cd0a8203dc01282c5049a0732002c99506e20012012c14b0f9a0474163817b02ba07ec6b3401f85fa125c072815d1dee0e2401d915901b61c4c5d58007802a007c10e4005800a047c1848168800b26544c8800710b623845908bb91aea001c0028991130e265401280c10122031c09480ad02c605bc0ae81c1026e1fdc3fc829103fa135415440ad82521f3413e809903421fe405640c790b6238458c8b3915462c845dc8b171c1a125c06382fd207a151c2878274818f125c42d88e116322ce45518b211772048481e85470a1e09d405b8127025e0282060c991132a0094003885b130e23845908bb9162e307c7068b97000a1f3481e80c702ea1fe43348129025e09f40608229206e12bc4cc412f82c605bc17281e3041a201481240c1825209f416382c5017b03040d340259322001c42d898711c22c6459c8aa31642283458b8bbf000a26542a0831901ea0c7c24b87330e9a25142a080f5063e1ccc24b87cd01ee0b1c0eb829f04360394033828a800f00144c38991132a0d040038105004a02f41358b17164238345df8c1f17723a3c4b5903d05d502f61a08007020a239c58b8e0d177e307c097896a804b052c3e6854101ee0094162809901a20732002c995132211744c88995000a08fc05e82c88103)))) (q (q (ReplayFast.packedGroup 6 0xa404f8c83000600140828029013e1fac5728bbf029e2e5c907819115ce2ce45748c7315de28b40a0801d005a09a43d9832d03aa0124470864d009a005c7c680471bba251c22d881508390136001801d005a09a404f8005005204140a087eb15d231cc5728bbf065a075402488e10c9a22c43d9814f172e483c0c88aef145a283478f8c99008e339c7c681af100501260018005020a00a404f87eb15ca2efc0a78b97241e06445778a0d109e210c06d89b7152e29ac24281db1e3e085c00b9188805b000c00281050052027c3f58ae5177e053c5cb920f03222ba46398aef141a307c00e885b033a095c4c489691b0a45344ab8b49084226c4242833c8053243c00ec01d092e32240018011003a217442d8005060e09541db80db10ca00a47d9931a8053052405580f911ba04b416a815c803b00742188002803b000c008809f003a260c00187eb15ca2ba460f8c7312d61aa4473880f019100460088002803b260c001809f0fd6320435a8aef15d221145dc8c73062a15644014005800a00744c440058006001404f801d13261fac5728aef15d22b9c5df8a0d18e62ce4029849910ba3af44a28947009a238441788fb005200b408489cd016a2a5c598804900f6099c5d58567017d01260018499013e0432016c003013e1fac5738b39091e12644a38ae91a222bbc5068ae3010e00b41a285c91b1e3b4410e89a90d9a26cc3d681df12aa2762014c0031326027c3f58ae918e621744708ae7167212644a2882f15de28340268ebd15ca2efc5cb80490212273445680291006483c0a78267002e138a024c003105e2bbc5068499009a21745748d11013e021c6c78ed10092165c2e34053803a243a026c003013e01bc715404995d234440cf885f24520a0c01489cc805b000c16d8ae716722ba46888aef141a027c04388611da2087485b8345091e325200ec0030862001600e80051311007600181eb0039009e3f58002803b000c0028983013e00742c58894803b02ac0b4832306ed00160018005005a007401381c7132633fc11e401d800600b400280491326013400e88b519fe052200ec0031326027c3f58ae918e62af45778a2d2596238442d88430212055c3d982f3003a439c4db8b4b12ae443a026c003000a00b40248993013e1fac5748c73157a2b9460f804d116a33fc084404d8006264c96588e110b6210c08480ab02ae1ecc179801d0cb62ecc2bf85e124a23f143ad86e71595012600185171b3500c60b48127028630a2016c027132605dc00c80030a6204bc0b480fd1b8a2e8c1a98247024e08cc0274019800604bc0b488dd179e08cc12f80fd0031009e0018ca9000b000c002809f271e1faa002c169025e0014090802701620d4c1b38126804b0094013c121025e05a42528b9517364a72012c121025e05a405883d706950016487816902ee0014466888502e20c3c0a1808c800b000c04f81770fd62bbc5dc8a2d141a2b9460f8bbf172e05a44b588f7000a052407c88dd00f20e841088425085612c4033812706ce013c28689790a92253423e875901c2098c0d9820701c617940a0819b020e074c15689050f5a1ec45e240058006027c0bb87eb15ca307c4b4894f12d62bbc5dc8a0d177e04bc0b4823301560d3407e8353014211e42588949129604541ee83d917ca152400789810a2a001435d86e70e0a07442ef85750ab608340cd88650ece007e4ab8b49117e1082002c0030156027c3ee83130ebe177c2ad814f033603bc0dd8957169226c421081d9223d000e4c88005003e002c0018025116a056c0b58027005a00c4208818d03ed00c60168003000a009445a816b02b61f3400f8129009a07b40e4402d804e00144558003004a22d40ad818f0bca007c4c6800b020a00b40188411037100c600f80250006001445a898d02b622ac0c785e5004e0414016812902e6035409a80311e6100b642d8298804f007c0028025116a056c455800302d63b64013834700d9009e0018005004a22d44c6801f0016056c0ba849517e602e4590850d193900964c38025005a0414001800511562634013885d0092056c0c785e5053101261539286805b007c00187cd0a8203dc16381ed03e20b141b19005049a093c986815d1e961d1c0b6843b00b5009e4c6801f004a000c2a08049059e03d41538cfa804b000c3e6801f0a8203dc16382c5000a009c0b08c3b02da069a001c01f0016001400188b5115e145c4c38025131a00b424a84110a8e2a145448b971c1a2efc60f8c7306860bf45f981cf020a017c8548d8514a100b600f8005000622d44c68987004a002c0b2802d0ea20162016c01f000a000c4c689870016009428b8cfb162e2c847068c1f1772151c81e848b15ee27b451a8ce706ae0c947474025800a000c45a801f030205a401a800b1156009401680a9015a014a016c01f006a001400188b5030205a400584950a2e401a012c85d092a22bc6ba8a85150e2e5c60f8a4112d62bdc47e89ed1f3228d400a82ff1dea00a49074015866e0ccc00a82e08007261c00f800b131a0094002802d092a000c0489287162e01c45904003931a00b442e801f001612540018025000a22ac67d8b171642383460f835f148e2ee42a3850d00c21f240ad80f9015e04fa030c0b5014900b6001801f001626340128005053a048c1648cfb162e2c8460f8bb9005a) (q (ReplayFast.packedGroup 6 0x1401a802917e62c7c623804510be2c5c5df8b191546006438980230a8203dc1b18049008e1ea4162896f049a05b2024c005038a1aec1108de50305011e0018005006a00a45f98b1f188e011407b885f162e2efc58c8aa300321c8438a8b151576307c706823312d225ac1a18047116222b410f80f10572019c02481e112aa066c0e980b5265e2c9409583808093000c39087151592046484740478006001401a83430e421c54061804903c20cd403980468093352c0cd40478006001401a87210e2a2b245658a2b164e1614917806b0ca5011690880028033000c91487e10f561ebc00c826d01e2062a014c00b000a000c01181290976475c0148755047200b43d98031116a055c28b81f28063001409183211dfe0572014c0050006008c09484bb23ae08cc18188b511ce2c8451680310e2600a2018c0050006002c11c823703ae00b43d98446805b00140e090c502de312200cc0190b8100a600180230466335c1814023800a000c01a8105004600a409e802d11d631dc58b8649088900b60028003006a04140118029027a22d445684ab1306002c0828df506ba2a142a5854f08f60cac67384c7266d00a60018005020a217c5f98c7719022c5c3d587af0e422e5c70681f88047002c0018005006a0c1c08281290976008c2a08123002a08cc3aa813d047208dc4cc88ab11523b9411a86e103e245ea011c005116a239c58b8b21172e2ee40924015800a04a407b81230131002e002800a80231ae45658a351666329c00a40058022264c0018023190a0012011c011121d0066322819a8023000c21880058022243c4c980030022001467f8268800b00444c98003063600440af80050a6603dc00c802512f635b414b84a9067500660088993000600140088989013e1fac5728c1f177e2e5c07b8533221e25ac00c810504e60be426782f6803303dc29984f3003205d200ec8f302e9005e32d82f3122100460018ca9003a301c00b8011000a05ac01480230156052408e815d023616742ee881f05d1008e001809f0046314475d40238022301c001809f0fd6008c577850f17f500a60018105013e335460c87eb075a3d1a011c003013e1fac5748c731ef2008c0738c5280473de423e8050802f000c008801d02d2301c002816b013e30643f5850f0a262bbc5748bb918e6153c7bc8479091229ac4758f7b015605241a9808b05ca005c114401d980e000c18d8010802f02ac0b4825f06a2018c17440118006001404f854101ee048c00887a9004a005c46e802307ca04141aa8f470fd5005e001800500221ea4012809f0f561ebc00b81050fd62b945cb8bbf183e3f4c5658b2705ea00744c24025824603dc2a082c5049a093c1bc401d8006027c0828cd50c92050200bc123000a03dc00b8025010605f200bc003002e00142a080f70246058c10980e9025e00443d787ab013e1fac5728aef15d2307c5068bb9157a34442a4802901560d4c1a68477172a0c3c82e807506ca202c4b58317103e135400e40298006001404f82330116019c10d858908b2355c5648585008a1d341688f7a802f000c09180050a8203dc0b180e9025e00443d787ab013e11e4244847d002e03fc1a583531016330c09380ab101a2e6c1e580b718761fac8878e4f15ca2e5c60f896b052a254c2678be3241609c2008c0030246001407b8541013e00443ed88dd07ca0d54011802900063d1c3f44029824603dc2a080e501b9008e46e812301ee1504063816308ea00c423b40118006004404f8fea803b000c09180ab069a0c3c405880d06a62e54261800501ee027c00e8459042e06b40d98ab300722c8c0c48c7f01c61d7c116401d8006001404f8521026e29ec4ff8f82802f048c097810f02cd0046001847d091211e4091800501ee027c00887e915ca2ba45df8c73003a23ac00b8695015620a4456825900ba053a00ec123000a03dc2a088cd07ca35b443d8fe119860afa00bc003013e1fa45748c7315de2ee45728e0d0246001407b854104661a542a588ab0cda231408281f68023000c091800501ee150404f80e9025e058c07f87e910160d2c1a98ae515d2203412f8cc3061a049c5cb8bbf183e2af411981f71876043c1e5896912d6393c422801714d23dec5918a6b15664e2a002c00300223554002401b84ba001e1a182fd13790016008811f003a051400280ab006e065404c4005800600143d887ad0022264c4c2801b1e06366c57285110a2a307c7674005800600140088993003a2614632811f0036125c04f87e500aa2b94577850d0a22145428b820b1c1a307c50683e515ee25ac1aa88fd11f64ad45368a310046001c1c3401d803a000c0088993003609545778bb9141a2b9460f8bbf092e027c887896b17ca366c47e88fb0a2a10845368b4900460be403b4023800600444c9801b092e001404f810500450076008898480370044603401783763ee432985b503350046001809f003a00a40088003190233fc1e8885d04d100460018029013e320c008800300520074016898905b62bbc5068ae5183e2efc04f885b109e210c13480ab008e036c54b8fc5003605040a782030ace077400b80210429006e0018cb3152e1ecc16d8aef145a2b945df800501e2040c1b7856702a607640cd8e910035011e001802905b62b945df801d01f622b40dd832d02b20394104402d8006) (ReplayFast.packedGroup 6 0xec00e872d00421f845738b3915d22af45728c1f0022004c2c08023008200bc2618a150096070a020c1bb1f72194a01dc0050a82029c462815c805f000c00586b70e5a25ac4b488fd12ae2d245a58421008e11fc40d40138006002c002801d0e5a00843f08aef145a2b945df8129001a00940538219064204e400984c30a22285415881d70e890096006804c8027000c010801d0e5a00443f0801315ca2ba40f08bbf183e2af432a819b0cb2064c2c2858303a60dbc5d98fb900450086001800d0f521ecc0124013800a000c005801d0e5a1f845748abd15de28b45728c1f001a004c01d858502ba19540538cb912e2008a009c003000a007439687e115de28b45728bbf001a004413680e501e2040c0538c7114564a3c90e82aa801f19c4481913e801b000c0028011003a00340078b971c1a004c0f3803f1516311c84487eb1e861c5c35c89fb1432092a009c00b000a003c008800d003e00744c281650001003e0058003001a00745428ae50805003600e8011003e003401f8a8506ba2612006c003000a002c00f800d028e00740088105130a005490887b303422b945778b97177e307c5168277229a483c196814f12d23184197802112ae054c4d18b48801b000c0058005003a00440828f0315ca2bbc5cb8bb904ee00fc0068dcf207a155c7ff854b1966143c020400d80060044082801d1e062b945cb8273183e0034267896900450036001800b0022041400e8f0315ca2efc1968b9704ee09cc5738b3915d22af45778bb90e5a007c006841b091606dc21b8549128e2154424804714e22ecc53e8b0b0a4222ec14d8330801b000c0058005003e23340898011020a00747818ae5172e09cc11d8bbf065a09dc5738b3915de2ee4396802f0a92143400980f7014e23144d783e5058a116c06990c5128a00343618047001e27dc0de40138006002c002801d1e062bbc5dc80110a9204145728bbf065a2e5c13b8ae71672145495a8a67008e2cac021805b002641b2017c00b002204145df832d183e007423f8ce7169e008c4b482f912ad008e00f8984803b007c6034011803e2254002800b0006007c011802f003a00d40348861092a1cb402e8a85150e2a2c60f8a411672311c57b848f128a42dc00887e080bb002c0018005003e008c017805d003a00d40348861092a00a4090872d022205e42a3903b0a1a143c02f80a1027205bc076806300c21c048b4829105122e6c23580f280c7002c0018861092a1cb43f08ddb15d22b9c55e8b39002e123c53540618006007c3d487ab0f5e36e44a38b37183e259c4a788f11301017e002812102da050c1bd405d800a002c0018023003e01a401a8f0315de2ee42a78003000a002c01a80691e062bbc5dc803f15ca2e5c23c805d01ca08a413b81ed06d10176002812904fd00fe6ba800a805f001408888cd0a8203dc1f2836706ca05b410280591b92068a011c00b000a00d400f8111008a2bbc5dc802f00463edc0948085028e22540058005000601145778bb91f6e04a451687b3088e075c8e6851702ae2ba46888abd15ca307c57b8549002e11e401f80d7046e133c121901312ce1b9c833405b80061cb45738b3915d2344491a402f803e00bc44a403f8006002c002872d05e6122c23f8a6b14da280c023801703a617242e0803f0b0207a200bc2f32246005a023c855060900be002800300161ecc01a804515de28b401185171fb22ba455e815705e6439c5dc89c915ca307c57b8549091611fc5358a4b136e0d8445c83c31066196a011c04515de2ee400f800b000a00d46ba812902e1007e0058003004622d44738b1f188e2c845dc8403003d008e002800b00b6008c054801f0a8203dc017802906c60eac3a582391b8607b40ae8219097e10ec21e8291050e1b641268bc8805f002c001805b005e007c082813b080900be0028023015200bc023805d009306a458e8048808f000c0058023003e01740238d1716422c7c5dc8c470805011e00280030152150407b81a502c2011c02c81a301a221743d487d31f1209944558eaa80bb002c0178023008a2bbc5dc805f1b9e017202fc00b1aea007a02ec005015204bc0a540118f561ebc008405b8016007c066804480b300142a080f7034a05840d180bd058d011e00281690152150407b8374805f002c00189a7003d00b6002802901d605b411087450946285427890c8805300140e2802c8047000c67f801f800a002c00180470eaa02a40148023006a00bc022804900b222d4208830b11ce2c5c5908b151c1a2efc60f8bb9157625ac81d85470a1e0bac12c813900b61eac3d7801e80b7000c00287e10cb2196c36381e10dd62b4202cc0050eaa02a42a080f700a60d8c3ec81c523ae370c43e81ed056e057414482870db2134c2ef85af11b220fc1f44049800a0884024802d1b85007e0058005061602a44b4896b2076151c28782eb04b205bc0e0801f00ab06ec1ad819b0ab61aba029c0050a8203dc4b7402f800a002c0238755015200a40118ae515de2ba47068c1f177231cc47391910dc622d445680b514fa00bc2a080f706c61b0c02491d708f221f43cc854709860612017c005006a002c017854a80a3152c243851114d9011e001800b000a00d40148bf3163e311c58c8aa3162e2efc42f82330046006438a8045008e1044099804d81ca057401d826c808f))) (q (q (ReplayFast.packedGroup 6 0x155c005404f801a013a068c005001a0e92001d0890005033e1db8002819b00145104001800a0002065c00d04f503260068b72818f0034002872e818b00140068244818740ec00540c1801a08aa05fc00523bd00d60028034817b00145e140b9800a088205ac307001502ce00282188163487c00140af801a421a056c00524cd02ae6aa8002815300148e040a7800a00340dc4037801a00da052c00d1529028e8b480028143003480f409f800a00340cc409da07a002a04dc00d0c7d025e7ff800a8127373c0054091800a05fa047c00d1cd502367818002811300147244087801a1672042c00d11b9020e00281ec810300146db407f800a12ea03ec0050ea901ee00687da80f3003466d4077801a05aa03ac005011d01c6002816c80df1044005406b800a370a034c0050471018e00280a880c30034341405f801a388a02ec00d0291016e00589a700050156006812c80a7001409440518446000a026c00d01f1012e396800280931c5c00140478e42000a022c7150005010e3d880028083143c005403b800a07ba018c487001500b624a800a804b153c00540238a96002a00fc7e90005007600686808027000c002800d000e004401a81290976002408280270fce1c4c38a87210472421c0d6876104ee358c0c94009800a003425d812902d61f6c0e5802923ae002411c874506c643440f682b5206e0a2414384410ee20d3c002800d02520c7441c883f0d09001e0058003000a003401a80111b9e2a145448c1f18e6009c0098007015200643d687b115a21b1c00e896b067d00760058411060e006e00681ce80331f9c0014007800a002c0018011006a373c5448c730026009c5438a41150627745428e0d0e2a1c843f387ad0d722b2400c80070016145c0a8807305fe330472e833706ae48fa00cc00b0a2e216442689b706b60bf41a182bd1379004e0058003001a00140138713006a04a460383071ef223ac3f387ad0f62004c0a482a28027000c3908a26802300340018005006a03e40138713002215043ed82c5180e08ec0098017020a09cc3f38a1f0dd22ad46398193029e2fcc3b0810a802f003400287db0a820e9404d8052802700340028cdb03da03e43ed8541058a04a425d80a7232e08e2008c0030016003400280270e26237407c80350fce1ea43d687b10022301c009830702920914341401380061c845658cd30016153c1e380508023002c0028035025212ec6038307006208e2006c00b000a000c00c8aef17722b9460f8e0d15c6007c0098147015200740068011002e373c81e81f503fe008c00d830b12d625a43a58b1d0a8e0bf447e894f218a1d7c128850d0a1e0b4c6c88db90b1e075c46f87af1302245c38986fa802f007c0098147001a044c181801703e90066022801b0e26006200dc00b000a007c0098147015200340ff8029003a08e46e18be1097e07b421d815d18aa072200cc0050006002c00c8011003a0114011801f0026051c054800d03fe12540fa81130fc22f343d587af11f623e400d850f0a8e2a145418a871c1a277459c8281128a22dc931401b800a002c0088023003e003400981f50226051c05481ff003a00946dc4019800a000c00e80450046007c0098147015200340ff884b10ae006438b87231c0a24dc101855b12d62a9c0cd4019800a000c005801d008a008c00f8013028e02a400681ff092a07d408980110fc21eac3d780190a1e0d5c2a38a851506383460f89dd0502006c3288cc08033001400580110046007c006801303ea044c0a380a903fe007400c80258a2640f45428a831c1a307c4ee823100360d6c0aa8cc08033008c00e8db91fea0062011c005002602a400680488033002c0028013003e051c054800d03fe07d4089801d109600446d380e50356215c24a80291b7225ac5ab8b55156a2ce402a83a91285004e0058023003a004c24a80250a1e151c5458bb9188e0062012c02d004a2bba016c019004b2ee401240198006007400988610e5a00445548ab90031009600580110026007424a8547004640f44308a5b148e0bf4012807322b9009617e9065074d008e0018013003a1cb401680250f521f840058011005a150400f88cd022603dc6b682fb07ca0d5400e801310c21254011402d8006002c00e8013092a1cb43d98fea804b001407b801f119a044c2a08d6d07ca00340089005058a0b1c2118fe103da0bc2011cae515de38345238385066e019c12c40178006002c00e84951395004e0058003003a1cb40098c4b0006001400b84c3142a007c08f8129003a003401482a90e8a07c40f681ef22d205742148dd71441005e0098025002d008600281290041005e00180230f5e005a012c005003e047c094800d0272055c13e802902ba046c0f68db70e8a40dc50a824f044d008e00f8985000a000c00580170f561ecc009801f023e04a400e872d004608c45ad8b5716aa2ee455a8b39207a00946dc802d128e434c0238b30805b002c0028003003e047c13e80cb001a00a400e82791a8607c415991690511008e00680290022007445b835b004636e44b58b5b16ae296c55a8ef700aa05bc12c40238016144c52e903c802f004c00f8017130900860168221206e3794112807f1c01005e0058003003a1cb43f08aef177240f45748abd15ca307c57b896b002e028a009c003000a003400f811f119a) (ReplayFast.packedGroup 5 0x964378805703261d84057400f8012000c00780b901020082007c00100b6001a006c029024201b4006800f0a7e2e6c06680bd00d6028c028896c801f0034090802900f601dc16280a901a20b1c127803b173610a406682ef0db200e2006c12100f601c412680bf0141002e03b8ae918e6002c67d800580ba018c06d81c901060012005cae918e6048467d806c800700040048007001602340138019000601b402480e5015e1d943b0817b0325002e5778ae9177231cc06b809d041e010401140018012001c000800b011a23cc03b800c80170004004809f00f601dc47688f3003a001c046806d01aa00dc09a400191e6002403b8ae515d22efc688800100160036031809b0391002e003800900ca01ec03b88ed11e600742f2805f0afe027c02588610b8e019c15c819280032b9404f8001130900260038009009a0214005800f011a006402e80630f52018404381c9016a0032007cae918e633ec475805d00c62174060400b8012001c04f801100160234479804d0226018c0458011010a003a008c11311e6013404c80130121002e5778bb915ca307c5cb809f0012044c4798085009a001c082920f007e361413b805300aa26144b48c610016003e064813501aa034c00e897f07c9002e5738b3915ca307c5df814f032602b4436802e801300245778bb901250026003800b0012027a005c0070012003c008800b13090046007810501262a147068ef7172e2a0c5128c1f000e0024046806301b204146c2920f000e2bdc7e28e6106860e1411880430055003e0038009011a006c055811e8013033c98d8b211772025a003c00715ca2bbc5748bb918e6003c0048025002d00260038ae515de2ee45748c73001e00d40128009002201f403680db0176031a012c00715ca2bbc5dc8ae918e6003c03d8b97006a0414139802304761434065401180122fcc603400f9c1a00d40498025001e0174031807d0021009601a80b5007a265a007c04d001e23cc08981170132004e03a815c801f01340128bf3004602cc072866c800f001c0074011818a0222007c011006a003c029807f0012004c082805d00fa09bc034855b035a48040a7400f80f600d4007805d00fa029c036806f11da031c06a808e801f260c01a8c0717e62c845dc80c3162e383417e8343148e307c5df885f004e011c022896912d6025401880b118fe003c4de8b2305fe01cc0194031808e00d44a8876712aa066c2dd81d320de00c460440958ec602ba005c16500150036006809480cb00341504005801a0014032402b800a002c006802a81bb001400681b481b7002c002800d05850366006833e80db0014006806c81af)) (q (ReplayFast.packedGroup 2 0x23402e801480071504042807b02c2016402780708003002403b80070002000c0068005000e002400180010016216c0258cfb003e2c8458c8a471546003c033805300e23e6c2e3802d016e067437780a5066d003e00080070012000c0068cfb16322ce458b8bbf0016012c00f885b00ee003c016806f128a) (ReplayFast.packedGroup 1 0x1c004800100f2000c06e805b0171000e0048001000601dc03d8541058a08ec003810504e62e5c5428ae5007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700049 : (runProg 6 (evenMask 217) (s700049,get4 s700049 0) p700049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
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
  intro h16 h24 h30 h40 h46 h63 h64 h80 h116 h118 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have good : Claims4 f s700049 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u49 Z2495 49),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z562 u73 73),Z3427,(R Z562 u73 73),(R Z562 u73 73)⟩,Z1240,Z1906⟩,⟨⟨Z158,(R u118 Z2762 118),Z158,Z158⟩,⟨Z707,Z3613,Z707,Z707⟩,Z1402,Z2027⟩,⟨⟨Z265,Z2964,Z265,Z265⟩,⟨Z943,Z3787,Z943,Z943⟩,Z1545,(R u105 Z2199 105)⟩,⟨⟨Z349,(R u127 Z3263 127),Z349,Z349⟩,(R (R (R Z1117 u24 24) u30 30) u54 54),Z1770,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u118 (R u113 Z2555 113) 118),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z594,Z3456,Z594,Z594⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u118 Z1953 118)⟩,⟨⟨Z181,(R u118 Z2781 118),Z181,Z181⟩,⟨Z741,Z3653,Z741,Z741⟩,Z1427,Z2071⟩,⟨⟨Z287,(R (R Z3025 u57 57) u63 63),Z287,Z287⟩,⟨Z991,Z3832,Z991,Z991⟩,(R Z1579 u63 63),Z2234⟩,⟨⟨(R Z400 u80 80),(R u128 Z3308 128),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u118 Z1140 118),Z1800,Z2376⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2626 u116 116),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z622,Z3510,Z622,Z622⟩,(R u89 Z1319 89),Z1972⟩,⟨⟨(R u1 Z205 1),Z2816,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z772 u80 80),Z3688,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1443,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z305,(R Z3074 u64 64),Z305,Z305⟩,⟨Z1020,Z3864,Z1020,Z1020⟩,(R u127 Z1599 127),Z2259⟩,⟨⟨Z496,Z3331,Z496,Z496⟩,(R Z1173 u24 24),(R Z1839 u40 40),Z2412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2648,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z666 u73 73),Z3542,(R Z666 u73 73),(R Z666 u73 73)⟩,(R u25 Z1357 25),Z2007⟩,⟨⟨(R u65 Z239 65),(R (R (R Z2861 u40 40) u54 54) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z908 u17 17),Z3756,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1491 89),(R u105 Z2152 105)⟩,⟨⟨Z330,Z3158,Z330,Z330⟩,⟨(R Z1067 u17 17),Z3896,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1725,(R u41 Z2287 41)⟩,⟨⟨Z521,Z3380,Z521,Z521⟩,Z1196,(R Z1869 u116 116),(R (R (R Z2456 u40 40) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u113 Z2511 113),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z569,Z3436,Z569,Z569⟩,Z1244,(R Z1918 u97 97)⟩,⟨⟨Z162,(R u118 Z2769 118),Z162,Z162⟩,⟨(R Z719 u80 80),Z3617,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1406,Z2058⟩,⟨⟨Z269,Z2986,Z269,Z269⟩,⟨(R Z960 u17 17),Z3803,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1551,(R u105 Z2209 105)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R u128 (R u127 Z3294 127) 128),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,(R (R (R Z1121 u24 24) u30 30) u54 54),Z1774,Z2363⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2576 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z601,Z3464,Z601,Z601⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u118 Z1958 118)⟩,⟨⟨Z185,(R u118 Z2786 118),Z185,Z185⟩,⟨(R Z745 u16 16),Z3660,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1431,Z2076⟩,⟨⟨Z291,Z3033,Z291,Z291⟩,⟨Z1003,Z3849,Z1003,Z1003⟩,Z1584,Z2238⟩,⟨⟨(R Z404 u80 80),Z3317,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1161,Z1810,Z2382⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2636,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z643 u9 9),Z3521,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u89 Z1323 89),Z1991⟩,⟨⟨(R u1 Z212 1),Z2820,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z776,Z3703,Z776,Z776⟩,(R u25 Z1460 25),(R u41 Z2121 41)⟩,⟨⟨Z309,(R u128 Z3085 128),Z309,Z309⟩,⟨Z1036,Z3869,Z1036,Z1036⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2263⟩,⟨⟨Z500,Z3339,Z500,Z500⟩,Z1179,(R Z1844 u40 40),(R u127 Z2416 127)⟩⟩,⟨⟨⟨Z146,(R u49 Z2693 49),Z146,Z146⟩,⟨Z671,Z3557,Z671,Z671⟩,(R u89 Z1370 89),Z2013⟩,⟨⟨Z250,(R (R (R Z2865 u24 24) u40 40) u64 64),Z250,Z250⟩,⟨Z923,Z3761,Z923,Z923⟩,Z1529,(R u41 Z2171 41)⟩,⟨⟨Z334,(R (R (R (R Z3182 u30 30) u46 46) u54 54) u64 64),Z334,Z334⟩,⟨Z1072,Z3902,Z1072,Z1072⟩,(R Z1737 u33 33),(R u41 Z2294 41)⟩,⟨⟨(R Z536 u9 9),Z3393,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1200,Z1874,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u49 Z2525 49),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z581,Z3443,Z581,Z581⟩,Z1249,Z1924⟩,⟨⟨Z173,(R u118 Z2773 118),Z173,Z173⟩,⟨(R Z723 u80 80),Z3632,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1410,Z2062⟩,⟨⟨Z276,(R Z2993 u121 121),Z276,Z276⟩,⟨Z970,Z3824,Z970,Z970⟩,Z1556,Z2221⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R u128 (R u127 Z3298 127) 128),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,Z1127,Z1784,Z2368⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2588 49),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z613 u80 80),Z3493,(R Z613 u80 80),(R Z613 u80 80)⟩,(R u25 Z1292 25),Z1963⟩,⟨⟨Z189,Z2793,Z189,Z189⟩,⟨(R Z749 u16 16),Z3670,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1435,Z2082⟩,⟨⟨Z296,(R Z3049 u121 121),Z296,Z296⟩,⟨(R Z1010 u24 24),Z3855,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u127 Z1588 127),Z2242⟩,⟨⟨Z471,Z3321,Z471,Z471⟩,Z1165,Z1818,Z2389⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2640,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z648,Z3527,Z648,Z648⟩,(R u25 Z1343 25),Z1997⟩,⟨⟨(R u65 Z225 65),(R u127 Z2827 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z896,Z3726,Z896,Z896⟩,(R u89 Z1474 89),(R u105 Z2144 105)⟩,⟨⟨Z317,Z3113,Z317,Z317⟩,⟨(R Z1040 u116 116),Z3874,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u128 Z1636 128),Z2267⟩,⟨⟨(R Z508 u73 73),Z3351,(R Z508 u73 73),(R Z508 u73 73)⟩,Z1184,Z1851,Z2423⟩⟩,⟨⟨⟨Z150,(R u49 Z2700 49),Z150,Z150⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3570,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,(R u89 Z1381 89),Z2018⟩,⟨⟨Z257,(R u128 Z2874 128),Z257,Z257⟩,⟨Z928,Z3765,Z928,Z928⟩,Z1536,(R u41 Z2182 41)⟩,⟨⟨Z341,(R u128 (R u127 Z3240 127) 128),Z341,Z341⟩,⟨Z1083,Z3908,Z1083,Z1083⟩,Z1752,(R u105 Z2307 105)⟩,⟨⟨Z545,Z3399,Z545,Z545⟩,Z1231,Z1881,(R u128 Z2469 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u49 Z2532 49),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z589,Z3449,Z589,Z589⟩,Z1253,(R (R Z1947 u40 40) u54 54)⟩,⟨⟨Z177,(R u118 Z2777 118),Z177,Z177⟩,⟨Z737,Z3641,Z737,Z737⟩,Z1414,Z2066⟩,⟨⟨Z283,Z3007,Z283,Z283⟩,⟨(R Z985 u81 81),Z3828,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1567,Z2230⟩,⟨⟨Z386,(R u128 Z3303 128),Z386,Z386⟩,(R u118 Z1134 118),Z1796,Z2372⟩⟩,⟨⟨⟨Z87,(R u113 Z2614 113),Z87,Z87⟩,⟨(R Z617 u80 80),Z3500,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1314 u30 30),(R u118 Z1967 118)⟩,⟨⟨(R u1 Z195 1),Z2806,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z764,Z3679,Z764,Z764⟩,Z1439,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z300,Z3067,Z300,Z300⟩,⟨(R Z1015 u24 24),Z3860,(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u127 Z1595 127),Z2255⟩,⟨⟨(R Z480 u9 9),Z3325,(R Z480 u9 9),(R Z480 u9 9)⟩,(R Z1169 u24 24),Z1832,(R Z2403 u63 63)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z658,Z3533,Z658,Z658⟩,(R u25 Z1353 25),(R Z2001 u40 40)⟩,⟨⟨(R u65 Z232 65),(R u127 Z2831 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z902,Z3735,Z902,Z902⟩,(R u89 Z1484 89),(R u105 Z2148 105)⟩,⟨⟨Z322,(R u127 Z3135 127),Z322,Z322⟩,⟨Z1045,Z3878,Z1045,Z1045⟩,(R Z1653 u80 80),Z2271⟩,⟨⟨Z517,Z3368,Z517,Z517⟩,Z1191,(R Z1865 u116 116),(R u127 Z2427 127)⟩⟩,⟨⟨⟨Z154,(R u118 (R u113 Z2713 113) 118),Z154,Z154⟩,⟨Z702,Z3608,Z702,Z702⟩,Z1394,Z2022⟩,⟨⟨Z261,Z2957,Z261,Z261⟩,⟨(R Z934 u81 81),Z3773,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1540,(R u41 Z2186 41)⟩,⟨⟨Z345,(R u128 (R u127 Z3244 127) 128),Z345,Z345⟩,⟨(R Z1093 u81 81),Z3914,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1756,(R u105 Z2314 105)⟩,⟨⟨Z555,Z3418,Z555,Z555⟩,Z1235,(R Z1897 u33 33),(R u128 Z2478 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z564 u73 73),Z3428,(R Z564 u73 73),(R Z564 u73 73)⟩,Z1241,Z1911⟩,⟨⟨Z159,(R u118 Z2763 118),Z159,Z159⟩,⟨Z714,Z3614,Z714,Z714⟩,Z1403,Z2028⟩,⟨⟨Z266,Z2965,Z266,Z266⟩,⟨Z946,Z3794,Z946,Z946⟩,Z1546,(R u105 Z2200 105)⟩,⟨⟨Z353,(R u128 (R u127 Z3291 127) 128),Z353,Z353⟩,(R (R Z1118 u24 24) u54 54),Z1771,Z2326⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u113 Z2557 113),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z595,Z3458,Z595,Z595⟩,(R u89 Z1272 89),Z1955⟩,⟨⟨Z182,(R u118 Z2782 118),Z182,Z182⟩,⟨Z742,Z3654,Z742,Z742⟩,Z1428,Z2072⟩,⟨⟨Z288,(R u127 Z3030 127),Z288,Z288⟩,⟨Z992,Z3842,Z992,Z992⟩,Z1581,Z2235⟩,⟨⟨(R Z401 u80 80),(R u128 Z3309 128),(R Z401 u80 80),(R Z401 u80 80)⟩,Z1142,Z1801,Z2379⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z634,Z3512,Z634,Z634⟩,(R u89 Z1320 89),Z1977⟩,⟨⟨(R u1 Z206 1),Z2817,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z773 u80 80),Z3697,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1447,Z2117⟩,⟨⟨Z306,(R Z3075 u64 64),Z306,Z306⟩,⟨Z1021,Z3865,Z1021,Z1021⟩,Z1606,Z2260⟩,⟨⟨Z497,Z3333,Z497,Z497⟩,Z1174,(R Z1841 u40 40),Z2413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z667 u73 73),Z3543,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1366,Z2009⟩,⟨⟨Z244,(R (R (R Z2862 u24 24) u54 54) u64 64),Z244,Z244⟩,⟨Z920,Z3758,Z920,Z920⟩,(R u89 Z1492 89),(R u105 Z2153 105)⟩,⟨⟨Z331,(R (R (R Z3179 u46 46) u54 54) u64 64),Z331,Z331⟩,⟨(R Z1068 u17 17),Z3897,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1731,(R u41 Z2288 41)⟩,⟨⟨Z529,Z3384,Z529,Z529⟩,Z1197,(R Z1870 u116 116),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z575,Z3437,Z575,Z575⟩,Z1245,(R Z1920 u97 97)⟩,⟨⟨Z164,(R u118 Z2770 118),Z164,Z164⟩,⟨(R Z720 u80 80),Z3618,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1407,Z2059⟩,⟨⟨Z270,Z2987,Z270,Z270⟩,⟨Z967,Z3820,Z967,Z967⟩,Z1552,(R u105 Z2210 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R u128 (R u127 Z3295 127) 128),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1123,Z1775,Z2364⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2577 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z606,Z3465,Z606,Z606⟩,Z1288,Z1959⟩,⟨⟨Z186,Z2787,Z186,Z186⟩,⟨(R Z746 u16 16),Z3665,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1432,Z2077⟩,⟨⟨Z292,(R u127 Z3042 127),Z292,Z292⟩,⟨Z1004,Z3852,Z1004,Z1004⟩,Z1585,Z2239⟩,⟨⟨(R Z405 u80 80),Z3318,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1162,(R Z1813 u97 97),Z2384⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2637,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z644 u9 9),Z3522,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1340,Z1992⟩,⟨⟨(R u1 Z213 1),(R u127 Z2821 127),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z883,Z3704,Z883,Z883⟩,(R u25 Z1464 25),(R u41 Z2125 41)⟩,⟨⟨Z310,(R u128 Z3097 128),Z310,Z310⟩,⟨(R Z1037 u116 116),Z3870,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2264⟩,⟨⟨Z501,Z3340,Z501,Z501⟩,Z1180,Z1845,Z2417⟩⟩,⟨⟨⟨Z147,(R u49 Z2694 49),Z147,Z147⟩,⟨Z676,Z3559,Z676,Z676⟩,(R u89 Z1371 89),Z2014⟩,⟨⟨Z251,(R (R (R (R Z2866 u24 24) u40 40) u54 54) u64 64),Z251,Z251⟩,⟨Z924,Z3762,Z924,Z924⟩,Z1530,(R u41 Z2172 41)⟩,⟨⟨Z335,(R (R (R (R Z3184 u30 30) u46 46) u54 54) u64 64),Z335,Z335⟩,⟨Z1076,Z3903,Z1076,Z1076⟩,Z1749,(R u41 Z2295 41)⟩,⟨⟨(R Z538 u9 9),Z3394,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1228,Z1875,(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u49 Z2526 49),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z585,Z3445,Z585,Z585⟩,Z1250,Z1931⟩,⟨⟨Z174,(R u118 Z2774 118),Z174,Z174⟩,⟨Z724,Z3635,Z724,Z724⟩,Z1411,Z2063⟩,⟨⟨Z277,(R Z2994 u121 121),Z277,Z277⟩,⟨Z972,Z3825,Z972,Z972⟩,Z1558,Z2223⟩,⟨⟨Z382,(R u128 (R u127 Z3299 127) 128),Z382,Z382⟩,(R u118 Z1128 118),(R Z1786 u33 33),Z2369⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u49 Z2591 49),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z614 u80 80),Z3495,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u25 Z1296 25),(R u118 Z1964 118)⟩,⟨⟨Z190,Z2794,Z190,Z190⟩,⟨Z761,Z3672,Z761,Z761⟩,Z1436,(R u41 Z2085 41)⟩,⟨⟨Z297,Z3052,Z297,Z297⟩,⟨(R Z1011 u24 24),Z3856,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u127 Z1589 127),Z2243⟩,⟨⟨Z472,Z3322,Z472,Z472⟩,Z1166,Z1820,Z2391⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2641,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z652,Z3528,Z652,Z652⟩,(R u25 Z1344 25),(R Z1998 u40 40)⟩,⟨⟨(R u65 Z226 65),(R u127 Z2828 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z897,Z3730,Z897,Z897⟩,(R u89 Z1478 89),(R u105 Z2145 105)⟩,⟨⟨Z318,Z3114,Z318,Z318⟩,⟨(R Z1041 u116 116),Z3875,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u128 Z1645 128),Z2268⟩,⟨⟨(R Z509 u73 73),Z3355,(R Z509 u73 73),(R Z509 u73 73)⟩,Z1185,Z1853,(R u127 Z2424 127)⟩⟩,⟨⟨⟨Z151,(R Z2705 u54 54),Z151,Z151⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),Z3579,(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,(R u89 Z1382 89),Z2019⟩,⟨⟨Z258,(R u128 (R u118 Z2880 118) 128),Z258,Z258⟩,⟨(R Z931 u81 81),Z3767,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1537,(R u41 Z2183 41)⟩,⟨⟨Z342,(R u128 (R u127 Z3241 127) 128),Z342,Z342⟩,⟨Z1084,Z3909,Z1084,Z1084⟩,Z1753,(R u105 Z2308 105)⟩,⟨⟨Z546,Z3412,Z546,Z546⟩,Z1232,Z1886,Z2472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z2548 u54 54),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z590 u16 16),Z3451,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u25 Z1256 25),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨⟨Z178,(R u118 Z2778 118),Z178,Z178⟩,⟨Z738,Z3644,Z738,Z738⟩,Z1418,Z2067⟩,⟨⟨Z284,Z3008,Z284,Z284⟩,⟨(R Z986 u81 81),Z3829,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1570,Z2231⟩,⟨⟨Z389,(R u128 Z3304 128),Z389,Z389⟩,(R u118 Z1136 118),Z1797,Z2373⟩⟩,⟨⟨⟨Z88,(R u113 Z2615 113),Z88,Z88⟩,⟨Z618,Z3503,Z618,Z618⟩,(R u89 Z1315 89),Z1968⟩,⟨⟨(R u1 Z199 1),(R Z2809 u63 63),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z767,Z3680,Z767,Z767⟩,Z1440,(R u105 Z2101 105)⟩,⟨⟨Z302,Z3068,Z302,Z302⟩,⟨Z1016,Z3861,Z1016,Z1016⟩,Z1596,Z2256⟩,⟨⟨(R Z481 u9 9),Z3326,(R Z481 u9 9),(R Z481 u9 9)⟩,(R Z1170 u24 24),Z1833,(R Z2408 u63 63)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z659,Z3534,Z659,Z659⟩,(R u25 Z1354 25),(R Z2002 u40 40)⟩,⟨⟨(R u65 Z233 65),Z2832,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z904 u17 17),Z3753,(R Z904 u17 17),(R Z904 u17 17)⟩,(R u89 Z1485 89),(R u105 Z2149 105)⟩,⟨⟨Z326,(R u127 Z3146 127),Z326,Z326⟩,⟨Z1046,Z3879,Z1046,Z1046⟩,Z1712,Z2272⟩,⟨⟨Z518,Z3372,Z518,Z518⟩,Z1192,Z1866,(R u127 Z2428 127)⟩⟩,⟨⟨⟨Z155,(R u118 (R u113 Z2714 113) 118),Z155,Z155⟩,⟨Z703,Z3609,Z703,Z703⟩,Z1399,Z2024⟩,⟨⟨Z262,Z2958,Z262,Z262⟩,⟨Z936,Z3774,Z936,Z936⟩,Z1542,Z2195⟩,⟨⟨Z346,(R u128 (R u127 Z3245 127) 128),Z346,Z346⟩,⟨(R Z1094 u81 81),Z3915,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1757,(R u105 Z2315 105)⟩,⟨⟨Z556,Z3420,Z556,Z556⟩,Z1237,Z1899,(R Z2483 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u113 Z2506 113),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z565,Z3433,Z565,Z565⟩,Z1242,Z1912⟩,⟨⟨Z160,(R u118 Z2764 118),Z160,Z160⟩,⟨Z716,Z3615,Z716,Z716⟩,Z1404,Z2029⟩,⟨⟨Z267,(R Z2970 u57 57),Z267,Z267⟩,⟨Z953,Z3799,Z953,Z953⟩,Z1548,(R u105 Z2207 105)⟩,⟨⟨Z354,(R u128 (R u127 Z3292 127) 128),Z354,Z354⟩,(R (R (R Z1119 u24 24) u30 30) u54 54),Z1772,Z2357⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u113 Z2558 113),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z599,Z3460,Z599,Z599⟩,(R u89 Z1273 89),(R u118 Z1956 118)⟩,⟨⟨Z183,(R u118 Z2784 118),Z183,Z183⟩,⟨Z743,Z3656,Z743,Z743⟩,Z1429,Z2074⟩,⟨⟨Z289,(R u127 Z3031 127),Z289,Z289⟩,⟨Z993,Z3847,Z993,Z993⟩,Z1582,Z2236⟩,⟨⟨Z402,(R u128 Z3310 128),Z402,Z402⟩,Z1148,Z1808,Z2380⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2634,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z639 u9 9),Z3514,(R Z639 u9 9),(R Z639 u9 9)⟩,(R u89 Z1321 89),Z1988⟩,⟨⟨(R u1 Z207 1),(R u127 Z2818 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z774 u80 80),Z3699,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u25 Z1458 25),(R u41 Z2119 41)⟩,⟨⟨Z307,(R Z3077 u64 64),Z307,Z307⟩,⟨Z1026,Z3866,Z1026,Z1026⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2261⟩,⟨⟨Z498,Z3335,Z498,Z498⟩,Z1175,Z1842,(R u127 Z2414 127)⟩⟩,⟨⟨⟨Z139,Z2681,Z139,Z139⟩,⟨(R Z669 u73 73),Z3553,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1368 89),Z2010⟩,⟨⟨Z247,(R (R (R Z2863 u24 24) u40 40) u54 54),Z247,Z247⟩,⟨Z921,Z3759,Z921,Z921⟩,Z1497,Z2169⟩,⟨⟨Z332,(R (R (R Z3180 u30 30) u54 54) u64 64),Z332,Z332⟩,⟨Z1070,Z3898,Z1070,Z1070⟩,(R Z1734 u33 33),(R u41 Z2289 41)⟩,⟨⟨Z530,Z3385,Z530,Z530⟩,Z1198,Z1871,(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2522,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z579,Z3439,Z579,Z579⟩,Z1246,(R Z1922 u97 97)⟩,⟨⟨Z165,(R u118 Z2771 118),Z165,Z165⟩,⟨(R Z721 u80 80),Z3619,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1408,Z2060⟩,⟨⟨Z272,Z2988,Z272,Z272⟩,⟨Z968,Z3821,Z968,Z968⟩,Z1553,(R u105 Z2211 105)⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R u128 (R u127 Z3296 127) 128),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,(R u118 Z1125 118),Z1782,Z2365⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2578 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z607,Z3467,Z607,Z607⟩,(R u25 Z1290 25),(R u118 Z1960 118)⟩,⟨⟨Z187,Z2790,Z187,Z187⟩,⟨(R Z747 u16 16),Z3666,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1433,Z2079⟩,⟨⟨Z293,(R u127 Z3043 127),Z293,Z293⟩,⟨Z1005,Z3853,Z1005,Z1005⟩,(R u127 Z1586 127),Z2240⟩,⟨⟨Z459,Z3319,Z459,Z459⟩,Z1163,(R Z1815 u97 97),Z2386⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2638,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z646,Z3524,Z646,Z646⟩,Z1341,Z1993⟩,⟨⟨Z218,(R u127 Z2822 127),Z218,Z218⟩,⟨Z894,Z3706,Z894,Z894⟩,(R u25 Z1465 25),(R u41 Z2126 41)⟩,⟨⟨Z315,(R Z3102 u116 116),Z315,Z315⟩,⟨(R Z1038 u116 116),Z3871,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2265⟩,⟨⟨Z502,Z3345,Z502,Z502⟩,Z1181,Z1846,(R u127 Z2418 127)⟩⟩,⟨⟨⟨Z148,(R u49 Z2698 49),Z148,Z148⟩,⟨(R (R Z692 u16 16) u30 30),Z3560,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u89 Z1378 89),Z2015⟩,⟨⟨Z255,(R u128 (R u118 Z2868 118) 128),Z255,Z255⟩,⟨Z925,Z3763,Z925,Z925⟩,Z1534,(R u41 Z2174 41)⟩,⟨⟨Z336,(R u128 (R u118 Z3198 118) 128),Z336,Z336⟩,⟨Z1077,Z3904,Z1077,Z1077⟩,Z1750,(R Z2300 u46 46)⟩,⟨⟨Z543,Z3395,Z543,Z543⟩,Z1229,Z1879,(R u128 Z2464 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u49 Z2530 49),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z587 u16 16),Z3446,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1251,(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨⟨Z175,(R u118 Z2775 118),Z175,Z175⟩,⟨Z735,Z3637,Z735,Z735⟩,Z1412,Z2064⟩,⟨⟨Z281,(R Z2997 u121 121),Z281,Z281⟩,⟨Z980,Z3826,Z980,Z980⟩,Z1559,Z2228⟩,⟨⟨Z383,(R u128 (R u127 Z3300 127) 128),Z383,Z383⟩,(R u118 Z1130 118),(R Z1789 u33 33),Z2370⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2600,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z615,Z3496,Z615,Z615⟩,(R u25 Z1297 25),Z1965⟩,⟨⟨Z191,Z2797,Z191,Z191⟩,⟨Z762,Z3675,Z762,Z762⟩,Z1437,(R u41 Z2086 41)⟩,⟨⟨Z298,Z3056,Z298,Z298⟩,⟨(R Z1012 u24 24),Z3857,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1593,Z2247⟩,⟨⟨Z475,Z3323,Z475,Z475⟩,Z1167,Z1821,Z2397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2642,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z653,Z3530,Z653,Z653⟩,(R u25 Z1345 25),(R Z1999 u40 40)⟩,⟨⟨(R u65 Z227 65),Z2829,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z900,Z3732,Z900,Z900⟩,(R u89 Z1479 89),(R u105 Z2146 105)⟩,⟨⟨Z319,Z3115,Z319,Z319⟩,⟨Z1042,Z3876,Z1042,Z1042⟩,(R u128 Z1647 128),Z2269⟩,⟨⟨(R Z510 u73 73),Z3357,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1186,Z1859,(R u127 Z2425 127)⟩⟩,⟨⟨⟨Z152,(R u118 (R u113 Z2708 113) 118),Z152,Z152⟩,⟨(R (R Z696 u30 30) u46 46),Z3581,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,(R u89 Z1383 89),Z2020⟩,⟨⟨Z259,(R u128 (R u118 Z2881 118) 128),Z259,Z259⟩,⟨(R Z932 u81 81),Z3769,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1538,(R u41 Z2184 41)⟩,⟨⟨Z343,(R u128 (R u127 Z3242 127) 128),Z343,Z343⟩,⟨(R Z1090 u81 81),Z3910,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1754,(R u105 Z2309 105)⟩,⟨⟨Z547,Z3415,Z547,Z547⟩,Z1233,(R Z1892 u33 33),(R u128 Z2473 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u118 (R u113 Z2553 113) 118),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z591 u16 16),Z3452,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u25 Z1257 25),(R (R Z1949 u46 46) u54 54)⟩,⟨⟨Z179,(R u118 Z2779 118),Z179,Z179⟩,⟨Z739,Z3649,Z739,Z739⟩,Z1425,Z2068⟩,⟨⟨Z285,Z3009,Z285,Z285⟩,⟨(R Z988 u81 81),Z3830,(R Z988 u81 81),(R Z988 u81 81)⟩,(R Z1575 u63 63),Z2232⟩,⟨⟨Z392,(R u128 Z3305 128),Z392,Z392⟩,(R u118 Z1137 118),Z1798,Z2374⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u113 Z2616 113),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z620,Z3506,Z620,Z620⟩,(R u89 Z1316 89),(R u118 Z1969 118)⟩,⟨⟨(R u1 Z200 1),(R Z2813 u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z768,Z3684,Z768,Z768⟩,Z1441,(R u105 Z2102 105)⟩,⟨⟨Z303,Z3072,Z303,Z303⟩,⟨Z1017,Z3862,Z1017,Z1017⟩,(R u127 Z1597 127),Z2257⟩,⟨⟨(R Z483 u9 9),Z3327,(R Z483 u9 9),(R Z483 u9 9)⟩,(R Z1171 u24 24),Z1834,Z2410⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2646,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z660,Z3536,Z660,Z660⟩,(R u25 Z1355 25),Z2003⟩,⟨⟨(R u65 Z237 65),(R u127 Z2833 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z906 u17 17),Z3754,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u89 Z1486 89),(R u105 Z2150 105)⟩,⟨⟨Z328,(R u127 Z3147 127),Z328,Z328⟩,⟨Z1050,Z3881,Z1050,Z1050⟩,Z1723,Z2273⟩,⟨⟨Z519,Z3375,Z519,Z519⟩,Z1193,(R Z1867 u116 116),Z2430⟩⟩,⟨⟨⟨Z156,(R u113 Z2719 113),Z156,Z156⟩,⟨Z704,Z3610,Z704,Z704⟩,Z1400,Z2025⟩,⟨⟨Z263,Z2959,Z263,Z263⟩,⟨Z941,Z3776,Z941,Z941⟩,Z1543,(R u105 Z2197 105)⟩,⟨⟨Z347,(R u128 (R u127 Z3246 127) 128),Z347,Z347⟩,Z1095,(R Z1763 u97 97),(R u105 Z2319 105)⟩,⟨⟨Z557,Z3424,Z557,Z557⟩,Z1238,Z1900,(R u49 Z2490 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u113 Z2507 113),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z568,Z3434,Z568,Z568⟩,Z1243,Z1913⟩,⟨⟨Z161,(R u118 Z2768 118),Z161,Z161⟩,⟨(R Z718 u80 80),Z3616,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1405,Z2057⟩,⟨⟨Z268,(R Z2971 u57 57),Z268,Z268⟩,⟨Z954,Z3800,Z954,Z954⟩,Z1550,(R u105 Z2208 105)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R u128 (R u127 Z3293 127) 128),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R (R Z1120 u30 30) u54 54),Z1773,Z2359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z600,Z3462,Z600,Z600⟩,(R u89 Z1277 89),Z1957⟩,⟨⟨Z184,(R u118 Z2785 118),Z184,Z184⟩,⟨Z744,Z3658,Z744,Z744⟩,Z1430,Z2075⟩,⟨⟨Z290,(R u127 Z3032 127),Z290,Z290⟩,⟨Z997,Z3848,Z997,Z997⟩,(R u127 Z1583 127),Z2237⟩,⟨⟨(R Z403 u80 80),(R u128 Z3316 128),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1159,Z1809,Z2381⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2635,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z640 u9 9),Z3515,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u89 Z1322 89),Z1990⟩,⟨⟨(R u1 Z211 1),Z2819,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z775 u80 80),Z3701,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u25 Z1459 25),(R u41 Z2120 41)⟩,⟨⟨Z308,(R Z3078 u64 64),Z308,Z308⟩,⟨Z1027,Z3868,Z1027,Z1027⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2262⟩,⟨⟨Z499,Z3337,Z499,Z499⟩,Z1177,(R Z1843 u40 40),Z2415⟩⟩,⟨⟨⟨Z141,(R u49 Z2692 49),Z141,Z141⟩,⟨(R Z670 u73 73),Z3555,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1369 89),Z2012⟩,⟨⟨Z249,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z249,Z249⟩,⟨Z922,Z3760,Z922,Z922⟩,Z1528,Z2170⟩,⟨⟨Z333,(R (R (R Z3181 u30 30) u46 46) u64 64),Z333,Z333⟩,⟨Z1071,Z3901,Z1071,Z1071⟩,(R Z1736 u33 33),(R u41 Z2293 41)⟩,⟨⟨Z531,Z3392,Z531,Z531⟩,Z1199,Z1873,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u49 Z2524 49),Z35,Z35⟩,⟨Z580,Z3441,Z580,Z580⟩,Z1247,(R Z1923 u97 97)⟩,⟨⟨Z172,(R u118 Z2772 118),Z172,Z172⟩,⟨Z722,Z3620,Z722,Z722⟩,Z1409,Z2061⟩,⟨⟨Z275,Z2991,Z275,Z275⟩,⟨Z969,Z3823,Z969,Z969⟩,Z1555,(R u105 Z2212 105)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R u128 (R u127 Z3297 127) 128),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1126,Z1783,Z2366⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2586 49),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z612 u80 80),Z3488,(R Z612 u80 80),(R Z612 u80 80)⟩,(R u25 Z1291 25),(R u118 Z1962 118)⟩,⟨⟨Z188,Z2791,Z188,Z188⟩,⟨(R Z748 u16 16),Z3668,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1434,Z2080⟩,⟨⟨Z294,(R u127 Z3044 127),Z294,Z294⟩,⟨Z1009,Z3854,Z1009,Z1009⟩,Z1587,Z2241⟩,⟨⟨Z470,Z3320,Z470,Z470⟩,Z1164,(R Z1817 u97 97),Z2387⟩⟩,⟨⟨⟨Z113,Z2639,Z113,Z113⟩,⟨Z647,Z3525,Z647,Z647⟩,(R u25 Z1342 25),Z1994⟩,⟨⟨(R u65 Z221 65),Z2823,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z895,Z3716,Z895,Z895⟩,(R u25 Z1466 25),(R u41 Z2127 41)⟩,⟨⟨Z316,Z3105,Z316,Z316⟩,⟨(R Z1039 u116 116),Z3872,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2266⟩,⟨⟨Z503,Z3347,Z503,Z503⟩,Z1183,Z1848,(R u127 Z2422 127)⟩⟩,⟨⟨⟨Z149,(R u49 Z2699 49),Z149,Z149⟩,⟨(R (R Z693 u16 16) u46 46),Z3561,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,(R u89 Z1379 89),Z2016⟩,⟨⟨Z256,(R u118 Z2870 118),Z256,Z256⟩,⟨Z926,Z3764,Z926,Z926⟩,Z1535,(R u41 Z2181 41)⟩,⟨⟨Z340,(R u128 Z3200 128),Z340,Z340⟩,⟨Z1082,Z3907,Z1082,Z1082⟩,Z1751,(R u105 Z2303 105)⟩,⟨⟨Z544,Z3397,Z544,Z544⟩,Z1230,Z1880,(R u128 Z2467 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u49 Z2531 49),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z588 u16 16),Z3447,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1252,(R (R Z1946 u40 40) u46 46)⟩,⟨⟨Z176,(R u118 Z2776 118),Z176,Z176⟩,⟨Z736,Z3639,Z736,Z736⟩,Z1413,Z2065⟩,⟨⟨Z282,Z2999,Z282,Z282⟩,⟨Z981,Z3827,Z981,Z981⟩,Z1561,Z2229⟩,⟨⟨Z385,(R u128 Z3301 128),Z385,Z385⟩,Z1133,(R Z1791 u33 33),Z2371⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2613 113),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z616 u80 80),Z3498,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u25 Z1298 25),(R u118 Z1966 118)⟩,⟨⟨Z194,Z2803,Z194,Z194⟩,⟨Z763,Z3677,Z763,Z763⟩,Z1438,(R u41 Z2090 41)⟩,⟨⟨Z299,Z3066,Z299,Z299⟩,⟨(R Z1014 u24 24),Z3859,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u127 Z1594 127),Z2254⟩,⟨⟨Z478,Z3324,Z478,Z478⟩,Z1168,Z1827,Z2400⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2643,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z654,Z3531,Z654,Z654⟩,(R u25 Z1352 25),(R Z2000 u40 40)⟩,⟨⟨(R u65 Z231 65),(R u127 Z2830 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z901,Z3733,Z901,Z901⟩,(R u89 Z1480 89),(R u105 Z2147 105)⟩,⟨⟨Z320,(R (R Z3131 u57 57) u63 63),Z320,Z320⟩,⟨Z1044,Z3877,Z1044,Z1044⟩,(R u128 Z1650 128),Z2270⟩,⟨⟨Z512,Z3366,Z512,Z512⟩,Z1187,Z1862,Z2426⟩⟩,⟨⟨⟨Z153,(R u118 (R u113 Z2712 113) 118),Z153,Z153⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),Z3586,(R (R (R Z697 u16 16) u30 30) u46 46),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,Z1392,Z2021⟩,⟨⟨Z260,Z2946,Z260,Z260⟩,⟨(R Z933 u81 81),Z3771,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1539,(R u41 Z2185 41)⟩,⟨⟨Z344,(R u128 (R u127 Z3243 127) 128),Z344,Z344⟩,⟨(R Z1091 u81 81),Z3911,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1755,(R u105 Z2313 105)⟩,⟨⟨Z548,Z3417,Z548,Z548⟩,Z1234,(R Z1896 u33 33),(R u128 Z2475 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u118 (R u113 Z2554 113) 118),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z593,Z3455,Z593,Z593⟩,(R u25 Z1261 25),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨⟨Z180,(R u118 Z2780 118),Z180,Z180⟩,⟨Z740,Z3651,Z740,Z740⟩,Z1426,Z2069⟩,⟨⟨Z286,(R (R Z3020 u57 57) u63 63),Z286,Z286⟩,⟨Z989,Z3831,Z989,Z989⟩,(R Z1576 u63 63),Z2233⟩,⟨⟨Z398,(R u128 Z3307 128),Z398,Z398⟩,(R u118 Z1139 118),Z1799,Z2375⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u113 Z2617 113),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z621,Z3509,Z621,Z621⟩,(R u89 Z1317 89),(R u118 Z1970 118)⟩,⟨⟨(R u1 Z201 1),(R u127 Z2815 127),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z771 u80 80),Z3686,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1442,(R u105 Z2106 105)⟩,⟨⟨Z304,(R Z3073 u64 64),Z304,Z304⟩,⟨Z1018,Z3863,Z1018,Z1018⟩,(R u127 Z1598 127),Z2258⟩,⟨⟨(R Z484 u9 9),Z3328,(R Z484 u9 9),(R Z484 u9 9)⟩,(R Z1172 u24 24),Z1838,(R u127 Z2411 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2647,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z665 u73 73),Z3538,(R Z665 u73 73),(R Z665 u73 73)⟩,(R u25 Z1356 25),Z2006⟩,⟨⟨(R u65 Z238 65),Z2840,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z907 u17 17),Z3755,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1490 89),(R u105 Z2151 105)⟩,⟨⟨Z329,(R Z3156 u121 121),Z329,Z329⟩,⟨Z1052,Z3893,Z1052,Z1052⟩,Z1724,Z2276⟩,⟨⟨Z520,Z3378,Z520,Z520⟩,Z1195,(R Z1868 u116 116),Z2435⟩⟩,⟨⟨⟨Z157,(R u113 Z2725 113),Z157,Z157⟩,⟨Z705,Z3611,Z705,Z705⟩,Z1401,Z2026⟩,⟨⟨Z264,Z2963,Z264,Z264⟩,⟨Z942,Z3784,Z942,Z942⟩,Z1544,(R u105 Z2198 105)⟩,⟨⟨Z348,(R u128 (R u127 Z3247 127) 128),Z348,Z348⟩,(R (R Z1116 u24 24) u30 30),Z1765,(R u105 Z2320 105)⟩,⟨⟨(R Z560 u73 73),Z3425,(R Z560 u73 73),(R Z560 u73 73)⟩,Z1239,Z1901,(R u49 Z2491 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700049 ok700049)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s700469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122609976598687) (lf 57349) (lf 57349)) (node (lf 972861642219094152) (lf 1711436586065559612) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416622741) (lf 3293529) (lf 12416622741) (lf 12416622741)) (lf 129206509478091)) (node (node (lf 79790579942186610048679940) (lf 136355549855912) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6509813785) (lf 9482770506747171700928) (lf 6509813785) (lf 6509813785)) (node (lf 9150449853405433594024) (lf 3506553) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 123709085573321)) (node (node (lf 95117487743109) (lf 140203773485263) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318121824393) (lf 3522841) (lf 97318121824393) (lf 97318121824393)) (lf 69823216705567) (lf 14564384919)) (node (node (lf 792713258540826760) (lf 136905775440055) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328842320922066958) (lf 3326265) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 117111747289221) (lf 16846151899))) (node (node (node (lf 78582687194285503361908741) (lf 141302345490649) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 14698111115) (lf 69827243728991) (lf 14698111115) (lf 14698111115)) (node (lf 7986405415) (lf 3514795) (lf 7986405415) (lf 7986405415)) (lf 12249052438445024641036)) (node (node (lf 110511187435657) (lf 16846282987) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140078338053) (lf 3350935) (lf 29140078338053) (lf 29140078338053)) (node (lf 16845873339) (lf 3539325) (lf 16845873339) (lf 16845873339)) (lf 8855378520966094717072)) (node (node (lf 25840603766799) (lf 3014769) (lf 25840603766799) (lf 25840603766799)) (node (lf 32438747488267) (lf 3227941) (lf 32438747488267) (lf 32438747488267)) (lf 105015911243935) (lf 66526963769429)) (node (node (lf 117108257235077) (lf 1693419988264353848) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715651726) (lf 3547567) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 118211393167559) (lf 15101305051))) (node (node (node (lf 4764852231) (lf 7852564549) (lf 4764852231) (lf 4764852231)) (node (lf 103364428988556) (lf 141304358887647) (lf 103364428988556) (lf 103364428988556)) (node (lf 66524816023607) (lf 3506535) (lf 66524816023607) (lf 66524816023607)) (lf 52232104534031)) (node (node (lf 2885902347) (lf 138554573144268) (lf 2885902347) (lf 2885902347)) (node (lf 56628003282983) (lf 3260681) (lf 56628003282983) (lf 56628003282983)) (node (lf 11658630518499585720364) (lf 1671244) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 5973385237)) (node (node (lf 113809185431691) (lf 68727597867061) (lf 113809185431691) (lf 113809185431691)) (node (lf 1053944579064422538) (lf 3195179) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 4362575929) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 2056315) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607917) (lf 3490121) (lf 132504104607917) (lf 132504104607917)) (lf 12101460469257547055112) (lf 53332690034767))) (node (node (node (lf 13745036271623) (lf 16040911047) (lf 13745036271623) (lf 13745036271623)) (node (lf 87421577519247) (lf 141304358969585) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115288719529) (lf 3195253) (lf 106115288719529) (lf 106115288719529)) (lf 131405666967695)) (node (node (lf 24740152582155) (lf 69826438324271) (lf 24740152582155) (lf 24740152582155)) (node (lf 127005338427527) (lf 3440913) (lf 127005338427527) (lf 127005338427527)) (lf 139100905971885) (lf 9003002018649834291348)) (node (node (lf 7600842271574514024582) (lf 2023543) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879686285) (lf 3522863) (lf 11879686285) (lf 11879686285)) (lf 1613893) (lf 6376104027)) (node (node (lf 5972893717) (lf 139105067163835) (lf 5972893717) (lf 5972893717)) (node (lf 1532085) (lf 3457359) (lf 1532085) (lf 1532085)) (lf 14564270217) (lf 105784551419033653416149022)))) (node (node (node (node (lf 1106053) (lf 8265145767599913156766) (lf 1106053) (lf 1106053)) (node (lf 1269787) (lf 16980599029) (lf 1269787) (lf 1269787)) (node (lf 16443220149) (lf 3473755) (lf 16443220149) (lf 16443220149)) (lf 120410416439435)) (node (node (lf 92918464454791) (lf 1925227) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362280977) (lf 9482761497348356702400) (lf 4362280977) (lf 4362280977)) (node (lf 4228358203) (lf 3195259) (lf 4228358203) (lf 4228358203)) (lf 123709085573265)) (node (node (lf 112711552868493) (lf 140203773452463) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416524453) (lf 3293467) (lf 12416524453) (lf 12416524453)) (lf 69823216607263) (lf 16577650887)) (node (node (lf 936845489248239752) (lf 140204310192311) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318524510351) (lf 3178813) (lf 97318524510351) (lf 97318524510351)) (lf 1630279) (lf 16846119067))) (node (node (node (lf 13221568645) (lf 141302345474257) (lf 13221568645) (lf 13221568645)) (node (lf 120409073901723) (lf 69827243532351) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416639127) (lf 3228003) (lf 12416639127) (lf 12416639127)) (lf 14027432139)) (node (node (lf 7379382255801213173892) (lf 16846250155) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10773348927599102173188) (lf 3449251) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12550758555) (lf 3441023) (lf 12550758555) (lf 12550758555)) (lf 712789)) (node (node (lf 43432789794827) (lf 17248952559) (lf 43432789794827) (lf 43432789794827)) (node (lf 10994736881380184383498) (lf 3162407) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 140200551833775) (lf 66526426865689)) (node (node (lf 14295670933) (lf 141303956299993) (lf 14295670933) (lf 14295670933)) (node (lf 106114751783085) (lf 3293509) (lf 106114751783085) (lf 106114751783085)) (lf 118210990497927) (lf 123709890928845))) (node (node (node (lf 9597689991) (lf 1892455) (lf 9597689991) (lf 9597689991)) (node (lf 990895282450497676) (lf 140204578824383) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 35737953542185) (lf 3457387) (lf 35737953542185) (lf 35737953542185)) (lf 61029271330831)) (node (node (lf 9597722763) (lf 138554572898476) (lf 9597722763) (lf 9597722763)) (node (lf 30239724199943) (lf 3490059) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559227) (lf 2031736) (lf 12953559227) (lf 12953559227)) (lf 5704818709)) (node (node (lf 96217938927759) (lf 68727329300533) (lf 96217938927759) (lf 96217938927759)) (node (lf 33538124898317) (lf 3326251) (lf 33538124898317) (lf 33538124898317)) (lf 106115691389105) (lf 123709622493337)) (node (node (lf 100615985488007) (lf 68727732002907) (lf 100615985488007) (lf 100615985488007)) (node (lf 132503030800529) (lf 3260747) (lf 132503030800529) (lf 132503030800529)) (lf 119310502125765) (lf 69825498701911))) (node (node (node (lf 40133852209159) (lf 15503777959) (lf 40133852209159) (lf 40133852209159)) (node (lf 122606218076303) (lf 141304358904001) (lf 122606218076303) (lf 122606218076303)) (node (lf 136901614297257) (lf 3342709) (lf 136901614297257) (lf 136901614297257)) (lf 131406606491847)) (node (node (lf 42332338626565) (lf 61029808201775) (lf 42332338626565) (lf 42332338626565)) (node (lf 1035927981531652230) (lf 3178773) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1564735) (lf 7986683991)) (node (node (lf 1140957193) (lf 66528440279127) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 3277107) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 6376087627)) (node (node (lf 5973155865) (lf 1144052860663447770) (lf 5973155865) (lf 5973155865)) (node (lf 4094107701) (lf 3195219) (lf 4094107701) (lf 4094107701)) (lf 58829174317131) (lf 140202833862875)))) (node (node (node (node (lf 1089541) (lf 1843297) (lf 1089541) (lf 1089541)) (node (lf 1270046982769172490) (lf 16980598973) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 9002857885867424645268) (lf 3244383) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1053962173263995018)) (node (node (lf 110512261111943) (lf 8255266891) (lf 110512261111943) (lf 110512261111943)) (node (lf 1297089471254298640) (lf 3219847) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 4228341787) (lf 3309947) (lf 4228341787) (lf 4228341787)) (lf 132506252353741)) (node (node (lf 7527046280383705464964) (lf 9372026984762366017710) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6789194545579406164104) (lf 3178785) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405471) (lf 1777753)) (node (node (lf 1243022086067363844) (lf 2039929) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 131404458762415) (lf 3244351) (lf 131404458762415) (lf 131404458762415)) (lf 56630687899719) (lf 68725987057755))) (node (node (node (lf 11074183301) (lf 1153045214564942032) (lf 11074183301) (lf 11074183301)) (node (lf 14832328853) (lf 14093884496544902529118) (lf 14832328853) (lf 14832328853)) (node (lf 16577454263) (lf 3391845) (lf 16577454263) (lf 16577454263)) (lf 14027432077)) (node (node (lf 7379454317793767399556) (lf 16175161517) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 99517145063557) (lf 3547567) (lf 99517145063557) (lf 99517145063557)) (node (lf 1548349) (lf 1179664) (lf 1548349) (lf 1548349)) (lf 1761493)) (node (node (lf 43433863536647) (lf 1974481) (lf 43433863536647) (lf 43433863536647)) (node (lf 129204361732267) (lf 3309863) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588751548590) (lf 66526426767385)) (node (node (lf 47832446984199) (lf 141303956283609) (lf 47832446984199) (lf 47832446984199)) (node (lf 97318524493969) (lf 3227975) (lf 97318524493969) (lf 97318524493969)) (lf 1035945575462789254) (lf 15101305037))) (node (node (node (lf 10134610055) (lf 7986798631) (lf 10134610055) (lf 10134610055)) (node (lf 4228112411) (lf 9445881521099733975230) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 3375473) (lf 66524279119913) (lf 66524279119913)) (lf 12322920488879339945998)) (node (node (lf 10403045515) (lf 62129856929839) (lf 10403045515) (lf 10403045515)) (node (lf 10847144912192706764806) (lf 3260685) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16980091067) (lf 14564368581)) (node (node (lf 113810124955787) (lf 139104933028053) (lf 113810124955787) (lf 113810124955787)) (node (lf 1351104630041640972) (lf 3457325) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 141300197728441) (lf 136904298930377)) (node (node (lf 963870386419851398) (lf 69827243630651) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8855301943827497320592) (lf 3391821) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14564270279) (lf 69825498701855))) (node (node (node (lf 40133315338245) (lf 16711999689) (lf 40133315338245) (lf 40133315338245)) (node (lf 122608365592727) (lf 141304224686305) (lf 122608365592727) (lf 122608365592727)) (node (lf 136902151184565) (lf 3277175) (lf 136902151184565) (lf 136902151184565)) (lf 8191291231262545068174)) (node (node (lf 9887797105876965343236) (lf 132507192090831) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31338833174537) (lf 3293461) (lf 31338833174537) (lf 31338833174537)) (lf 35738356211759) (lf 6376054807)) (node (node (lf 114908697059469) (lf 69826975162423) (lf 114908697059469) (lf 114908697059469)) (node (lf 61027123585067) (lf 3473717) (lf 61027123585067) (lf 61027123585067)) (lf 46734412128261) (lf 6107521051)) (node (node (lf 119307280507029) (lf 2072701) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074917) (lf 3342675) (lf 4094074917) (lf 4094074917)) (lf 58829040082955) (lf 123710025162911)))) (node (node (node (node (lf 2483134469) (lf 1585320401457348696) (lf 2483134469) (lf 2483134469)) (node (lf 10671579275) (lf 16980353213) (lf 10671579275) (lf 10671579275)) (node (lf 7986421815) (lf 3408225) (lf 7986421815) (lf 7986421815)) (lf 42336231399437)) (node (node (lf 92919001325701) (lf 1958123) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528357437477) (lf 3285391) (lf 55528357437477) (lf 55528357437477)) (node (lf 94905178124558541550600218) (lf 3416479) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 123709085524113)) (node (node (lf 43431850270731) (lf 24696987758) (lf 43431850270731) (lf 43431850270731)) (node (lf 58827026571307) (lf 3293473) (lf 58827026571307) (lf 58827026571307)) (lf 140200686117047) (lf 66526426882121)) (node (node (lf 10268876933) (lf 66528305946681) (lf 10268876933) (lf 10268876933)) (node (lf 131404458746023) (lf 3440961) (lf 131404458746023) (lf 131404458746023)) (lf 47834057990151) (lf 68725987057741))) (node (node (node (lf 1006706695) (lf 876645) (lf 1006706695) (lf 1006706695)) (node (lf 12684796045) (lf 14093884494345342271550) (lf 12684796045) (lf 12684796045)) (node (lf 9076653869361651826838) (lf 3539301) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1695823)) (node (node (lf 2885787659) (lf 16980517069) (lf 2885787659) (lf 2885787659)) (node (lf 98967590576260) (lf 3424519) (lf 98967590576260) (lf 98967590576260)) (node (lf 35738221977645) (lf 1409068) (lf 35738221977645) (lf 35738221977645)) (lf 1744981)) (node (node (lf 81605370723237347941498886) (lf 16174948529) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 129204361715851) (lf 3424553) (lf 129204361715851) (lf 129204361715851)) (lf 1581121) (lf 123709622509769)) (node (node (lf 10256777044238889312262) (lf 17249018073) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132503030849681) (lf 3375433) (lf 132503030849681) (lf 132503030849681)) (lf 40136939708425) (lf 16980353237))) (node (node (node (lf 13355901063) (lf 2023655) (lf 13355901063) (lf 13355901063)) (node (lf 6375858207) (lf 141304359002361) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023577) (lf 3482023) (lf 66524816023577) (lf 66524816023577)) (lf 114912858300559)) (node (node (lf 13624369291) (lf 69826572574799) (lf 13624369291) (lf 13624369291)) (node (lf 127005338443943) (lf 3260687) (lf 127005338443943) (lf 127005338443943)) (lf 12953559213) (lf 16443482325)) (node (node (lf 113811198697607) (lf 138555110105300) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879686315) (lf 3408175) (lf 11879686315) (lf 11879686315)) (lf 1153027620231151800) (lf 9150593986187843240136)) (node (node (lf 48929945346057) (lf 13946306040904549089338) (lf 48929945346057) (lf 48929945346057)) (node (lf 483381) (lf 3539277) (lf 483381) (lf 483381)) (lf 119310502109321) (lf 69825364418639))) (node (node (node (lf 22541666230281) (lf 16712081577) (lf 22541666230281) (lf 22541666230281)) (node (lf 999903581552459918) (lf 141303956250817) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115288604825) (lf 3408249) (lf 106115288604825) (lf 106115288604825)) (lf 8781650092016033906830)) (node (node (lf 112709673787531) (lf 132507192058031) (lf 112709673787531) (lf 112709673787531)) (node (lf 1333088032240467976) (lf 3227927) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 69823350956079) (lf 103367511432038939215052822)) (node (node (lf 97316510998665) (lf 13798732086115580952630) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026049777679) (lf 3473719) (lf 61026049777679) (lf 61026049777679)) (lf 11953940565911115702276) (lf 14832853195)) (node (node (lf 101715094446217) (lf 68727329235005) (lf 101715094446217) (lf 101715094446217)) (node (lf 7852171285) (lf 3424599) (lf 7852171285) (lf 7852171285)) (lf 58829979607051) (lf 140202699612367))))) (node (node (node (node (node (lf 90117) (lf 140202699579551) (lf 90117) (lf 90117)) (node (lf 972878684850667668) (lf 14020088513050675216444) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16443187381) (lf 3342681) (lf 16443187381) (lf 16443187381)) (lf 113813212455051)) (node (node (lf 79791760533807327459983364) (lf 131956832010408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4362330129) (lf 9482770506747171569856) (lf 4362330129) (lf 4362330129)) (node (lf 9150418326558640242840) (lf 3539321) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 132505178595529)) (node (node (lf 112709673787525) (lf 140203773485231) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416524455) (lf 3162395) (lf 12416524455) (lf 12416524455)) (lf 34638307647519) (lf 14967038151)) (node (node (lf 936828446616682632) (lf 136905775308983) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11142328850567594852366) (lf 3359035) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 112163609419908) (lf 14967070875))) (node (node (node (lf 9463472261) (lf 141302345490641) (lf 9463472261) (lf 9463472261)) (node (lf 14698373275) (lf 69827243728959) (lf 14698373275) (lf 14698373275)) (node (lf 93696104730989123407757334) (lf 3539297) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1495237412451287052)) (node (node (lf 110512261177481) (lf 16040943819) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528894341157) (lf 3375365) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325099) (lf 3359103) (lf 12819325099) (lf 12819325099)) (lf 8855446076609906966672)) (node (node (lf 43432789811215) (lf 1974511) (lf 43432789811215) (lf 43432789811215)) (node (lf 58827831894059) (lf 3260709) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866543) (lf 53332287332377)) (node (node (lf 117110136316053) (lf 1693419988130136120) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 3178821) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 127007486189767) (lf 139103053766861))) (node (node (node (lf 2617434119) (lf 7852564517) (lf 2617434119) (lf 2617434119)) (node (lf 120956615032972) (lf 141304358887615) (lf 120956615032972) (lf 120956615032972)) (node (lf 31339772715033) (lf 3539303) (lf 31339772715033) (lf 31339772715033)) (lf 61028197556239)) (node (node (lf 5033385995) (lf 138554573144236) (lf 5033385995) (lf 5033385995)) (node (lf 30239321546759) (lf 3293449) (lf 30239321546759) (lf 30239321546759)) (node (lf 11658900736126696767540) (lf 1687630) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 6241820741)) (node (node (lf 87420906365063) (lf 66528306045013) (lf 87420906365063) (lf 87420906365063)) (node (lf 1417261) (lf 3244331) (lf 1417261) (lf 1417261)) (lf 1441187619047702584) (lf 136903762043033)) (node (node (lf 100615582834823) (lf 69827377979499) (lf 100615582834823) (lf 100615582834823)) (node (lf 132503030833297) (lf 3539273) (lf 132503030833297) (lf 132503030833297)) (lf 1477220814650114056) (lf 69825498701915))) (node (node (node (lf 22541129293831) (lf 16040911015) (lf 22541129293831) (lf 22541129293831)) (node (lf 105014032031895) (lf 141304358969569) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115288719513) (lf 3228021) (lf 106115288719513) (lf 106115288719513)) (lf 113813078204559)) (node (node (lf 42332338626571) (lf 61030076637231) (lf 42332338626571) (lf 42332338626571)) (node (lf 1035927981531660455) (lf 3457297) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 16980091061) (lf 1761367)) (node (node (lf 1187857) (lf 69827109511271) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 3162419) (lf 12684992677) (lf 12684992677)) (lf 46734412161093) (lf 6241869899)) (node (node (lf 48929945329673) (lf 139105067032763) (lf 48929945329673) (lf 48929945329673)) (node (lf 1532087) (lf 3490127) (lf 1532087) (lf 1532087)) (lf 7969930299079227113608) (lf 105785658228184424664186910)))) (node (node (node (node (lf 1138821) (lf 9371954918371161129118) (lf 1138821) (lf 1138821)) (node (lf 50029859659787) (lf 139105067245789) (lf 50029859659787) (lf 50029859659787)) (node (lf 12148056213) (lf 3490139) (lf 12148056213) (lf 12148056213)) (lf 129206509461643)) (node (node (lf 110510650499207) (lf 8255299691) (lf 110510650499207) (lf 110510650499207)) (node (lf 6509764625) (lf 3162371) (lf 6509764625) (lf 6509764625)) (node (lf 4094124075) (lf 3219847) (lf 4094124075) (lf 4094124075)) (lf 132505178595473)) (node (node (lf 11610988677) (lf 131407143362735) (lf 11610988677) (lf 11610988677)) (node (lf 12416589993) (lf 3326235) (lf 12416589993) (lf 12416589993)) (lf 96114251527134608856891422) (lf 14430036119)) (node (node (lf 1220629) (lf 1144050661371723990) (lf 1220629) (lf 1220629)) (node (lf 105015240155303) (lf 3244349) (lf 105015240155303) (lf 105015240155303)) (lf 47834058006599) (lf 9224371956933029609626))) (node (node (node (lf 10000375941) (lf 141302345441489) (lf 10000375941) (lf 10000375941)) (node (lf 981886983952621706) (lf 69826975227967) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16577405111) (lf 3260771) (lf 16577405111) (lf 16577405111)) (lf 13758980293)) (node (node (lf 7379454313395251101828) (lf 15772246187) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10773348927599370608644) (lf 3482023) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16845856939) (lf 3473791) (lf 16845856939) (lf 16845856939)) (lf 745557)) (node (node (lf 43433863536651) (lf 141303419363505) (lf 43433863536651) (lf 43433863536651)) (node (lf 10994736881380318601226) (lf 3211559) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 140200551833759) (lf 66526963769417)) (node (node (lf 117110136283269) (lf 141303956299961) (lf 117110136283269) (lf 117110136283269)) (node (lf 97318524526737) (lf 3342661) (lf 97318524526737) (lf 97318524526737)) (lf 127008023109831) (lf 139103322218709))) (node (node (node (lf 10134560903) (lf 7986864231) (lf 10134560903) (lf 10134560903)) (node (lf 120958896734348) (lf 140204578693311) (lf 120958896734348) (lf 120958896734348)) (node (lf 35737953542169) (lf 3506539) (lf 35737953542169) (lf 35737953542169)) (lf 12322920488879339946054)) (node (node (lf 10403029131) (lf 1957999) (lf 10403029131) (lf 10403029131)) (node (lf 56628540203047) (lf 3522827) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472891) (lf 2064508) (lf 139101174472891) (lf 139101174472891)) (lf 7852433429)) (node (node (lf 113810124972175) (lf 68727329169461) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538124849165) (lf 3375405) (lf 33538124849165) (lf 33538124849165)) (lf 141300197744825) (lf 136903762026697)) (node (node (lf 118208171532423) (lf 68727732002875) (lf 118208171532423) (lf 118208171532423)) (node (lf 132504104607889) (lf 3293515) (lf 132504104607889) (lf 132504104607889)) (lf 110514274869385) (lf 53332690001951))) (node (node (node (lf 40134925950983) (lf 16712081639) (lf 40134925950983) (lf 40134925950983)) (node (lf 122608365592731) (lf 141304358772929) (lf 122608365592731) (lf 122608365592731)) (node (lf 136901614297241) (lf 3162487) (lf 136901614297241) (lf 136901614297241)) (lf 122609439662223)) (node (node (lf 42334217707533) (lf 69826438094895) (lf 42334217707533) (lf 42334217707533)) (node (lf 1384489) (lf 3195157) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 5973401623)) (node (node (lf 1224988445433233416) (lf 66528440279095) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 34637770743847) (lf 3309875) (lf 34637770743847) (lf 34637770743847)) (lf 46734143692805) (lf 8255168603)) (node (node (lf 84628054252196339615170568) (lf 1144052860663447738) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 3825639461) (lf 3227987) (lf 3825639461) (lf 3825639461)) (lf 43435877294091) (lf 123710025195679)))) (node (node (node (node (lf 2483101701) (lf 6510338141) (lf 2483101701) (lf 2483101701)) (node (lf 1270064574955216906) (lf 17249050845) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1499191) (lf 3293535) (lf 1499191) (lf 1499191)) (lf 1053962173398212746)) (node (node (lf 84122371432581) (lf 8255266859) (lf 84122371432581) (lf 84122371432581)) (node (lf 1351717) (lf 3227907) (lf 1351717) (lf 1351717)) (node (lf 3959775259) (lf 3342715) (lf 3959775259) (lf 3959775259)) (lf 123709085556881)) (node (node (lf 1171471) (lf 8855513644349823500462) (lf 1171471) (lf 1171471)) (node (lf 1400875) (lf 3211553) (lf 1400875) (lf 1400875)) (lf 140200686117051) (lf 53332287348809)) (node (node (lf 1243039678253408260) (lf 66528440393817) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 131403519221903) (lf 3350935) (lf 131403519221903) (lf 131403519221903)) (lf 47833655336967) (lf 68725718605901))) (node (node (node (lf 13221666949) (lf 1153045214564909264) (lf 13221666949) (lf 13221666949)) (node (lf 12684845197) (lf 14093884496544902529086) (lf 12684845197) (lf 12684845197)) (node (lf 12282290327) (lf 3424613) (lf 12282290327) (lf 12282290327)) (lf 121509793800333)) (node (node (lf 1138699) (lf 16980467917) (lf 1138699) (lf 1138699)) (node (lf 99517413499013) (lf 3358983) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222026797) (lf 1245208) (lf 35738222026797) (lf 35738222026797)) (lf 1794261)) (node (node (lf 43433863667727) (lf 1974449) (lf 43433863667727) (lf 43433863667727)) (node (lf 102815948431499) (lf 3326247) (lf 102815948431499) (lf 102815948431499)) (lf 9371810785588751483038) (lf 103971162662587912732344344)) (node (node (lf 10256632915856673923078) (lf 16712114393) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 132503030849705) (lf 3260743) (lf 132503030849705) (lf 132503030849705)) (lf 1035945575865442438) (lf 16980386013))) (node (node (node (lf 11208351879) (lf 6912794663) (lf 11208351879) (lf 11208351879)) (node (lf 6375596059) (lf 9445881521099197104318) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119897) (lf 3408241) (lf 66524279119897) (lf 66524279119897)) (lf 12322920488879339913230)) (node (node (lf 11476787339) (lf 69826572574823) (lf 11476787339) (lf 11476787339)) (node (lf 10847144912193109417990) (lf 3326221) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 106115557138605) (lf 16443449557)) (node (node (lf 113811198697611) (lf 139104933028021) (lf 113811198697611) (lf 113811198697611)) (node (lf 1351112876580225036) (lf 3506477) (lf 1351112876580225036) (lf 1351112876580225036)) (lf 141300197728433) (lf 123709622395033)) (node (node (lf 1253401) (lf 69827243499579) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 3440973) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502125705) (lf 69825364451407))) (node (node (node (lf 22541666164741) (lf 16711999657) (lf 22541666164741) (lf 22541666164741)) (node (lf 855771350710796430) (lf 141304224686273) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 101716973658265) (lf 3309943) (lf 101716973658265) (lf 101716973658265)) (lf 8781587041621250719886)) (node (node (lf 9887797121270128132100) (lf 132507192090799) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31338833158153) (lf 3326229) (lf 31338833158153) (lf 31338833158153)) (lf 35738356211743) (lf 7986667591)) (node (node (lf 97316511015049) (lf 69826975031351) (lf 97316511015049) (lf 97316511015049)) (node (lf 61026049810447) (lf 3522869) (lf 61026049810447) (lf 61026049810447)) (lf 55530505150469) (lf 8255135771)) (node (node (lf 101715094462601) (lf 68727732084829) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852236853) (lf 3391829) (lf 7852236853) (lf 7852236853)) (lf 58829979639883) (lf 140202833862863)))) (node (node (node (node (lf 4630618117) (lf 123710025212113) (lf 4630618117) (lf 4630618117)) (node (lf 12550660251) (lf 9445872513900345000124) (lf 12550660251) (lf 12550660251)) (node (lf 4228309031) (lf 3440993) (lf 4228309031) (lf 4228309031)) (lf 51132458688525)) (node (node (lf 110511187370117) (lf 2056427) (lf 110511187370117) (lf 110511187370117)) (node (lf 29139809902597) (lf 3293443) (lf 29139809902597) (lf 29139809902597)) (node (lf 12819341499) (lf 3441021) (lf 12819341499) (lf 12819341499)) (lf 132505178546321)) (node (node (lf 17043571204103) (lf 24696987758) (lf 17043571204103) (lf 17043571204103)) (node (lf 32438613270539) (lf 3326241) (lf 32438613270539) (lf 32438613270539)) (lf 106115691307167) (lf 48934106505241)) (node (node (lf 12147957909) (lf 1693419988264583256) (lf 12147957909) (lf 12147957909)) (node (lf 7010555477762724118670) (lf 3473729) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 56630151012359) (lf 68725718556749))) (node (node (node (lf 2617319431) (lf 194620672491620) (lf 2617319431) (lf 2617319431)) (node (lf 14832279693) (lf 115457101795695841518534718) (lf 14832279693) (lf 14832279693)) (node (lf 1515577) (lf 3359079) (lf 1515577) (lf 1515577)) (lf 52232104534087)) (node (node (lf 5033271307) (lf 16980517037) (lf 5033271307) (lf 5033271307)) (node (lf 1368103) (lf 3522823) (lf 1368103) (lf 1368103)) (node (lf 68723839311925) (lf 1425454) (lf 68723839311925) (lf 68723839311925)) (lf 6241853525)) (node (node (lf 81605370723245044522893318) (lf 2007157) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1053944579064430763) (lf 3457321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 35738356260921) (lf 136904298930391)) (node (node (lf 10256777044239291965446) (lf 17249018041) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106114751766697) (lf 3408201) (lf 106114751766697) (lf 106114751766697)) (lf 48933166964745) (lf 16980353229))) (node (node (node (lf 13356032135) (lf 1892551) (lf 13356032135) (lf 13356032135)) (node (lf 34636696870927) (lf 141304359002353) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524279021593) (lf 3506545) (lf 66524279021593) (lf 66524279021593)) (lf 131405666967751)) (node (node (lf 13624500363) (lf 69826572574767) (lf 13624500363) (lf 13624500363)) (node (lf 100616656707719) (lf 3293455) (lf 100616656707719) (lf 100616656707719)) (lf 139101174472877) (lf 14832803989)) (node (node (lf 113811198828687) (lf 138555110105268) (lf 113811198828687) (lf 113811198828687)) (node (lf 11611234445) (lf 3440943) (lf 11611234445) (lf 11611234445)) (lf 1153027620231151792) (lf 9150593986187843240088)) (node (node (lf 48932092846103) (lf 140204713140459) (lf 48932092846103) (lf 48932092846103)) (node (lf 483383) (lf 3359055) (lf 483383) (lf 483383)) (lf 13490495625) (lf 52232641437727))) (node (node (node (lf 40133852274697) (lf 16174882985) (lf 40133852274697) (lf 40133852274697)) (node (lf 999903581552427150) (lf 141303956119745) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 136902151184553) (lf 3424633) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001)) (node (node (lf 11610988683) (lf 140203907735759) (lf 11610988683) (lf 11610988683)) (node (lf 1333096278779019272) (lf 3277079) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 69823350956063) (lf 14967054551)) (node (node (lf 114908697043081) (lf 140204444672231) (lf 114908697043081) (lf 114908697043081)) (node (lf 61027123585039) (lf 3178809) (lf 61027123585039) (lf 61027123585039)) (lf 117111747322053) (lf 16846135515)) (node (node (lf 119307280490633) (lf 1711436586065756252) (lf 119307280490633) (lf 119307280490633)) (node (lf 93091568025198314593222676) (lf 3473751) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12175328519691929477130) (lf 122610245034143))))) (node (node (node (node (node (lf 90119) (lf 140202699514015) (lf 90119) (lf 90119)) (node (lf 972878684850667656) (lf 1711436585662906428) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058213) (lf 3359067) (lf 12685058213) (lf 12685058213)) (lf 120410282221707)) (node (node (lf 79791760605869319544422404) (lf 136354878521512) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6509813777) (lf 9482770506746634698944) (lf 6509813777) (lf 6509813777)) (node (lf 9150449853405299277976) (lf 3162491) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 114912858284177)) (node (node (lf 11611021453) (lf 131407411798191) (lf 11611021453) (lf 11611021453)) (node (lf 97318121808009) (lf 3244315) (lf 97318121808009) (lf 97318121808009)) (lf 69823216672815) (lf 16577716439)) (node (node (lf 936845489248256140) (lf 140204310323415) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11142328850567594819598) (lf 3391803) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 116561655931012) (lf 16846119115))) (node (node (node (lf 10000343173) (lf 123709890961617) (lf 10000343173) (lf 10000343173)) (node (lf 102815008776331) (lf 69827243663455) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819308727) (lf 3162467) (lf 12819308727) (lf 12819308727)) (lf 1495245658989871116)) (node (node (lf 110512261243017) (lf 16040943787) (lf 110512261243017) (lf 110512261243017)) (node (lf 55528357404677) (lf 3416479) (lf 55528357404677) (lf 55528357404677)) (node (lf 12819325083) (lf 3383707) (lf 12819325083) (lf 12819325083)) (lf 8855446076609906933904)) (node (node (lf 43433863553039) (lf 17248952559) (lf 43433863553039) (lf 43433863553039)) (node (lf 58827026554891) (lf 3309861) (lf 58827026554891) (lf 58827026554891)) (lf 140200551866527) (lf 66526426865737)) (node (node (lf 12147925125) (lf 16712130805) (lf 12147925125) (lf 12147925125)) (node (lf 8781505959233624260750) (lf 3195205) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 113812943986823) (lf 14832853197))) (node (node (node (lf 4765048839) (lf 6778560549) (lf 4765048839) (lf 4765048839)) (node (lf 120958896783508) (lf 140204578889967) (lf 120958896783508) (lf 120958896783508)) (node (lf 66524279136297) (lf 3359083) (lf 66524279136297) (lf 66524279136297)) (lf 61029271330887)) (node (node (lf 5033517067) (lf 131957100478636) (lf 5033517067) (lf 5033517067)) (node (lf 56628540153895) (lf 3326217) (lf 56628540153895) (lf 56628540153895)) (node (lf 11658900734477227950124) (lf 1835104) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 7852499029)) (node (node (lf 96216999387271) (lf 66528306044981) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538124898341) (lf 3260715) (lf 33538124898341) (lf 33538124898341)) (lf 106115691421873) (lf 123709622493385)) (node (node (lf 118207768879239) (lf 69827377979483) (lf 118207768879239) (lf 118207768879239)) (node (lf 106114751733905) (lf 3195211) (lf 106114751733905) (lf 106114751733905)) (lf 1477229061188665352) (lf 53332690034719))) (node (node (node (lf 40133315338247) (lf 16577781959) (lf 40133315338247) (lf 40133315338247)) (node (lf 122606218076311) (lf 141304358969537) (lf 122606218076311) (lf 122606218076311)) (node (lf 136902151184567) (lf 3277173) (lf 136902151184567) (lf 136902151184567)) (lf 122609439694991)) (node (node (lf 42334217674763) (lf 69826438291535) (lf 42334217674763) (lf 42334217674763)) (node (lf 1035923583082487942) (lf 3490065) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 16980091053) (lf 6376071255)) (node (node (lf 1140973581) (lf 69827109511255) (lf 1140973581) (lf 1140973581)) (node (lf 11611185293) (lf 3195187) (lf 11611185293) (lf 11611185293)) (lf 55530505183301) (lf 8255152219)) (node (node (lf 3825410057) (lf 140204578791643) (lf 3825410057) (lf 3825410057)) (node (lf 12483739828) (lf 3539279) (lf 12483739828) (lf 12483739828)) (lf 1663051) (lf 105785658223678075989245982)))) (node (node (node (node (lf 1138823) (lf 9371954918370892693662) (lf 1138823) (lf 1138823)) (node (lf 50031738740763) (lf 139105067245757) (lf 50031738740763) (lf 50031738740763)) (node (lf 16443154597) (lf 3162463) (lf 16443154597) (lf 16443154597)) (lf 1053962173398221003)) (node (node (lf 92919001325703) (lf 7449960523) (lf 92919001325703) (lf 92919001325703)) (node (lf 6510092313) (lf 3187075) (lf 6510092313) (lf 6510092313)) (node (lf 8254890043) (lf 3244411) (lf 8254890043) (lf 8254890043)) (lf 123709085556937)) (node (node (lf 13758472325) (lf 140203773255855) (lf 13758472325) (lf 13758472325)) (node (lf 11879653513) (lf 3490079) (lf 11879653513) (lf 11879653513)) (lf 96114251522628260181950494) (lf 16577650839)) (node (node (lf 46732801155093) (lf 1117028512710705334) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318524477583) (lf 3309885) (lf 97318524477583) (lf 97318524477583)) (lf 56630151028807) (lf 1810525))) (node (node (node (lf 11074117765) (lf 1013431976714764496) (lf 11074117765) (lf 11074117765)) (node (lf 10403094669) (lf 69826975096895) (lf 10403094669) (lf 10403094669)) (node (lf 12819292327) (lf 3309923) (lf 12819292327) (lf 12819292327)) (lf 13758980237)) (node (node (lf 7379454317793297612932) (lf 16980517099) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517413531813) (lf 3514795) (lf 99517413531813) (lf 99517413531813)) (node (lf 16845856923) (lf 3506559) (lf 16845856923) (lf 16845856923)) (lf 745559)) (node (node (lf 25840603750407) (lf 132507191877809) (lf 25840603750407) (lf 25840603750407)) (node (lf 102816082665643) (lf 3227943) (lf 102816082665643) (lf 102816082665643)) (lf 140200551768223) (lf 53332287234073)) (node (node (lf 954862087250813060) (lf 16712130777) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 132503030849709) (lf 3162439) (lf 132503030849709) (lf 132503030849709)) (lf 127007486173319) (lf 15101305045))) (node (node (node (lf 11208302727) (lf 7449927719) (lf 11208302727) (lf 11208302727)) (node (lf 1302559) (lf 9445881521099734106334) (lf 1302559) (lf 1302559)) (node (lf 66524816023605) (lf 3244399) (lf 66524816023605) (lf 66524816023605)) (lf 12322848423038629232654)) (node (node (lf 11476770955) (lf 69826572574827) (lf 11476770955) (lf 11476770955)) (node (lf 56628003266567) (lf 3178765) (lf 56628003266567) (lf 56628003266567)) (node (lf 12685107373) (lf 2080894) (lf 12685107373) (lf 12685107373)) (lf 102762974726248130400518164)) (node (node (lf 113811198713999) (lf 13724918087123332661300) (lf 113811198713999) (lf 113811198713999)) (node (lf 11068316684945203691532) (lf 3391789) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 141300197744817) (lf 119311307448473)) (node (node (lf 118209782210711) (lf 68727731871803) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320616) (lf 3342667) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14027399367) (lf 69825498701903))) (node (node (node (lf 13745036271621) (lf 16175128777) (lf 13745036271621) (lf 13745036271621)) (node (lf 105014031999119) (lf 141304224751841) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115288703145) (lf 3211639) (lf 106115288703145) (lf 106115288703145)) (lf 131405532684431)) (node (node (lf 42334217674757) (lf 110621361574202983892762670) (lf 42334217674757) (lf 42334217674757)) (node (lf 31338833174565) (lf 3227925) (lf 31338833174565) (lf 31338833174565)) (lf 35738356244511) (lf 6376054855)) (node (node (lf 79724190736521) (lf 66528440148023) (lf 79724190736521) (lf 79724190736521)) (node (lf 25841409253391) (lf 3326259) (lf 25841409253391) (lf 25841409253391)) (lf 55530236715013) (lf 6376087579)) (node (node (lf 84122774184073) (lf 1135045110511911098) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639445) (lf 3277139) (lf 3825639445) (lf 3825639445)) (lf 58829979623499) (lf 123710025162959)))) (node (node (node (node (lf 4630585349) (lf 6510338137) (lf 4630585349) (lf 4630585349)) (node (lf 1270064576834289691) (lf 17249050813) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4228325431) (lf 3318163) (lf 4228325431) (lf 4228325431)) (lf 1679437)) (node (node (lf 92918464454789) (lf 7181262891) (lf 92918464454789) (lf 92918464454789)) (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (node (lf 8254873643) (lf 3375485) (lf 8254873643) (lf 8254873643)) (lf 132505178579089)) (node (node (lf 17043571204107) (lf 1974385) (lf 17043571204107) (lf 17043571204107)) (node (lf 32438747504683) (lf 3244321) (lf 32438747504683) (lf 32438747504683)) (lf 106115691372719) (lf 66526963769431)) (node (node (lf 1243039680132481045) (lf 66528440393785) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 105015105904783) (lf 3375425) (lf 105015105904783) (lf 105015105904783)) (lf 56629748359175) (lf 53332555767885))) (node (node (node (lf 7231862348606289805445) (lf 1153045214430691536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 14832328845) (lf 14093884496544902398014) (lf 14832328845) (lf 14832328845)) (node (lf 16577388711) (lf 3457381) (lf 16577388711) (lf 16577388711)) (lf 13758931085)) (node (node (lf 1006739467) (lf 16980467885) (lf 1006739467) (lf 1006739467)) (node (lf 94569275629700) (lf 3383707) (lf 94569275629700) (lf 94569275629700)) (node (lf 68723839311931) (lf 1294366) (lf 68723839311931) (lf 68723839311931)) (lf 1794263)) (node (node (lf 81604190059559036492267526) (lf 17248952529) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 102816082649227) (lf 3375401) (lf 102816082649227) (lf 102816082649227)) (lf 9371810785588483047582) (lf 103972048137830297584173080)) (node (node (lf 10256777031044749778950) (lf 16712114361) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106114751783057) (lf 3293511) (lf 106114751783057) (lf 106114751783057)) (lf 1646665) (lf 139103053717709))) (node (node (node (lf 13355835527) (lf 13208400242012120989734) (lf 13355835527) (lf 13355835527)) (node (lf 4228112399) (lf 9445881518900173848766) (lf 4228112399) (lf 4228112399)) (node (lf 35737953443865) (lf 3441009) (lf 35737953443865) (lf 35737953443865)) (lf 100949364644899552838074382)) (node (node (lf 13624270987) (lf 62129856897103) (lf 13624270987) (lf 13624270987)) (node (lf 100617059377319) (lf 3211535) (lf 100617059377319) (lf 100617059377319)) (lf 12953559221) (lf 14564368533)) (node (node (lf 96217938911367) (lf 136905641074869) (lf 96217938911367) (lf 96217938911367)) (node (lf 11068316684945203691532) (lf 3522861) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 141300197695665) (lf 136904298930329)) (node (node (lf 3825410071) (lf 67627146502203) (lf 3825410071) (lf 3825410071)) (node (lf 8855301943827363070096) (lf 3457357) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 13490512009) (lf 52232909873183))) (node (node (node (lf 40133852209157) (lf 15503794345) (lf 40133852209157) (lf 40133852209157)) (node (lf 999886538786652302) (lf 141304224555201) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 136901614280873) (lf 3342711) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297806)) (node (node (lf 9731940491) (lf 140203907735783) (lf 9731940491) (lf 9731940491)) (node (lf 10920724715757726105608) (lf 3162391) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 69823350956087) (lf 5839052823)) (node (node (lf 114908697059465) (lf 13798732086666477617206) (lf 114908697059465) (lf 114908697059465)) (node (lf 34637770711055) (lf 3359031) (lf 34637770711055) (lf 34637770711055)) (lf 55531042021381) (lf 104576584825608357357895706)) (node (node (lf 119307280507017) (lf 68727732084797) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557072917) (lf 3424597) (lf 3557072917) (lf 3557072917)) (lf 50033081278475) (lf 123710025097375)))) (node (node (node (node (lf 4630683653) (lf 141302345490653) (lf 4630683653) (lf 4630683653)) (node (lf 14698143899) (lf 2089087) (lf 14698143899) (lf 14698143899)) (node (lf 7986470967) (lf 3473761) (lf 7986470967) (lf 7986470967)) (lf 51132458639373)) (node (node (lf 110512261111941) (lf 1925323) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107371) (lf 3473789) (lf 12685107371) (lf 12685107371)) (lf 132506252353681)) (node (node (lf 25839664226311) (lf 24696987758) (lf 25839664226311) (lf 25839664226311)) (node (lf 58827831877675) (lf 3178789) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117039) (lf 66526426882073)) (node (node (lf 14295441557) (lf 1693419988264583224) (lf 14295441557) (lf 14295441557)) (node (lf 8781505959783715651750) (lf 3506497) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027736550504451858438) (lf 123709890977997))) (node (node (node (lf 4764803079) (lf 1925351) (lf 4764803079) (lf 4764803079)) (node (lf 14832607381) (lf 141304358985951) (lf 14832607381) (lf 14832607381)) (node (lf 35737953558569) (lf 3424615) (lf 35737953558569) (lf 35737953558569)) (lf 61028197556295)) (node (node (lf 2885804043) (lf 16174915757) (lf 2885804043) (lf 2885804043)) (node (lf 30239724216359) (lf 3178761) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311917) (lf 1572928) (lf 68723839311917) (lf 68723839311917)) (lf 5973385285)) (node (node (lf 87420906365067) (lf 68727597867109) (lf 87420906365067) (lf 87420906365067)) (node (lf 1053937981860438154) (lf 3506473) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 4362592317) (lf 123709622509721)) (node (node (lf 87421443301511) (lf 16711884985) (lf 87421443301511) (lf 87421443301511)) (node (lf 97318390276241) (lf 3424585) (lf 97318390276241) (lf 97318390276241)) (lf 48933166948361) (lf 9298167940976811344076))) (node (node (node (lf 7305658333200028598407) (lf 1892519) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 52228882915343) (lf 141304359002337) (lf 52228882915343) (lf 52228882915343)) (node (lf 94300641436780481776877592) (lf 3539313) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 131406606508239)) (node (node (lf 7453250302387237781643) (lf 62129856700463) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100617059360903) (lf 3375377) (lf 100617059360903) (lf 100617059360903)) (lf 16980123837) (lf 14295802005)) (node (node (lf 7600770206283894702214) (lf 136355885252788) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 97318390243469) (lf 3457327) (lf 97318390243469) (lf 97318390243469)) (lf 1153027620231119024) (lf 9150562459341049888920)) (node (node (lf 1677893641) (lf 140204713140443) (lf 1677893641) (lf 1677893641)) (node (lf 168229171806260) (lf 3408207) (lf 168229171806260) (lf 168229171806260)) (lf 14564335817) (lf 69825364418591))) (node (node (node (lf 40134926016521) (lf 16711753897) (lf 40134926016521) (lf 40134926016521)) (node (lf 2080579601) (lf 141303419248833) (lf 2080579601) (lf 2080579601)) (node (lf 136902151184537) (lf 3449251) (lf 136902151184537) (lf 136902151184537)) (lf 123709085573325)) (node (node (lf 13758472331) (lf 140203907735727) (lf 13758472331) (lf 13758472331)) (node (lf 1333096278779002888) (lf 3293463) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 34638576082975) (lf 14564384967)) (node (node (lf 114910844559501) (lf 140204444672215) (lf 114910844559501) (lf 114910844559501)) (node (lf 11142112669538808283150) (lf 3211577) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 112713432342661) (lf 14832853147)) (node (node (lf 119309428007061) (lf 1711436586065756220) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685090997) (lf 3178841) (lf 12685090997) (lf 12685090997)) (lf 12175328519692063694858) (lf 140202699612319))))) (node (node (node (node (node (lf 141837671120900) (lf 9371954918371161194702) (lf 141837671120900) (lf 141837671120900)) (node (lf 972878684850651272) (lf 17249050875) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058197) (lf 3391835) (lf 12685058197) (lf 12685058197)) (lf 129207314800843)) (node (node (lf 84122371432583) (lf 136355549610152) (lf 84122371432583) (lf 84122371432583)) (node (lf 6510092319) (lf 9482770504547611443392) (lf 6510092319) (lf 6510092319)) (node (lf 1531963) (lf 3187075) (lf 1531963) (lf 1531963)) (lf 132506252353743)) (node (node (lf 13758505101) (lf 140203773452495) (lf 13758505101) (lf 13758505101)) (node (lf 11879653541) (lf 3277083) (lf 11879653541) (lf 11879653541)) (lf 69823216672799) (lf 14967038103)) (node (node (lf 936845489248256136) (lf 140204310323383) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 91277957943849737030778894) (lf 3473723) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 116561924366468) (lf 14698504347))) (node (node (node (lf 11074084997) (lf 141302345474265) (lf 11074084997) (lf 11074084997)) (node (lf 120407194820747) (lf 69827243663423) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416639143) (lf 3195235) (lf 12416639143) (lf 12416639143)) (lf 1495245658989821964)) (node (node (lf 6198790635083801870468) (lf 16846250187) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528894275589) (lf 3424517) (lf 55528894275589) (lf 55528894275589)) (node (lf 16845889723) (lf 3408255) (lf 16845889723) (lf 16845889723)) (lf 8855446076609772716176)) (node (node (lf 25840603750411) (lf 16175194289) (lf 25840603750411) (lf 25840603750411)) (node (lf 10994520702001000833034) (lf 3326245) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 105015642808479) (lf 48933972287513)) (node (node (lf 14295408773) (lf 136905775554745) (lf 14295408773) (lf 14295408773)) (node (lf 97318524526761) (lf 3260741) (lf 97318524526761) (lf 97318524526761)) (lf 127008023060679) (lf 16980353243))) (node (node (node (lf 79187223900077411688054791) (lf 1603345245796859940) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 120958896783500) (lf 140204578824415) (lf 120958896783500) (lf 120958896783500)) (node (lf 66524279136281) (lf 3391851) (lf 66524279136281) (lf 66524279136281)) (lf 52232104501263)) (node (node (lf 80396297311661228071944203) (lf 138554170245292) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 56627600613383) (lf 3391755) (lf 56627600613383) (lf 56627600613383)) (node (lf 106115557187757) (lf 1966192) (lf 106115557187757) (lf 106115557187757)) (lf 7852433477)) (node (node (lf 113809185431687) (lf 68727329300565) (lf 113809185431687) (lf 113809185431687)) (node (lf 24741897609229) (lf 3309867) (lf 24741897609229) (lf 24741897609229)) (lf 141300197744829) (lf 136904298930389)) (node (node (lf 118209782161559) (lf 69827377979451) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607913) (lf 3244363) (lf 132504104607913) (lf 132504104607913)) (lf 1477229061188648968) (lf 53332690001999))) (node (node (node (lf 22541666164743) (lf 16577781927) (lf 22541666164743) (lf 22541666164743)) (node (lf 105014032031887) (lf 141304358904033) (lf 105014032031887) (lf 105014032031887)) (node (lf 101717107875993) (lf 3309941) (lf 101717107875993) (lf 101717107875993)) (lf 131405532717199)) (node (node (lf 24740152582149) (lf 69826438291503) (lf 24740152582149) (lf 24740152582149)) (node (lf 1035927981128999046) (lf 3522833) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 9298023808194401697964) (lf 5973401671)) (node (node (lf 1140973577) (lf 69827109511223) (lf 1140973577) (lf 1140973577)) (node (lf 6936768500368374268044) (lf 3227955) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 42336097181701) (lf 6241869851)) (node (node (lf 5972893705) (lf 140204578791611) (lf 5972893705) (lf 5972893705)) (node (lf 1482805) (lf 3162451) (lf 1482805) (lf 1482805)) (lf 50033081294923) (lf 123710025195727)))) (node (node (node (node (lf 9262121092) (lf 9371950412022486253726) (lf 9262121092) (lf 9262121092)) (node (lf 50031738707979) (lf 16980599005) (lf 50031738707979) (lf 50031738707979)) (node (lf 16443154581) (lf 3211615) (lf 16443154581) (lf 16443154581)) (lf 1053955576194228362)) (node (node (lf 110511187370119) (lf 7449960491) (lf 110511187370119) (lf 110511187370119)) (node (lf 6510092305) (lf 3195139) (lf 6510092305) (lf 6510092305)) (node (lf 4228341803) (lf 3277179) (lf 4228341803) (lf 4228341803)) (lf 114912724066449)) (node (node (lf 13758734477) (lf 9372026984762366017742) (lf 13758734477) (lf 13758734477)) (node (lf 12416524425) (lf 3522847) (lf 12416524425) (lf 12416524425)) (lf 106115691405487) (lf 9076798002144061472918)) (node (node (lf 46732801122309) (lf 1144050110474928310) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015240155279) (lf 3211583) (lf 105015240155279) (lf 105015240155279)) (lf 43435608825863) (lf 53332555817037))) (node (node (node (lf 13221601413) (lf 1153045214564942040) (lf 13221601413) (lf 13221601413)) (node (lf 12684845205) (lf 69826438225983) (lf 12684845205) (lf 12684845205)) (node (lf 12819292311) (lf 3342691) (lf 12819292311) (lf 12819292311)) (lf 14832771277)) (node (node (lf 7379454317793767399558) (lf 16175161549) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 95119098552453) (lf 3522821) (lf 95119098552453) (lf 95119098552453)) (node (lf 9224227824150619963546) (lf 3539327) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 185823505596500)) (node (node (lf 43432789794823) (lf 2105585) (lf 43432789794823) (lf 43432789794823)) (node (lf 96218878664843) (lf 3260711) (lf 96218878664843) (lf 96218878664843)) (lf 7084410014100092207262) (lf 66526963769369)) (node (node (lf 1237015) (lf 16712130745) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 3211591) (lf 106114751783081) (lf 106114751783081)) (lf 1035945575865450695) (lf 139103322218701))) (node (node (node (lf 13355786375) (lf 7986798663) (lf 13355786375) (lf 13355786375)) (node (lf 2080595983) (lf 9445881521099734106302) (lf 2080595983) (lf 2080595983)) (node (lf 31339638497305) (lf 3285391) (lf 31339638497305) (lf 31339638497305)) (lf 12322920480632667160590)) (node (node (lf 13624254603) (lf 62129856929871) (lf 13624254603) (lf 13624254603)) (node (lf 10846928735012546469894) (lf 3244301) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 139100906021037) (lf 14832836821)) (node (node (lf 96217938911371) (lf 13724936101521842143284) (lf 96217938911371) (lf 96217938911371)) (node (lf 1351112876580225060) (lf 3440941) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 106115557171377) (lf 136903762026649)) (node (node (lf 963870386017198214) (lf 69827243630683) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8855234388183685070992) (lf 3375437) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455614601) (lf 53332689936415))) (node (node (node (lf 22541129293829) (lf 16175128745) (lf 22541129293829) (lf 22541129293829)) (node (lf 122606218043535) (lf 141304224751809) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703129) (lf 3252619) (lf 106115288703129) (lf 106115288703129)) (lf 8781650092566125297862)) (node (node (lf 9887652990688889487364) (lf 140203907735787) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 22542605918217) (lf 3277077) (lf 22542605918217) (lf 22542605918217)) (lf 69823350956091) (lf 7986733143)) (node (node (lf 97316511015053) (lf 69826975162455) (lf 97316511015053) (lf 97316511015053)) (node (lf 34637770743823) (lf 3424565) (lf 34637770743823) (lf 34637770743823)) (lf 55531042086981) (lf 8255135819)) (node (node (lf 101715094462613) (lf 1144052309766652090) (lf 101715094462613) (lf 101715094462613)) (node (lf 7852204085) (lf 3293523) (lf 7852204085) (lf 7852204085)) (lf 50032947060747) (lf 140202833862871)))) (node (node (node (node (lf 1409392645) (lf 6510321753) (lf 1409392645) (lf 1409392645)) (node (lf 1270064576834265098) (lf 16980549853) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825655847) (lf 3375457) (lf 3825655847) (lf 3825655847)) (lf 51132458688581)) (node (node (lf 110510650499205) (lf 13355992209000575352874) (lf 110510650499205) (lf 110510650499205)) (node (lf 24741763391493) (lf 3260675) (lf 24741763391493) (lf 24741763391493)) (node (lf 8254873627) (lf 3391869) (lf 8254873627) (lf 8254873627)) (lf 132506252353737)) (node (node (lf 25839664226315) (lf 24696987758) (lf 25839664226315) (lf 25839664226315)) (node (lf 25841543503883) (lf 3277089) (lf 25841543503883) (lf 25841543503883)) (lf 106115691372703) (lf 53332287348761)) (node (node (lf 1243039680132456452) (lf 66528440164409) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 131403384971407) (lf 3408193) (lf 131403384971407) (lf 131403384971407)) (lf 56630687948871) (lf 68725987057749))) (node (node (node (lf 1105927) (lf 843877) (lf 1105927) (lf 1105927)) (node (lf 14832607387) (lf 14093884496544365527102) (lf 14832607387) (lf 14832607387)) (node (lf 16577388695) (lf 3506533) (lf 16577388695) (lf 16577388695)) (lf 8117504253868195217548)) (node (node (lf 1812045835) (lf 15772262573) (lf 1812045835) (lf 1812045835)) (node (lf 98967322140804) (lf 3408135) (lf 98967322140804) (lf 98967322140804)) (node (lf 68723570860077) (lf 1376296) (lf 68723570860077) (lf 68723570860077)) (lf 14631485652)) (node (node (lf 81605370651179753903570950) (lf 17248952497) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 129205167055019) (lf 3408169) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 103972048106303450790821912)) (node (node (lf 10256777044239291973655) (lf 136905641107641) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 132504104607919) (lf 3342663) (lf 132504104607919) (lf 132504104607919)) (lf 48933166964805) (lf 14832804045))) (node (node (node (lf 11208417415) (lf 1958119) (lf 11208417415) (lf 11208417415)) (node (lf 6375596047) (lf 9408965512754617893054) (lf 6375596047) (lf 6375596047)) (node (lf 66524816023593) (lf 3457393) (lf 66524816023593) (lf 66524816023593)) (lf 131405666967755)) (node (node (lf 11476885643) (lf 62129856897071) (lf 11476885643) (lf 11476885643)) (node (lf 96218610196615) (lf 3244303) (lf 96218610196615) (lf 96218610196615)) (lf 139101174472885) (lf 14832804037)) (node (node (lf 113810124955783) (lf 139104664330421) (lf 113810124955783) (lf 113810124955783)) (node (lf 1351112876580175884) (lf 3359023) (lf 1351112876580175884) (lf 1351112876580175884)) (lf 869299194305118384) (lf 136903761928345)) (node (node (lf 31337759301641) (lf 13946297033705294348346) (lf 31337759301641) (lf 31337759301641)) (node (lf 450613) (lf 3490125) (lf 450613) (lf 450613)) (lf 114912455598217) (lf 69825364451359))) (node (node (node (lf 40134925950981) (lf 16712081609) (lf 40134925950981) (lf 40134925950981)) (node (lf 999903581552459926) (lf 141303956250849) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 136901614280857) (lf 3375481) (lf 136901614280857) (lf 136901614280857)) (lf 8781650092566125265038)) (node (node (lf 95117487743115) (lf 132507192058063) (lf 95117487743115) (lf 95117487743115)) (node (lf 1333096278779019300) (lf 3211543) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 35738356146207) (lf 7986667543)) (node (node (lf 114910844559503) (lf 13798705064517816729654) (lf 114910844559503) (lf 114910844559503)) (node (lf 61027123585063) (lf 3424567) (lf 61027123585063) (lf 61027123585063)) (lf 11953940565910847266820) (lf 14967087323)) (node (node (lf 119309428007063) (lf 68727731888189) (lf 119309428007063) (lf 119309428007063)) (node (lf 7852171301) (lf 3359063) (lf 7852171301) (lf 7852171301)) (lf 58829174300683) (lf 140202833862815)))) (node (node (node (node (lf 4630814725) (lf 123710025179345) (lf 4630814725) (lf 4630814725)) (node (lf 12550627467) (lf 69827243729007) (lf 12550627467) (lf 12550627467)) (node (lf 3691307031) (lf 3490145) (lf 3691307031) (lf 3691307031)) (lf 1495245658989871172)) (node (node (lf 92919001391241) (lf 1925291) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528088969221) (lf 3326211) (lf 55528088969221) (lf 55528088969221)) (node (lf 12685107355) (lf 3506557) (lf 12685107355) (lf 12685107355)) (lf 8855446076609906966728)) (node (node (lf 43431850270727) (lf 24696987758) (lf 43431850270727) (lf 43431850270727)) (node (lf 58826892337163) (lf 3195173) (lf 58826892337163) (lf 58826892337163)) (lf 140200686117023) (lf 53332287332425)) (node (node (lf 99516071190661) (lf 13872496543863466033208) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781442908838841073806) (lf 3522881) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 12027736550504854511622) (lf 139103322218715))) (node (node (node (lf 2617368583) (lf 1917158) (lf 2617368583) (lf 2617368583)) (node (lf 14832607373) (lf 141304358985919) (lf 14832607373) (lf 14832607373)) (node (lf 35737953558553) (lf 3457383) (lf 35737953558553) (lf 35737953558553)) (lf 43435743043599)) (node (node (lf 5033287691) (lf 16980222125) (lf 5033287691) (lf 5033287691)) (node (lf 25841275035655) (lf 3211529) (lf 25841275035655) (lf 25841275035655)) (node (lf 68723570810925) (lf 1638472) (lf 68723570810925) (lf 68723570810925)) (lf 7852466261)) (node (node (lf 96216999387275) (lf 68727597867093) (lf 96216999387275) (lf 96216999387275)) (node (lf 1053944578930204810) (lf 3522857) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 4362592313) (lf 136903762043081)) (node (node (lf 100615985504407) (lf 9445854497302812229816) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766673) (lf 3457353) (lf 106114751766673) (lf 106114751766673)) (lf 1477229061188665412) (lf 1826911))) (node (node (node (lf 1122313) (lf 16577847527) (lf 1122313) (lf 1122313)) (node (lf 86441664369572064459407374) (lf 141304359002305) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 94300641405253634983526424) (lf 3178869) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 122609573945487)) (node (node (lf 1155085) (lf 69826438324303) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 3408145) (lf 127005875364007) (lf 127005875364007)) (lf 12685058221) (lf 16443416725)) (node (node (lf 7600842263877932630150) (lf 138554908508340) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685025453) (lf 3506479) (lf 12685025453) (lf 12685025453)) (lf 1153027620096901296) (lf 1794139)) (node (node (lf 3825410069) (lf 140204713140411) (lf 3825410069) (lf 3825410069)) (node (lf 1499317) (lf 3440975) (lf 1499317) (lf 1499317)) (lf 14027399305) (lf 69825364353055))) (node (node (node (lf 40134926082057) (lf 136355549855944) (lf 40134926082057) (lf 40134926082057)) (node (lf 4362330137) (lf 9482770506747171700960) (lf 4362330137) (lf 4362330137)) (node (lf 136901614182553) (lf 3473785) (lf 136901614182553) (lf 136901614182553)) (lf 114912858316945)) (node (node (lf 9731940485) (lf 132507191861423) (lf 9731940485) (lf 9731940485)) (node (lf 101716705222823) (lf 3326231) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705583) (lf 16577667287)) (node (node (lf 114910844559497) (lf 140204444672183) (lf 114910844559497) (lf 114910844559497)) (node (lf 11142328850567594852390) (lf 3309881) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 117111478853765) (lf 14967070923)) (node (node (lf 828746454143238280) (lf 14020088513050675216444) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416622757) (lf 3211609) (lf 12416622757) (lf 12416622757)) (lf 120410416455883) (lf 140202699579599))))))
set_option maxRecDepth 524288 in
private def p700469 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7c1fe8409192a325c64e86b10d9e080c1038ab5154a2aac02f80930142027c5598ca3172e30646298b5117aa003c65f8cb7027a206430f834f0a86248439585b705da331c6648047162229846668d73946a28dc4258976962300dc4df886b0b62263c173883f11de2c441388805198604c465d83b907452c4613c852d197604c4661868b0ced08360c580df0412090425882430f1a02dc6b98cc9041a0f6422689411af608445818a8d1622361c5528c971409361e0c580df0412090c3d687a10d6e32d43f8824109622e5c6c382891966150c0e084e904ed361e63c8811052207844d14d7b84a228142a18c9719322e5a106c0b7002e08345668acf151a2a545818d7a841b08346b98cc90316037c1048243048212c43c680b7002e36240cb81910d561b0436584590512084c5818b05151a2a545028b1116ce325c5528b9718f2361c4cf8491083a0f726c4c18b01be08241218d7319920904258878d016e2ba45468b030422125c6c48b97154a325c5004d89816e2ba45468b03042212445758a91162632d40c580df0412090c3d687a10d6e09042588d87051232cc2a1873d038210ec1014d8790220a4422c8542841b35cc664818b01be082412187ad0f421adc37189f10a720904258878d016e005c13f8251050632cc0c88cb101de1cf45748343151a2c0c5b18be7041a085c3578487092e1b0436484e714020ff464b8207154a017c0508bbb1b03171c65f420d8ee6083450083dd192e11045528d79972e150a6bac42507c935ce6ba80b7002e35e45468b031ae62b3c54a8d7b95da065c0c886ab04fe084a6b9cd79151a2d8c5818d751ae6062c06f820904861e8469a87ad0d6e27c412084b10f1a35ec3b98a01192e2a945cb8d8104fe0944141820d196632c41ee85431b0b10ec21e82071b07027c65b4d819ae6062c06f820904861e8469a87ad0d6e32d43f888331af22a3458180b713e235ec3b8876d002e2a2c0038bdd1afa331c34e86870d2e32c46618cbf02ca35fe2c7864c9afb314c4904d7b8a72062c06f8209048202dc00b8213042e09fc1418487196603bc1a184e707fa1024101870d137d35e66ba8d730316037c10482430f4234d43d686b7048212c43c680b7002e2ba40cb81910d561b0436586c903ba0a2413f8213196232d458287f1152a28144198a93192e1a2434c8007154a330c65f8bbb0b1e17026bbcacd159e2a3454a8b0315da085c10886ab04fe064a6bac3f907da0f646b9818b01be0824121824109621e3405b8a05192e2a945cb8d75151a2c0c10882510a852b4654c8ad09aeb0fb41f3818b01be082412187ad0f421adc12084b10a8613a41288cb50fe209dc0e081cd19660f940c684a11af2355c6664d739322062c06f820904861eb43d086b70dc60904258878d016e005c53b8a63103a331c6668d71192a325c55a8aa519462e5c6b983d707b20fb46bb8d79151a2c0c635821704221db44e284fb1ae935e60c580df04120904258801715d2064c2a1828904fe13a427c8cb1196a32ec0a482789aef0fb40c580df04120904258818d1966150c27484fb196a070413b4d738316037c1048241096202dc00b8d7307b613bc4e38d770d5635e45468ae90322077c2a14d79960631ac10982531ae935de0cb8ae9151a2f9c63586af0eda35d651b8a3511a625da6b9c18b01be082412084b1016e005c6b9819703221aac0ef8217160a2a545b383dd09ea150a6b9c0b715d22a345818b63042e08441ee876d138a13ec51a84190a8535c65008a05138e27141fc86cb042e35be0cb8b03190e2ba26b6c4e909f632d40a4827a9ad71eb435b4d698ab6157c288851708e20f926b3cd67106620c43cf8d349acf1fac3f88d351ab220d26b2c7f3121a053434486769ac70d9c65c4d619196236469c83a09abf25ec41f4d4f9436254c6a78d418a4635026aec7ef1a75356e527897b19c935364ee8d4c9ab31eac3cf86b69aaf1fbc6aac97d14a1353e6a7890912fa293a66fc6990f66337a6a9c7f3121a294a6a8cc871639353e4a886b7121235363f48a529a97138c26883e49a9307fc6594d479206276c5274d459a6a207c4ee8a509a6b1cec69a4d43949a29544ef8d418a520f9269fc221048534f62b3856319ff001c67f86ae9a7725f43874d39829a330a69bc831106a1bec3f48d358e8e1ada699c145027e003a698c07900f632dc43d8cbe9a5f21ec65b4d299a5232da696c8ad107d34ae438883e9213240c484883e9a5321e46644d1790ee21e468b4d27927a268a692cc5916a1348e5028d219346347e64b8c9918f1347601a800e8a3b147465d4d1b9832346664c8bd09a2f32dc03f8cbe9a2b271c50048b9999622e46604d13915e3446436883e9a1f0c4c1a94d0d985a20ea685c315070534266438c5e9a0f1e7435b4d0590860d5a681cb251a03001c54e8a9a99ff2fb467ecc4f152d33ee5268ccc916733044598cca99f3226467bc857107d33d6230846d07c933ce64c8c1899e3332c4568cef90de20fa676c8f3197533ae23a846907c933a64d18cc899cf178c42d8ce5916620fa671c7390e8a1ada670c6c5129d337e3a88a6d1069337621b81c11319336e36f840f12b93366395899a85b332dc16c8cba99af1cac2df4cd581aa184a669c66f0cee03543084cd19346266c20c8978999f171c2df803d0b3d) (ReplayFast.packedGroup 6 0x1abc5748c8717cd37061008429040d36fe6438b629b7b23e4479883e814b029465b4dbb9916303a0eec1dd124136e650e88069b6f1c3438282769b6b30746d9cc5915c52e7e5588b9e9b63316459d4daf9b1233226d6ca8d17ce1aba3b6c8f50ed936ae6528b569b4f02540074da198de2d9a69cc6b10d6a1ef2576cd9912412a5662c8c5694c3330c47d8cc68f63137c26683e4892f09dc13c8143039d094e101820700960742128ca61199108366108c1e83bb315c62c8b9a816f08240c580df048609041068cbd09b232e424b80b7050a03ac0c6ccc50f62330205bc49704a609440c580df041209041068cbd09aa13241f2841309b2137466584b104861e3405b8cb115da1e843d887ad0d6e1b8c6d08da3196607742a8854f0856109c1278ccd031a36744658a9519760e8c1ce813f113e0cfa127c7ef14a2295445089ec83c334d46d441dd8316083465e80df0412090426a84c907ca2bb412187a10f5a1adc6d18cb303be077405b849704a2094c6588da109b232e412780171a7215741e583c5198e32dc6d381e10dfe10e449082bb1b4b317417d8d7195622cfa0f0c18b01be0824121820d197a090426e84d509b232e426483e5092e093c1288cb115da1e843d686b7016e094c6d08da3196607740ef80171a72369c2ae83c5196e078466584b10f1a36a46648dab0872369415d87ef05f6333459f8d71156232826d5c961131226846668c7b1ae22aa464d4da9930636226d3c7070e02369269cc18b0412090426a84c907ca090c3d087ad0d6e368c65986e309ba332c20984b10f1a29ac53e88290aa633346638185031a35c464a8ab5194628dc46d88d91a7232ea6d2c55d10660ed41e583c50d1232ec6638cb7198623744908c5118aa2ad45548b5716720e0c1a382fc9b47118c0e38b029b431e843d686b70dc6137466584d90f62135426483e5082612c43c6818b085e109428a85190a8e32ec6668b031966063454a8d9d940228dc6cbcc951b2332946514a959196236c4758cc719861a743f688330dfa231c44e866e831b271c3b98217160a2a545b38beb07ba06343574d8d9a6a3622581c73d04052bb6658849704a6037c1068cbd016e005c662828119662bb4078818b0412090c3c682410962137466584d509920f946628b030c2a118c6cb820303fe1c4436780a10f7a1ad46c68759199a25fc6c84d9783160824121878d048212c426e8ccb09aa13241f28cc51606118c21b8d911992365c6ce855d1b1a333440c8a69183a331c6cfcaab18ae24826cec3cb1b36331a6cbc7110e56081c0508cbe9b2318546628ccb0f1a364438886cf0f7a1ddc3bd8d8d199a29945284d9199961e346c48a7914ca331c66689211ae2363e6298d6f9932325a581c463031610bc28c8203199a1c446c64aed959a2b3c5468a9516062bb40c8819307b21aac10b44978316037c1048241041a32f426a84c907ca090c65a85171b0e32cc6b78cc50516125a6b7c7a10f5a1adc0e687f104ed125e0c580df041209041068cbd09aa13241f28cb50a2e331424b81cd04ee200c6c78ccc892f3314658818b0412037c121820d197a090426a84c907ca32d46c38cb303c2145c26e8ccb09621e3405b80171b2233246b78d970852125c13b4d6f8316082406f8243041a32f412084d509920f9465a8d871966078428b84dd199602dc00b8d9d196a062c10482410962090c3c68279092f1efc3bb88190d6e306435c8aa5192e28045028497128235ba6cec20d197a062c06f8209048213746658cb1196a12c4121878d016e005c0a4814b1976330c6c78ccd14d2331c46e891d18a62a9464b8a01140a125c4a0893f1adf35bc1084d8f9962062c10480df0486083465e824109aa13241f28cb51b0e32cc0f0851709ba332c258878d016e005c6c74097812e32fa6cbc5170f1a08242ae83b5079632ec6638d9d04ee10dc6cb4d9d8f1a1efc6cdc9211032366662b8c591839365e10482790296330c46e891d18a62a9464b8a011ae236564e08d9394a233326c8ccc50316082412084d509920f9428b82431b2a062c104824109aa13241f284650a2e137466584b104861e346c98d890d9e1adc3bb877b14a23642679ccf3192d365621b897f04ee09cc3bb814b100d364e0c582090482135426483e50a2e137466584b104861e345328d91999a363e6c58d8d9ae2325c5528c191031362e3df87cd04f2052c6614d89937e1b644af4d878a2e06fc2318277040635ee3bb86cf0df61ada106c18b01be08241208243041a332c3d987b91a961e9c66286b7051a0a1c1478cb3196a32c46bbc1bf1aee021c0a182010df609d26bbc1bf09221bec13b8275084a04f40ff8b518126003a248c1bf04060804212809304e604f400743f98876115c6c181fe841b02dc00b820d198a0a34143828f07f22b3c6bb8a9507b22bb40c843f9996232d44f885390316037c10482410962090c3c680b7002e03c40778615068612445468ae90322064c1f383ed07f20fd435c86c109ce28143de84a10936325c64e8777154a2aac13c8b9718a631e45a8814919760d3c2a184f906e2333448e8cc719d22c465308a5114a625ec3b6c8ef107d12461a18615196a32cc66289f10a7212c43c6820915162bd45818c6b000e0844109803707b6121c249849709221ab43af876d0ee206dc2738a010f7a)) (q (ReplayFast.packedGroup 6 0xf9200bccc5197a0a3c00b4da7800e369c5d1497d92fa33325bdc7cd1471117e22f83dd1b7e2dea45fc8bf197138666c88b949b0b33046c28cb89aab33344018d5499cb21cc6724e1787ba2a845b64e15999a33e45294e13994a2f6a6f7c007159a369e6438a8a9b3332945ca4d85917a331a6bbccc7199633244358d2c99e7366448e4cdd91b2247a642ce1b010e0622606c85b0b612f9e1988cba96c7227c41f48b7916e32e25a8c6711985005e6628cbd050e005a575c08716a12a3666e82528d831b2c6594017996232d421d8cbd0316037c3608017048208643be8cf3181a3322248c2bb07090fb60a1800e816f02246d34017943a1e341f68cbd016e005c0c580df096208dc248845908ae11046798cb3032232dc3bb87a707f22ba404f8ccb037e2a346bb87b116c6052465c83dd197613bc4e383151c4d124666281df199208dc50e878d07da10ec00b818b196606445748aeb151a2a445458b6316fa12443bb87790f4a1e9c6608ccb17ce06fc0ff8275010e38625f3c3ed016e005c0c580df0f6232e40728007006e32cc2588a1d087632f429f8be70e22321465b845f013e10640ff8d770292052c1368cbb1986362c47588191472364460b4d7784f2060424d83b10a61321621e83dd138e389c6f783151976052413a81f503012f9e21d82071b0a024c1ee800f138e389c09e831301b912463658be70d6e003436786d9092226fc42c898e8d8332d465e818b01be1b04120877d19e632146644cf38876116422b8cb3196e0fe404f81c1040e337636786b6990b062c120877d043210ec606cbe703be32ca5f3c6cb0d6e1b3c1018207037a2d42360c1df0d812c462958803039a09da360c237199a32d41f6843b002e062c65981910d8235dc0df852b040609dc36787fd0d6d1b066598ccd196a10ec65e818b01be1b044c883f908ae070465b809f040e1b3c3ac86b70eee1dec528826d0bba060a528ca5114a6217c66e46c18f62352c6598237196a10ec0c58cc90d8233043db87a50d6e1b2e3a181c104051b066648cb9199632f429f8aeb15222df45748a8d151632cc2588ccd196a1e341f6843b016e005c0c580df0c2a039400380370d82017c01c803b03fe081c38886cf0eae1ef465f875f0eee1dec0358cb708be0f6c5f386cb029609b4588869e8d972bc454e8c6715d22a346428cc503020f24663869f0c721b2c3548cf31af92f9e70d818307920ec40a58cc71976330c46e8e248d83185469c8ccb1972332465e853f15e22a746338aeb15222df45748a8d17ce2d8c65984b1199a32d43c683ed198a062c70b8e150f7a1d7c3bb87790ef61b041ed8d85087a1c443ab8cb7013e30340a588790d3d303665f861515e22a746338ae9151a3214662818107921a7c31c86cb0d52164c6068cf3954a325c5008a0513b220e44a64c0d97761712365cc0d17ce1abc3f286cb19e62062360caeb15222df45748a8d16c632cc65a83ed0876062c1ee845f1c26044c0a4814b02ea32ec6618207062a378438886c116ae1f1c55a8c171031384e6648af1153a319c5748a8d199a32d413c852d19760c5436086a91c3a2d5c55a8b4b192a384a70ec2bf006e37841bf81311196330c52686850cf225ec2d846c1981a2f9c35786c10d96281464a8c97156a2a945ab8c191bc2206409887e49c2b00dc664853f19661e3421d86b90d9e1b644df82071b0a25ec050809f02fe05d41ee845f05ce32fc70e8e151c4f280424c8c95194a2e0a70ec313062a32ec296839a9c2f00dc6658cb90c2a32f429f8cb309621e341f6843b198a062c70b87bd0ebe1ddc3bd8e1b1c3a105c21e8cb7013e0f241d881ff0306331c65d826d0226294c4658e25870a388e48e8e1f96ae32946284e1d9972332465e853f196612c41f683dd08be38743578e1f154a2d3464b8a01140a12544a68843069d387e5ac8bbb1c3e060c0508cbf0e2638862c985c49c3b0bac01b8e1b19721b0436586c9140a325464b8ab5154a2d5c5dd8e1d1c3f044c0a48cbb062a378270ec2790a5a36041e64e1b830a062470cc13d16a1385e01b853f19661e3421d86b90d9e081c6c2809301420f7422f800f197e04f40c28def092a38564e686af0e26164c2e28bbb154a2d3464b8e13869e2814708c299129937be5008c95192e2ad45528b8318a6126449083151bde331a707c3b5079632ec6638e0d91b624626d4cd3508ca36a2705cddf131237c250aca15199538263d88cb89c0f21ac41f4e058942126c5274e03915e20fa700c86f1bff22c441f4dfd80f20bf2584cc15161137ee5508c689bf327045004df78d2e32fa6fac49b07c937ce388873110661a6465f4d7587fa126c6ba4df18fde2944250824e9b13362420489be9bdf0ee465d4ded956a2b726f5c8b51a5537a663689769b9f085c6e786ae9bcf10e46f2ccb705aa32ea6f1c8b11971360643b8d809bc30afc1be4a939526001a6efc5130a320f92674c87719d1344e6608cc71a2632fa6eec8f111ee20fa6edc4c909aa0f92585caa1161513165c484c49bb331bc5f54dd791fa35041ce4dd597b632945dc4dd38e5a1cbc6e6cdcd197d374645d8cb89b9f2fac6378b049b9b21dc6644dcb990e32126e4cacd01e11a6e34d8cbe90fb32dc43e8cbe9b8f2d8c1ee4cf399e628126e2ccfd000d2c365568b0c91f71ffc47d866e9b87) (ReplayFast.packedGroup 6 0x3abc67a84c70a26156a054c7ad0151321657580f719093afe2af8ebf0ab92c065588b009daf11946844d21927a348434b4c6b990e31aa76ac7d71da72fb43574ed186ce3b3e1ff82b684eb09d465a4ecd84ee32d2458ccc91162381a765ca7d106502960528cb291e704f40c2433191e60cc2764cc8519692a465488a8f16ca001c14d83dc9d8f24ec3704ec594022f065ea8c5919392ab64e189c51c810e7e5568bc086630cc41cf4ec19cbe3b02761c4f9146d3b066848e6a9cbf118472f4ebf8a2e34226ddc6af0fc636ec5f44ebd8b1a171275dc5650c4d3ae63298dd50b8939c62c6858b1d6a3a0c7388bdc9d6f34645dd4eb58ca23a443294d519aa231aa759c26f04e20e8a758ceaf08c611bc6848ddf0ab53abe2af855d09a6377a722c5eb0bce162c67f4dbd9436332a6ccc3a31975340e4e28d3c95172a2c0034b339b320e0a573c00b001a02b255ac00b001a02aa554cdbd1975249665d85211c8922f62ad8cbc917711ac23b83e4914705ac3d8cab115cd176e2c5871912ca170c74d89a08a4f149c65d45cb9772170204ec09d0122003a242c39f197502a670080a8816319c433b88a30c2102a60548203016206746ff80ae816302a4101848501621b842ed85ca874b0e9465d45cb816202a410184850dc200a42e546cb9a060aaa2e5c8bd0b0512163598ce30e9202ba101c1050d9502a605480b10d66044c024800f0052008c01286e10e2234d43a48cc91966080c121824b04ce098413484b10f62137c26c8cbd08b2172c34e80950292052c41884851976330c5338ccd09f223ac2a18b9517322ad45548b5718f60e144d0887b857621e64b084388b9732cc1448cb0840702a4024800f004a1acc01182430496133411540a98d661ac400580fb040602a434e86cb04860fb40a086d5106a20b4533880e815303ec10185cb01511a5e49e8a048b97067412140a9801a002c34b80a8840722f407d80d10d96003400586b310f2338c10185cb0d2f21ec05345cb8d2e1acc67180d901a202c40ce88350dc2172c492867290f3003400580b101521d240ce85830dc11b2e34e83c30309080e10c80b10d661ac43658a67101e21e43708203105921e6006800b033a21e441646cb801a002c05886cb0dc2067441a88798d2e1a7405446cb906a080e00586970b0502c635986d30dbe22ec058824304961ec42668eaf0d2e1a74599846b04061b2c0e1822b001621e40554eaf91761b7c12586d3106a29dc5994c2b953230aa70cce190a8502c63698eaf14ee20d434b869d10f202be0588009015d3abe45d86df1666092a756c1bb1d571abc57b8ea999162fa254dc83b1536001a70cce191d3d3a9e3df882c93ff1e4c4e289fe9d4b1cc42e348bb9176008c0828e01016237fe4368dfe9d47103415b4b33881213944ad4aa195422cca750c3dd03762d946458af69d3f28dc51c89c3138a3a5e4b289631c813a462c58e829d1f0cb41cd48bb804603ec00780490096041465886df0da63a3445d87b10466136421282731d2232f245dc403117629dc74748bb8dbe091435988bb196a08ac14184a5197a0f042ad48bb8dbe0914201821b07ca11ac45d895a980b179c3c98e970c4230146528bce9d3b171474dc1df18fd3a663288ded82d637b45ed4e97938a1e4c3ba4e958b6e192a749c3dd06522d9c6378b42875b0eb46634e9199620a0c65a4e8f94e2256a746c203040e012c745c023001d3a2621d845708b232dc65982071d0f023404c800e9d0b080c65947f58fea20b2741c5e70bd23906357883b1c822fb2740c5610c2e1b8449d8a049cff1fdc5294e7d94a6333273dc8530b8924e649c8cc69cf312fc1ab4e77857a14141c24e75862a13fc1c14e73862e0e0a738caa517a21892684c4c709a60f9257ac1bb129e342457a4e6f8bce17ac69e86269cdb39ac26b84cb07ca33d472f4e6b8abe156c2888cf4985730ac41d4e698a2e11942ae4c29985220ea733c7f5198539962c586529cc711bc1f24e618a22086c13b4e5f8a2e157272ec4cb0a22156272dc185031204f405b47b58f6a1e8c35b4e59811e026c0074017998a32f4147801695e32a745784e578b3e39560038baf19162a3a441c2eb1105394e2c585c496db2db43578aa117e139465728aad18b624825b4cb6907b9393e003813b151e322c56a4a5594aa333267eccfd07b91b2e3658243049608743d886b7037e1d3c1014877998e21dc65f4e4d9736315e5558c5712390fb609e83ec9c97241465d4b0f95622c3a54fc00715422a7a724c58f0b89241e4838ccc9c8f2a445d74e458a4e0f92721c3dd10762da4720cc4f185538fe6f780f09bf737ec1ee4d999b322d5a6fdcb6d1bf625320efcaab177d005e0ef80169c7b14b4402827a99fb001c67e8b6887430e8465d4e3b886e073a71cc219048538de46e891e813f027c71ac3b11c55293e5278ccc985b19fc7174a9b953630546164e3395522ef42e34e318e9e25443704e059c0a333270dcc5917c1005e00b8e1b198938be0a581829c5b2bc460a8c669c5705240c04e299836389e63e8bbc9c3b1dac5004e1b997a32cc658843b0316037c121824b03fe0a1c65a41ff893e086410e8aeb040e07fc0de81c1037e003c35b83e50da2101401a487790f621dc65b84571991355627484f709f2355465a4dbf874e0e8c1d082d5065a))) (q (q (ReplayFast.packedGroup 6 0x147e65e8cb50a3e333228eccbd0a3a333228dccbd196a146c65d4517997a145c65a4511997a144465a4d5d999233346ae8cc48cdf19bc66146778cee330a33cc679198535966628ccd196232ec6b28cc28c6b18d4660457b998215ec65f45818b0233022bfc57f197d15f6660857d197d175e2eb8cbe94ff27c44c88811143a245453f4a87932224544088a1d0a722a1a6b0ccb11ac232ea4dfc9bf1991081e1038cb2840b081465945578aae32f22aec55d1979353e6648ccd1976332c6a78cc48abf157c65e45598ab232f2056c1d30b6a0bac05646a18c7224542da861502c61a8234fc8110c72185448a85b50d3d1a9640881630c7224542da86a4910f0bac4c885b5122a221a353c811122a16d430a81630d4d024665f8091196d028e65f8cb1014632da0b6c16d196105ee0bd8cb082eb05d4658409b997e026c65941f983f232ca0fac1f51965028665f8cb1014232ca04bc0971961024e65880931965026665b8099196505e60bc8cb0860b0c1465b40a5814a32fa04accb7012a32c2044ccb1011232da0bfc17f1961029e17581d302c6029a057c2eb03a6058c2da80ae879f0da448a816305d60d0c1e743cd85d614e41b48343122a0f3215bc2eb056d0ad61758343056922164c885b505d62212440c2eb1322245444046598cb2330a305c60b1985183e31c86150c1d184630a86108c2718e430946058c0a3302315c62b198118263048cc28c5b18b4660460d8c72185430646039982180c66146298c523302055c1630b6a0bac0554111868618540b1811082bb18e40b1824d02b9057e1b4863902c6057a0c0c181196109e613c8cb484f709ec65a4183830632c20c3c187196119d633a8cc28b0f18542c341ad83a606b22c2c5b50b091cfe65f873f19911cee662873b1991072e0e58cb4839b073465a41c1996a070465948bf998222fc665435d86ba32e226cccbd09b232e226fc4df1971139665c84e51995136e6658cbd09b632e2085c10b197104266608cb1021232e21deccb9196e0ef465843a7997632e41d38cb6878332e465e83c1198d0efe65e8cb1077e32e21d4ccb9197a0ea465d41019962040465c43ab997232c41d58cba901f18e450e824d101d05861b48639049a05821e8c369122a14e40b1834307a10f4e1b482eb02c6245429c83d2830b06146584189831232c26b4ccc9196a35a465e462f8c5e3302086c10d198119fe6608cb10cfe330a33eccc1198a19f466146318c62330207cccc101f232c2081ccc1020632c2347ccbf19621a3c6604693998233143498cb0917322e466346919982331c3488cc48d2b331c6588695198134d66648d35198918ce3198cc08f5733143d58cca8f731ee466547b399961ecc6624d59999635646624825904a33123d1ccc10f46332a3ceccc10f3a33123dbc7b71981207640e8cc49427284c6654829905233123d7ccc1198a1ebc66547a78f4e332a3d2c7a519811ef64f888110c2a1ef23ffcccd0ffe330a3f6ccc30fda33123f7cccd0fde3312401cccd100632d23f4cccd0fd2331240dc81b1989207e40f8cc49013204412686391011202e31c8811143a09344054db9902218e46dc47fb996a1fec6614801996a20046614805998633344028cb48ffb33343fe8cb484df09bc65a47f7998a33343fb8cb49acf33147338cb48fe332d43f88cc48fd732d43f58cc4906b20d4662482d905a3312419c8331989139e29c89f10686139a542c9f1102214e448a8a1d15092a064f889910a72287448a8a80950727c450e8539102226445414a7b996a33246658d6719890ede65d8cbd076e331a1d7c3af19790ed665e8cb1076a32ea532ccc9199a299465e4905997a332453d8cc4878f32f466383c7196d0f2e6638cb1079632f2403c905121620fa139c27b04e61e0c40341059962041465c420189c6066c1f086b30f72255c122824b0dc2032c2bf8e59001e08ac0de82009e33306c529cc7d18f52936529843114991eee66587bb19813c5e44c883e84ef09dc102827b01a239621d7ccb7075e32ea78ac7490e7a1ada789c07d00f232fc3a9c75319653c464ed890114a53c3e41988350fda3562786c7510eaa32fc03d8cb29e171ebc3a988349e13049473a4ded9bda194a1d1c39b0746229454c4a9d88e211941f24a9990ae243a1b3c4e90a2e146c1f28cbb08160e0c1898366854f27cc4e3899d12ca259c74b86af108e2fb45f78a99153a2a5c5b58007054e0f72754c96512c616743578ea9175d0b560df82d508ce10e2783c4730336081a782c93f127a3a5a781ca711ab220c2338c1130246330c2ff86709e030b0415f8a9a9dff24645528c5d1cee2ac65588b609dfb18043384efb8b4219c277cc20119653bde62d8ef598422b92552c91918a62a9464b8ef394022814778c9c7138a3a2e49f894116d9341e0648e8a8f531ea46834eef907a2202776c68d106220cc3ce8ce29dd73b9c02b82729437062408183ed030d25764ae8a1a96db2db41ee4ee99966003413e8cb5029e3b9e13982790e0e073a772c32d0a1e0e7243ac04901a6003a406c875107d202e40586b510193b8e41e82df073a0e8c069833e9dc30d4c1ab831506320a5414c8e429cc7118c7314c85990a32d276fc4e909ee3b761398cb49db70ab42084aab993a2aac5ea86269db3053c112852104f13a3e7478cba8ab7) (ReplayFast.packedGroup 6 0x54665a81511985052665a8cbb029232c23d6c7ad19892546664895119951d3665f874d19651d3e664874f19651d26659874919891fce6628ccd0fe6330a2d0ccc30b4232fa303c607198518066618601198119963328cc28ccf199c66146578cae330a2d2ccbf0b4a330a0a6ccc31976053465848f7998623dc6634a6194c2333247fccc3198e23fc65d415b998632ec0ad8cb48297330c658814b196923f66668cbb11fa331a0bbc17719610e461c88cba861b0c3465b417382e632c2185c30b196d0ec665d8cb7076232c21e1ccb919620f0c66343bb997232f41dd8cb6875b32e41d68cba876732ec66383b3196d0f266638cb7079232c2495c92b198d0ee665d8cc7077232c21e2ccbd19620f1465b45558aaa32f22a9c55319791e863d08cc48bff33042ff8cc28ff333343fc8cc28fcf330c3f38cc48c6f18dc6604ce7999633046738cbe9a6f33346648d37198934ee6648d3b199920be4178cc4906320c466241fd83fa32ca0fdc1fb19651d4e65f8753198907c60f88cb28bbb177465f474199661d0465f474399661d0c664473d998a1cf46594739998a1ce465f4ce3997e338c66245d98bb232fa2f0c5e1197d174e2e98cbe8eab3324662875519651d2e664874b197d1d1e6628747199117462e88cbe8b93172465f4745998a1d1465f4751997e33143a88cc88eb7074c40889910eb51d6640885b513221d624d8c9b1199126a64d48cc8916f22dc660435f86be32e250cca191995285e50b8cca941f283c6654a119422332a504ca09199522d665c88b519950d8e1b18cb89247248c66348af998e22bc66048ad998e22b466549339266331a493c927198d24c64988cc69bc7378c663410f9982043c65c41079982041c658417182e232c21adc35b19710d961b28cb886c30d8465c40fb81f632e207bccb901ee32c20bec17d196103fe07f8cb082df05bc65840f581ea32c207ec0fd19811e7e665879f198937466638dd1199517362e68cbe925b24b466345df8bbe32fa342ccbf19621a146614681998a330c3408cbe8b9f173c65f465d8cba330a32fc65f198519ee6608cbf0cf6330a346ccc1198a1a3465f4699998a32fc34c8cb09a6733146fb8cc68d07331c65f868319851a1e6638cc50d0e330a34eccc7198a1a746584689998a330c3448cb08d37331c34d8cb08d17331c658868b19851a8e40881630c2a18e448a86a2947b28f466648219042331251fca3f199926e64dc8cc8940f281c665492f925e331a2a3c5471979208e4118cc4905720ac6624935926a331a413c827198915462a88cbc937726ec6644a4194823332494c929198d094666382511999298e6648cc514c63332536ccc9199629b46624a5d999a331452e8cca94f333246638a79197929de6638cc914ee331252ccccd199229646654a6f9992332c5378cbc94bf32f46668a5f1995296e6638ccd14b6332a4d5c9ab199129ce6638ccb14e632f2534ccc7199a29a465e4a67998e33345338cc494e3331c6628a71199529d665e8ccb14ea331253eccbd198a29f46634a6b997a33145358ccc926f24dc663495b93e226444ad4cdb9322336a4c5c991143a262a4acc9f1132225623aec9910b6a074c3ae4a89932227c448a853910222a2243fc5b51322245443f42b986860ae24c7ccbb1a6632c21eac34305d6058c48a853907a9243e31c8915143a243a489ca1d131d220e2da8915110516c62da85b08b5f16d431c85ae8b6718e42d9436986d2245431c891292230da448a8a1d122134b66638d2d199524266668909197523261a189f1122a185446448c193e2245430a88c0918f27c41a18615118d230e4f88343122a230a4afc9f112bd160e30a85b50b0519ce3398cc29a9b332c6668d4d19890e761ce8cba9a5733246958cbe99a718546698cc29abf33246af8ccc918b0d0c30a8915118927b64f889ec93d327c450e89e899ab18e466a49eb93e228744f549ef943a27ba52bca571999355e6648ccd1aae33126a9cccd1976330c6a98cc49a87332c6668d431975351e65d8ccb1a8e33326a2ccc9199633346a28cc4866f0cdc65d433f86860cfa19dc36906860cea5f3cbe719710e5e1cb8cba86b30d6465c4389871232ea197ccb9065e32ea19ac33519750ce619c8cba86670ccc65c433d86d20d0c19e434186d20d026adccc1199233346ad8cca87330e6465d4303860632da16bccbb05ae32da173c2eb05cd0e361c68cba85c30b8465d438b871632ea174c36905d10b7e16f8cba85b70b6c65b42dd85ba32ea172c36905d60b92180c301196d0bfe17f8cb68a6f0da41268a1d0a6d0b8e175836905c526364c8898c83a309340e841cf83a6073a6a0cccd1a8232ea241c99105d6074c241448193220bac29c8480899f332c2678cb8898f32e42638cbc865b32ec1968cb88997332c2658cbc93c7278c6654229845232d228cccbd0a323332135c26b196915262a48cbc8a8b151465e4523999a148c65d4395872a32ea289ccbd0a2633321c7c38f1975143e65d850f1979145665e8515197514ce1b4824d143a14e4299427184e232d2521ca43199909b61368cb484cf099c65a454d8a9a32f22a5c54b197914d61b4824d143a14e429a453186d214e450e85308a5f0da429c824d0a5d14b66668cb50a5a32ea293c5271969149666685251969148665a85211975)) (q (ReplayFast.packedGroup 6 0x22ee65988bb199139a66648cb51cd232f2736ccc7197a3b2c662409d997e027465b4e61997a32dc6658e6d196937767538cc4996332f47308cb48407331465c8cb10406331a677ccc31df632fa4c8ccc31bba331a30accc719de32da058ccc30c2a02c2458ccc7116232e23b6cccd0eda331a4aec99112ba332a746ce8d1965074e0e98ee719693b660e98eeb196924964928cb49da332dc76d8cb89d9332ec65e8ee519713a3e7478cb89a1332f46848cb88ab732f46668cb70ab632e2642ccb11966321465c4ec1997232f465a8ec1196d3abe65c8cbd1d5e33326ffccbf198e37fc65c4e7f996a331473f8ccc868732ec1a18ee29d7f32e41758ed08663331c65c833119753ace65a8eb319753ac665d8ed9196923ce65a88f319613a1e65c8cbd1d7e32d272fccbd196a397c65b4e6b997a32d47358cb69cb332fc72c8cb29ccf32ec0e98ee89cbb32f46658e5d1969286e65a8cc1143632c2731ccb31cc632f272dccb31d0e32da573ccb9197a33347588cb28feb331465a87f519852ad66608efd19851ea666087a919892a3648a899105d63bba2dac2eb0b6a074c573416385d616d40b18ab493e333046628eed197d07fe6598cb503fe32c2126ccb3049a2a320f0ccc913e207846624da99992331465e89f11b51382e66689f1197a382c6624e31999232cc7188cca9b7f32e465d8dbf196d381e6638e07199138f66618ccd197638f465a40b7996202dc65b4aeb99622bac6594ce59982332c65b8ce5199138e671c8cb48a7332c465b8e5b1969005e4088539002d2c4665a8b11199935566aa8cc894a333344c88cb314a232d2606c5b51819392e6598ec9196138ee0e98e3a813f32cc65d8cb71962027c65a4e2f996232d47178cc29c6b32dc65d8cb11c6a32d2715ccb1197638ac65a4c2d9982330c6588c2d19691b0666486c11969383e65e8e0f19611ed666087b519950fb665883ed196935ae6b58cc484a732cc126825291f7331c66688fb1985380e6638e03198136066638d81199133a665f8ce9198d37ae6648cbf197237ac6654d87996a32cc6c38cbc9bbf32f46ef8ccc9bb7376c65e424f999a27c41278cc49be327c46628df1199936de6db8cb49be732c46f98cc49c0332dc65c8e01198d37066e08cb29b4732cc65e8da31989374e6e98cc69b1b27c46648d8d198936be4f88dae9b1327c46c48cc8960732cc5818cc4892f32c40e98497196935b665d8d6d1961362e6588d8b1969375e6638cbb1bae333269cc8110c2a27c469c43f999660fe46584d319a62331a483c9071985242e661890b197523d666388f5199923e666388f9197537de7258cc29203330c4808ccc920732ec4818ccc99db33b466348f1998623c466348ef999a23bc66349e793ce33324f2c9e5199927864f08cca948f291c6664a49949233324edcccb13b63332522ca45199926164c28ccc930f261c6664981930233224bdcccd12f6332210dc21b1969087610e8cb4934b269466449a7934e3322506ca0d1995282e5058cca84c3098465a426584ca32d2131c26319690e6e1cd8cba931326246664983930633224bfccc912fe33320e4c1c91969138e2718cca92a733244a98cca92af255c665495592aa332226ac4d5197908ae126822a834306846594199833232ca0cec19d1965066e0cd8cb28347068c659419f833e32ca0e3c1c7196506f665981bd196907b60f68cb2837f32cc0df8cb488cf32dc2338cb28cdb19b466146698cd2330a32dc65b1985169e2d38cbe8b4732fc2d18cc28b5716ac661497d92fa33224eecccd13ba332a486ccc3197624346664a4b949633324efcccd13be332a295cccd0a5632d2294cccd0a5232ea4dbc9b71991118e65e8463196511e66598cbd08f232da234ccc908d232da235ccc908d632ca23accc908ea32da237ccb308de32f2239ccb308e632da23bccc908ee32ca23fccc9196e11fc65941f383e632ca238ccc908e232f2232ccc908ca32f20f7c1ef196507de0fb8cb288fb3324659847d197926b64d68cc8936726cc664430f861e32da438ccbf10e23322439ccc910e632da4dec9bd199126be4d78cc8936b26d46644d17998e345c664486b998e21ac664486d998e21b465f44e19996138465c44d39972134c65e44d79996135c65e4d4b9a96332a26ecccb09ba32f22a7c54f197913362668cb889a3134466544c9899232f266fccc9197e332c6588cdf198917562ea8cbe8eaf32fc6648757196537366e68cc686130c2465b42b3856632e2183c307196d178e2f18cbe90fb21f46644311862232da156ccb7055a32e2157ccb9055e32da158c2b1196d11b665b846d1979118665e8461196d33d665b8cf5197933ae6648ceb196d360e6598d83196111ee6648cb708f632f2694cd29198d34be65f8d2f198d21be65b886f198d33c66638cf1196d070e0e18cb28b5316a465f41c5838a32ca2d6c5ad1985022e65f808b1961023e65f808f19650236659808d196d021e6598087196108961128cb4844f089c65a4219843232d21c9c3931975198e3318cc284d309a465a466b8cd6330a09fccbb027e32c20a2ccbb028a32c20a3ccc3028e32c20a0ccc3028232c2330c6611985056666181591975054e65d8153198504f6658813d1969053e65d814f1969055665d81551969050e65881431969055e66181571969) (q (ReplayFast.packedGroup 6 0x3f966ed855e90d721ac7a14fdd8c6e090c68bc0330b0921ae4358a791fca345c06f80eb07961a740c48fd7030a248c6948dcd1c0e16d4024889d02c23f747e54fe59fca11f453c89331f693f96435875508fa35dc53c893317da3f1c2af849b0a6e135421784311f6d3f8e16082fa9fc301240b04fdf85323e6e7cd83569fbb34d439d87e7181a19ba796cf2d07053f6e1c28b57194a2cd417d4d1790d629e468b827d1fae24e47eccbed1f6a144454e4fd79fa234d43d08fd38fd620c27e8c83510661eb43d08fc98fe21ada68bc86b1a2e35dc53c83cb0d3a2fb47e38d291b9a13a47e8883510663f2c3c687ad0f423f2435b843b0dc61fc40998fd3194a2cd45e78fd585f60b043a54fd391d63f4c3df8b5717b60e0c1c28e771cf20b045ec8ee117420d1459f82fc9fa71efc5a58b53194a30845ed8bd71cf13f464de8d351f923f327e7cfcb1a6a3f363d087e710613f2e41a88330f5a1e843f686b69f933f1c4758bed0abe3ed425884d51bb604cc3ef841308623f243888eb90b1a162c7708b4b169a2d4c6528c9918422f6c5dd8bd70ca2171c30b874a9f9336bc41a4fc797da14646ef8ddb1f8b11c42af4e798f1a1ddc31386b70ac615943f881331ce12a5e5a68bd119562a5a5f6c55d117a11946ed4b6b8bce17ac6e74a979f8204944758ded1d3216342c5858f0bce17ac3a5879b1d061abc5f78bed182a313c5b58a97000e0a9473c835707ba27dc2828a369f870fac73c401d8d9200740cb4fc1896e3e9e18a83529f4b0a5473c486b94f221ac7d28fa715393efe5b583dc9f4f3e9c7dec2810a213eee0a08147001e3bac0c4802504813e9e2648fa711793ee654f8bcc9f4b21ac53c8fa51f4e3ed62af8e691bb53e96140886b90d6380c6bb8a7908fa24cc2af855d096213546ed84e91bbe104c2188517085e3edc388875712621e643e882851032306460e8fb51932316406f8c97177e06240c28a0100be2bac2e285c70282162c7a385631f493ede4df8e85033a257a7dacc191846305c64c8ba1194a2d345e88c9716c2328c3138a05140224ec4e289bf0eae34a4770835311ce0b0418b8a39070a25bc0968d3c9f6708747664fb19bbe25fc7d7cddb0ab136d609287cd02d636d440c4fad8eee1e0c1224fab83363a127d4c95f137d3e9e14583ca9f4b16345564fa38d6a1bec7d0ccfb14aa129c4f64f9f848e091401581ac9ce339c43294f9d9832307464c8c5917a22efc2e2858d0b161d2a7cdc2fd1f332d3464c8b369f2f110c17d4dc7990e371a545cc8715153e562f2878a9f27147c52a4dd98d5e37645e34f91863217f2796c38506323cb27c7c205004a3a127c6c75510693e2e3f386b69f0314447c04f89898636861ee8da117153e1e26e855e9f0b08243c54f838abe39a472e84d707c93e0628b83e49eff18947418f7d85320bf24dbc9b71a6a1e7c4f18dbc9ef7091c122802b14393de652789531bbd3dde45484ab06752ce663e8b3896bb31645ae4f75845e3b327b9c799021d3dc63bf86729edf192c7b6c6170b81103620682b89ed3143c7b44f6b8cee19cc3bf86109ed314541f24f678a3a36627b2c4851b32128c19f4f63915212ac1a04f618f1208aa7afc0fb0216003a683c0491a0d3d7667688a907393d6e5f3883e9d573aac0dc4f59946227cc4cf4f578e1e1ada19bc337073921d61ce88751b313d5602584389ea722bc30a4f5187ba275c5b38c6f19193d3e09186509e9b14b41d24f4b90c60b9a7a4cef7123d358646d8d609e8f21045024f459276268a7a1c86b1c053d06397872d10f93cfe53086769e7b27145004f3b80b22d4279cc8050ce93cde03f82fd1e6b247c59c8c7d18a935f65a68c991af93cce64c8b4c9e63116443e4f2f916620fa796c3171e013cae38585b29e531e244f74eef851e0a1c77781889e4f1fac6624f258e0e3562791c28f051a0a1c78ac0871e293c8638888349e3f07047664f1d8432090278dc5610c4d3c567758e4a9e27066c7834f11821a003a787cab1195d2b96572835718422d4a786c72b0e5e0292785c24b01960912783c219048908063a682009e07091410e8cc49dfb1ee43d386b69df713a427c84fb02923662777c18701fe0fb2776c6b50df6334a775c0f501fe003a761c8eb1d853ba6201840d06213b9e1fe840506213b962398ee38336352276dc6d504953b5e10c82789d9f04044c74ccd865e03dc6b14ccb922626fa664c5a50ced330e4b18a38987f316461f8854997f162c325474b8c4e158c3a54cbb912e314c64c8c46996b31645ea4c7b98f631f46544cb381be06025b2cc8b16ca0f723a5c6270c4a1594741473f8e7e1d2c35b4a1d881e1b7c0d6481181be03ac3dd8246900f22f42af850f19e918e66618807197509ce50e8639102209cc65a4201997e32cc1008cca949b29346664277997e32cc13b8cb4998b32cc78a8cc499833c4c6624cbd9986332c7888ccc9973330c6658f0f198932de6648f0d198924566608ccb198a32cc7858cbe874718e448a8cbb143a0e8a54eccc9153a32f254cc915143a18e454c4367996a32e41b38cbc85ab32cc65b8cbb05aa32d2751ccb31e0e32da663ccc7198a3c0c66546718ce23302688ccc71a2232fa406ccbf101a32da175c2eb1d453b2e1758ece9d4f32f465c8ed7199102a66638cb901523312554caa9198d) (ReplayFast.packedGroup 6 0x217442c907320de2bac07c818501a240e43db87a51f421adc38390751bb6118c28c8438a0eb157c0fc8240a0e32a5c5de8d1320e241d4839507792ce268283ad06f15d603e40c2818d207141c654b8bbd10d622e468982a7125e41c4839c107031141c639587d120de142457580f9030a044c0a08f0f11d641743c69038a0bb206460c8c1d182e307c64c8c59194a308464b8be1194632043288a39146e1dbc782905d140941be835810301f2263c836caeb030d41ae0c48185027e2baa832c29300692ef65de8e03152e041c0c481850502063481c886ca0b725842c4870ea073012482d8161001e009401482430c6e1e1c81c505b81aa034431b8fdd0dba090a5dec2a7152e380c47c8bbd10d5415e41888350df61d74828c6b3101d3f9641886370efe184a5dec107206e06240c2813f131e02dc012824b04821e9411583e107c6143c241855696af147481e8a4f1b32034c255833e969b3a2c4fe4a97854e21ac13e892f12462d3454b8b57115a344482d8ddf08de41925abd033118e226c7f2855d1cfa293c231870513192a5e82b8b4d125e048c13e82a710d61f7c5de8d2d16ae416c44284790abe126c828853707be10b42178a9700be2b8e6a4831103320ae254bc0eb02d62b7c5718c9918b22a5a834c2071a923b9c38082d703a12d5e5de883f111221ac82b87df169a0a9c075892f024609f469782850ea620d4419878d0eee203c35886e30e061c1c830850916ae017c5e8cef90bc606642c34b5791d605ac6f68e9915be2b8c56e85e7193231646528bd119562d5c3138a39070a258c15f8e470ade3aa2830cfef1cc6143c26488bc977b415c3ef8b4d054e03ac497812304fa21ac424903310da21bc03e828520b605ac2748adf15ba2b8464c8ca518fa2f445ab8bbd20ce23ac1c183851bda3a6418b82bf0b16179c8008d3d20c1419e28a850f1cc60f94832c4d70abd2d36491892f04fa22e470188af10b22d34142905f0f521e743f78fa0a0bf20c441a87e919892d361538e0310de248c4978d1300fa415c42488b9024609f443587df050a419428488eb1e1e063441888350e221d24662875f0f061dfc7ee80df02d62b7c5718add193231646528b4d195631fc5ab8a391cee3c1482f5065831a20c441a8cc50f0640dc8098feea0c707f412550618b8e1e34790505f9dc241764d184b10876157a57ccc6f15f13f9628c8ddf08de3f9282dc8bd0aba11e473188852066132a82cc49d067d415e13e892f050a41567e58fcd1989414e3d08830a0a311e47f7504f8fce1fb466287a9106941360a9800ea0971acc3ac5049927a0a641ab8847169e31f461950478962091a787c3191386238451b8f0f0705411622d82fa9c8f20ec2ce8e47184d410e2ce82d1176a3054598504185820af47214fef8abe3fbc2ae503f99c617443f3866ea07b14741ce4ba7989e2e9a81dce771dc140e6121824b0c6e1324301822aa06f376c26485150685369e6d385769f73048c08d8fb90bf940d6004800d0222092a819c83d118d40c6264822aa05f341c1204c85990a409a7e4c7eb1f91409e0c39027031140b6045809707da003c07b8184a05713640828189030a05241f68027004a358c80584a9048140a629c88a3204f04041f65019a0462bac0c3901903114096080800ea04703dc0a0818497df2fbc35742a792620a9a810c94114093ffe3f98676872b109424183e10a6d0a9e6f182a7125e38041e084d9020a157c45e81851ffe128c1ca80d30681407e26c8105031206146c1809315d6034c068901d9ac6090420582b6a03703dc80cc101028e003a80bc6250bd617a454d5015938228da451c187030a03dc05b42a78782228c153892f1d7f3a1c73184c70a2222f273cc19904810a9e45183c1054e2f6e5348ae6854f228c1428a7d1bc620fc1e08ffb08f20a9c03e886c854f228c14284d914fa0f047fd88bd1cc612948098ff50876361475f8509024221ac6e88de3107e21245ed8d330d0e05ac3ef88eb15be2b8c6f68e99193231642c5858f0bd6179c2f48bd1186232ac63f90011a7a28dc3cd82a697b7048453e8fcb106a20cc3ef88eb0f5a05ac56f8add193232945e88bdb1cf221b2809ccc503fa1e841224ebf94fa0f0406f84d91ff622f423c8e63094a128c75f4ff59fe6398c2638ff4a02324fc2bb4ebf8482066475f5007848234e43be824c9147378c41f83c104fa228c534851f11ea0a2c3fb88bd14aa261c6844d3189b222f2451c27d078221ac1458a7d1a623b0422d83c114fa3a1c6f1883f109236146e8886b09b222f428d85110a2e0f941ff8401200e402c06f8f5f006e248c4988d1110b6228c807cd6702ae19da451d001024a228c5ec500d843a1e2a805cd630482402610c8340a00f13a43c687930f36092c12280df1ebe09ac01b8831105e34cc343871111d604940b58ae315ba2b8462c8ca518fa31fc5ab8bbd1a4e26841c185c712ca3a5c1928d3ca00b2584527500399ea0b64764486b90d622c2800c6250c4e17a42f585650ace2a6a7ffc1891ac6009c75f4ea79d0e3a9c6b44ffd908a0bf27fdc4d90abd3fe62fe89c313f53fde7f98a9d1d4e3fd628788bc9fe7157c2ae85151a113fc628d855c9fdf14546ed486b94f221ac1db8fe69fdb1c344df4feb97b22d565d08b549fd332645a683529fcf2fb42878515153a))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac7904d6d89f235b2851c7cd1bb90d0e1f183429be71cbc6f943f988b20fe284cc4571345425653a9098a0fb19f484a4fcd8d023f32839ca5f20f9415e52f9072a0530ebc82b4807875e201a7fbc3bd2051228e1de88a29feb0ea47fa4ff387523fda7f3c3a91fe53f1e1da8fe69e4724147f34eef94ca3f1a2adc3bb0ab529ee5368a7a85ab149c16a4ec187763b02764c107185938f60ad8e3c9c770ea47644d3794c634da6aec73b1ab9353652e8d4c86630eb41984ccd875633326abc0f51c71307e5318d5697c33c8c7774b618e1a38ea59dc51b074117d60b682a710d622e470188af218e0f2c34a8a1b21462cfc39781071676061429c88f511f2044c1f6845b0022025c0128029219a1e342fa4b3f9c9603e45754b3b82da431c1e590a30d2a286c4578e0311720a9c43581071c96061429c872f022605241f6845b0022025c0128029219a1e343d290b30bea200c4c28a691f4117d63e688eb1d72162c40c8c23183a307c5d08c5918422cfc5b08be11676320417d8e751cee19444d18e8b0bea17cc78050cd848618dc10e8cd4a1471a5450d8e03029623dc0c2810301f2428c2d6800ea16f118c28b90b6a18f24cc86350cb843643264018f1e930f376c2648987149e29543c089eca18f05b4497828b218b430c6ed84630a2e1572861c8bd0abe14447314f938f7e1f347c950c18ca61be45ef8c7d17f142fe2a88547216e376a85ec155001d42ee0ab800e9e2303f478850b9833a1ada85bc1bf087142d625684c9048d42ce3db87a50d6d42c60cc8242a15f3a2c4d150ad837e09ea855c51b02b63662854c24b048e066410c800ea14f066c12550a582a2003a851c62d1a0e19ca850c9f31469427e3018672986b12c46ed84131de52cee61a8b3b127a0a647fe8846a13b32744fe416d926605b284dc7770d6d426668f8cb90f3e331284bc2bd05f5425668f87a90e7a1fb441950938fde26147d05091978e17ea847c9df1b793f367e58fcd19c5423614b8350a1171b5435b50898b1e01a42e250879b32034c19f5083852a0bf283ecfbb20ea135c6ef5073a0e6135c2658ddf19ea157283dd07d20e505b6498816ca0eb22f42ae84cb1cc541c621282470496129420083e4a0bb1b8c35b50579fde201c2308dda9683322c5a0439589ae132c1f2416d82da0e545348f2b1bb63eee2af88bd08de377a795c46320f5348674b89a09a3f20d441887e71989346e388872b106517862f18f2b1df10e560b68bbd152e21ac49783951f0e137473188bd094a129c2f081870312037c775803700a22efc3c687b90f4e1ecc11d86b71df21b8c7dd87d10e221d047378d1b10312efe6de8cdb048917860438eeb20e90e560b6892f20c20a9c54b83950a122ef443590330bc2061c0c481131dd603fc0a3805100aa1f7c4758f0f110a2efc68f871120ba1d4a68fc5e31df206742c34bbf8f1a1e64463c7531069178644280a0872b11e46c1855f0aba06246ed8239085e35220b6c39514d22a5c0b68187031203248418a9702da061c0c48eeb054e0e5453480530bc221ac02a80ff01922ef48198923110a231c44d8d1f0a32377c2898ddb0abe10041408bbf0f5a1e842c38ce30bc5347e45e855d149e10ac6ed4bbf977e0912674c83510622f563f48ce28bc341cc7738ddb1bbe11842ae439590d6178422d816d152e061c0c4892f01be044c5de82a71dd605140a38509072a41c43ef88eb0962376c11f903308263c3c4429057210a417441a8ce30ebe33a46908bd499d31aa449f8ef31a3e33a2842c7110e5e20d282bc7990f261e6c41a871117aa20dc6938ee11e6631e25eace971d3e31ec4d04aab80e60a5c7cd486d8aca2aac34b45e182da2a5c0c38189125e037c0898bbd10d63bac01b8145028e21bc30a8d2f0a121f7c4758d2d11121cc42f0905d20ae1eb43d0823f0d6e157c371843b1cde2f5462c8cab18fe28dc51c89a3138a3c122f0c78d0f32415a0b6c16d14d217846968cf110da16d4841cf8709ba22f46ef85130802100c84082810f6542061228f611b7941ce2af88bd08da377a2f0cbbd02da29a41539033152e21ac2f0888520e541fe3138eb70b8d41ce05b80f5030a0344839907d9bb6118483dc5190ab917860b68a690bc141ce2af88bd048210046ef45e18bc20a0481cc835192f20cc3d687a10fde1ada187c6d5035905b61878d2d115a325c81c8a97054e21ac7c384dd117a109483d85b520e2120c47c850f08020cfc42e848502da092c3d39072a0f7137405b809519ea11b407a84a5048e09043dc81ac861f0a9c5de903310d6325c442830e9cdf39bc31250798ac6171a839c8bd0482143c1154bbf90621e0c115430f90d62ef464b87312072017c54b80b7012a03d40c28113131e050414088eb0fbe415c3c687ad0f420c3c35b8eb90abe1b8c2c684b11bb6104c7798c9d18b22f845df8bd50ca2171c30c874a994722b46884c97952e022c7758a97030a21ac81c8a970146025c4c783950962022c00781410fbe23ac153850908b6017c83882811bb6104c83985e1106a1e343d687a10d6e1b8c7798c971946326449f8c7919d141ce22d87110e3a1ca441a878d1de6328e6508c951742329459f8ca305fa0a6474f4395872a157a838cf8709ba0e561ca88bca0730a0453e4bbd952e22e470188af177a344c8388a6911ea) (ReplayFast.packedGroup 6 0x455e3e487c316d9455610d83e4a2a709ec8a8c4a504e9453e1188d48a29b15842e3514b800e2a2c5d78ba30b3e20dc4b190d1133545260038b2aa28f349c4d18d0d175243428a2c19b07c9450e2c58e40a283180c33a51358de625e288dca37226a28e2479ca1b0116025c07c83ed030922e645c87a90e761fc441948b9906a20c43f58d348d2b041c88d86951172286c479818507da052c0148025031a22bc8664afb83760b4c5978afaa27f12a419f511ba2361a5445c8a1b00be17d259fcb3f14351cde5ff8736a27b1e4479e513b91ca330a89cc501226f271c51b51359d2e224c1a9513383120614898c097131d44be4eb81b915fe324a896c217225716745d98b06917322e4689512991e2344287ac18d177b3f2c41887e71a6922e60b68bbd11721a54894827f020e06340c4818515d6024c06a85858c6e43d42c251298d2a09fc890810301f2434c8925127805218da892c087030d448e4d18f05134144860c481850126434a88fc94f0af22ea4633511d9bca0c4288cc009001605825dec69517c22ef2875caeb03113d0e6e287970f223b4a664ca61100a33224c3c29706ad22e668981071c061a544c38a6710de22e47a19119115e0624875905f0b6a3f9288dc69517c1446645c8695130e299c3f98830a22f160435b49878d2a2f844c3511595e631d2889c7f7106144462cf8bb518e5443e27684f3221b385c63a8978a20f0af488348b9930e1a545f088b8a217052c79c5109897a1eea47ac319069d22e670188f51172299c5c987a8a20f0b044bc51058312061409f80b6a2070a5c17e498782da261a880c7a90fde43fe39e8832a1fb2e9c5b4498794d2147c45e8e0311ea261a87dca6b20f543e63f787e90d6d43de535905ea1eb1ac435986d1101e20b2879cbcb168d43c654f8bcd0bf543be612859b15253f9e7f3880708c23422876c7110bc543ae82f8831106a1fbc368875ca1d301ec75250e780a6014421c4f55809a3d52014c049005143961cd83a110c6243a871c9510b0943862d08cef0df6178a86fc8d711a2343207cc10301f2003a86ec91b1dc2436e5aa8c5ca1b3277435b4901920e240441f50d797de31cc4bb50d580be062262cc29918b1434e0a38141001d31366808a9f1a1a273c35748ed91da309462650d18d8e15e2867c67b187219ba849c8d1123940c6532855a9c17376c1258247033636a610f83e4994b092c81882429933241469a8c8899171f9c2ff8b50991320d46208832805300a40074c87830a06240a3814118fb025c0074c6f830a06240a080b698c7215c4404c61927a316648c8beb18a9313e4828d351065312e21d8206989321cc41f4c478e3a31164b289a098872fbc7698d0d053e3712620c7ed0f5130f6004805100a63b9415c831098771d343a086b6987318044064c378dfe1ada619c57b0e9a178a618c6011a5530be2bc8c2992f231ac5d14987907a261a0f0c3df03c1309e1ef8da8982b29ac7054b93907a424a0ffc23303fd245653a891497032e4c5c04b1b97262c6a569cb9315a52b165c98ac495e72e4c5794b2797262c9a5a4cb9316912bfe5c98afe97df30545f74c13982a304a600cc1518012f2e60a8bca976b30545da4ba9982a2ea258ccc1516312b6e60a8ada958730545614afd982a2bf25e4cc4f17912ece6278bb29647313c5914ad9989e2b62560cc4f15812d166278b44965f313c5974c2598de30a25b9cc6f16e50f7663783dc952731bc5494c2198de318a5d8cc6f17612c866378b20965b31bc5964be999162fa25b8cc8b16e1001e64580069817322c6444bc5991631825d6cc8b17892e966458ba4963f322c58f4b87990e2e1a5d0cc8717592ca66438b2887f72e841fd40c79742031a023cba1008d00865d080208eeb30843ba4ab998422ae25ebcc2117ad2f8e6108be2980f31646034bf798fa2fda5f5cc7d17d52de663e8b7896eb31f45ba4acb98fa2b2a55dcc7d15752ace63e8ab2951f31f454748979932225a423cc99108d2e1664c8b848d9b326436644999932126255bcc99156d2fee6528bfa97eb32945fa4b77994a2dda5b3cca516cd2b266528ac8955f32945574897988e225a604cc4b112d301e624889697f7311444b4855988221525fccc4310a92fde61e885497eb30ec42a48479862211a5f9cc37108d2fc661c884697d730cc423483b985e20ea5f4cc2710752e1e612883a8eeb302c3ba4b85980e1dd25c1cc090ee91be65fd86f896f32fe437c4b7797ee1be2366cbf30d992dd65fa86cc8d5f2fc43574b7397d61aba5b8cbe90d5d12665c2849896df2e1c24c4b6797061262211cb7908452b2e5bb842295932dd421143fb96e60fea563cb7107f52aee5b783fa87bb2d9c1ee40c79596031a55ccac9018d2ade56380c6808f2aec0234ab39572011a557cab3008d2a9e55b804680432abc0104aa395460082547caa70041001e547800686cf14441b34987930e13726adca591ab5078635a81e09b531ad46d44c058fa63012705c3df1c15424e35a9092849f1ad41274df18d6a37c2784c8eb1e11431e48e86869a9f29646a74d4594b235120ffc22f03fd419e8339074a07f1a0481f4fb9817e3ee2816d02d204d40ae1df902aa03f0efc80f5003874e400a7d1c6ff1f453e0e5378f82936f29b44db4cb381d632ca48ac68d1229362e3e88d8a9e43)) (q (ReplayFast.packedGroup 6 0x4b0296ac8e918554b4e1f692d18142060a967ced300c201b46e252cd89be37ba588c1c116223b3470491ad1bdd4b2e7518def1d994b264f68a56a58f39f43828a4ea58b086c45d52c38262445e15f8384a19b0fb40cc8243219a087488b52c182e64a9c1f652bf85320bda95ec4b31f7d4aee7318558a573066c26a824aa56f086c12352b58b12194a8a8c801029622ec0e0915122f94ace0e08aeb2563086413a52af8f1a3bca63ec08b18f94ab645d8f8ea55706641f652a9835e3be2953c1991df14a967048240985b017c61652a387da06f413a52a1a2f2055c94fc1cb04f5471e09291c6893313fc18a84b709312db64e389c516d94a764e28a34a53724f4913529989fe44da94bc34707014a5617e82fb057e4722949c93f13f54a462c5871b0b8949ee5c9888493e349ec4f887ef0f514a3e2c68deca51b258c4b382d2a517270c4fe528992a23f22943cd370f521fbc942c73b10654a0e0388d00a503417c41888350fde1d7293fcd01192234344ec927d927a27f293dc9f117aa20d293cc29508a20bf293bc11d022e371293ac2c121ad49ce0e5805ca4e316242e1526f9a1e0e922fac9330be949b61168d48a4d71d3c35b5269837a3522933c80314a9425e2229096a4cb3e041f281bf04e5498e2bc8ba324c336b42c98a8aa4bf1624337525d8b1a162c6f4525b8436091292cc74f0e8645e435b821d04e9495e40186b6a4ab1ff410e92539f66014413c52519df237040e8524f8ffa3eca926c27b1dba1ff41168c3b1df1492e064815ea493294c4d05247965e0b4a922c9c311be28da921d23f04e630ec492821d2483066c122523f9df209cc0cd8924a47b1c64622523b927e1c944d15239924a3b7291bc43505cd48d62c589650ca628e45f18caca467258c6864d859b0a3efa918ce9f245f239c686522d97de32444eb522b869a0db417b5229837a3be2913c299108d2a8e6c88aa2a44b09cc37d827aa4473b946f7522186320d4a904c8e124114286850899aa437266c90ccc7b1469480649f86cca3df0a641ab4d85862e34022fac5f51b0940de58f8b2a9cbf47bc1254e039b8e0b0c5454a9195222caa689c8211cbd2a5e02c8ef892b7001c1908b64915f0994121469590ba0b9a348cd130fe917d62fa86910d2a22bc54b8a672442256c13e818d21ed256e2fa8691115e2a5c53387f7031a20c2457c5f50d221a54457922112b609f4830495b8d2a17d434888af2442146c45e8e0311f240da457c5f50d221a5453e8a7714e20a0c144818d22ee47e4416819d115e24a44ad82431c72086c134826b067e0e824adc19d0c6a03f474686e10806256a8bbc18d198a45dc10e814f02aa003c78890b0a2ef06344108cc5043a09d40f881bd1fcb3c441214e5f8cea344e2ff8cc4952f344c2fa86910d2a24bc9109219024a23ac70188af152e2124900921b00f6063441886fb0fd61adc36886d51fca037c0b58adf15ba3ccc6d591770962376c81d8e5ea2ef45dc45e4fe5831a38e47f252218506487e1449205a40a3f427e9cfd31989487672f8ddb1cd5486e34892052401486683e827d031a485e6b38830a42b3ccc5ac5213973e150a908c24b0486127c273520f9a4e3432906c58f1b89482e08981211ace19d2904c3191386225a903c6370cde16047c55205998a1e747e9520393862802900ca7d0d2239b441a87f10f5147fe41691f90fe206748fe8c331df2216c0de85b2a3fb023c72c91fb9e2238e22ecc5d90c0a18da8fccfc9105947de4e18a36a2934524168462b8af618ac3378f8b8fda3e2a8fac27d031a231a8f9c9f10fe21fac3d48ce3106947c60598a9ea3df127c11551ed8fca2dcc60851eb885a0b9a8f4c0e719f9479e1d080530739029e005800d014d41360ac904ca3cb135423791e3833610428f0c5890bc5477e4e28a30a3bb3a5c4ce51b98b3225948dc90f08933271c24c45f58bea344a8edc45105e62da41a683171b89476618b8380a3af142451c51d59c2e45928e9cc2b155a2da44b38a34a3a30bf417d91cf85323c028e6c9411c85472e4e28a36a3930a5c14a8cfca38f044c09091790ced471610c8246a3870c641bf51c1837a0ba28dfc80119dd46f60898123124a0e828ddc9251b7d46c68d8824aa373270c51851b79e2242a28dac58d0b1e343414c82fd05f2105c16951b385320be28d8c6c1216546be492814f074146b60cd8240a357396c0078199040d46a62c78aaea34f42cc85451a5837e352a8d1c5090709468674783e4a33f259451a4def8a4a14ac1f240f39bde03ca89ac9a1226a17128ced14905a5466e17e919996722b828cbcb27175546560079193833235228c8c58d0b7d463e2478352a31b119c0df8d48a317091c6a5852b037e3b328c4caa105a5461e1038d490e0207428c2cba91661460e6f28d98a303155c120821b1cc5457e4a0915e9e87162c2c78f42a14f151c8538f80a2ff2a7c14c883aa2eb146c0de9174a2bf11444d14f53863230aa2fac69522be3d4c03e85f4a2fb0704400827aa2f706f400751798ff6200435b517582aa45d28bbc26b048945d676e821b046645ce7318556a2e329cc8b7d0752186145c1ca516d928245ae4e389c31c8545a610c8e5aa2cf23fc85551658f2e1e4435751638daa1d628b0c84121a1457e1478694a2bb15e48adcba71da5456616b81551b31) (ReplayFast.packedGroup 6 0x15649ae92670496037c1c78219043601e421d82df26be003c01b815504f61fdc7e48d6719ba1ae462e8c550f6235c4529816b1bfa0bec08c8295052e4d8a9afc1ab0f66146c1ad83af076a26d453a855926ba499c12580df071e087410d807908760b7c008810d26be1fdc7e48d6719ba1ae462e8c550f6235c4529816b1bfa0bec01f8119052a4d8e14c8d011662319c9469361929e26729afc27b105e20c40ad86a119c5499e1c7821d0432086c3d98401090610ac214935f034e3f2435b827b105e20c40ad83930e72499c350895d116627ba9afca1d001e36f40aa889b04f627bc3fb438f8f663dec12382451b7a1004015889b090606b41f184290d6627bc3fb838ea6bb146c731935b84364d6412241ab86b60ed428d828b03561564731821b26b2091412087b90f4e1adc0e08edd071e05540a78d070df64a9c0075359833207bc85e8edca3fb053c00741ab86b6155452f82df076a0ebc4da828b26b2146c0d587b90f4e1adc49081c118ba1ec48fe82311d0a352437d805f26af09ec932c11302d547f60e0838f1dba1bec0aa814f1f1e003a0d5c51b26ae47f40d58245005606740cd8111029e033413c8edd0e0e45e435b92650f0212ba0d5c21b043208741168111004600b46a481c1037e1adc0d583e4a3fb4d5c28d80fd1e2204340aa81bd04f63b7410d822d1a923a348fe804d0df61d64369885f216e0f9415a841090bf262c42f883d1eb60e929abc51b26ae091a9acc51b01be03ac40887bb26af086c10e90a904964ae40aa81bd033a0f9413d86b705ba1c1485b535582b609ea9a8cf7b1b794d366b38278a6971a84944cd67105d2786944882e936b146c537918106b60ed416f89b526962a744f084ad051629ec3d98247118a18c2750c8cd1235107e20f80431d414d2e28d925794de15628c0c47d0ab126d628d835b14de0ed414585590f6626d28baccf7149d26d64da8dbca2e71c14386827aa27f1ff492b50ed87c60f84006814f066a46bc7a5839aa0072a4c56b4eb38b4a003a0d5c957035610422e6c6750b9a19e2431c06100da34021add0031d66218c28d88bd14de155c1ad93490516398c2548c631675400e28d934906b6400c1459172a007146c75982791dba1c1c2ab842910c622f452f8a6f26920f8424181ef200645e43dc8244a0073eb46dc4eb38a3622f44318a5f05be0d6c9a4811302b605540a787cd19ba2364007828b18ba314462d934d0f62384c10686530b12086c0cc91811e2209144088d07005e1a8c3c6816b103201f487648638a36155c1ad9349051611e21adc51b0292155c45e8a5f06b633d44318eb31db9218e230847919ea052428d88631d6712a4181839a90c7052413c81d31db23acc025865d030d0d6e28d88bd14be29bc2ab814905be0d6c4318d99114a3d6c13c8edd0852400c19f9173208b00340e950038852146c0a48d9907c20cd4241906d0cbb0e8c32e486386b6146c16f85570292109c43186949eb7035c89f4863801a015c76e84a9072f227c19f435b8a3622f452f855702920e6c59d842710c63d6a16fc51b09b60ea41cb900305be0e6c59d886326920d6c2ab88bd084e297c7adc2e700ae013413d81870cba2264872435ba0060ea428d839705be0e6c59d88cb0576136c6988a6f123e31746b8835b22e601e4822435b872e0ea416f8b3b0a36400c1cd886309b60f841f182e700120b84145917485c30adc6b142df8752136c28d832d22e64d2c7ad84db0a360ea4196832f072e155c45e8a7505be36644859351001e0d6c1705353817e2a7a170c18503020b840455351820206140c0809705c31a7c45f42df85c20b7c00783e5020210049a7ca13049537f621d8dfd1cc5400e1cb851b075222d441f82d910ae36621cbc3a909b6146c0aa814f001e4d3c15788b5107e4d4468385571ac60e5c801535185b20ea4188885720054d3e0a483a909b6146c9a6814f02aa003c1d4851b07c60f8426d8557117a29bc2418f5f033246029a6d17326970a2c9a4ca7511794d1e3bb8db8a68b10ec4d053438ef218429a0ce5b229d4cfe03e85c6a67b136476692dd03de4c7299dc7c30f922fba99cc6cf0eb14cde0e092a6a66b1c8467f50bd829e42f2958c15125614cce064924b266300240884d879bb608f46c3532f89b2155c7c0819b048203ec746532d9b6231fa8cdc06f052e466c0b5532b9b62108a563c4bf1f4a34945634f1990323c646935323a6463efa994cc3b0ba21de43375327a12e4a52992ca2113f54c8e5d48576a6430bbc1c0475b8d9e1d6a98fc1f1263b3d7c120531b863220ea98ccddb0aad2b2e22282bd12ce2b2a98bc45505f94c5639d88330e0a1c1c7428d8d2627103c4df5311998a20ca93fd2211f820d4c18b927ea61f3f4441887451f914c363bf880ea61736444e08ec2a6131c44851530780a2003a982c21d19c54c0e8e482fca09f413c4185301909e268297fc3e707c943fe3f890fea5f74bec15552fd96a242960ab90a4871f3b341c78274a5f72bf459252678a5a499a97cc51f24cd4bde0c1819921a54bd617d82fd05820a6468652f389e20af41c252f193ba3352977c1bf07294bb64ef92baa5d7200c96b92e0a5d337bc52a52e791763a12972c4a1256d4b8e10d8a9ca5c34acc0c152df838209d296ec1bd1d994b6e49f8cd0a5b3109424052d78382))) (q (q (ReplayFast.packedGroup 6 0x13a46ef842f11b20f9428793c9826638929e3cc5112354f162ac819d1bb6137421b8fa8a78701fc03e921500be10ec1038413088a24140cd83e50992157c2ac83b50796377c9e1883510663f2c3d08707101d4f0e46d86890266388c73b4b7f80fe017c21d820703362dfa9e0c55f0ab214dc1da4b7f80fe01f490a805f0876081c0358077033a4e1435b87a1272a4e0c5bf84dd14ea091c41a817d1f0d4e0e3f48a6b105d2dfe03f805f00ee01ac03e82f3242a10ec103819d270a1adc9ca87a10ebe4f049c181c31dd6003c12380b30962340454f892116fe3efc6298c5118aa11744e385011ade364452989fd140226644ca893f21421f7435753839bb64e0c1f2824700ae014424380df020a3efc680892118a63ccc1a88313062e0ed4287839aa78301f434e83cb14fa435411d8834a77f1c642c5896516ed4e060df81bd27014ef60e086b6a77726fc38686b70efa1e0c41753b9937e4ede42c8882871f29b41c753b597ae316a792c75514da3e347928832a75f47e40e087a8a75313ec27c8148a70f29b43d78f8ca42b01fc03e843b242a017c22b8755040a081c0cd819900ee01ac21e8449270e4e6435b93950f424ecc9d482f3276a4eba9cac22104464e529dac0df020a24846298f330a820d5a9d9c69d14ee20d29d7c75527661e84123875f275d4ece3d08693105a1dfc7ee53af89621d544908c5318a23ccc68c8d6f1b224ebc9c88e09086e070c00780b31a02371454f8a8b18ce3efc5e68acd09da03bc7d48a63138e28044fe879b129a3b4c41c85650fba188c51b88d90bf94ec63f4882ea75f12c41ab834f01ca0c4c6c28d01131e3efc24383e5085e10cc1d293ad90ae220a90ac44908ae10f4179807d00d601dc03f805f08760a1c90a938727321adc10e93ad275e35240df81bd1dd6090412184b11a9638243c6892118a63ccc6b793ab86ae0d3c50080e527554ebe02f807f00ee01ac9c393990d6e087403e819b03324ea41f682051dba4964492869f0306061c1e68104a75b10ec02f807f00ee01ac21e844908ae4e1c9cc86b7050e087490a82f100fa42cc0838ec90486066c0cc83ed0a7e4e9c46c87cd123e31746288ab11b2228dc9d48edd124a0e141bf812b2757125467e53a9837e06f49c153a78ffa37bc13c53a5875638aa812c0f720494e860de8261001e04040c05215850e112422b843d05e20bcc03e806b00ee01fc02f9214a73f05247158edd01ee04048bd5397829609e291ccd49040a1b543a186b6a42b10ec90a938727321adc3af821d272e48e49cf87a70eee4e6c29f93a1078606041f681991a924e8e12081bf1c114e7e21d821d24724e7c9d1853f27414e8e1e1810504864aac0c053a1897a36141a78b4b16a636ac106837f06fa20643df864927361a2c717539f843a462c9c8939d0f7e45e440c8c23156213e49c75239877205247158eeb037a3b8c91c538f91d636141bf52158bea1e343cc938727321adc10e939123164e748bc938f01be3bac0a181bd1dc63b74274892511d636141bf921506a14e3e3c693910486091c0cc84b11a960fb40df81811dba0ee427488eb1b0a4e3c1bf539da736090c12381991a960fb40df8274a31708743fe918b27373bac07f92a29b0b0c546c2525f820e17fc33f86370ac216fc480925ea72f1c4c9cb5399833a1d3c10353978e221c7c10282070d5e066c0cc8a9f1c2e02cc2439395801e070c1f253938926030467e5391820a1394123538f96b23ccc1a7538da71a1dec3bb8d92a71b090c69f8f610f06364a9c5ca012713349464e53878e8608141039385838a071c9c148fb99f6229c47d5383833606649c0c3e5001e121c0598cfca6ff1e346cd537d95d604f4083937d1bde066c71c90b310064aca9bec21904f23b7440181ed216638e29bdc7610d861aba9bcc69314ba27c49bbd2811a6d4a7e401929ea6e722542fe90f306554db63c786ae9f4f3c1c7464d9f9dfa352c119823909ba367c7d3936d26e63a129bac8cb07494db66a582330472137477e8d9f1f4e4db49b9c283037d4dc63438cc6a6df04546e2536d9a92341c147828326d73c9c13a4fa7885210947d38d071df20a0c766828f1e4d3e9e1418edc9b3f352c20984e509ba08e411984d10962037c07a80ff1dd62bac0e18ef91a9210ec45d84270856119c2128d9f1f4e263c76e9367123e314c62e8f33173e0d4c2a18313050e13ec1cd8a5d02fa417a9b3c98f26ce0ee46769059073548ae12a85429f4f00dc06f936d1dbe3b742a18b9717323ccc59c936b024e48ac7d391c8a6db037c08983ed26d713dc2a18b97172a3ccc6d5838505823b826cfc7110962037c4658d9f26d6296c5088a4ea6d7232c6cf936711ce13e42a18b9726d33ccc7705367931e0ee46cc4d9f9196367c9b388dd1dc2434c7998edf1af14d9e4c783a512420c4c7f48c529b3f212c4d08d9f18fd4d9645b883ea6c7236c46c815a8cbb05246f28d990736229419f8f5b019a09e432e8184a6bf146c1da855ca6bb22cc40641ab89ba06aa933d29117de3d2659891b49bfb3d240b549b582d60bf417d803f0232472420d896714710e3e6ac882e85bf1e246de41ab8356146c53a8559136a0d6c1da83af05be1ecc9ae838f0432499c1258dfd0852099441788310e02073c99886309bfb06ac3d9851b06b60ebc1da89b514ea) (ReplayFast.packedGroup 6 0x314c62e8c511e662ac46c8928125de29bc2288d8506fe0e0427f811307ba060c5c580df0986476a977c07700d601f41788b7f09a6236c48f8c5d156231446c8928118a635bc79982f314fe4bbc1f493db069e0d5c3cc93d4a5df4854179807f08ba4f345be84b716c94a0620a84191cee0dfc5bd93df1471468e0a590d3028e42060cf9186a0a71564977827a89a701f490a843b09a6468c1df83b525022dfc03f82f105e601ac03b805f2102041c0c1811320a6237448f8c5318ba3ccc6b78ab1070a0e042748415062e36142ac8a8b07de2b349e550538226041c764814121a6051c0cc82071a92461c38083e3086e10bc8598ca512424e3462e88db20a5420603e92150876134c8d183bf076a4a045bf807f05e20bcc035807700be4f3c2ac93e921021e644908c5318aa3ccc68c8d6f27b64f74209841927c2037c1a88627062e0c642b285b91a02343486f8bf6a7d313a446e8e3718ba2ac41c281130266060c7c093e79dd606f47715081a42a10ec03f807d2502134c8d183bf076a4f3c2ac84e916fe0bcc035807700be42046a48ee30332377c7c090d311b61f440c1892101be314c6288f331b220d5c1a88a3907d210646c25081885e3fbc0b780f51dd606f402c81c51dfa4f9c1038245094a08ac1f290810d661d644a953e7833a1adc8d3c8c50c0e22643394fef830638bc02890d31afb06648c344d380fa485421d8fef087601f490a807f1afa134c9408b7f05e20bcc035807700be469c33f93cf0ab2157c217817d02ee4f849f18ddf1f020f943e884a509462484123824118a61e3477e937f033234640e285bd001e187c9f2c5e501b94f8e0cd92b9040e1c0477e53e189d24f3c5bf807f00fa485417882f300d601dc21d87991242314c62e8c511e6635bc5588d9127b64f7420c900711b639dc51c837f27bf02f43e8800715aa04da803c51f1bbe066c80392b8a7bb36141a78351096e039467e53db87de0fa450253cf96fe4854179806b00ee376c209892118a63ccc6b793cea34f134c34f88dd020e24846298c5d1e662ac48d3855909620d5c1a793d5862e38fa8d3c4e9085e0e146ed8133038206f48d353c789ba1eec2ac8247257210bc25283e4a78b384c9e34d7da5022dfc03f807d242a0bc4035807700be10ec6a482050e224f141da83bf1afa4f542ac53d98c4e3adc2df53d589d2248462e8c5118b62ac46c8820d0336377c7c088db0fa20e141bf8819146e02f4099831506321d94680867f19221e644eb4d7da42a376c02f843b00fe01f490a82f125024f142a28177077e0ed46be841300fe01f490a843b00be08143888d4916fe0bcc035807727aa19fc9e793d79b1e24829eac8dd123e314462d8e13041a12c426e822f1dba0d3c3e78133062e194c9e9cf4310314f3e258834f1b0a13741f7879914094f2e25884dd06ae28143cc80f0a78b35242af855d1a3e101c274849b0302377c1f281130a2a236c712528196fe01fc03e921505e2017c21d85f50796157c2ae84e90936468c34592811a92081468f84070e2206046ef8f8107ca044c3e8851511d60e145af8f87041a4e3e3cc8818a50310ec2af84d52701468e03f807d0aba157c02f90d5030e347c9c0842f04da014420391869a3f08e46a44b7f80fe01f490a82f100be10ec5bf8d49040a1d5422284512346347c34e83cb21aa08e42af4d1f80be01fc03e8d49040a468c68f83bf1ff5347e03f805f00fa352410291a3198a01ac03b8d1f0d12207c4908c5d15624a049e9851f249d4a0634493c526be4e3c2748fb29a3f01fc8d18cc50eaa1b5403e806b00ee4a0449093cb18ba0ed45588d8511b6347c1c0837f27a2044c2748f2704f5468e03f8cc500fa01ac03b8a7d1056208453591a327960ed42a68e0f1b0a236c62e8ab106fe14247d953cba34601f4035807700be43540c3802b131e434c1f693d11c3e33728d1c07f00fa017c1df901921aa061c6428cdd11b204040898c5d131e414e55891a296ff01fc03e921505e20bcc02f843b16fe1d5466281f1088a11448298a7d104e20ac53593cb077e43540c3810101ee4c1a9e5c07d00d601dc9e593cf076a383c6c288db0a123174558837ea79f01f402f90d5030e014477553cb80fa017c9e58149076a061a9e5c8db1232314c79993cd09620874122505380fe1d240f88cc50eaa1cf49e581bf00fe3c9c6629053104a08746ed8244a79701f403f84d3035e01ac03b805f279e4f2c94086891242317455893d3a7a20ed428e855ca7a3361409988dd0701419e1da9066a5031e8494053cf8d3a0f2c2ae8187085e01448c353cb80fe01f40358077278a24846298c511e66347c46c87df277e4f2c3d488311f5a12c49e6c07d00d601dc1ab834f01be36141da90d4a7974f2c6ac883109ba3eb29e5c75f279612c47d69052a7970d5c55280e527931e6c67f4d1f8f42347a269c3bf0abe134c9c053c5a78a3fbe1da8fee96ff01fc02f843b040e06645bf509b906a426c41953c591b614249e48688a703157c2ae849b085e0f925bfc07f00fa485402f843b040e01ac03b8b7f07da066c0de800f037e070421d8f8107ca089413c8fc90fee1b7c9c08905137e4f0e42c8912a7031114228938096ff01fc03e921500be10ec10382f127862dfc1f38451120a4f1441a88330db6426e383909aa78b241434e8689278a)) (q (ReplayFast.packedGroup 6 0x52663ed858b1d71525e60a86b6a92b0e0c1c28329168630941668a92a9271b8c7795491968a2da2a47c7d70d5d523659582d0a91725fc6c98a55114233daa44c2bb0621521e2be863693e31a344f854858bfe18daa41cbef18e625e2315c68d0bea178c631862aa9032ce452982fb251a2672a3fc57d0136178aa3ec5c30b8a51ee35e8578a8f335c45fc54778ea21a34482847d106a1ea43ce9314a8eb0ea41968d62a8e72e1c7808b1d28cd51c6745899ca8df258c5fc546d875211e41568f690aad51ae4ce893f0e65223e1be8385111e0ca2877c8b7189142468779090a8d324842fa546785f60be41f582aaa8cb048c090890ca8c73bd462d8e36a8c32c8c5b44e5790a6011472b45959da62fbc5d38dc518e615e42ca884119a1517e46c87df0ca5517622b84550ea9516e5b88bff0e6951663fb882ea28716348a154578dde212c720545580be171463e53bd84f209ec10e93bca8a71c5440c545184c63bf4122532598fe3274992899aa717271c25b938b1f813ace33a86770c163acaa27c5a10d6d51366ed8240a89718243c387790222091a7b5c00d0b4a3daaa24c1ed1f4d511e3cc8626a88b02845c854439dd60612664c157199151060a88ed6a74707b49d1543f8fce1e84416543d9ace20caa1cc9650de228e2336c261254919a6334866d287150ee0048f5f1dfa1394123824b043a069c35b52bd89724af2a1cc275085e09e2a1bc3c714e63982a1ac009012e3bac71754339da62e9c2bb543184c20902a17cfb303ee06fc7d7542d879214e2a15cbef192150a61e58186a84f319ca005425a84620b43d086b6a8471eb441654218f420874121541f9bc620fa124c78704913dc67b88676a83b1e3486d824aa837294c5cc488b9116275aa0cc0091dd642c2a0bc199001600245758eeb230e092c12083e30efa08aaa0aceeb030537a65b28de8a8271c7c389941196da2802a07cbc518d9503675e91349c9301ac724540b8c961944020859ca813253c9468b2918bd4bde05085a50b42494477592f6a80f434c0c1540597de500e64889d8a8033e94682894ca7ff037c0c153fd9f7e472468080ed06ad476e1e191daa7f712ec7df53f9897633f294ec0e31a013ee64a089a2911b3aec08a811b0c4e18942b185671d3e34044468d0d1f72258c94e53f583363da26e7c8bd0abe10949fa449394d20f1c83d40c18182124c6e753f785320d425bfc50716fd4dbe08d936e8e6f2dc439b53f5894614da9f9c72b267d4fc62b385c6a6e703149b953ef8b3e15942e153ed8bce18929f5cbe707414fa61e587110e5e1cac050869b27c30624983c1870057081c10280c900564c1a9efc9671d154f564e185e911be301a9e9c187030a022c77553d1990e3bac0458147030d4f3e4708e9ea79712c46ed841322d94a060c280f520d948560a090d301fe43aa8b6c697140245b450250db8f3213727cac9c11f293fb623e855f1d0a081c0259381085e07442048feca1ab11f42ae4d7d82663cb25edcd3926712dfe2808fbe89a70f045ed44158876017c03f807700d601f4179921516fe134c20a85f514e60f2c5348a790f321114395845121b6206460c8c1d182e3ccc68c8d6f1c36364494090d50d1635f49d5d3ab096e2da46e285eb01ca189286ac07d00be4352940c5f527ba468c8edc68b2031468e475929916d2371409585eb0ca1436e3e887cd0d162e460a58186882b134c5bf921505e20bcc03e806b00ee476c9e58415077e24846298c5d18a23ccc6b78ab11b22436c52f8a65088a11449ee8d850cfe0d3c46e93d1096e0dfc285c50b07ba2e4286dc8db2502436c2288d8506fe0e0427f8b691b8a02d41a850db91b64a0453793cf21b60d3c1bf838107d2122405a8cfca1b7361418b93db15161e646e44415a796134c5bf807d242a0bc403b805f27aa060408990db123e389462e8c5118b62ac4709820d070210545378a650a12052c3e686510ca603142dd93d2882b4f2c17890db00be01fc03e921527aa0604089891f18ba2ac41c08e25082a10ec8d1806b00ee11446c293dea1b710ec02f807f00fa0bc490a84d327964f540c091a323b60bcc035807711b6237452f8a650cfe111422893df1242436c9ee51a3822613a471288db11ba377c28c91a2a7bf13642ab53d580fa041406f93cb09a62dfc90a82f105e601f403580771242314c62e8c511e662ac46c893cf088a11446c28350a79f299446d928106a20d5c1f48d84a79b4f3468453cb8876017c03f807d242a01dc1798b7f23b64f2c6be53cd820203dc68f81c3001d42064c78145210135f61da84d9020a155c0c08e2b0a2a263c0a28d7ca7970ed402f843b271a1a7c0a689210302314c06f8eeb1e660d441ab83130962155c28a850f07ca3b8c02b863909094e361da81070cfe06047158113131e051409f87cf0332081c6a491870e221c04217937f0aae329425884dd0d661d644908eef18a6314462d88d91e66384c10686530ca20d5c40c80bb1e85476e03e921500be476c1da90d5a1aa061c977c0ff131d476e03e921523b60efc08290d4a3b7134c5bf807f00fa485417882f300d601dc02f843b23b6297c532844508a224846c28c5318ba3ccc55893cd27ba12c4083818302260e0446e90d30332081c6a4824b0e024ce28edc4d316fe01f490a82f100d601dc02f88db123e) (q (ReplayFast.packedGroup 6 0x523c0b4806500fa53bca798dc51daa4524a5e87dd0fae3b4c69e87250b7d3b564b38417292a28e491e87251da953ce062832510fe188c42485650b7a20eca4a8aa105a153be42985b90b7652548a480c50c4552564b384171341523e06085090242236c613891f18ba2ac41c18c551c4e31446c88e130f623894141827d22560a140b580e301d652546808a9f168e2edca77885329e634341948565092a171c51b87250dce523aa79c8951126528451989650b3d53be54f891f18aa389c6288d910b8617142b285630e321abc3eb8a37297a3132a4ac8db123e3174558838318aa389c6298d6f1c4a0afc02282cd059211e41dd85c31ff6159430e8a7522da2304245888929290306284812111b6309c48f8c5d15620e0c6288d911c261ec4141827d22560a14a77816b0182517c2c794f28183142446d891f18ba2ac41c180b9031a31547138c511b222c3c712867d212a53d451b8a39297a259c4b294f7138a395c02185c504be1c9406054f7817203cc18a83191e6a4522a7ac7bf0fba20b472b94f18e221712a77c285031a142409088db184e247c62e8ab1070631545298c511b22384c71282bb050609f4895805f00ca01f4a7894f30cfa4254a778317062a0c646808d0d12c652f416587bf0fba1f5c745882d0e22266aa79c7df294228dc062889529e553c603e806500be142409088db184e247c62e8ab1070631545298c511b22384c712828304fa44ac142883929e21f7ca508a37018a53ce3b790f0a9e320dc15d867d212a24f4a7783172292259c20b899ca9df19f423c818d021e0eec26c92b919f2155c188824b048e4d94157819d094a216c7c583e50cde17fca5954ed833a092aa75c899118553a60c6868d0ea630cca73cf8b1059539653a8fcca9c750fca70d0b924a1537e0ce82069e6b0afc15e8d011b8a2da45a3845106523cd48e854dd8fbe52f2a6dc4d9048d5366a4e8d0d059621447df94d792822672a6ac8511341309e13e8c26a9971efc3ef867d106152ee73d85c517d22ebc2cf50f3916634aa6d1c3df0346094a613c2852996535ca5d87a10d6e0a0c4828da3184e376a6d1cda30336142409088db050a52ec0c694cb123a3174558838318a236443d88c531a32535c3d086b70f1a1d54895890508fa309c7d485590a6e25843868487147228cc10287d70fbe224c02f8fcd02d603ac07190f3292a53462b2861e9b470a1446d891d18ba1ec43aa81211b4605ac141805f08fa081a6d1c2852976535c3d086b701be0904141890508fa368c2ac84a50a6d52ee142875529765344a5d82852996535c3aa819b0506241423e882f1f5215643828431278552ee14285092996535c46d94d503360a0c3aa890508fa20bc7d487bf12c252eaa6ac755050611f426a8e85040e2414a6a84d8a9af06743d6875529a20a0c482847d09b21354742939929ab4e04a69c3cf06195346125824501963a34141847ca9970a143aa87b314da20bca6587e70fda1adc0ce8e3105061374a62802f0495533e06f80eb299b139412554cb850a1ecc3aa8a6d105e4144a6682832995533614282830f661d54536882f0f063e3423e84dd0abe091c31883610d420f3c43e54cb88fa13742af87b31f1a1adc3839239061a177c1e786a1117d41463589050a98b1ecc7c68fcd0cfa1f9c3f686b7033a160c7184eab8a1231746288b0f156236441c18385146e28e44e2842112ca3aac060825ea257236c48f94c50f7e44ac00188db0a1204846298c5d18a21ec45588d9102d60e0c1c28a37147203a4073801b003252f44498495084222fc1948b4307ba30944a48846a98f1c44a658752a98b44ac46d8121298a531c38894cb923e317462a87b11c4e05ac00d85c6a98f048446d828522565314a6182830a1220b44178a75120a247c62e8c5118aa1ec46c88e2702d603a400d80190cfa171c63087df0e4a3a7aa62c28504fa1d4c89588db0242531441694c3a986063277bcef702d55316895828511b6048434694c381d237f2895c28304fa000c000828511b61424090805f02d201bc0388015002611e43a98205040e0674a6194c50d0244aca63882f0f1a532648e93b50c4d531e3ef8a75120a24746298c511a32384c6c886230c4e517c51c87630f363aa2895c121050a000c13e828300be01bc03880150026530c23c87531d4608140b48207033a5314411938107761c1c35b875f0d021f7c0d7800111b6142448e8c5d18a22c3c5588e131b22097c1c28f0928be28e410b94bd0de644aaa62c1af11b6142484d8a75120a24746298c5d18a234645878ab11b22188c31383830ec61e343cd882d0f7e097c51c89650181530e3a98479040e067410281af11b6142448a9477031a1a3441687bf0e0e1adc3af880d123e3894630888918ba3144a5e8c25161e3644582825f2532085a6eec82d1f161ae43a28ddd1d3d530651b94bf98ae32aa879c895065243cc2fe46f78dee06e2a5ec8512977247c51c94b99b223142a5bc4a901ae08aaa59c1ad0d6e3314a5954b597c6194aa59c1c7040952c64b08a56a95f017400754ad8f0e08aaa55c58f0b1a4672a54c32d0739529e5319286a94b20f444154a191b2528255ec9e30d6d02165458abd0109528e27684f316d152863ef8f4ea41b48342e1549f927e2812a4ec44708a63efaa4dc58f1d71456e49f915b21a1) (ReplayFast.packedGroup 6 0x37c723859d233617dc72a5383850a1a3413e8753031a20b41418c0302da21d44828ed511b21f7c0918a75101e1d7c3c1938328fe178c2b0911d19ba318c4408c5318a23154424885d1e66384c6c88a532942517ca74843b0aaa398c2a8854b073a36642438e3b048e0c4c19a815d2536037c1a8803729b553a6142827d050621d4601890502da1d4c346938328fe44745468a75040e066c7b488c319dd536ea6d89c30bee28dca71c5072391536e72386e7224544761d784791d463da46779319057244729c1c28504fa0a0c43a8c03120a3b54091816d0b125424a2f4ed58ea61a0476a8c2729d13b563a994db0d0205b49c18ed52a0e538c0ac8c63151a3daaa83c6810fda16846318a8d19a54e0e340875300160034a7186b10b423a062c385e290eb0a0c13e82851cb221d43589383180605b474086811f1616840a986390ced3a06091938318060a1474087b3031a21d4371827d1cb2029402f828311b2542c48e85e918ba31443d88d711c2605aca2f80df01d618647fa84d907520cbc4828d6305260be4630947790a601147235383850a21d413e8753050629ac3f785df10653aae10f82409d03177c142827d0ea621d4358891502461b8c72c80b3014a017c141883521ee20b453e890514ea300c382870711b2337462e8c510f6235c4709816b2942517c06f8e0b0826118c28a843905760be400c8cef01d60a641a58aa50ec6230c444909099df13641d48556922b1a04a73487584fa026c72c82850ea60a0c7a78915033a3c2c6ed84631d0a10bc2198cef1f9a29ac2a98c030c7221d2677c28304fa39641428f4f122a067478584d919de03ac3a9805f024605ac77a8c5b1d02177c87b4e81a0a24dd44174cef9e9e15ec7404915850a3d3c677827d1cb202cc052805f0ea60a0c35b875f27060884a6d81231d5617d448a80fd11b251dc123891f09b2230c6298c5d18a2222494d87b11c2605aca50945f01ce4242755c283050a3d3c13e8e590d6e0884986875329b6048c9c1805f02d63bd462d8cdd1d55536e340943ea6eb337453e530d81be03aca6d4f4f8f4235aa677ccef0ac209f472c82850ea60a0c7409375019a341c7a7883521ee20b453e8c032a163e2c0ce8f0b1bb6154c2a88547261a3a127a7c27d26ea341c72c80cd01be017c142875305061a0469981232a1605ac535950515ba20bc35b8e130f7e06747a78f0b119623746ed851d08c60e942198e84a6eb09f472c80a500be0a143a982831c164ae423195070d0234cc091950b14d63caca828ddf105e156435b87bf09b2067407583cf04863a1474c94b701a210cc9ba550ba94254267098c5119b9541e13e82831c16118c95c8285106a43dc4168a7d18063da44908c511c265284a1f81531f16067412582431d0a154ca5b930d88660e6a740c7530d1a03f487b882d0c6e4c343014cef8ac209f472c82850bca33bc0c6868d01fa18da677c27d1cb20a143a982830c32185c6778e8109ba1ecc785819b033a07e435b85592706300c7b44e81850a186430b8cef1f9a048c02f827d02d62b7c6b782831d0154163d093829d033f3430c8e5900be1d4c74086b70f424e0c4638d3321c323646fe4cef84fa017c141828514fa29d44908c5318ba34646b787b102d6044c09187530d0250fc31386250ac217948708e591d023e2c67786b69d031eb40ce8e8109623c2a870c7530d02178c87085a529c5540e31186250d8615daa80c9c3146553fe3ef88df0bd23d3a947c07d251d2a3e14b8567151d53f63638576a45f159c2b18f2d17de48baa7dc44f053a0bf29f7cd01153e34345db93eea9f312c477054f78e4a4802a5ad4b516bd53d63439054a45f238491754f3870a23842fe54ef8aca188a8eec2a307ee477283cc7270b8d1d9e39390788417082c3b387711a02159c31047738ee628daa6ec8530b8551ae0188310a22f1b1c35e899a9807300c755c28302d92f465e885f4984f16942d094e29807030414288db1806309c7558680984f300c142827d01820a0c46d85090242309c755c91d11b614240908c5d18a22ac47098385008a517a613c0370ea6309c416891f0fda3174a718ab1222e0292613c753287e06343d686b7123a168462e8ab1070a0afc0528ed50bc6002c2c34c03850a09f406087530506309c46d85090242300c48f8c5318ba314468c8ab11c260e0c06280b929421a04a729385105a1efc7c586b91d554e163c68625031944ae1028207033a066435b81c5001d3b5623c91ab040a081c0e290b89807236c28481211c4a44ac6e28ed5153e300c5db80c1050609f4613828511b61424090891f18a631746288c55152a35bc5878ab11c2636445298383291e1674a2f94e5270a259c20b946b29294e1628488db184e523c89593852291523e4b287dd14714e16895800715ee2a4c5828a9f176e3714680828504fa03043a98283184e236c284812103721674a2f868129ca4e1451b929904be271410b5385968e1efc3eb882d1da61e3449f89fb264a224c24a86bd1a1a31641944ed5850a09f406087530506309c89588db0a120b044b194dd297a0b2c48f80a508f21a04a7287bf0fba1f5c6298c55040a081ca1f882d1da635bc529819d0f1a24fc35b899d27b64e12060cc272256236c28481211c4a247c6298c5d18a2315468c8ab11b22389c52983830182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da40cd8245295a152c746882b10421c4403e892118ba31543d88e2702d6171408981230b122d42384cff514fa0ea42ab843b08f2398c03e832d124231743d88d7102d60bec08982bb0735134e1d484d92572092c7b481990aae11e47318ecb28e904860ae828304fa0a145358709198a1e8482f81210f0a21d426986a1021e4ae41258ddf03fa156243ac283050a29ac13e81210e1233143d0905f02ba29143c28285050629ac13e8709198a1e8482f87490eaa17d443a89dd12ba18c495c487582ba0a1413e87090eaa0a0c53587850242048c66287a10e22248462e8c550f622ac4529888702d621d406f90630ab1221e03e806500e240a423c88dd0ab213a46ef838507060f9c18b83191b0a340420b82cb241d1e160908123050a0a0c535827d0e1233143d0905f0ebe1d54388815d0962136426e8ddb08263cac3c285f51242314c62e8c5118aa3ccc6b787b11c26389c5298887205223746a9816900ca01c4910835324fe0c5c2c690f10c9d354e090828302ba1c24388828504fa1d545358cc50f42417c09184b109b213746ed84131e561e142fa875f124231743d88c551c4e294c443902911ba05ac2e38ebd0b8a5264a6380e10b1e1654003893f18da3342443c07d1c924cfc0b58ebd0b8a006c070858b000e16546368979222d1e1635080eb076e124c03e816b15be2b847998e271d7a3b82090c285050629ac13e8709198a1e8482f87550e220574343907d0f0a40a42ad812101d624846298c5d18aa3ccc3d88a5302d601940388887096213746ed8353082636147e18fb8910f09f43848285050629ac66287a120be1a1c3c29029024241f42ad80eb124231743d8816b00be11e42ac8ddf0a32066c95c8f0b2662461a3c2c283050a29ac13e8709198a1e8482f868712420a141418a6b04fa1c2466287a102ba01f483e87e90e22317462a87b11c4e17142c488750f0a51940b580eb261a136411192ba8f0b1e1473e4875850a09f43848cc50f420a0c28e8ddf02424ae406f816a8f0b1e243c2930d24ca19e2384c283050a057413e95051daa21d481c847d0e1200340b194e11aa6221c3434d5385060a145358ed502ba1fbc417818d148b1a840b6470985060a14535827d2072398c2648fbb10ea057421d807d1daa44743c6818d1e9e1b8c38481230d420edc26980eb02d62b7c5708d1916723f52384d11d050a063413e82832072398c6a989e72686270476a881b1e9e1ecc3c68a6b10ea05742898487087601f4343892118a631746b787b11ae2280417d82fd07e2291452a87090cf2044c0b5938301c603ac7018b8909812916142827d05063b54343887502ba40e473184c9124231743d88d53095a206c7a7807d28ca291432d816b0e1e037c0f782409aa70a1413e82831daa206c7a7818d14d640e473184c91f7621d40ae847d0a26121c21d807d1b264b1c4b088cb28ca24b43508d53218e530c62e8c550f6235c4529816b05f60bf484b899d01c60afc1fb8cfca23b0a0c1428a6b04fa40e473184c91daa541441787f30fde1adc0ce824b02ba0a0c0b686a10c6140e643a828505065414535815d04fa44740b1903520721eb40ce8e8d194940e66ed950514d61adc3f7882f292e1eca81ac5590a26377c115819b1ca33a341204875850a09f41418a6b20f611e4186911c8aa339440b5415d850609f4142875310ea057488e8479050605741428a6b04fa1d4c43a911d1cc613247dd848708fa10ec76a8d330aa23f340919505206a0f3c81c8f4f0d6e06741b0824aa0731b8c3f7882f0f66248462e8c550f6235c452993832072038c0b482fb212e0afc16080071a0231b47df897929ad4476a828a6b040e066c0ce81992966377c7d75035850a0a0c13e875302ba541453588750a3a40d41038559033606740cc94b31bb540d6142828302da0574535827d1fea154407590611f9a048c3a9950510ea10ec731854f08fa121c8cd90391e9e1adc0ce903524a140e637187ef105e1e343d9892118a6317468c8d6f0f624e140b585eb0bd2179c0318d01153e324435789d925253b5653590388aa30a0c142815d14d647d20aec875050609f41428c0302da3b540ae8fcd1fea048c46c911d0876398c23e848719ba314c62e8c511e661ec46b88e131b225284a2f855123eb1a348fa45518fbe048c60180eb270653fc2f585e7136a15440318d0119222d1c4eb832b14624fdc919511d850a0a0c601816d04fa21d476a815d1f9a23643ef81231fea1d4c1028207033606740cc8f692136156434684dd1bb6070c21b891d001e3ea46298c5d18a202cc79987b11c2636442a8945e9dab1d4c72ac479040e066488e415d82ba0a141418c0302da09f443a89051daa23643ef812314ea1d4c66e8c5318ba314462a8f330f6235c47098d9114a65284a7f945f0bd6179c2a88e552706536c031804505f610ec10393f519dd536e0038d01175e34342ce893d12ca1b9c4cd538381d201bc0b54e5591b21f7c4b18597147213a4283850119de10eca38455181d605ac7d2806f00c6001c6808baf16fe523c51c89630b390576142827d050621d460189051daa048c53a816d0ea60634346882d27061b8c38187070bc608142b0843b08f2155473185510a9633746318a8d1102314c628884910ba384c1ce8d991c765284a2f8f5b066a057494d8247006e) (ReplayFast.packedGroup 6 0x9148c3882100a252b479d412382d20a0c1428121180619c48148a7d0e12248462e8b0f18a63ccc13e847902461f7c765805f110e13a42a38f6903363b8c12281af12bb082412f4887875e155c98c84b11bca217e1ab8293062105a614182850242300c338902914fa0574482870914ea248462a8e2718a2384c6298d6f075e09f423c80df01c205a40b280eb01ce063495c8f690aae4c6425884131bca1e1446c945f2942162c552858f0ec62a7c87886af112224fc4fe4785831a19f43c28711198a171c2ff85610c6d1e1695c8f69287e20b47c5819d194a090c06b8153073519c6384815d050609f414286711bb61e1442f8905110e257406f80eb1aa619f4a1f8a451b82058c652495d85060a1442f8a7d02ba1c2433884dd124231446c88c5d0f62314c79985530242300c6ed8515082612c403e835706a605ac189811304aa045408d825707424724465913690bf0a0c3388ddb08261374258870902ba01f40908c0304fa41841db892118a631746288f330f62364442f91ef06ae0d4c0b5829704aa045408d82571a0247244e3831d146e234c686485f85060484601827d20c20edc0ae87090ce224846288d911c2631746b88ddb082601f414280e102ca03ac073818d20fa532c46c945f2942163ca5580071a020bec17c8b2b236a0fac4488b7f146d1e1614186711bb6104c26e84b10e12057403e812104fa0a143888755198a1d7c3d0878501c203ac07385f51242314462a8e131b22389c99f85c510be41f4a6588d90b1e52848dc8aa51b8a1b0c769485f8e2209f40ae82850e121e1407585f512423154713933f0ac2037c66287a11056354ca424785850a09f4662875f050619c4090875502ba1c446018ddb0a2a12c4384807d0f0a29f441585531d9624846298c5d18a2315479987b11b22389c1a9816b267e1714189811304aa045408d85890742322c465948f1a791e16142827d198a1d7c141867109ba04843aa815d0e2201f46019061076e3b2c490907d18a631746288c551a321ec46c88e2714a605ac99f8255022a046c12b8d3d111a259485046718e12057403e812118060a0c13e82850f0a0f7c237819b10be331433887a120c24ae478583b701be3b2c83e81110012008c8c3485f84fa1e140cd828308de0f7c1f0815d04a6081c35a8163045639423c2c12118060a0c13e82851ed21e142ac8905110e19c442f8a451e162572522c70905060a1453e8a75124231446c88c5d0f62314c68c8c55120a221c13e818b033a1adc3718a4501d6354c7c5867d1059354e38480e702ca03840ae8283050a241453e807d124231746b8927918a23644709812118061f7c46c945f2942163c0038d0116562dfc8da8891146d2916384815d00fa0484142816b0246095412b8f8b105a19f4547888d26de1e6c3c98ed290bf0a0c0908c031ed21e142ac86710e1205741428a7d14ea24846288d9118ba1ec46298d1918aa2414443807d04fa1acc3af885f048e091406f818b033205ac0918255022a046c12b8f8b287e19f4547944b111a2a7c3c5879b1382467c357485f8442217c0cc895d9d1a092a42fc22307ca088435a9395001e08147aa82dd0092217a338c709050605741428a7d124231547138c5d0f622414443807d04fa1c44662882110564cfc2e285610b1219c43c3895d02d6037c075863692bb044c0918b508ce30574141828514fa1c244908c551c4e241403e87110b8a1624415882104fa331462e87b1110e091c12280df033205ac08981230ce2512c5a84785850609f41428e630f0a331411190128f0b0a0c13e847d02ba01f4142895d01be1e1453e8a75148a248412b8ef68f0b037c0ae807d0242300c141827d20c20edc3c28d531d97048c8704d53850a20bc384827d20fa3e2c3f687e7033a3c2c088800900465382522c121050609f423e815d08761c2403e892118ba314462a87b11ae23644529816b05fa48ec12a811502360a6414b8e9f1a02234c4668d0c8f0b04840ae807d050a1e340c687850f6525760ae828304fa11f40908c031ed21c2403e82851aa641841db895d0f1a06343d980eb0f0b24846298c5d18a234643d88d910f092576090828304fa11f46018f691aa641841db815d1cc6121c231843b0e1201f414290b50496382c417819d0332003c3df8f8b006e048c46c8cdd18ba314462a895d0f6235c46c88a5302d60bf491d80e1053229126a9c15d050609f423e8e63090e118c21d870900fa0484601828514fa29d42aa892118ba314462a87b11ae2364452982fb05fa48ec15d8299110e091c1258e0b0952066400791e7073600dc465811302b205ac3ef80e1148b538c74f48878e120a0c0ae828514fa29d44908c511b2231743d88c531a3201f4090878d031a03ac3c2c16b04aa095c44647098242300c0ae828304fa0a147fa84d9075229f44828a750f0a1eb4443807d124231746b88a451ed2155c384843b1cc6037c17e829328e9291613e82830242300c1428ff5120a29d43c288270f5a221c7a787a109b205741f0846f03363a1410381c502c63d7c4acc22b0481221e1d484d908f251b42ab8f6910eb25648f2478585060a140908c0304fa3fd41d484d902ba134c06f80fb1ebe1c242a58f6903361e1472d82d71dd23b423c2c27d0506048460184d301f60a140ae84d91fea29f406f87090a1e)) (q (ReplayFast.packedGroup 6 0x1e6440c8fa51d761c4c38f8b6d12e22ab29c0d41727592b8e4af8f69137224140b6854708fa360c1028207085e0f942528ae3062200c415c9381275b434c0828180a703407c082869f21ab18bc1234ae380ae21cc174495f88fa43542af84e91ed2377c24d8537082605b446d895f0e221d543ab87090fa21d7c7c3891d18a2316c7098d91041a28e440c87970f32041c5719275224319fc89052758266483c93a8e249fdb04cc3284ae388fa157c26c90d5085a4e046c18ae292bf43547b4847d0abe126c6ef853708623fb44df86df12be3e1a9b7c2e7107a2302998c3df07c211f4839839514de4f027f5c3571fd6189a95dc19d033637bc9de510d857a0b048865293929e2fbc6335287851a12c412082470db607bc0fc82750302060c8bc928707861a7c3175287851a07e40c1818122121a7c49c525186960bda306c7bb0f4e1832797c78f27d926462f488e30ca116b644e883f118a183c2d68991028e1a2c7b84d5b844203d41234a4b970e0c746e347b59166357c3da8f2f13ba49446ad8f2f1496277c52c89bf11764a1c3d7882ea50f0a343da4f2f9ab6296479789bf1aea404e3dd8dbc9e5f22cc3da8a59107e215c67d9155051a1c2414387fc9ab729643da8d5b202626fc79788bb14b222cc41f885714aa0a3413f87f6a10f421c1ce526b8d264a1a797ca592026277c52788571e5d356e3da8d5b13ba494669a828d0e1148ce22a8c489ab722cc67b8d5aa2ab1fa469a47b59166296480987b51a560e5428c8c4914224552907c8dd0b161f1c32951f589fa3efa8aac5f5275a293a3dac7b522a9477617c837f052e36128aad1551a55467662e8e368f6b2964809883f10ae1ed44ee87091a6a26f48ce8a550502147a8ceca4b0ab146361a78357017236148ce47b599f636f437d87b4a2eb277c2898a4ea2ab404c2fa8a5919ca26fc54e94a513be144c8ba501392f63cba763c7f725d1217642e83108cb30ab41dd86578622217443f422987d647720b4c16900f6017c11482859e060874831422980f605a403e846722a905a68c681691ace01ec03e805f241e3d3c1148cc5050a3b3483484671bea404a142c1bf037a07dc0f883e5048a090c81e84c91c12003c1e8802d050a0c42114c05f00f6483c7a7918d0452359c03e9425105e47d40df83e50cb209e424d8eb103de195a32cc1bd037e0544852826d0cb246ac0cc843b08f211fc12282431a9612840178a811242295c3c58c5512c21adc5298ec71339483e6b3920ea31b359c03d805f231a483e0e0873d23eb09d48f3d2a72149463603d807d0d0e359ca12918d03fa195a8c6c6871ace50946628f4f00be09148f3849b231a0f928f3cfb3037e0f94250878b0c0e18528dac44d1b09467e5ec8cb5173e32742a1844122d944761e3855c8caf359c03d805f1e063d3c8319069033206fc0de800f207a0f92114c07b00fa017c1148656a22f19f431b50bb90c216c285ac857122140f60a88609216a09e232bcf031ace3d3c831821d20d206fc0de83e5207a3ac40f8821d1ace1fd48d58657288242d6253878aa0d335249588275033242ea831ccc529be1ada81ec4a109361e2c3338278a073278c3c54e5d94ea39727ddc66104f53c0e0e0873d040908a66b3807d00f6017c23383e51f761984852903903323be439e8cc504523c0c76650399ace07040fb94249f77359c03d915303ee07bc03d8d6700be3be40e0821b04f23c0e24d8eb19e9e09120b4cd6700f601f402f815b02d224948be827b04f206fc0de83e51d6212a4114800f198a1adc0d082070c720e661d082ff074905a603d807d00be11cc7718d6702b601ec0e081bd02d23eea158cc0d073219e20b4c07b038201f4239805f02d2081c7e181a30c121ada0b4c5e500f606f40e0807d08e60f9c0ad8d6700be1d5466286090bfe1e1c0078279056213a428d8c0d073219dc3438f03074e05a41884f0382b601f4032807b00e2017c49080eb18a631747998d19173e53bc78184bd0a860d4c1ab844105522c747eaca8b0636371a1ccc39907220c427e1c207040a067c8bd4fbb8c72303433c4f039ace1ecc7958f3b1d46138c7814f3b924a09ec13c81bf22a93cae0cd819d124a3bde8bc93bc9dd322644604ed19462258c4b2859c8bef37142fb8c2a9ca3258c4b389650b3e2ebc5da800716ca15b468688cd13a228da5b1c2ad1ed22d8a6dfca4f0a3a40f46cc80d311520cfa6a9c35106a60fc41544d0f822612125b1c6391b7d291641d888d92ce385a443c32b169220ea3c2c9dd1cfa293c3c1897b12fe0f945b184ae8e87044c1cd47098e8649aa338c31100ae0a1642e82e884fb22d4406416985b221fa0aecbb51a02159c2e185c70e32167a091c3df080e41a2090c28504fa0a0c0908c030e1219c4814847914fa24846298f3302d2057402f88871ed23a8c413882b024629120aec78502d20a0c1428121180619c48148a7d02ba24143848a75124231446c88c5d0f62314c68c8f33075e09f423c816b1d96044c12a8257111a1e345bf8ddb26323da40cd92b91e16396c746882b14892dfe1d785151bca155c1cd84b11a1d1e160b48283050a04846018671205229f40ae8709124231547138c531e660ebc13e818d024619f4522805f1cb603f47058de50f0929168148479110e143c28a85471ed2066c7518ee31e16) (ReplayFast.packedGroup 6 0xed43e8850911b624746288d9109ba4dfc51b89c1136636f26afc3db12e648b2571c42d05c5128e2fb84dd094516b64a893b88947070c1e283cb08fa16b410280a115d605cc0bc817f1d0a3e3c3db85f7076a0efc2ac84e91abe1f4446d891d18a6314468c8d9123ae28dc4b089bf294a438c441884909460f8c209833b15c6091c46280d90c6d2b8e3c68efd0f7608c49bf86e301ba1c7c4bb85e521ae31c430f89cf0aca30aa251c8db0fa21564274891d18a2364451b8c5d1562314c68c80b31c164f043c68efd0f7608c49bf84a30dc61c7c06e85e50c4a2b8c30f4d5f9bbe254ca528b6b9abe26fa2d6c1af0f6e17dc0e183b507960f141df847d09ba505c2ac84e9085e16b43c68efd0f761b8c0e2870d1dd6003c4df895307ca377c24384a509461f4446d824126fe24740f68c5d18a22c3c7098fef0266030c328825f0e3e2daa7f7c8db0fa224746288d91146e31745588c531a3202cc8698fef01ba1a142f288830e3e189430f884915c703b42b28f2d025a31322d6c47d0bee13742ac842f282e070c1e583bf15c60f942d684a521a6091c0bc817d01ea3bac083912b00b2469a571c19b257205e410345ad88fa17dc26e85590f6e070c1df83e51bbe1294253880b048e05e407a8eeb020e44ac2d6878a8f6f070c2fb83c507961edc5718693077e52944624ae38eaa1ecc41a47b78eaa11f405086991e4a08122fbc47d0bee2b8c3ab87b7224244b64df86df1f51448623e8ae30eae0284102870d086e17dc7d8887112253e1644a83170bf52df633f940695c7070c1e283cb077e52944614ad3886e07422fbc47d0bee21ee26a85588f6f11f43ab80a1040d17de1ef83e103860ed41e583c508fa151429b85f702fe05e40508aeb10f6401c70587b70f4a257e38483e10d6e52944be8cf713da26fc67d840f0e0e3a1243dc47d0eaa20d441987ef0eee368c35b45f783860f2c1e2847d0bee1d5410282070346103c84d89bf276e1a622fbc1c3076a0f7c1f085370a8a0f2c23e819b1dc6461c10381c500b2014438887570e123eb44908c5318aa316c68c8e27041a093440c87cf0bee401c06f817d0c4a1dc62f28b508bef42cc92f424d8f1a1e6408392b8838711f40e185f7049a070c23e819b1372081a126c16d03864cc41f383df07c211f402f8d8301422bac3b8890514ca1f444908c5d18a2316c6b88d91041a4c646ed819b01ea382c274853704821e341108819049a1c4c38f8d39224223645bd8a3716da108420c82fa8ee311f40e185f789aa157a0e1c47d0ee2155c258895f14ca29bc482816d15a62b8c5be85f7038606222fbc95f02da24145378a6508fa1dc42ab84b115a62b8c5be811311b21f442fb887d0d3e247462e8c51161e2ac47098d910ca2179498c84d9187a4e6443d813f137246aa2fbc95f02da24145378a6508fa1dc42ab84b115a62b8c5be811311b2202c3e8891d18a631746288c5b1ade2c3c5588e131b22083489e945f0ca2179498c84d9273217dc3ab868f040a081c3cc81c7045e08f450086b713821e2a2fbc5e50fa2044c46c869f0b1a162c2c7887b131e00440cc938d1b820a6438885f710321e5c769487b90161f44284887b146e06bc0e389c104be42cc7c286b696fb044c46c87d10126360c0508aeb131e02cc284891f1c4a314c62e8c5105820af46b78ab11c263644896913d070619449078b7b112a25dc2fd8bcb18e52b8e4af8a6502da2b4c46c890508fa1dc42ab84b10fa229bc571891718a631746288d6f1ae22ac47098d91227a4c6426c928108264c1c0c0805f01422bac34f93ad10f64fd415d82f905f60a5422e8b7d22722d929fac4391b320e6c4c088a5121d21ee284813316f621ec1c253ed857610e29d6c41311b207b40e384332166090c69f80d70d6e0e6c35c850924ea2dea983c55702f6070a571c5571b062b8a569c47d0ee2155c4af8a65120a1f44537816d15a6360c98388db122e316c1068ae3028e050490a91ab0cfe4e06388938ea60f360c2ab814d15c706040e1cd1f2632070c7754ad392be2414569847d0ee2155c2588a650fa229bc0b68ae322421e6426c892118a6316c7998d6f041a44f49018a011032271c98c87130e3e104c5f78b6d168e0a547d2834f01720caa896c7990fa224846298c5d18a2316c6b78d711b2208345008a05225a206446987130e3e504c4a48aaca24319fc8374ae392be2414569847d0ee2155c2588a6514de05b428488db123e314c62e8c5118b63ccc6b78d711b22083498c84d908262b8c890912d8fa228e489e879910322814a0987130e3e0fdc1f790d7297a0bda571c7d101be041c7d2879928262062569c47d0eae0284571477192be2994482816d08fa13a47b48ad30eae028410281af085e0f94243887d0ee22b8e3429307190d1dc63e880c38266236c48e8c5d18a22c3c5588e131b22097c1c292c328be194451c80c30ee20b04379912c95a7257c532816d1ed2236c2a384e9120a1f44537847d15c6247c62e8c5118b62ac47098d91041a28e451b89c515a604cc73b92750e3e1e5c40c4ad38fa2236c48f8c5b041a505c6288d91146e270c4e28a3918ba2ac46298d191e664e048698aeb250202cc33f879910321c4c38f86af16e62b4c5e385fd0c4a187c00d85651a7a03bc096922ea7034e043e8941721a64a040c0867f01be))) (q (q (ReplayFast.packedGroup 6 0x4504368951a8fcf501c00746d18cfe063433587f3106229ac3688199004a09fc76446d18cd619fc0c687f3106229ac8a0810718de17d412586d10fce32240a68d13031231061e6835e8fcf19fc0c6866b0fe620b40838cf90296508433b86fd0d6d1b46083818d0496090c24f80090cfe19ac3f9882d2282545c2fa86b30da208ac88b814b28861804461835e8cd70634083866b18823e2c6b387e70016069c2c08c988fcf19ac6208f8b031a041c63781030cfe2df487a85b520aa06743f350f5820e2df433590f51882359c13f8aea9883041c67c867f22823104a8dd0d3001e2df4a03c04f0ced3106620914121ea041c637867f0bea32240a68d132a320622689c18d0052009464cd521222d32268a0818d020e33e433f81830cea0094a904c418cfe06344168831228232640838cf90206052c76486771a26013c37e875d001e069c3f3ca15049519ae0c6810719f219fc2fa866b0296359c76487e7030a450433b8831105a013c69a800f150200942a9824a8cd7041c67c867f1912434ca03866b0cca3102a03cc89028e0504869818d020e33e4081867f0bea20b4a03866f222e1bf401480330b620624a8d824aa80f19fc0c6882d106232242fa90d30282041c2ff86012a4234d40128a810312230c1df4c89831a041c67c867f030632248a086750cee54840278025001d322633f81070306061467c87e7031a31bc08185f50f7e3e2ca8e8aeb280e547c3009521034e1b540d4800f19120134a918247295a52dc25283a511b6142448c8c5118aa36445298a3713862714a7f827f1209548e1af855320b2139c1e6849b074954861258243093e52b2a8fc673222e013c2c0800eaa3b1fb47c5867f020e060c0c2818d18de33e408185f5001a16d4301819d0ce6092c2d8951b86be20f44615519879a22faa8bc7f3240d31be637867f020e537aa8ad50f1ec9544e216843514a954467b18d62aa1f20f443f4c6f98de0a341438d831d9154360a683b1030d542e6499509927a1a5ca75c9fd0eca2762903ca5d0f5e20c2637c1070cfe31bc0c19207029531be33f830d18dd481e33f8cf903062df490394eb1881481e33f85ff0cca0634416827f198931069038c410cdd53ae33f8183028e040c335818d29d620b2a7fc73122451f9e2ff87e70ce953ae37e8c0ca28333e433f8141228153a63b08e1ca9c725443da54df878a31baa65c3bf203143462fa891f18aa294c22d8c4718ba35c43988e270b8e3ff44d182fd003e43445d186c71b5a49e484b85c518a6369415f94bb229636142fc89cf112d43d60c681070cfe29d426e94cb1f96092c36a8f8a993319fc53690f48f3b326448287e70f3a20c2a65c7af14ea20c2a61d4a10b3e52f637686f31471528602280410709525e23e9238a90b1cac396847d037a48e2a36c2c105ed3d4e1c2838305823d4aa32c2d328972a8441d54078cfe115422d8c98a7eb1efc5a853c78092013c5a853ad923e4eb42df53c199ae247c9d6c39f18b5369622d8da512314e365f78c671da62d144e389c3065624646298f331ade0d3c50283f712994cc644989d89a130f8c1df8d090666358a6cbca011b2e28c284fc2e707491d6e15f8f01153e272435746338f8a515a081c67f020618cc3ad862d030540fe14c834e8eb7040c319867f19f219cc2d280f9030518ce67c867f18fa175484f4103829618cc33f8cf921a6025c2be875b0c02040c31b82810f5240fc96dc5a10bc51d6e869857d0206025c0a58cf90c6619fc695883f0b46178c3ad85ff0502338a968cbef21bd48b65f78c7295732ae45a9475b8cde18dc81f86fb0eb53dc670b8c928cc72dcc4b78c248c6719fc05086630c66060a63dcf710cea16942d18783001e20fc44f80dc8c6b31ec51c46338c66198c2ff867f01f216945a886b322f2322c7b885f50c6a318c25146358c66198c33f80f90b4a3dc444c880c8c6730ec319863525a1339e631880c8c6718cc33180a10cfe17d42f185a501f218dc673922d0f4722744614633814219fc3d18c3b25a203e431985a50bc54b4633180a10cfe060a3d1c6630cfe17fc3bb87a30cea48b4a7585f48cc719fc86981030afa198ca3f8c3b0bfe18dc3bb8cf92651198e2d090d3020615f433f8663216618da93acd0d18562fbc63892daa4bf24646298c5d1ade2ac434b8f2ca45b19fc08492d0a30f35248c384330621469e1d5814d030144e64808cfaa2430ec4871cd830301244e23f93991d4608147d4870d086e21cc4894b8185820af44bb4aff93ee28da251c2870185117638986ae818711f40e183bf078a0f2c1da84a3120a29bc2a98a650fa2142446d94170186247c6298c5d18a2315462d8f33161e35c45588e131b22389c1069299147228dc4e28e1f08ba1bdc354871312e61bcc93a88190b8a1e6402f810716f91bde8b286af0e3e206222ecb810dee049c54f829700ee0be417e82bd06da117425f834e8def2c2c57f85091cee0e0c18b82170dee097a70fc12d057e3892061c1c30946154c23e941707960efc5328905076a0f143ab80a1040a4e640d780c30d0a434c0c19415020e169474040c391b614243e881330186247470f8e748f6f037c08981828bef041c9e344a383860f2c1e283bf0bee128c3db875708fa52947f78ddf12a623143da4fef89ba15623dbc4a303860f2c38887b70bee) (ReplayFast.packedGroup 6 0x31d45c04ad19242497c0c681d11e9e1b8c082878d10e611f43aa83631176121c23b843b18a631746288d191ae22ac45cf8e131f1a2374a8e81830312044c96b92f309ee2b442a192c3070a12ec1608e17176e1674a2f8a630fde20caa8ecf4f0dc60634266878d090e1a6440d951d15a207048a94ad189ee04cc2a192c307064bcc25d8e6f16d202e45a28ad101de0ca42b3951f8bd2187aa8ec105022605dca8e83ed09ee0e0c18982e0aa3b446499b4f8d899a04141d5832d0302358c4c7829300620bdc7748241057612941ce4e4d89f239342a14ecf875641ac6a7cecf030d074692f875514da0744267c7b3105d074608288731176133c92f8a6d0eaa11f423587bf1f1a0024a8e8ef90e0e3c946ac81d10d12353c9d28fc90fee25446de891f138231446c88ec2aa3b06647c64d4f91b223744ef8d4e9f1b54740ce88732a3a07bc08288bb099e497c536836308fa11dc7e48f8b0f66091c7c69071043e088c25684a9001e1adc60f82e10e0613ec46c83ab02ee017409982bb1c49547608288731176133c92f87551df21c1c6ac824aa4bf041492f551b8d0a38ba943c9c1095a129c6c58a36a4bf21cc23e82872a3621cc45d9287099e086c120824703321eec1f6925f0305546e43988bb250e133c23e82870436454477e8246a50f248443988bb099a041423e8c5d173e4a1c14393a4a50f10ec143821b0482091c0f781990db60fb40c191531dbe1ddc2a187bd250e1a3aa03cc2b191d4f5e9eb8a04a72b21643f3530b87861a740c452d191b240c292fc69f1bd5464e52c8dbca2eb1c2435b91418346081a89cc53104f142b64028def215a43d66f783e5093e09e2818ccf31031183e44e860e999711247df4ad3833e3522439c10510e60efc5698199040e35243848755050e06fc10e92a495a721cc1af810515a6060c43983c32062332c87a90a9048e06f410e9238a1eb4e6484787090eae35ec3be87a50d3e41a40f88240a11f081c102819b046206f40e081bf001e1adc1f2877906660372818d3990eaa0814103819b1b52091c3d98f4f10521c346d74da9840e066c9ca912b296636a2665c873050e0efa569c87307560efc1e1810502ee0fb4569828721a623741f693990eaa081410380511e4a066c0b080d301a2091c3d08f4f29664c541f28a63123a1f7c29a8c51261612ba569c35f10e704140c08ad307da030c4398051040a0a1c3aa487395a604140c0800f10e603440cd84df04812b4e08281810332081c6a4875515a638240df828709b12b4e0cc9417286121ce082818903020d8c1f6800f0186034c15b8d6309ca24c414386990d265294460436386c634a21b2c9ad13ca364a1b1c1051996360c1de836307da06021b1c87306c640c4665836508fe360c1de84f70302044c86988dd1c4a0aec18882ad050e360c23f93990eaa298c10280510fce3ea43868ad286c7332c1b2847f1b060ef40c0818902260fb425180c30eaa0814028800f01a211fc3aa84f711b621cc71282bb06221f9c1b189131052091a665c36508fe360c1de8009055e217418882e90866360c23f919286cb11fc6658d83077a0d947dec181131e05141578199230d0d9623f8d83077a03dc080800f05ae0d941884ccb9b0604149d247fb909e1bcc72047e7916a20fa39fcbbd19721e7c69a45cd8206332c1ca88c50b9a2a747de847c8b9b423c537889d1132332c3f3814b1ad21cfc1e287fb294a1732665c7e70a2d1cfe41e814b1ad20f14a528685237e1cfc66550d19b7a226c462508f92a61f9c7c04d438fa231be46d94bf23ad30b677e8c6e9413276c69546038aca158c968460193be364a297cc2d14b218044a98951120216ac52a8ddf1bde26cc29745ab92a2254c4be897b12fe1adc77e883f113a28241f282230f1514be4808a5519f6350c4ed89dd13be14bc41f86b7085e16aa300c103185a180c3008a5912fa25fc35b8efd1a9627746de460394b21ee4300897b12fe352c3018dbc8c031804764ca59227130b640282871859344e268908e98df352c6de4c2d900a1f9e14080c28cff3ff42bb466b94b245d454e89be8c07276c41f460193b62312081c107020617d43358cf90cfe180c3f3814b185a31bc396828d030a060c1df80251242315471385c50b1219dc33987bf0c024dfc12588c309b931be0498e2e8fcf19ac14387e68b5716ac38747e78cd6040c30187e705021eec5be486590ca16c23f3c1030cd6260430187e70f1a0a045bec00b0332024c061824b194a376c35a86b30eb237024c0c72b0e5a030a3f3d46918b608346298d6f0cd617d43018011001631bc67c867f10320a0412c82570fa21f2c3e290eb0332532c06183b50da212c4120824b282e1df411590b30a92155425692c68da31a5c502925f127e4b42301d0d3020617d467c867f16fa017c36887e70c0619cc2c48703216618dc2b085c31c4e315449047e796fa1b4433f90d3030a19ac67c800f15d6013c33986010fce0a0440091792166344c125824304d60a342fa810315d6017c63783bf076a376c2a788db1eaa43444c0883e9a2717d40818c6f0cd619fc0c28aeb050233e402786730c02012c02f81a9051a0efc1da8f8111b6434476e822f04362a742ac88c314dd326614b8c8980360d5a3f3c28110091b468698cf90cfe45043f3466b99f219fc083866b0fe6)) (q (ReplayFast.packedGroup 6 0x2c464018b10a547248453e4da38d62368a776c6fd1dd94a8607593fea4e31f649df4acb8a0a2b2a8c5c7a7231549ae3d79378a09f19f4827520b824a482a8dec12523791a4633e8690a21f13ec8875101a202417a7c9c7cf1f25305635a8c14a4bf19f4a8b51f394c649aa684c0f71a113cae0ad8f2aa2cf131ca3a402b9a0e00aa889c68527a144163429434a1db1a14a2250bb8a4243b245cc693117141c634c88c69f6f29ac8894fa980124a8a7b0c6b12541361e11b8d8695cf29ac5734f29876e459a792c68d23e533263418cc8991719f4645479d8cfa1e72755c3b12209321e3428c8691e71a3c4794de99aea41c24afc0d92959128e2568f2886c712b47b042218aca171a0e8c96116f5070e10c93a31db9035e45881e10946087c0e880a103c2070c34f80d7044205fc1b18eab15d603dc059805f12be2a149be4cbf9196237450bc32f0741257e53288d9123e31746288c5b1c26364410684d906671f342ab84e91f02146c51b83e7253221e44e289c3057a3efc70b8bcb0dee17ec65f41c381ae08840f081d1043e05d40bf8eab15d603dc0e1833309b2086412081fb265d21e65588d7105f20dfc149860d8626358a199ca85100a08644af41c38946078206bc1e103a2087c0bf81c3050e074405081e115d6087c0bf81c30c1a0cbc06b833302ea03dc43c895f142e1a7c0e8821f02fe070c11081751d562bac07b93a304824df476e81fb033644b42188530942f45e40ce824092bf4e8c13a487983a22bac10f817f0386183406b822102ea3aac07b84df1c124e8c382827508623edc38481fb1af634fa0e1c1c31d7d18361b181d11d56087c0f082210c1a05d457580f709be382414381bf04321c1413a80dd08621dfc3848fb68e0b06fc10c8edc8c1b05fc57580f701260b846b1855f08162bac07b8241050e0862110c1e103a2087c0ba817f01423aac57580f701260d8c382887909ca0b8430688bf0e121a7c304822101b921e638281e103a2087c0bf8eab06c6028457580f70126128c50a82e11ac622fc2c18a071426102c34f8e310d821adc8bc82270c121e2a382c1d115d61c1406b877194264e42382c1d115d6035c199821f1d5607840ba870507ca1dc443c89bf086210dc2518edc90f3074457580d7142e4e423b8c4e503a207ec57580d701ee0902382c1d115d6035c75580f709c218340fd824083c30744755875503c25342306c953272a26fa175c27b07420e6c0df8f4a83c3087c34481d102ea05fc05083631d562bac07b809301861d5417581c7033606740f084b11c1208f42728413124231746288ab1173e384c6c8860d12be13ec38280dd0bca150c2248771026621e4325858d0b1628dc51c89c71bd1257e531897f22591dc638280dd0bca1dc432888799196236485d47058f7e1c123b8c8dd27ca1944382c82f0fbe298a306c313065e237427b81330705078612382e110523d3c3d9833303c20f92175c0d705d6066c11782e085d7035c11082090eaa3a140d7860d05d63c2c704842f08660e6c71b813318ba2c3c27b825e85d720a43d6823727760bac6b1460d8eaa1efc3ef8a63105e3d3c3d687b30e1a257c7d4421f83a23aac57580f724be3e34306875529a213dc3b88209043e088406c80d1030a1c1474281af1e4a21e47a78707262a1c2c5318b511c6e04cc3ef8c5d161e097a43cc35f1e151c1627b87550336067411881ed07ca1adc69b882d0fda1c1446d853302664fb47124771a4be074457580f706c63e34755860d0eaa534427b80a10126071c0cd81ed0ee2044c0b990d301a62374170891f1c4a3824266823d18a20aec69b90a31b2214cc43c8a38838f3a1412082431c12071c7a747718eaa02cc02f819d03da4f94419882d14c629b43c68f4f031a236c371891f1c3e314c6288c551a32384c6c88e2720b649c43eb8d3d0b86187c2c48770a4e31b8c46d8c6f146e25844e2870f1a7a49c282dc1330fbe517c82d8c6ea7cb1efc7c588dd0266247c62e8c511562384c1c1865106264f92a68caeb01ee024c1f6821927463a1413a9413833a3f22306ceab03a22bac07b80932a4a0fb410c860d2746496474292a584ea06748bc460d83a22baca92821901260fb407b860d0f7e1f3413c92bb0a564a92306c1d10142497c1b18aeb01ee3e3446e891f18b608346288d9118ba2ac46298d192a4a086404983ed1d56021ca9388190e221c4c38f94132a5209040cd81ed1dbe3b746f78b7b1d862584a9587bb0c1a0af4a68460d86fe0c4c06e88b50c1953461608b8121ae31b42f389cf29a22fa2a95ca851b5d54a6704823d037e3a12a09cc5d173e314c6b781d115d6086404983ed01ee021c0508363215238e49c884b11c1207b42098edf1dba150c29584492825549e642878d06be42a2a92c28724bd42ee6a083a09e7345f4402827901b23ce485d8b50aa47298c3fb8832911f0afc447551d8eaa20ca92fc3bf038632127c6c3ab20d53aae0e88aeb117603dc0fc84cd1d552b461f68edc90e73d2c1d041d19162497c0e8868910e626ec82a41d190e6497c3aa8ad103a21a4c7c652d78d261d547c6c9bb10690746568887308fa074492f83631176121c21d8105099a092c1239071033a086c11184ad0d6e307c37188d909f61f7c48f8c5d18a235c45588b9f1b223e342a18a39026612ec97983851c2e) (q (ReplayFast.packedGroup 6 0x376c1ac83b71e52155c23c903305cd1a561f18ddb043614441ac835b1c162af48b882451f5a1adc36b8d7b0f7e4d1c34a81111d1a0024011847d0d46291e1db8a6921891a8e351937f0e56178c42d85e08d2b144410d835907c6376c1ad8abd1c1645c41229347001a032406684af147a291c40386951e9945c60ce81990d6e04443c08bd1819a12ba55ece0b03821bec4008d391dba0914999935900550d6e1f18ddb06b203ac10d85112a82551c3df835b286e45c453983b70ab25514aa4819d033207bc0fe81f922f22af4123878d1dfa1c0caa58db3183a20643958bd0aa9705ac03e8bd192722f42aa4d5492a8d0d6e288821b06b20f8c6ed95472a8206ac1ad95498482091477e81c110024ccc76e435baa8a551c3df80eb033a06648bc88dd123a314c62e8c5118b634643d88e13041a05ac3298651007a2af4123878d1dfa189c40c86e3002a0d6a55ed33302223b7406681c1157a12baaa3c2791d9a070477e8245048e06640648110aa8b044c092827922fa45e477e943b833a091299ec4790a220ebc7f8855714fe12745208b3aa66b056c47f8b3a86b30d641534e0b848e09043bb8d392171264e7098bce8f7b179c2f58cfe898f1e646288c5b1c260834328881928a60d6e2f385eb26690d6628884c706b222f42ab847d04360d6c53f90c9267a28f440287fd095e1adc196819d024a38dc120824518ba037c6bd87b102d6017c9e5435b843614441f1835b1dba07040de8efd2876382c007435b8a22131c1ac855704364cf43df847d08f222f41ad907311b6247c6288d911c26317455887b1090e044c3de84af06260e0415f899325cb284c12349938226037c7af810f02d6055c9c1807d0ca619444c885e70bd62a4c0038c8d175e275c76847bd8a22131c1ac8a0711790d6610d851106b2264c76692dd03821ef47af8efd25c9550653791808f7b086c288899325ba3b341ac84c72a623d7c12092e5033a1dec3de5531838242cca984993aa82264c1ac87810a22131c10d83e31ebe0904705819d0d6e4324aa18a0e9c173d7c7055543913627a2aa0c993098e086c00794859ebe39e24c9c3590f021efc4e083a907760f04263821b0a2200dc0de8edd022601240ab949711ba247c62e8c510f62384c6c886530ca2264c3c087bf13824b9412280df021e06740b593830bd61adc03e8a9f21922edc7684993837a3b740ab81130f7e0124a4b891f18a2384c328865318b608346c88c531ade00dc3c68d7b10323be4a428721033a1adc8648a3113263aa42f389fb0f750d66263821b0a220d64257553f9196236c73e553d8156012413d552b879e06aaa5ece591876081a83ec04902bd133ea9588db14ea156427484cf0e2233143a98cc10ebe247c62e8c5118aa1ec46c88e2702d6171c2e28125022e047483e94bd1a79133e53a84ceaa5f1d243d5882eaa5729d47e487eb1e4e1eac41a952b1cc6426e4f7952f0ab140ee79387f11f9212c47a7819d1f4e092a7d7c9c713860caa0f9cfaf00be17d453e953d037e07cc0fa909b223a15742ac8e6d01520edc25883950f7e1fdc09288eb02d637b474c8adf15ba17ac7998dab1f823e9473b903b0b364ff2a9ecfaf14fa3b347938fd0a1c33f8c81d4faf9f5e34cc8708ecd1dba3f2440d953d08f24472a9ec0491a0e02ac0d08242a1c33ebc53e81f3127215727d7c05f1f5e29ac4118279022643827d7cfaf1d9a3b743fb81132a77017c8704faf837e07cc7d7511d94fa44726fec8dd024a37f28a0c6b7198a4502a9cc3e5044a396c1425537824a2374274851f1f0233741f38e2518ba31543d88ab114a605ac1c1949500e201946c255359dc63e02a98c1bf037a376c8db552d88f208140df9531040e06f4a098ea3050a376ca9690a8aa67002c0af553188f23c0c7a7440b89d215347c0851b0816236c2488310aa5b3e040158278aa57132c53a8511117a3f243d587f70fd624e40d583cf06c254b25fec7331b5a2ff2822cfc90f56359c3fb87eb14ea1374a96952b07c6144410d88bd048a06740d386d5106a18c449c836102fa06ac9999045022154ae26e8fc90f561fdc3f58a7513de54aca97c9571f0154ae53a8fc90f561fac3fb84dd13de1b4c41a952d1ace3fbc45e8e6302fa54ac77a8c5b19ba24e2a96c2470496086c36f89ef9b7a226c4f7552baa560edc1e3812500f205aaa95cfc90d721fdc3df8a7503562364092816b00c201ec03680791e4a3b0471b8c5d18a22ac47098d911cea194c4c886510bce17ac54f8c930d5e275c3798a30aa53247c1bc82faaa4f439444c83a09217241c601890aaa4b09147858362aa2f0d1c31354f9862a13ac1c1546d97de4a4c639829528da25e2a68c1c1037e06f477e8d4b1dd642a2a62d41904862b440de8eeaa96717a431254ad9b6e364aa3ac58f00d62abaa22ceb50fb61f545f7543587861a6c81653ff92fa3b1a9f6c68728794f960ce93e39e9e3f2441753d191d62dea9e5c4cd0436067477c8241277f06f47af4535905e09e410e8d348a6714cc1f18534a45f159491745958b6e165232ec65d07c9433685990cc96ff11845bf4f3982a23ce29ddd4f909b14e5653694c4a6f34f2c26e52358fb248d29bac3df29654cbe23793e2a5d74bac7254c3d809230f2547c077151d4ca69ba8a6a8f0b29643c2515b9082456a98acd7b2651) (ReplayFast.packedGroup 6 0x2f465818e851a924dc45e88752a5bb066c35151d981be46b28c0ca7506b2398c7bf8f810a36135c86190652302133c06f87b32571460684f917183362c0a84fc939198d419653a8f8109ae07041318d59105e414e0f88eb09eff0d6473190529e3324142ae47a9a78644b2137c7a90d2620b20d0cfc904de068273cc5e50c6d068609e83ed15d6068477c4df78dce1f643294bd182c641f21acc3590a220f8c6ed821b148e32c413c81c11e9e3ac412381ef03e200aa523cfc90fe2291a557c9e907da2b4413c81c11f92291e0ce8eb086b314441f183591bb6086c4f483ed15a209e40de94d11dd6382ca9849e981fe39e2112c3ed001e089413c493390b22632497c31913b11a561a9834f01be419232fc18101260b8223ec5970ca50d6e532918086b324bc34a835b0bea0d6410d851107c6376ca988ecd1dba197c49989e914fe11f498c86a3079e28f60cc90bc93d354c476e85f50ab2430c1e7815526b23c441204933a1921ff4859943b0d6d197e28895311dba044c76687bf07c6376c2fa8487035654ac3dd88110cbe237498c9073048e10ec66e80fd1e22466c6298c5d18a200dc79987b11562384c6c8816b1cee194c03e8933095e27047688baf16ca001c14a831706a124be1ad8359043614441f184791bb654c498c8ecd1dba0ebc351819d125e1eec12380fd00561bec35b89e3095e24ce459833c925f086c23c83e31bb60d6ca9885111dba1a8c0ce85f50d2a4c641d78ecd0ab20d6449782050df61adc9278df7137124be3df88dd022624746288e130ca6364462e87b108f2156402f8e5b014a05ac05980d3241e163c2c680e7095e37144e08a3d18e228c451b8df7083a25da351c2411a0e352232fc5110cbd1a561ad821b0a220e22332c711040d197e2659540871354c47668edd100245e4332865f02ae429485985811e2218da1adc359043614441f18ddb06b61e6434a82791d9a4b740e0838902b65104852801103320914351933d08fa24cc862892f022603ac243892118a631747998d6f0f622ac47d2816b00c601f4546833d095e27044fd893f127a534c5d18ba91b8e2a2c86f82bd23b124ce288835907c6376c10d869504f20e240ad90a50332091496e8ecd03825104351815b079e24ca351c3e31bb611e42ab855923560f1c36786b70ef612bc19e88a51372543c2ee93148713086c28886951d9a070496e827907c6376c1ac838908f2155c1d7933302be091c12080d3033a12bc3bd86b68713086c288869525ba3b3413c83e31bb60d641c4819903de003c2ab8559213e053a1c4c21b0a221a5476681c125ba09e41f18ddb0482091492586a303ee1b3c2ab86b707121dec25746a384360f8c6ed824106b2144434a827901920444017801125ba492c68382451d9a06bc089835b0f3203ac015843b08fa1a8c1db8a47218a1f344f48bd102d62b7c56e8ae11b66346459c8c1d0c4e1894a298ffd1d061ef4163859b155d2f463e6879901d6018c03e8abd0e2a1ef44c98589126a178a55ec7cd0f32206460c8c1b1a32294ca598f2f224527a63e6879901d61aac39088191832306c68c8a532966448a351c0eb0d4624843e38c5318ba315468c87b114a6189c312816b00c620543de86c713451a561ad83e31bb60d6410d8511090e1efc7058abd22e209147d68d7b0d6e1ae436b869513d24d1c9998edd037a2f4423c8f1908f92f462ac8e8d147a2f4278cc1250f3203ac563805f00c601bc03e82070d4610ec53490c31efe16242d98849132617a42f587bd1a021c5478c8d0c932718944c9864c9eff24e42f14ac7824a1e64075816b15be2b846d98f331a322ce460e8fa51e5e514c3578e17088a3f8c7bf49e986b21a54288821b07c6376c1ad8abd1c1645c47d6880513d22b1c8628a7f125e4312563c51106b20f8c6ed835b0f7e086c7058abd22e209146bd8695100a3eb44f48df7267a10ec35b86d70d7203ac24383cf2a86044400880231df206bc563932b2a920bec93c929505fa045c14c816b20822b7c2f89208aa9303ac59b8b3d1e663bd47d2816b2a8b49dc5b4532b857a259c282932b212d2b1e008879901d6018c03e86830bc634442c48889158e0c5c08b954b2712552415e9544a71312fc7d29389140955263cc8b692a923c649fb87151a4a2db464e89faaa932e9c8209548aa97250449e90412a8a2da45d39549985615dc4b188e70c4e2f5c42a55458a0a2b2c5ad837c958f371454f8aef1756064c5638941127a2da42bb8acb17a6189a563cac7057a259c282899d159231da563cb6923922b1aaa1c0cd2a8612baa69cd191ade189c4fd893d0aed50de82082faa67b155c2ac909f879e24da6fbc4790aae156453f83c693d30f8c6ed86b70a2211f49cc91810aae534c53c469587c6376c10d851106b20d6c7058abd22e209146bd8fad0d2a056c4028edd037a37dc23e85571d1a0ebc06684af13d220f4450909e9bef0d643df869506b62014a1b85110436056c76e81bd07c6376c55e8e0b22e23eb435b86b9048a1e640758487267a24849bf8c5318a21c543958f331a3236447d286270c4a55141739549062612bc1d28df713d155261a893f7052e15dc5d18dc71b5a259c2f6876f1462234c5c35545909220f44f484af06260d449fb82970aee2e8c6d685ed170d50de288821b02b63b740de835b07c6))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc615501586b2398c2ab93191eff361c0ff8621837e506456844cf81da23ac3e6879916f625944b38ef3097e0d248d18383007e0dfa0d1c3591cc6133c0d18a7314de297c0d58621202a41942c98f7f2a6a427a8b9c8910bf945be05f8e72a2971f0c3b78a36a14f22444eb509f899e068c5398a6f14be06ac310901520ca164c1ac8e631a92081436a909b0d6e1bec955827aa137066410e8ad08c7f0864568459391b6247462d820d18aa389c62e8ab11ae2314402f80a115d6360c93c90970e5602cc2e385c50442159c2b1863f09fe3efc70b8d012676164c9b688188c7f52847968a931b0a2b5c1bf81371cf63c042c5863f189a2fea832d0150c42068c53981ab14be29bc26783591cc60efc64284db0aae13a47c094d1020a066c771941d11b6017c0508aeb1b0605ec395869f0166247c62e8c5518b621e4713820d0b8e171440c85670f92395a80ac6210206068c52f84cf06b2398c26e94d1020e1eec85382472152087410c8143010e489489546218c423dfe0df839506b20f940de81c103360dcc77e86b71e0e42a44ab800f1ca300b48f246218c423e041f381a30a8e13a453981ab14be236c53784cf06b2398c0cd83731dc63a1402f87111876247c62e8c5118aa1ec46b88ab11c2636447138a530b8a171ca508f551eee09ac10c8e5b0d4e1eec85380df021e05aca9b81171efe394451c4f7fa9421f0c3e4914b052e15ac17c8b71058239165d794c28d4f162446d86a70ace158c05887cd024a39143284f7784ea35ec1224f5584ce4b72310c1a314e606ac1ac8e630c4209ec76680d109ba3ecc61b90a503323524683934e986f057c83e8ee31a9208141f2819d186e439a351d0a502ae043485446218c421e0c13483591cc6137410c85570d463ade74282051f1e06740cd800f0d6e0f948b98f548d4713740d18a7306b2398c6bd86fb0d6e1b546a4824b1cb654ac1b04621834629cc0d58a5f14de0d647318edd09ba4b7435183e5033a45e43108eb71af61bec123924b1317439c42c898a9d6f0d647318edd0226068c5398a5f2a760812310c1a309ba037c97241a386b2398c0d18fee8c0b1e243c08ecc834745bc7c0854503460dce10e819b0f4e09120d1d16f0a8a3e041ac8e6303360b7c74281a318750b7e0e0945083470d6473184cf1f0245bc2a2833b00be066c28d851f09d2068c388870905be18143c68efd0f761b8c37e837311b6247c62e8c5518b61ec45588e27041a171c2e288190ace158ca5087c31da634f493b80e302d50dce77e86e30f761e3428f805f1f020f9c2a2851b09d20f041e380eb02c62b4c120826706e604740b58add15c236cc6d58e27183a4cfc40c87c3245d0dce075878d1d6e1ec45aa8d710c4205ac47088e706f20dcc08b82f927ee0a5c54d4eb79786308c641933f0b8a088440c85630f9a1f0c76992931766266c5e8c9630b3d1886075878d0f6235c4558816b212e049408b80b1125a19e42f29343111218842b385651b0a3c041bf4621a7e63adc3104ad380460442302c4cf0a3e0d64731916f0a8a0b7c7c0833b00be066c0d1909b04963c1c35b8d070046396c37e86050bea04441e0460581be146c28f88db123e54ac62e810f0f621a9c0588411824a05aa19dc19b1dc6081c0e082630e1230ec99c824485bf1bec6bd909b0d6d068e1ac8e631fde0efc1e283591cc6147c7c0854505be1acc0d1895721361044367820701260ad216fc3591cc64d7c1e5851f099e3e0427482df06763bf2207c26d15a60fb219dc78d11b61ad40e0901501422bac0b9891f18a2316c6c8820d0676103c40092b0881f1f345bd881912c21c4439589be867707042078e851af64aca16fc3591cc6147c2a28f8105be1ad40e089ef081e3a146a486fb02e64aca16fc33b06b2398c9af83cb0a3e236c26785451f0213a41df86b705be2f44575817302f2247c1138c511b221814138878123b23a12302c8db1eee1f3451b89c10f16181444e88c497a33f0c103800d027a103c0c190d101f10b7e35b83591cc64d7c28f84cf0a8a3e045e880a11efe53446a482df033e0fb27bfc2710f024caa19dcf7f02fe05f40bb83591cc64d7c1e5851f11b6133c7c083bf0f1a405435a877d0ef2247462d820d20ca3f0c06e889f067541961e583bf0e2220643e686850eb2173280ac6b703823b8a7bfcf8102fa4ae25e8c3cb11b6151427483bf123e1d6462889530b9a36446de87cd2029133e2678a7522dd133e53a83591cc6133c5e88fc920ca05dc0be817f1efe3c0c7c08d5925710b7e6a48275081e0b7a5e8c4cf14ea0d6473186b30e921eaca2c883521360e5428b81bf20ea05fc10244cf899e3f2482287ab01be1374a7644cf94ea41945e883591cc613742ac8f81099e427c6628825218646041318789265735248ecc40f1b79460639e905304e93dde30480dd1eee1e2a861ce5b03ea089c13a509f899e29d41ac8e631cc220bc6ac830d1e052f462678bd10ea60294a964bd1899e29d47608e61075e0f1c1ac8e6309ba15647c0826723b22f440a890650d421ebc41787112a6e1d52832d0ff1ab220c25e8c26d1f020d647318e5b1f86352438887550ea6067ca9b90a4899f29d41ac8e63099e147c7f744cf89ba460453a83591cc615648618f810a36419413391d9099e2f440cf909f1e0643fc02480ab1a65) (ReplayFast.packedGroup 6 0x1b5411790c90eb10bce1ac8e6303e6147c534855d078e103c02f807d05e60f940df8f7f099f493c61d447d83e629a417987f706b2398c28f855907ca06fc6c3924f198a20ba179c1f314d20d64731851f10f507ce0f983c705e629f48624405880e1014773885d2382352219dc11d00ca05aa179c5f503461e640f983c710d623c438889271032306460e8d6f1c360cec0fd8e5b014a08641798bdb09aa091219dc5f5034621ac3cc88f10e2207cc4938819183a386c60c8d6f078e43141ac8e6306760bcc1ef83e71dca4c6413884e9099e2af2179c00b0bea068c3cc886b06b2398c7c083e50aae0bcc20984b126f2044c8528ef311ce11f219dc3c706b2398c19d8ee31a923e040cc8557001e08bc61e8edc924f0f1c1ac8e630f7e1f34493833b1dc635248348f81045e155a19dc3c710d60d6473181bf07ca376c98c833b155e34ba55ec86b06b2398ca208f810a8e0cec3598aaf1252412a493c1f52562396a478c1f3078e103c2fa81a310d603ac3cc938b06b2398c7bf805f1cb602640528f0d016636d485282f309d23e041f388f1124e158c83f49278f921f0c99d8b731f7e2f1c493811d059205ac56f8add1a3236aca798624924f34f483f48f18f3203ac40c8c191846305c68c87b11b22189c75d816b0ace158c08e8d010d074f3c91842f386b2398c382931883e7103c2fa80eb034621ac1ac8e6305e623c49c581f3157a249c7bf805f0136396434187cd158d1a0e34190a51a2224a481d49279d661efc0d1840f0bea21ac47881f3157a03ac9c582f306b2398c8628f7f00be026c72c8927158f3a443908ac6924f1a0c8528d11124e40ee2ea90158c1619ca759c1a3081e17d443588f103e62af4075938b05e60d6473190150e4220547598f7f00be2b1a80ac1a3081e17d443588f103e62af41798e911d671a0c1ac8e63218a34444938f7f013642947594f7f840e08140cd8f15837e0f92748c0eb024a23ac3e688191832308c60e8c171e661ec45588e1b1b223e940b593831cee018c8d14abd8e563c520f9c40f0bea068c07588f127160bcc53e93ed024a23ac0f988331a6601f40b58adf15ba3ccc68c8dab1c263e9431386251d7639dc2b185e71ce23efc3ec8bee83e729f49f685f5081e03ac0d1886b06b2398c3df8fc920761ae455e8d33106a1b6c742820704e209940f94abd80fa4a3c4368e991d2237b2478c2f30bea068c3cc8a7d1fa224e486242f38bea068c179878d0f323c9c6628a7d043a50bc8628f810a8a4902179c40f0bea03ac0d1886b27160bcc53e88f112824e22478c7530bea1c440758cc120fe158c2b38cc50ebe3c9c80a8bc317b2171431285890bca23c40b58113024a1a1c5a848f195c22ce484b8fbf17de162ca7a42f38bea03ac9c587111e2a30ec3a68f7f16aa2ac47d288f100c601bc2fa80eb1f4a1c440b3909b11d62af473b82f327b9426e894904b9a2245e434186070ba219ba478c7b102d6044c092868322f24054688801111e23aca7bfc5f50e223c540758bd91846189440c85e50f7e1f343418d110ba223c43374f1581d64e2c03e907f0ace3c5456f8b3702d6425c93c95449e2b03ac03e907f0ace15949c58f331a323e943128f15202a308c40c87c31efd40563d88d7102d6425caa24f7f8ac601f43e4933b1a7a3efc08e9097233205aa78ac0eb022e0c5c2f8816b20822b746d98dab183a0df41c08a2f10312abe35a904a8c7f20bca098e848adf46cc4a6440f86b2398c2078f81033613542b78ee315d603d478e456f837a098c7758240881f103c1ac8e630c7e15bc0e081bf037a0f94775819b0482087410c8aeb22e915be20783591cc6164c6a4909b292d103e207856f01262bac1f6859301ea086438281ed2899188632385c48adf15bc31081a3081e0d647318aaf0ab229fc75f81c1037e06f41f28eeb03364ae410382412672087461d4ebf9a92493c0ce81990d6e0fb440193bc955f103c31fc3591cc63dfc6ed4621881e405431f840f06b2398c3108553050a2aba310c3591cc618fc781840f0ab20a147a786211bb518fe043863f038207d475f8f1502f23f442a990659e9e42a278acf151d7f103c0bf90148c7f103c2c9c0930c7e2baa207c40f20ca05f42a2817f0b263e041ac8e6303364ae419d877d0481164e207906502fa05fc7c083591cc63c0c7a792b8881f0d647318f81081e164c9f381808b2741947c083e70a3615bc28f88db09d2068c02f80a11b06247c62e8c5118b635c46c8820d212e164c08186930f9a2dec51b929912ca271470b86f68b2741940bd8f810b26431441492b88b27146c28f81a30ade29fc2c98ebea0cb419484f83591cc63e0420783e70a3615bc28f88db09d2068c1df891d18a2316c6c8820d2302040c3e68b7b146e4a644b289671c2e2db48b28721103146062c993e70305427e832854d20db43fc7a78fd39fa620d2832c3591cc63e04940840f827a2bac207456f86b2398c1e590650a3e3e0428d856f0d3a392c8368d07081d41b67c083591cc629f41e5855f080e1a74725942920da032c84f936b1d09427e13881f5106541961e590148adf0d6473193e9079617d40d182a7202a13a47c083e7099e052c3459280899f1e643e688eb103230646118c1d182e34646b78ab11c36364494c8b7b146e133c4b2896312ce270c3138b6916da)) (q (ReplayFast.packedGroup 6 0x2f1c2fd888910191d3e1ee8b7323720a8436cc0e706ad11f67938fb319890e361808d8706b20b941f2953104da0ad40f9840f0346398c53f87570e121d3c4d4821d1f66439c1c4877f1e221a9a180c35905ca0f94a98826d056a07cc20781a31cc6155c2ac898314fe1c244d4821d0f4a42dc76e8389048e014c925838c85cb54c413682b503e6068c1ac8e6309aa066c7718559130629fc23e8d07236109b613b81f3081e0d64731851f1f02146c26a819b04da0c0417295311dc611f472d83cf21890b9615a8f8109aa066c18281a303e6147c28d88db123a316c10687110f3220643e682e4860b331439e821d1d610b9613b840f01d60ad40d181f30a3e146c46d891d18b6083462e8ab118a635bc68c8f33152a3e0427487110f32206431286270f861f248b782e486030ad40d1827703e6147c28d88db123a316c1068c511b22314c6b78d191e662a541ac8e631f021354136819b09d21c4400680b304323c2c120878d1af6037c788862504ea189c0e08eb11032452c3e687c905cb0b9449d86c723ca2dcc1498bc71f220d42172c71113f6270c2fe8bc716e6158c9928756856b103c0f9827703460d647318f7f00be0ad4274851f1f02146c46d84d503363a140e0953104c603ac12282411d6224743c68ad318a6317462880b31e6634646b787b11ae23644313862502d6452c092811d05ca0a4c00f91e5153e24ec5e68ff885cb017c1a8831906da17f45e38a930ace0be405242b586b2398c7bf8277081e0b940e081bf037a54c40f683e51bb64c641808db500163c2c36c91e5056a0c126dac277081e2b4c00790a9004e36d2493c2190482032413c43018d6e08747d68241277a032456942e586b2398c7bf805f081e07cc13b8e851f1e066c0ce83e500923f248bc835d001e086438280c90226053c06a830111ba361c48e8c5d0f6205ac07582e5014a1a9e3528fdc85cb09dc20781f306b2398c742819b07ca3e3c1ae800f0e0a044c0ce8f7f00923f2402f81a322f2053c46e891d18ba1ec40b580e701d61efc6288e130ca619446c88d7101920c0405983cf02c6431435386b70ebe1ff453f82e512c228c44e190f121221dde15f91b285cb09dc20781f3079e0b9486246a784ee103c0f983591cc63e3c1ae800f1d0a066c1f28705029e0f3c8628f7f02c601240648301043206747e481a3219236dc53f82e585ca42fa1aecf7f001a382a180c3591cc6155c0cd83e5033a09dc0f9840f2152003c11887770e0a1adc0a78db7079e0c0485b40499d0a09ec766802b009208bc11890a884ef103c1ac8e6309b21a9c2ab83bb06ba260c7bf89271d223a147c7819d1f9254f413b4e91838206f483249839e4e331439e8fb3043a414a1aec4d906b2398c3538557077633bc20781f306ba0d6c46d89830eae1c2403e891f043a31743d88e91037a4c7a748c21d1dba3ecc0898d7b02d6037c12349838d4e0d647318f7f130600340de8e0b80922b1e75b821d1db9260e1ac8e630d4e249c7bf84d906ba0d6c2ab83bb19de103c8548e910156003c10c81c327463b3496e90a507ca4d1c4c190b705cb21c4172435d89b20d6473186a70ab207cc0d18a7f06ba3dfc4938ac721523a44007821921924e8c7668e0b21653a461ac8e630d4e249c26c90a91efe52147c78027043a07040df86b707ca36d636c91e4958f3dfc00681bd24aa012475b492781f63d7c0158e8d037a08b476e435d83e613641ac8e630d4e15640d18a7f0e220d741f281bf249e249c7af8f731312248435b8c5b0daa08346a488191a0e1efc56349278d4e07cc26c83591cc615640d18a7f06ba0f940df924f1876249c4c493391db61ada4c4c98921ce4a7a493c6a703e613641ac8e630ab2068c53f835d07ca06fc9278c3b0aae0eec677840f215235ec99c8ac71d9a262410c90b7186e0b9441e890725910d760f984d906b2398c3538559034629fc0cd835d1876495410e931c86bb136435381f306b2398c2ac81a314fe0d74563819b0aae0eec20789271dc6341c02481630496003c36782b310e9249e0e081bd2672249a1aec7fd06b92b1e13d93bd037a1b3c493cf5f21510d7626c83591cc61a9c2ab88031af61adc95c86d306ba4792353c4d906b2398c7c0819b04da0bcc7428f77043a1c2466281f30a36147c46d81a3081e13647c0819b05e60d647318e851a92247c62d820d18aa389c6288e1318ba2ac46b88a9504da11f4760871100be13a410e821904d630ec9f985c529421a9c08792b90f1a42cc40c86e30f861f34493915b2649249e00f856b05f23b4c1608bb30b3d11f61ac8e631d0a07cc0d18f77043a331453f870883e707cc15342f3837a098c98e426d84da3d520f9c3591cc607cc28d83b70aae11f402f8ddb05e606fc0a78155232911f62fa81a306b2398c0f983b71fe229f43cc8a690a36155c20780eb1bb606fc179811302b6053c0aa816b0f9a003c6d98f8f183a1c4440c42f383e60edc1ac8e630a36155c6ed81bf0bea068c7f88a7d0f3229a4258840f01d621ac76e827b0e0a087411787bf297a3adc395922510324cd460c83131fd107ce2fa840f03460d6473181f30a3e29a42ac855d078e11f43cc82f309aa12c407583e50826249c0b58adf1e6634646b78fc11f4a48843128a011c2e1dbc55ecc9313b1249e0898125215923c64c492f890f7) (ReplayFast.packedGroup 6 0x1b6406182230a96129c5df42238db2398c2658247048a07f40b981a30446281c83a9067079605f428488db106a52fc94342238db2398c265824701be4e442438479087605cc0d180c3177e12bc0b68a75062624846298c551e66294c1a893f706a60a542618b8b18420f744b389a1133a1c844a741f99cc6132c243847902e6068c36c80c30ebe278c11182472722037c5df816d14ea152c3e884af12420c4c6298c511e6636441a88353052a130c5c58b8907ba372c2838967146a222c51c41738db205cc26e81f90f4e356c4938aeb048a081c1118e6283f31b6483983cb0eb213741da83bf14be1ff477e892118aa294c383819b0462377c2ac843b1cc607e44ef84af258e229419e800d01a650543868d930ffe202642b83688e1b068c36c80c312c226144d0836913021a12383c6d920e60f2c0d180c3078a0efc4908c5d1ae205cc1da87071df23a1402f8aeb0876398c0598487264d1c1e3fe8efd09ba297c36c87070e1a0714775824110124bb46c948098db21ff477e81c51dd61c2c38390730796068c3ac892118b608343c685131bbe08ac4af932f01a202840bf898116a21f3c40c47fd83461b640619073079613740b98a5f1242315452989272a4a092c78588091b7a3bac81a893b038a10ec2a4899d0ffa25846c9492783461b6406184dd14be066c6ef8559124e398a404c6d9049605e477c47fd8db241cc1e581a301861d6426e892118aa294c0b98a5f0d6e20240ce87fd2a4a15646de843b1276267448090048eb313740b98a5f0db241cc3d995051daa20bc0be87ef2172092a0b9c1730df635ec52f81a30db2030c26e87590d6e27743c18bbe8eb31b4c0ce85f7aa4a36f20b9c7110db241cc1e581a314be05cc4ed89df13ba398c66284dd0ab2377c524819b2a4a3bf43dd937f0e021bf43e78d4902fe334a0b9cd1f0bee1b6483985490a8a377c28c85130796068c0618a5f033605cc3d990f702fa092a0b9c7110eb21c0437e8d4915d605cc0bc817f1e1609049bf895f0f9e2d423accc2d0da61d622fbc6d920e615246ef83cb077e0f1452f81a30186028477185f71b0f2a344624d1f94be3852453c8a70cdd046e18c88d10705045608d81151a0130de26e9256986b4ae47858e8c93631474677474386261d0a4d4c83313171fbc6ac4989852e45fa493ccdb1a2521ee82082f890eb23a441d47fd8346377c2a48da28e9f05b40d146d98242068a351c4ff1f7d089e1028f0306b606fc0a783e52282089c3f58278881f49c408f8cfe86b708147e18f1486b31c7c76942e5877613a47c0854707060ab430642b5800e2dc438c82768277001c54f8d0115aa20ec86f88d5027509de038801f0b8d09b66808d85164a259c1548843133507ce6628f271cb6054486141a383e6103c0d183591cc609dc15a871104da0b941ad86a30f321b64384821d0e9e06fc0f883e51bb63eb412089270ab204444d88e508e9f087476e8fb326c61efc81846d99242314c62d8d6f041a29fc40c85590f9230d2351c26d056a260c23e81bf1bb50d6e172826d056a09dc0f9840f03460d6473186a3037e07c41f28ddb06b61b6461d874d043a1ff41208927022200b443a46d984da0d6473181a3081e07cc13b82b505ca1a8c0df8ddb06b607c418283e5037a07045ed875921523c1c3698e5102211a8e075871108fa493c3cc8c3b1242314c62e8c5b1a321ec410686250c4e1d3c40c85630f7e1da443d935685cb09b420782b50e2207cc13b81a306b2398ca98847d05ca248462d820d0db2155c2ac89890f2220643df87c104f63b34a208e3d0d460f3c9a0498988fa493c3848c3b124231743d8874f18b6083462a8a5318a635bc38889890d721aa43cb893f24761adc40c8a0513f6266c1f490c910061bfc25b89c10832086413d8a571f7e0e4c6098c370fc9262692787091876248462a8a531c4e31743d88c531e6611f4388887b0b8e262418085c49313493c008801f01ce0d440b5831302263b7413d82190df62014520800f0d6e04947a686d5009a352243dcc3b00be01c40328d49153e1b5482e86ae8e9f493c61d80b301c21d3c0b5805f00fa3b946a483e503321b5400789890d6d1d3e08b81191c791b6623e924f0e1230ec4908c5b041a31545298e2718ba1ec46298d6f1e661c44258887b1a92017c2e285c707120e34353830101c205ac05e83528d4f007c36c438d8d86527a1c4c7911c3a2062180c59524c21bcc5d1916119b10b9615a826d2a6211f4207871103e609dc0d183591cc60b941f28413060212c41c48705244a3b7413d9259043a08bc8bc8c3b1a921ae402f8e5b1242314c62e8c551e6635bc3d88d711c4e294c89e92790b8a171c1c6816b01ce03849308ba322c227f44cd86a592ca2db21c6c16523de0d5c1a9801f017a498a1c4c3011b0e0d6417283e5056a09b4a98847d04ee07cc20781a31cc60e342ae86a50712056c0a8822f079e396c6a446a58e9e4d8c48e8c511c26044c23e87cd0ca21794353821d043208bc61d8d490d4a449a353d363123a3144709811308fa1f3432885e50e9e3b3412186fb0daa1a9a3a7cd071a3d1a9e9b1891d18b6083438888190f2e314470981130ca2194c2588c531ade44f46c88c5d15623ccc12181990e9e1a9c3ab474f88261d643a7898b001d1d3e9b181130166053c1e78e750e9e))) (q (q (ReplayFast.packedGroup 6 0x1e343cc879b0f263b4c5f784a70d063d4c3df8127105a34f46e2871100ee171a253c5652535020e081892118a2364446d8509291e316c1068c5d1562314c79980a10106129c95087d10c1e350c7d28a370a1f259c5b644458a12236c70f892118a23644a478c5514a631745588c531ade346454a850f0fae15544fd8a05264a288425f8725133a11145b64555927a24fc7698f53024e34f46e280ed0c4d143e28488db1c3e24846288d91291e31547138c531ade475c94c8a3712c6259c77984bf095e2da45b6812717663714392856b199d08ee36c810302e6068c342868913021f449c7412d8db205341da92808107040c050850911b624646298c5d18a23ccc6b88ab11b22129c0c192a11f4a3f04257812d024e020c1bf8351057a4722041cf331f4a02841b6823b000e361455f8083212d08ee3a9829705f20bdc00a843b2536081c11d8ddc895f236c48c8c5d1562314c1c183851cee046c15f90411b0a15cc94d44a791b6044c8698383070a046c73a8011062e0afc79a8007157e020a19ac6d908f20f149f041f991b224646298c5d18a231547098d9114a62ac43ef850902664b0c8eb9299291e28dc78783831cee258c4e28ef1062e063c32a8ea91c8e536c2ba929a831f0c5c8e48f8521e22f1c1ee8b73097e11440c783fa82e7068c36c80c302e60cd4253850f077e0f2c0fc822382661f7c46d85091c3e247c7128c5d18a20b045588e131b220e0c08d8e750ca2523c51b83170ede15520fcc4a703461b64061850f07960cd40b988db077e142408182230fa224746378e1f18a631746288c5b12ca258c7998ab11b22083451b81f90c1e3b4c25781271ce512be2578dc5112603b4846460f8e421e5440c44af8aaa0c54246835306fe0d3c07691ce83f31b64287833502e60f2c46d81a30446040c48e8c5b041a31446c88c531a3213740fc941721a61f44284878f22962064312898101be0284257455593ae32345498c2516e6250c2ba8c588a1f129c0b981a3066a14240fc86d901863e1c0b68a7511b61f4448f8e1f18ba314462a8c5b161e2ac47098d911c4e08348eb948f12c6259c28781032226260440c87950f1e3b4c5d98ccf0aca34f46158127064a0e0a287c5090fa228dc09983830ca2031424a914b214e32346488af9161206e410b825e894f07e436c83c5094e41d450a8556894f155428786d91b060f1419a81f902e6068c26e9113282e202c3868ee5040a30ec2538537085a0c442ee82b9203d129e3d38d5b094a129c123878b0c1e041a386c4dd03f21b640d19417078a3e1c6c1833502e610bc29b867107c2129415c87708aab1b641e281f914ea3e1a287c6d9078a05cc0d183350a1207e4061816d0fa2260446d850f090e132c2ab84a5122e31746288c5b1562364410691d7291e28dc40c896312ce1d943c69391048e041c7758795006e1abc5b98aa1191a0b448e189d68a1f0cd40b981a302da1b646c183c503f213742ab94170a6e0f7c21683110572407c08288bf03021a7c869433583f205cc0d186d901860ed4833816d14ea1f4419a850f1b0615544c0870d122e316c10688190f1a137472a8557155e3da40cd8f0b045609120cfc6d91b06068c0618d49040a067c8b18f6907ca1bfc6f3470d8aaa068c36c816d076a143c0b980c3119623640a69121020a03d477582d72a29155636c850f1b060ed40fc81a309ba505c72a898f0bba061a287c1a302e61b648338a750fa205b41da81f9018613742ab84e91ed214541f3850f01420cf48408181030e037c34288d9020a066c77180f51dd6081ca5e81af122e00dc388875f0f4e314c62e8c5118b609147998b0f1b2208341048b7b291e28dc40c825f12ce1e5409486af153e385c14b848d06ad143e36c906714ea068c0fc83b509ba155c7b4816d066a05cc3e886d903462604061937f03364ae41228f0b04562abc74643358996143c2ab41f98db2398c23c846303f2024c57580870aaa0ed4287898f066a21cc1cd45558db207e457580b30346030c23c805f1cc6121c21d81730e9e236c48f8c5d1ae24c9c17e82931a110cf6347906e84471b64344909483f305cc0d186d903f21ecc77e816d0fa24dfc38882231dd608ec0e28ef88447068c0fc87b302da1b640618479124231446c88e1318ba2ac46b88b0f02e61f449bf872113021c4477e86e30f76398c26584870876088c1da85490a12236c943833d022604cc257c68503050cf61c18313095e082411892a904bd088e643818111b2044ca2f86510bce17a45b88b73175e32344eb8ed1007a011417d41f99cc6132c23784790db2068c0fc8223296e0cf42aa870d020a358c125803105c11c360d1833d02da29d40fc8223296e1b640b98e63094a15546b084790186247c6288e130996121c21d87590e1a041a3acc6d90346092c0c08199033a07f40f7898f21a61adc405905a8e1b52dc6b0891f18b6083462a8a5318ba35c43e8820901be3bac07f822d006e1c344c7839b0576015c17b8ef9052a0a643888c3b1032268c91e87950f1e4a4a386c91f18a2364462e8ab11ae22c3c6298f330fa214246a1948f12ce1c1c1c1825f062e06bc0dc93271df22bdc61d8077000d1c1e09391c905ee0db41a8433d9cc6088c25684a5099611e40d186d9018641d46de83bf0796336c1258d87020d088e73184cb0346) (ReplayFast.packedGroup 6 0x26044908c5318ba315462d8d191ade2ac47138a53041a20643e287cb04ae096408d8463098e49d449e8ebb0aca1a5c1a58846849b049c0b9808303461b64061832d049a040c3cc83351242314c62e8c5518b62ac47138a53041a20643e287cb04ae096408d845108c611bc1e284a724ea131e46b88531c4911be36c92152501118e2e28cd70ac6005430185650d5e38947968ac500760202228c1a302e61b640618127049a0cd4041832d02061e644908c5b041a206412c82570f961f146298d6f0142444c1e284510b4a4bdca0a8eeb1876434c00881990da212c4125877d13d111460b986d901060cb41268921066a040c3cc8c5b041a206448087bf0cde1b641269113078a02840d181730186049c19a8083065a040c3cc892118b6083440c825904ae1f2c3e28c531ade34642f286250c3e037c07692a10ac21b4486986670bc612c40cc931504950cd6041832d02e61b6408187990346030c388898101420cd44908c531a324bdc2f188810ac211442f2861e88a3028448385a30cde19cc3ff87f9028e5382126c12702e6068c36c80c3049a0f1454688c2870f165c745424d8346020c19687cf11ba04cc0b986d9123a314470986510bca316c1068c551c4e09340839381070d0936041832d0db2062402f824d01410e1e36c92810346020c19687cf11ba04cc0938173018624746288e130ca231746b88c531a323ccc06f8eeb1a0e041c0158fc1006e0cd43cc85eb098e10ec3138015264d0cb676a90f70e7a3d3a126c17303461b643e7898126fe171c40c85610f3218da093c0830db2068c1df8127049a532c082928121d64464228424d8db20cb434783bf0106068c06184d9049a11e46c185570cb2377a126c4d90db2020c1df8ae703460cb43478981024e040c46e87cf021205cc48f8c5b041a20643c6824d16fa091c6ef82e10aae12a4731432d824e020c36c83bf15ce05cc0d180c30f320e1c21d892118aa316c1968a53041a23744688685130248ec40c93451a4e18ca1c3c6d9020a13641df8ae702e6155c28c9006865b068c09386d9070e1a140998083077e2b9c3e7832d02e61e640618c5d18a2316c5588e13041a264432986511032514c30785e70e221abc5b8810516922ebc0c0911908a2058401b80510b3a08144298e63090e096c1c044518db2041426c83bf01a2034c120819b1bbe0b8423c8556870f0cb40b980830db20efc57381a301861a7c26c81050302434c0a3948516fa1df469c8bdb29c10cb604186d9077e2b9c0b98799024e068c02f80a115d6260434f80b31242315462d8e27041a171c2e288190ace1f143e5825704b2180c72b8e24824f020c36c83bf15ce14741c3832d01260284575898f01ee32fc835869f024d0cb636c810506590e1e28e890d08a10cb636c83bf03120e1c36c83bf010605cc4d884d9020a398c23c846308de0cb432f890909a50b9e41e82e689a738ec0a2936e88a31b641df814d07420cb41978e6315d6155c9e691a6824f33cc09343878db2042431784d2824f1b6404183bf15ce068c19e898102061f3c08488190f1a134a041c1a30db2030c0b9812701063fd453f83bf047620a408284d2847741ac76780f715d5020e04188d903461f7c28494c101062364a5f808311b24f140d186d90186020c46c87df02e6475c4b389630a12270c4e38127031e04cc32986510476388c1c3423b82e627140d186d90186270c04188d90fbe475c78289630a12523c093818f1b0611e41df8bb710761abc48e8c53047616742b48847088b0a4c32b438795422d2412d8387008a0b4212dc0c5065108ee36c81a3018605cc0418127031e360c23c83bf006e163c81281890d3229fc7fd418f8266142446c87df1c3e389449082c1057a31746288ab11c2636441c186530ca24a64a478a37112203141948b4317620f745498c250b3a0a6c2b68c60824f020c46c81a30fbe05cc36c80c3024e1424099891d18de3c3c6298c5d18a225944b189671e662ac47098d9107060e1473a86530ca228dca50876f1de208ec0c784af1f4a12fc30d8efe84770aec18b817303461b640618479078a360c18882d122920a4c5958bad17d23e142b98c60824f049c096c6d9076a41ac9779280824f1b641da81730106068c0618127025a10ec7318487047629fc830423b91b2245c62a8a5318a236447098c5b18a61f7c34c8693247a48ec2538e9f0476141c25f8e1716da1abc3c985e70ca2096c3ba412d810623640b981a30db2030c093891718a60ed40968a7f10561a644148693094e08ec25885571ed2066c61a423b91b2245c6288d9118a635bc3ef823b1472523c74f8967088908ee46c891718a635bc3ef85010a0e08ec35484458f363bca11dc8d9122e31545298c511b22314c6b7823b0f26111451889fd12ca3a2a222c9f3144626744cd84510e322db211dc8d9122e31545298e2718a635bc50092031de627148a18719247a10542e2412d8db20ed48304127a0521b646c181730346030c53f882b1ca9020e0b981a30db2030c0418d83024e54343448a7f2051049e36c80831b060f1423c81a30a12236c48e8c5d18b62ac4106823b29be061c08990d3070a00b4a4440838db2020ca658aed0475020e0d186d9018605cc081892118a631746288c5518b62ac46c88e27041a08ec096850911b6523c70f8083088a)) (q (ReplayFast.packedGroup 6 0x20d484287bf19c626443af87e92246088a231c29920810cb67758037020e037c0418731065a05b219ec5631e5a51148fa43358106116c6298c5d1e6635c45588fe3212e0bf49dd8297117a13a4796432d810601fc09988dd0602526471b8c5318a2315468c8e131c4e39bc2e3878d0c2e20c43df8650849b014c041819f00aa116c099818907962374126873100fe52640b98e3718ba31546b88ab11c4e294c93c909722060bec7248d85070613f488689a08603020c0b98a6a849b014c0cf805503120f2c46e81330106093453a8a6b03f21f7c2848e0f1e1e31746288c5518de387c6b88ab11c26294c4b18e750706194c257831729b601cc93c424d810608fc418883519c61d143c18247048613540d6423f9e9e1eb40c68739047e20ca0cfc0ff2232060a02ac90500a601541e5819f0ea220d44198f4f0f5a063411fc7031d01067e0cf81a39a6e3d3c3d087ef189d067e04181739c6e04b6284807f11ba04cc62e8c551ae22ac47138e751cee4b0c1c2838302360c5c94a844f208236142b680c383d2171a02ac18703123bac02a8037020e037c777850911d6241402981330106030c21d89bd106a1e347a787ad0dc63a0403f8e6f1fb62f6416082bd16aa35c45588ee105fa0d141c140c3820e037c777850911d61f7c48281330106157c2588ddb047e104c41a87110ea234d403f875f29323ae42c690dd27762d2c5a78dab1c4e48bc6c04053878a061c0c49119020a3bac029812d08f62414061412d878a0624775803721f6142447587df026604b4697891d18de3174628896512c6259c5588e13070a410ca2f412d878a06247758037020e041487d808302da049e398850911d61f7c099891d18de389462e8c5118aa258c4b382d11562384c6c88a53165639d408d8651146e302c5f48b650bce429c2298d2681870f142af831109aa0ae2041c1a302da0cd423c833501061b6412683b520c229ac09681a30f9e030c34f830108c5030e0b981a30db2030c0cf8127049a04b44908c5b041a31746b88c531a320cd41968129025e020c1da906114d61f3c089851d01420cf40c087990c1e037c98394530d5e189c21d8a9f002a440a19ac24d01061b641da906114d605cc0d1875f0f8a1e44255892118a6316c68c820d10321c444c080a1067a3cbc06f8181028a263c09f94e1033234e4652419f81061b6412683b520c229ac096851d066a1a7c0cf44ab81061b6412683b520c229ac0b9879103461f1409686851302366a196c32d08f3020c36c824d029a0ed44868f670576418453581a3025a1a144c0851d074205cc0818799024e030c4908c5318ba315462d8d6f1ae2294c10688190f7e1f2c281893f0d5e15a423c84ab268915a604186d9049a0ed48308a6b02e6040c3cc81a3025a1a144c08c5b041a20643df8c531ade05344868f670a3a155c98c84b1086a28044e08a56895725844ca8a5705f622a4255806b00ee47c419f450393f63364269c9c129610cb612680830db20ed48308a6b02e6049c0d180c30f9e0cb423187991242314c6288c5b1ade384c10694530c1e2dcc6468451119e17a432844638346020c36c824d076a418453587cf0a3a05cc061833d1302067c4908c5518b6389c529820d19b2268c40c8419082a1e5c75e85c50b16520a0cfc6d9020e0ed419e819f03450cb60d180830db209341da906114d61f3c1968300833f11e46c18e552242155c4c784c916fa067c38090b286031b64041824d076a418453581a3067a2604061810702e624fc093892126fe314c62a8c5b16fa3ccc7138a53041a263c40c818113f2017c57585c70b8a02cc180801f19110cb60d186d9018605cc49f893d010609341da906114d61f3c09681270f321a7c4908c5318b6346410694531b5a0cb45d186250c3e03b42bb43358db2028409685dd1ca90cb636c8083049a0ed48308a6b025a1a7c05081730f32068c061893f127a1f3c0938e8311aa245c62e8c5118b635c4709820d0ca620642cd88530e2226643de8e55052e0bda126c173024e020c0d186d90186093419688dd026624746298c5118b635bc709820d066a1a3c34c87990f9e183c329865128a626442f38b73191a114449e8e83098e140c27e8e8a88a327ec50284b713b10cd6093824d02e6068c36c80c3065a237448e8c5b041a31545298e2718a2384c6298d6f0266020c231846f066a140c27e8e8b09a61efc3e78a6b0d2611442aa87110e4a20bc357878d1c2e12fc50245559d16268c8af84151c2e171c2b186ae89a7068c0b986d90186093419688dd026624746288e1318b60834231846f066a13f42818e8b18aa294c04186530b1a134c4c0881919a21e5c91644d3865a09340d1813311ba049c0b986d9018624746288e130ca61634328846f18b608342318c5514a6314c0418a6b0d2611444c884a71d061c9493a446f8fb63992231c6d903461f5432885e70ec61a4c4c08818866b049c126817303461b64061832d11ba247462e8ab118a604cc041833513021c9453586931da611442538f52866b049c0d1832d026609340b986d90186237448e8c5d15620e0c18a83171c4a046c62d820d18aa294c6288e1318a6020c19a8a6b0d2611448af84a72081114636c83c520f50cd63e7869f103219442fd87971bb10cb6126812702e6020c0d186d90186040c34286890f32) (q (ReplayFast.packedGroup 6 0x1b6c8bc44998d0a040c04585a50306178c06f8f1a87f744140a5868502061efc2c28d8a84bb24147e641e38206040488983cb076a10d4041845b0aea3f34a728a6b11b6383c6298c5d18a231547998d711562364452985970a12097424c81131cea0e141c18e77095e0afc18b91c924f2457c4a084bf03c60fea24cc50911b6040c34281830b36037c775943f1f4a3f0401b8711095e26844b3870684bb142446d805f18fa0bf417d9097220602cc14c82bf23923cb494c825d0931166e67186850206060ca838eeb1e9e16946ee85e3053215846304597a2263f342a686850206052c6b391050b0a4d322bac685020601540a591050aea147c40293970b0b510410e800f0b4a02c22bac101086a444c1da83cb020601540a580830e5e116c4908c5514a626844d18c5b041a31446c88c5d156235c46298d6f1a323ccc34288db188e258c2ba881926f2161435c893f0d8e189c30f80df0bca060c8df8c7d1dfa356c35b4585944228b43e189671a32040c99d8ed31792161441c894510823efc313861f1cea02d42fe458595b23a5c7a98319112e0dfc8b782bf026d15d64b189670f2a1e3c3cc88131b5a2fbc62f8575129e3a5c14a83f311e915d622d88390532251497a82f71f7e019c039918d0ae713fc2b5c48d146d10d61e2911285d310d443382e88a6f227c6b14101877e0402281c93b137d130e28a839b084e1572080cc870d0a408c0808c7d21a6061a252c5a5039d11e66ed808314ca156454e84710436091c12081d30db600240d643359f061e6440c87cd1ddd08ae1c2848f070107e646e81f91da62fbc5d3822b0bd24bd2115c6250c3e03b433f41f98bce3cbc328861f016a03b40988ffd1b4d0756a3683d7252505fe62d820d18a236447098083020e23cc347817f0f1a42cc40c87110e5e07541f6818318fa022c10c81cd09d2147c2a285490a9a2dec1208961143a26fa0e6c3ed03a6073456841d58d1e025c2be81830bc6044c95a417f8d1e041c6288e1318ba2c040bf818302260fb4328857d1cf105fe47981070106017c63e80971aae08640c58a1d048e153c2a284d51bb6154c56881ad035e10dc36a89bf08b61cbc0f54173912a2474328812d97c6316a093c1070d1e0622029c05300ab0a04041405382da014c02a83bf024e05cc46e805f0266020c71b8c5d1ae22ac42814055824e05cc46e805300be020c02a8c7d0d32025c9e980b301ea0344069812d02fe091c12087ad035a0f841ef84012632157c29b8a6a82ff020c0bf845b1b4a246415f8c5d153e35c4881417f9bb6137434c890517da1d442b4846508623622093c17311ba014c02f813301060f1404490fb012a02dc0518eeb0fbe049c05983c501061364126822b0e62228c75c86930b1e2a7c48b85671c6631520b9c8dd00a604cc041817302fe022487d8095016e028c77587df0a1207e426c8479049a29d4398822b11461a4c4148247122e082462e8c5118aa2c3c7098a5304be0cf44c881d5224508ae06880d3048e09046b187ad055a06b20fcc05302fe028c0b990fb01123bac05b80950106049e252818501aa049c0d1c18d0b0905fe0b9805300aa31f434c809727a603d406880d3025a05fc0c683010ad2091c0fc84dc82ff05cc0298055012e31f407a869927a60344069812d0166237402f8133010638dc6298c5d1e6635c455884fd098615cc777412d89b2407202ac053010616d40bf869302f604b426c81a300aa3fec45e8de9084a1e8424183e1080225620d1c4d9120a3bbc7fd8dcf08e2358c01382e0825b020c19a8e37025a3bba0bfc053010616d47f08185020a08ac0834173a33a014c0bc817f077e0f1446e805f0266020c5aa8d71156213f40b98c7d016615ac26181a30ae7116c99344c38266237427e80830a1239dc961811b070a0e0c8e482c1107653ec71b8dc71b0a4ff46298b8901da15cc2618d19108e27e4313456b89fa020c0c683011cee4a5422d8569920a1d4441a430194d627c20b9c0830b6a0c04115818d02e620d441893770fd21b54652422b81060cd471b812d0345014e099808300a61a74349869911ba08ac1e283bf00fe38dc62e8c5118aa35c45588e131c4e11bc19e85030ece1aba281c4fd0956140c2218e1689fb13f4685450385fa0bec14c8297057a3cb427e8e168957113c841433d8bce1f5432843359c6e31547138c511c2631745588d7100fe2374099845b0e6249e484b8fe32206088419e85c68457014c34e88dd0d321a4c09980830456129403f83011c6e317462a812d1ae22ac47138eef08b61cc48818221066a3cb407284fd264d129634e86990d26020c87d8127824e11ec48288c91f0d049e3ef88dd02661cc40938069293508ae029869d11ba1a643498133010613640828181223208ac87d87df0a12093423c8a751052091c48b820918ba314462a8b0f1c26294c12f89910ca207542f394fe88f313640418ffb117a33d42368de9094a1eb4196c1ad0481093623d89050abd08ae88c810509b208ac4828eef1ff6373c23882e08457041426c808300aa3fec45e8de9084a1e8424183e108020904068822a80ab1a7453a818f14d5014e02983bf020a0622029c19f00a6015412680df020e0cb40b68133010638dc6298f3308f229d45358fc11f4a142425744799c6e31545298c511c26116c099823f1062) (ReplayFast.packedGroup 6 0x2b7c77a8d6f18b62ef69ed8bbd123930d619a843b089611242268a030eaa302c3fb8d671f92236448e8c531ade4f6c3c691ab1ebe067471c4c09866a10ec2258449089a280c3aa8c0b07de0fa41f38bdb123a314c6b793db0f1a30245f64c0b811a06f41024c09a3563d7c85484cd1c123dfc0df805f08224ac25f6cf3b11eb055447a4bdba7ae2ef63aa878d105e298c46c88db1761280e1f783e90f324f5c22748f5829e46aa227c33508921134694433587d60fbc1f483e70876020c229844f11ea3e04501808313e21e645028c9f041a20643df828b078a3bbc19a85571b16052ca208233016e0602501cf81120a1574760911d075e0f14075835716a63ccc6928ef518a6327470680eb1f0224143fb8a030f1a20bc29a8cb724c9280e50189c11f62364a47ac083089e114c1f3843b00aa241447a8f69075e157247ac083089e114c694843b0106114c02a8905089e04841e2855d07ce377c5de88db11ea4f6a5dec78d0f320484482902900a61a245de4bb182b6359c79d4b8ba6963f4a5c4c565108d2df6686914317ee194c01f82ce95cf162c37285c495b317d4075816b15be34642f38e990ec21892562c58f0b852afe492935a955f1d549d94a8f81da2a3a524ca37109628d2510c3cb140f35a473483948bf301d49f8420f8d56253c62f8b871516371c4e785f9041e2e124f8c28d034d278e27c8b7a937b1acc6dc827893630f3443e49a5820e060a4c3c105272206044c2c21918f9260634d83b927a5257e074929c92b3112c21f8e16925f0f6441c88cf1396253448e8d8f13f9249e46e8382920f2d945c7850c91eb315c64e48c3896a12ec70b4895874e45644608be70a6e0e8415791fc912323544678c2a91033464312861f1102222e68c8d6f0c3e21044fd488181d215da439c4b527f521a61ed84f51017275c51944c59b8e13123e8c8d1212627242f68cba849318449a182488e5f1efc3e892fc8e5b0e84242867710d247aa1bbc37705f51c8e695863920291c5e076898683f302fc3b48cfe83a342948bc8b50801b003409e81d2834f07440d3872f1375069e145872f03a211c41408f8117da2a7410d84651bb61cb438881f91f3e091412381a70dba3bac0bc817d15a201642f141f99016374c3978fc70e5a078c46e81d108e20a047c08bed077e2a7410d846508f610ec39187170f1a24746298c5d18a234646b88e1310ce42cc24b81e70f7e07e2433c97d1006364c4f38d2a8cd7277c77e866b1006364a405cdd30e5e3f1c39681e311ba074423882811f022fb41df8a9d043611946ed847b08761c8c38b8d8b10163e7c3c6891d18a63174628817f1a3235c470981e703f1202e35886b31b72125a335c9a712fa30b20e8c1d10e5e299433584d90f963abc09083be8ffb0a043e5c51f0ab119ae39781d114ca374c7a0872d0e461c5c4908c5318ba314468c8d711c260a040f3828b03d2205c40a81e31f8e07e446e817e83a31cb43e5828b03a20a046e988d9123e31746b883b51e82146c0a483a30576079c0f482fa83a31f346e988d903a21cb43978d2b1e821c8c38b82811242314c62e8c5102fe34646b88e130f32079c0f481f905fa13641df8105052614da0e8c72d0e5e34ac6e9871114de19ac3fe88d905163f1c0298c3709d23e0448f895318a226fc6c881d08ffb1cb43e5c28b03c519ae53789db0f96226433547cb92fe25f44d28c2c8cd729bc7bc866a8f8b213c86b47b98c96194c05f85fa8eeb02ec2fd47718a3e201465e476794ca14be28f852e8eb323544678d0c8e9f146c6774721809a48da386c63902a6182c33c47078a3e29942ae46d99e5e50cc313446389560bf423182fa8da3046473787931a7919fe1e08d308ccf3f4498787391e9d197e2f489c327aa302464e8be322da27ec32884b50fa63a2a32ccecd04ea35d48174655924a52a41f2463391ca1d8c74b858d17de2dcc6488bc70bf6186c30b86030b862f0c5dc81df0f6235c46c88bf518fe18cc20886550caf047c0b5465597de2cc43de82cf08ae4e0c17e899d0c820a6c9498ef1146118ce3b183db09ea1104519899d13e6429a301c06500e21ef22e5c5f50c2e450c38c85bf01063a5c2fa861b0bd633c40ef8c7f177249c46c88bc30f621f642e5864311ca34340b585cd80ca4a0a2e5c719287214fc7ac45a38e3249c42e5459b9bda3a642f491428b2f002c0d643fb97522d1a0f1c08303c6097414083fa8a9b03b40728d0089330f6424c452f8ab212bea458dda89330a5425f8a01125e0d3a1fdc3fb22260f2c0f1825d0202040c0a5849909ba14bc2e68fef153a086c13c91790f7225448684499a20a052c1fd91130796078c12e8103020210d43428799095e022c2d2818301be2484629854d1a321c4424c454d98a6316c68c820d0c4a20642f293f4895f040c3cc83cb02960ed40418eeb001e060c10c805f0b0a236c257891d18b608342a688188b0b147c2bac805288112be10c80b31dd6040c1e5814b076a020c46d891d18ba31446b88d91095e15363df8d8b2562145c2a281cf1a72091a257c71101064a640f484af09d215142a48f81147209044b09312895f020c0e9841325290fee88983cb03c6097408183b5010629942a6855314de236c3cc891d18a6316c68c820d0502052c88283fb10321c4424c8eeb001e0864a2082470482))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cc422d81bb0206248446e8c5318ba315479b8d711c4e294c6178fe30b8e4a448af89a3003e456c8b09147139217cc5d188970646371a0ddc12101061b0c22d87310bea00a403f89210376317462a87b11ae2389c5298fe322062f6c87485c51a4e268491d85790de62e8c5d08a8b01c2167a0ddc33301061b0c22d87310bea00a403f818d021e1364490824b18ba31540c58b011ae2389c52981eb185e2f6c17e85c522be349c37a81bb04ee4bea361c02906662414361810300a622e2361c3330bea00a436183cf024224147ec46c382420ccc281c905031a043c26c8247043a086c69a8a9d105e09ac2ac40298666020c03f85f50d861cc422d8503020600a44908c5d18aa35c47138a5322060bec2e38e7b1c92349c4d0923b0ffa15e2014c3b502061a4c0418109031206142da8029031a18dc45b8cd50d6a1acc3bf875d04dd1b0e19989051f8e140e09080830a06116c39885f500fe1b0c4908c5d18aa35c47138a5305f6440c2e385c51a4e268491d8e7b0af201143fec4210f232e8c59482d28d87140c19983a90bea020c22d87310a3601fc0c6810f09b233bc698824b080229ac0c58483082610a42a78cdd18ba31545808d711c4e07ac17d8e4925223af457d454f9ace4d52281c5030bea0ccc644890511721e7428d808300fe24846298c5d18aa3ccc6b787b1160235c471384ab0b8e17147249291031a142c2588ddb0d4e104c0708d0118ce3d247df892f13961b0c50040e181c204640b5450b8106156421d8a9d05f6121c10d841f048a062c0f5450381061c9c38d87110bea0ccc64489050f3a146c03f892118a631746288d6f1ae23644255818d1e4620bc3df87f711b2142c2588ddb0a9e104c5b68a3113fa2584281450b86661e742fa8711120a020c45c818d105e1fdc46c87bf00fe248462e8d7103d20bf414b82fb18a236443d887270e36156454e84870436091c06f8f1102d600dc08c8a9f23921abc20d8421138a28ea199c083050217d404181a700fe0a3c08188a51242237462a8c5b1c4e294c10685c725220ccc22d8f371346007c8ad87910f822062199c5f5010601fc452828f124231746b88c2f0206069c62a8e270b8a16349488e490b8e2ac446e81070666147c5328eef077e12ac65f8ddb08f22ef43fe811307da3ff454e8011090e142c7964cbf851e020c77783bf14ca316c1068c531ade3ccc0d3846512fe1ff425883891dc2006c6c2834f053232f43cb915c997b316c1068c531ade206450087bf1b290cce2fa808300fe2294147892118ba35c4617810318aa389c9488c5b041a31446c888dd034e1f341999299103212ac8ea4c2f857a3e5a199c5f5114a0a3c4908c5b041a020c0d381030f9a20643c68c511b22384c62e8ab111ba041c03f83bf09b2091c125821b153a155c199812b06cd22961478083020e040c2fa81a700fe0ed40a48185030216d465e845b098629fc452892118ba31546b88e2714a60bec88185c71d7a4a44693923b1342108461748a58a36020c67784d9114a120c200862f0495229628d8429084e09ec5208f668987052428d83b51a6222f49af8ddb084e130c6cc88a520b132f628d8083034e01fc77787cd196e4dfc4908c5d18aa316c6b88e27041a171440c87910f2e499c44490e51eb641641234cb78a36020c6778a9d08ca329610d8ed91d1d1b7608782470496087430986370dba345a141c05f00f60a0c7814c89920a3fca630cd270af1242e7998d6f06a6280419592032661218644c8ce71a55074633d81030c6e3c5c2bd857d10c2242c0e8428f85160a3c041497b919a234c61541c5838a023402e47ff8ffe34ea2d8c97b12fa16c262cc4df0a6d315e4a58b7298131afc50246c9803a1b246e14bdb857e019c17d47f991b623743fc89dd2a7d2ef6041843b08b629942ac413b8ea224140c6868d106904764828f24822b437c4688115022e047409d4a1189e210f42a1444f942229b422791551a9625fc5268ec911322022501c39512fe14646c9473b878a1572227c4dd1422113c39d8d591a6a1d5425884f9123a31745cf854304fe08743f5878b113a48ca227cd3511ba236c3fc89ad1d91112e53890ff1ab23f4a1f7c75514da0fbc53d86c1040e1adc6ac89510dc226fc9db85d687df1ad43aa87eb071d0fa627c93d0866b429495d41c79406054419a8449089a112c1f583ef07d20f9c21d8755089e2ef46c1820717b6298c896897d038e418a5edc7551b06081c10280d7273206646d48d8317b6314c6288f331ade384c1a78357140a0c4c06f861b0f1a091c273849b181230d4627868929cd313e3ef8fec986b263c8904c0991b60ec46b04bdb923a337446d86892a192ef60908150844b1fcc4178f4f12fa36ba0e3cf4f2761054619a8449089a34a450183350892112c21d81511b063c0c0e387eb20c5071e1f38335089605442268a030eaa10ec2248d83040a06fc1f280d7040e302c1f583e9038e0d5c7998d2518a632745de41c781be3a440cc849b0449054619a843b089611242268a030eaa302c1f38bdb01be03ac8d58c3504322fb40e38151123a314c6b793db0f1a20b485484cd1c123dfc0df80a50d424ac20a8c8db11ba054495d4bdb866a280c226844b07d60fbc1f483e718120d5c7998c53123a2f6c3fb8cdd1acd302619a8a03089a112c1f38c351812) (ReplayFast.packedGroup 6 0x48ec274841b14762a443fb84d3159a2b1c08992bb277a3cec13d82790e9206f410c8f112152003c2048332959b2b9ca748dba89a700a42bc84571196213449e899d09a627f2426c84d0bea233ca328d0d0002163c5d4947c9523106c22b923d09de2a443e98a2d28e12a4646c923d00fa2b1c08c811f159a2a449464acda3be51c2563c16b0ca2194c00c80bb295528ee0c68a03a09e45dc30049a7805217d425884bd021e0a3c0c6824704960874144819b033233143fe860107a6049471b82e10a7a31741898ab1124d1ff612590a9033a066c0aa85819f923cea2bcc7fd0b0200a42bc828704fe1a4c9c345798ffa040c2c085f50052269c143827f23e613ec46c87df123e31746288c55173e36447138543147228dc21e8449082a15e44e38b6524ba17124d3c7fd0b0200a425e827f01ad1ff609085818b0200a43fe89a7051a200a4d3c0290ffa041c081858100fe11542fa89a711ba38dc62e8c5118aa35c45cf8d911c4e30bc17d9291051a1a4c8f9818d09f2150c25888c3048e31d410e8b811a6a428c51c49a780521ff408381030b0201fc22a85f502920a3434991f3030a23641d5891f1e6e12f414b82950532317462a8d71173e389c17d854309de13d45b48b2f174e51f42c6858f05a51ff62c08289005116062fa80290b02269c40180d7020653443dd81070ffa28341e688dd1c6e12c46a58c5318ba3144209846b1e6635c45588b9f1c2636440ff939d048650640ce83ed227e060476f83e900be2bac961854301661124501831506fe0bb41a74a0396ca472463682f9069e280c5c0487ba39221ea401ca6d11711ff60a4810329a21eec08387fd100628346a584d108d6149c3829225158d28368548247010e087410d88bb2471269e2c0828f100729b43aa87af105e3f242fa819d07de200c2358d4a9007092c1228f11043a086c0de870925cd16062c080d71006199601485f5079a2cfc349810311ba248462a8e2718a2384c6298f33097a041c4d3866501660c5c4528aeb03020fb440a8199229a1a52332c5f5005212f44d38107079a2cfc349892118ba2e7c508810311ba31547138ab11ae2314c7998a0d26fa060408983ed29f200440cc9295125e10ec3328e48941b248462e8b9f097a284446e8c5b041a31446c88e13156235c46298d6f1e6613e43e6913d2586150c94c84492392385c17c834f0dee280e1b6920e934f041c01485f5124231745cf8a11079a040c46e8ab118a63ccc02f841500d601dc0c08543022613ac497831726420d3a497d1c9151637241ab48038b0205244018755102d242e17e82fb0a860a5c20d94aa902f1a4c0c689a523f22bac0ce8d569007160406b86f50ffb14b40a4937d0f72200c89f90b3033a4e6496294c48f734ef479d847727311e5e4908c531e6602d441f8d6f18b608341c48c511c262064452864d0f2e233c79985b92286489c14c8d0501720d3a078cf33020617d40038a8b1b8a2a4c56a8acd191e2d0c09a80f106a6123c195890b119e204c0b946f58bea00a44908c5b041a31547138c511c26314c6b78f33097a040c46c87cd227a229437a87b90b8e392440c8c990ff91ee601485f5097a248462e8c531ade44f43e688d918a2384c6b887130e3e205c5b98bef24062f1c7a487b88deb01ac03b86f50ffa2062452c83f0ca202d605e80b506a520fe05d80c506a51ff60038f4315aa04d432946f58e2616ec37b865326a6192a2c0c581051e1d5403e85f50052063430088dd024a38dc62e87b11ae22ac420892f30f6a13e437a92c30236249c07080e723a211246c247b58eaa1dfa37ac5f5005238dc62a8e2718ba2ac46b888dd09f24b0c49380b901e6006400d82fd0af2171a2c0c28f0eaa06342c086010dea1dfe53194588deb17d403e8029124231743d880e118aa389c6b88c531ade3ccc25e86f50b8e171472486a7151634045d18f4922c24a2a37ac5f50052248462a8e2718ba2e7c6b884bd0af20bf417d8543052e0a5414c84f509de2da4a558ba728f6170a300c67d0fe916063aa810f031a16042668e0911763dfc0df852702c63e3c1ae800e8b031d5485482471d22092c10d819b117624941ae457991b2247c62a8e2718a236446298d6f087a112429f85410af22b9c3748a388af323642bc86bb0e6a2db45ff8a370fa62dc22bccc0928210f3e0fd81f103fa41a2199c5810dc100a619985790052180453a81030f5e1a4c41883cf010620d437d875d20a222fc459883f00a6020c1da851d121215741a188bd07fa120a300c055079d15e609083cf805217d40d583cf02062374041833308b61cc403f8f371c6e317462a8d711c4e294c2e389a31ffa007c2bc43cf805217d40d5828f14ea180428f88bf079e1b0e26e88bc8c0317d4041833308b61cc4014807f11b63cdc48f8c5d18aa35c47138a5321d209dc4d18ffd0af30fdc285c6c7223d0cce19986c30206014c0148a6f0a16147ca7187b5227e15e42ac8a0d140515e65378a9d134e1802285c0830d8600a453788b9034e15e419985f50206237403f891f020e317462a8b011ae2389c3dd84dd048e12ac948821d0436142c4f789531f011b0e2fa8333005229bc2bc83cf0242281a2f9c58d185515e601488be866700a453783331f8d132e2ae84cb15390cce2fa8029037704840d54029810601fc2fa80290d86)) (q (ReplayFast.packedGroup 6 0x664935898f0346060c06c8aea872f048416ec0f1005215e422b85f50c420b741cb87970a161a4c485450b805215e422b85f50c42040c16e8e3718ba2e7c1cb854309d613a4508879718aa294c7138c511c262ac46b88c531e662374078872b051a39244d0810726fa142c27283cd0302044c1f6920f0022164c14a860585ee0dac1a74593a21a36141c0450b820e1eec854814310990e5e2fa8621020600a42bc82dd1c6e31545298e2711ba03c422b839700fe1cc479b89a30b8e0fc4421801f0a150e5e2fa862100520b7407883970d26546459f43978c4212c42fa8103005215e416e8e3718aa294c6288d9101e2115c39589a312760e5c3dd8107049642a40cd81431bde21321cbc5f511ba13e43e68a87146e270480942dd8c42040c07880290af2115c2fa892f0c42181431082dd0292040c07880290af2115c2fa872b0f76041ca6885930a5a4df4269884d1dba3afc6a584d10432109c1cb89090749164ea688cdd150e317462a8b9f14a6150c4d184e91ada24ec2c98edd244a1e0c10d8ef9045e27ba16ec621020603c4014857908ae17d416e892f80fe0a3439886931216337446c8c5d18aa3cdc6b88e2714a60bec75e8e490b8e268ca4a82d3003e46148b0490b8fee481a16ec4b1029222fc884810729a2092c12390a9033a066c10e821b010e1adc79d83e50e060b7402e484d8f76041ca68824b04f619960ce913e8c4303c4014857908ae17d403e86210cca0a3c3d7879724be38dc62e8c551ae22e7c7138a5305fa0bec2a184eb102e1c443c848178b8a268c4d0858b07ee44323cbc8db1c9919962fa80290c4215e422b869105121992348c4b107a601f471b812518ba14f43d88d711562249c20882fd06260d1406f82931ac5199625880f1051e1ebc1e7cd670c023314182821d079d1886014828901e200a42bc84570bea0a3c3d786210fee297429687910e2233146a689dd1196364c48f896124923152310c5f5005215e422b807d0c42199414780f119ba317462a87b11ae22e7c71382fd05f6150c20d84ef0d2249e488180e10532385c4858bab28f91a463d784e50f2d1996078828f0cc9188601482890bea00a42bc80f1051e19943d784b108ae1a443fe879701be3c4425981550c421fdc52e852d2a5e4ef2310c07d19ba236462e8c5118aa1ec46b88d911c4e26d4310816a8d2317d4014857901e201f414786650f5e12c422b87110f22337462e8d7105fa0fc43fe879701be12cc3484797821e1ff23c8ca5d28b11a4638c872500fa337446c8c5d18a21ec46b88d9102d603844da82fb22061f4c20f840e8ccb1ebc50143338836107417d932d134103c6014857908ae17d4199866501e2248427b80f3a4263172078c66501e603c434980290d2204241d5827f20d51a46332833301e6040c014857908ae17d44908c5318ba314462a8f331ae22e7c7098e270a8648ac12c84f30d220bf417d8299109a229448586528d2300a4332857908ae17d4199892118ba2e7c2a184ed09e609649158c5514a631447098c531e6603cc081806b00ee24bc452883f11aa19342dd858b1342457c8874665866603cc08180290af2115c2fa86651242317462a8d71173e389c529854309d613e4348807f0e624a4417d89a122be4432348c0f1005219942fa83330af2115c079892118ba2e7c2a184f90fee13ac62a8a5314221a4237aca0514021dbc74546dd8e3216ec329864f0ed236ea348c693031a0a444168b130e22457c5b2466581e6052407886930666040c014857908ae17d408389a5030a017c1d5892118ba31546b88b9f1c4e294c17d91030a86106c30287311c92171c75e89a30f224582302c18d02921a4c7e99177102d03c601482870bea00a42bc80f302060ccc395845701e2248462e8c5118aa35c45cf8e131c4e294c5088543051a39248af8d27134213ac27c86651c2e2da463a860500ee3f8c89a460596463714155812b05ee483c88640f1805215e40798103051a1cac1998457020e51a46298c5d18aa316c6b78d71173e389c529820d0a86268c27484d3071203c42e385c52206162c8ad40f18bea00a42bc80f306661cac081828d020e115ca348c5d173e150c27484d318aa294c4d0896115121bd465e881318a635bc62d820d0712389c72480770f2e03c2269c149274a070c575433381e6040c014857908ae17d425884bd096a12ec0848333050e1a4c0c6824b048e08242698133124213dc46e8e2518ba314462a8e1f057a2c3c7098a5304fe2d947df846f24762bdc5f781b90faa097a269c3ab03120614012898e866703cc01484bd021212c408183330d2606341238219116e1b72199c029097612d425e80f3020615e422b85f50e560ccc4908c5d18aa316c6b88a53041a48ec69389a3134227e440c87cd0f821f1c6d6910d163a0bec17b807705550cce01480f3097a042425883ab051a3e3471580870c5e42a2079c12100fa00a42bc84570bea269c14782890666102471b812511ba314c62e8c5118aa35bc3d88d71173e384c7138a5302d60bf417d90970a8648ec00c82bf09d613e4566865101764a540794409831a17d43488d67209e18045408cc5043a1e2c51f860524aa07c47f243338bea00a42bc89a7051e0634144807d08ae51a46298c5d18a231546b787b11ae22e7c7098d911c4e294c17e82fb0a86) (ReplayFast.packedGroup 6 0x25fc6a243cf85120a3c65f83cf0bea107c0148503081213946a58413009213e446d891f18ba31443d88ab1173e384c2a1844d13d60494784892702363efc18b8bcb0b9a104407389a70b1e193c32987690ee927ae0c68a15209d10261e78cbf051e140c0c68029081227ac3fb804915fe11cc6ba839721ea127c766805103de3f9257fc5f5009238241e887f7031a2bfca9c8def09ce43d48648ecd094230f40af8f1101aa334471c40498fee119c0df852b1d9a11f4024828493d717d414783cf197e140c2048e3718aa389c6288e1318ba2e7c55887b111ba049420f84f9246a38941c18543082e11344f58f09062e2a947df8e170b9a05ac07389a70b1e170c9bd865293d717d420f83cf197e0a3c28184091c6e31745cf84f90a8610ec70481bf13d63f24793819d1d0927ae1e784cd197e0a3c28185f5083e102471b8c5d173e13e42a1844d11ba2ac409283831c4a105c5408c511c260634014882f198a08744f585e50c9e16342c782d11656256c03894c693d71e2c45b89ea8a0706340148755109a11fc78891ab043238e4203819d1f922a44536850309ce126c25082791d9a03540e08cd183da1e2c8314665837e14ac92792390e123a14332804895ff066c57f8404997f0f3c014828f051206346688cbf22ee302c8d58f111c72101c0ce8fc917d9334e3fb92ba99a306342398d75072e127c9ac82431e2206f416e4cbf831a32f47888239011a49a265eccbd1cb638e40a78407033a160265ec2851e06090c8318407033a1fac49293e303e23b3264cd0b3047a1b0257fc08d23f6396a4d3c8dd070a150c493841723690f3e14485f515fe269c1e8828f031a107c01483cf136a46dc09288dd01be02340de891d18a631747998ab1173e0d5c1498bc709d213e44c187f7125e4b2a5e3c3850a860aec21d8310934f0a3c0148289031a46dc04681bd1dca269a0d2c1a9034a1adc7b0800e95ff00a4087828f031a0a244dac2470432396c4da4503805243ba20fc503083e00a41e28103096217d408386290a721a4c57f87bb04cf091c10c821b016e33d40c082670aad2bfe258862f11ba020c0d383c51cd612dc48e8c5118aa316c6c88a53041a2bfc53f851f0aae10ec67a84611346268410d89f9001a206405b87c10f8e06047458113083a10847124aff8106069c258847b1dde155c3e684e915fe2062317c0830a3616bc71a8cf508c202dc10d800c883f140c08184b1005217d431786931fee12f425c84b32212200c4858107048e092c16d845911b23374755821903161cc462e8c5509f202dc5808ab114a6269491e89a102260fb44b38e25124e004420f8d8500d207aa317c503096200a43149109051a0b6e0838247043202dc10d821d049646dc285819d072e0d6c0a182db0d6e1bf40e24629820e3fdc1de8629030202dc10c90d48c5303741de8ff7020e0fb409e82af1ac614dc31792b7068103761de8ff7020e05240c080b704320cbc31480dc94070abc8b34503940612c4014828f0a062b560c6851f14d61fdc64c85588a0712c4501850315ce17d41478afb031a020c398807b0052236c48f8c5d18aa1ec45588e270b8a2f1c53a8c09024a2b540708ebd0b1e05ac28280e7069245241c04c098cfa485a5e3c5f50a06280c041873100f612c457388db123e315471385c518ba0a3c57d8c09178d32665948cf4981312fc25b87b1024a2b54070858f02d614148f44bc78962280c2818ae70bea0a3c041873100f6236c48f8c551c4e17142c490e90ac2359c33e8bc7021a3c44852900f156a42d25e3ca03051e0634258850315ce17d45d08afa922319f46b385890ac217d446d808300f613a4a508bc701be0434788816b214a403c08b8b51156a24442f288492412530c5d780070ada2fa25e3c18d177b17d45d0c7a3222d2ca6288821b1962091c13c80511e212bee0c680290bea0eec08782470432086c67a85571f020ab4a8783411ac52b9e04187310bea01ec01488070b5e10ec67a846d04362b1c1479329031a3174123824516023c440c582dd035e07aa563c51b0356056c9a6827914fe2012281ca03010601ec25880290bea11ec2d78ac7051e2414281855909d2467456ac1250f622ac40b58349124d2b1e147879c8b5f146c1d785568af3055416b83a70af20b5c0de8155011a0174781885b0b5d2a463aa882e94070a245014a3f843a091a51dc8d911862db435787d32981280e147818d0bea12c401483cf236e00dc04681bd1dca21344d3812511ba38dc62e8c5118aa1ec45588e1314a626d406f810f02d612e42a0853d00e23894493811b062e36142e68a9f0596108468689a1133a250c38c85bb0dba1abc3e98652936b091c28584670509269e0de87fd124a0b744c1892f845a3be2426c47f0eaa302a1e7c18d079d188610e936a8af311cc1cb89251d1d142e123824b043645121cbc46708e60f9216ec92502aa3b72078c8d111ae20ea014c5f5005215e422b80f105ba142c1cb8103050e1ebc34985f714ba09fc82f45f789f603ce0798cdc8b272974880450b85ba03c401485f509620e5c08182870f5e1a4c2c98cdd11b23144709827f020e142c1258c4f0332068e2f281a28b270e5c01482dd050e03c452e86930f5e12c493588350daa1b4c2fb450b872e00a416e8103050e1a4c07887af0962041c1258247033a))) (q (q (ReplayFast.packedGroup 6 0x96a16dc1030d2606341238189030a03447f041a1918620ea073c837229103760908081810200a407383c501ba041c3dd84dd04cd037604080830052039c1e28503034e040c20f85f505b616bc06e89210342314c62a8c5b1e6635bc7138a53041a14341c486290302017c05b85c72522171475e80b3071a16545f7856d0036488468646299242314c6b78c5b041a0e2462a8e272112294c6288e1318ba2ac479988dd02260fb490780110cba2c9c54f8629062e0f5c223834f1a4e0aa232ed165293e1aba314caa1153e0c5c41f83810c9e163416840dd8bea00a4073810301020f1428182db0b5e020c0d3841f029224846298c5518b63ccc6b78e2714a60834083862f01ba38d46ed805f016e2dfc1c485c725221714059838d003616522d7ca7f24390b6e073808100520f1423d870701ce040c2fa802901020b6c46e81a1078a140c04181a7083e1f342d7891d18a6314462d8f331c26083490e88a510321e343148181012a022405b82191aae091c2038547035a07344de462982260fb432980111e8516be01480e70102143626c862885b717d40ffc47b26be29942d781490a360f1465b84c909aa19720d0c0e7020d0206073841f005217d404081a10d26200c281890b076213e446d891f18ba2e7c2a184590d2648143d78107142a26d20d0c28d0102068401480e71b061eeca6882db1a9613442338f7f1a9207fc8b186fb273906860148ce50103039c081841f005217d40d080810d26140c7fb83b11242314c62e8c551e662e7c7138a530e8e1434398845921121dd42a18d2709f213ac5b48e17164631d43ce807528191e761548d85069d14362fa81a10052039c04086931b06481454087f70a1918c6a7c87b71f81005646e8b691f7e2b045f7858b0b8a4eb400a80391a0200ec1c2450d8d2606344d2882d07da331410e941881030a3404043cf883a2da45b28c2b171e258c286408183421cac2fa80e70206107c0148107013e24846298c5d18aa3ccc5588b9f14a60f3c3a387750c6202023bac941089a268a3a3c44109e2150a318c1030bea237418a94f91f820d3c098812b003238fa040c92118b6083462a8e2718a2384c6298d6f11ba1cac5b48e17158218c48b2920f0b164f042e280398072005404046318712206450287c71d150f3e07385f5034200a43958107013e248462d820d18aa294c6288e1318ba2e7c5588c531ade040c46e8d83083e0ef40c0811307da483c1578bc726ca13c4275838910ba3a2c21d89a2834317d40738103083e00a41e788dd0c621a4ca538ff709f2247462e8b9f0a8610ec0d081e903ca041c0c685f511ba247462a8e270b8e1584353c7a30c6d09be4bb89c7146506863498d830eaa213478180f904de06840c14631851a039c0148d8308fe18c408393990d4e37bc0cd8ee32362098c64c82428d4f44fc0838ebf277a070413083ed216642c2318c02901ce360c2fa8631079e040c46e891d18a2364462e8b9f083e13e43e68a8507d2150c94c89130832041c22f87110e120f9c9bf821d05b6090ca0c84e703e2126c568463181ce0a3406b43cf8052039c1d883cf0a071a4c50d8539011203e21e7c0e700520a34083809e84db0ebc28d847b1e3109ae2c585be821b0ab449240e7805217d41e7808300f60a3c0c6810d0356137453a8ad51d82302446d812504d61cc448f8c5d18aa1ec45588e2714a603840b58f090b8a2044073858f043a086c68089ef293a3d12135c3cf051e06340868a750052137456a847b14f6397461b86311f02091c4a981c9843a27ba086c28f031a0f3c041807b083e00a42fa810d0a3e29ac3fb8ad520523b04604882f09aa376c09288dd0e2230540e4891d0eba314c62e8c5118aa1ae46b787b11c26389c5298acd01c205ac87492910b8a194407385950ede1d8c50041c9831a1fdc417826b1a6a4954788410d851e0f3c041807b083e17d428188db039213646ed8413123a314c62e8c551e661ec45588e2714a609b439890e90b8a1a9c08680e11e12163c680949d1f723efa086c4d51f0213640c68747021a08cc852934c8e8f15845de426d8bea140c46d83cf0392136448e8c511b22384c62e87b11bb6104c26a8f81051e0634041807b120a1e7409280e102d6037c073826b0f7e3f2432986b90b1a163c6808dc518e6162c769897723bd09ae41785351a6a1d1ca108fb3035a0144a9941c98bea140c46d828f079e020c03d841f04d61cc457d891f18a6317462a8f331ade1ec45588e2714a643a42e286a7071a07240708f090b1e3404545949d174631820e4c5f50a060f3c147826b15f6236c48f8c531e66107c0418c551c4e43a4353807b0e6217145298c511b22317455887b1031a00a46b389111652510413683e50eea043478890a5039209ea3bac5f5079e020c147818d0a0609ac57d88db123e315471390e90ac22e82136c3e7034a037c19d816b06ae0d4c08b826c834b091c125821d034909ae2fa850311b60a3c0c683cf010601ec014847b120a1e742ac8125123a31743d8816b01be091c10e826b0cfb34d44174503851e0f3c041807b083e00a428d83af20523c8c573873109b213246ed8de52546314c62e8c551e6635bc3d88e2721d21714353838d0b12140c07092910b1e37145458ed3174627148b089fc8a07056c6b3867d28822ad419f839a8813) (ReplayFast.packedGroup 6 0x338c2ff81d10c6e1724337411d851205fa048c091023a0c1e0908106823b0c1c04080290602024408e81e10242140a0f0cc0300a50476183808100520c04048818d0206300c08e81e0860f0c1c13f8090861f002c0d68d3e812302040c680290d1a17d433386290afa218418088d9123a3144709830f0f7e20847e4857b0cf63c4404885e30e0e162425747078a360ebc16b8155074519ee01480810d1a2042187c5f50afa218401480810d1a199c314830111b2247462e8ab1060e06344168ce3043a19ec092830f1e220244929840b8a8e152c2058244861f0874a10824709aa151c187868f84f20024a99467b805202040c6868d105a338c10e87390afa0c1c28d83af1f6609e40aa814f217a3c440e7809d28423794230946a8afb0204014868d060e063414480a3020e060c1f6857d102118a6040818d00521a343008d6719c617fc3148f110b4a055c5a84629805202040c6860119c617fc6b381d10f490c1e040818d00521a3406e85f50106231c052830715024d72183c17f005202043a9818d0d1a20b43f787e90d6e53840ce8a97186505fe01480810ea6063438386008103037401485f501020c1c147866511e6040c347862913e2116c14683b5020e237448f817f18ba31543df87cd0f8e1f046b88ab114a6147c5ed89a112c219ec08983ed002215f443387bb14be22cc31b92f11b25219e4d089a322be349c49f8ed317de31cc7a9841d1b0a25e416083808cf718a41468665051e040c18385f5005223cc1da88dd123e05fc3e6851f0f7e1a3c4d2898504f118a63328029051e23cc18380810bea020c1e68628827f00a4050868f020e060c09f898f0afa0664a908636860f199418341e1805219ec0f086370af615f4826867318f6513a183c307051e0a34430c3c50bf520463ea880c900714b441e8903131a3d344548a568f6f02442d487b68fab227431b47b785ae055493943078052029414788f30d1e041c969857d03320c1c01a47a5805219ec86786750b42429485994868f3b13bc70b47419d462fb22d3c39704364d64121410984ca3be2040c081051e0422040c08100aa0a1c040c28f0b660a34014828f0d1e169c04085f501ba0284969947f1fee060c3a08a8d21991a4e1f984c48ccb0a0414380828b670efc2fd412d91ba049409645a78b66169c14788b7051a0a0481545a78b6602040148083051e028445b93650b4e0a1c86681828b6700a4147868e895f23740928652843f119c704415982b2300c0ab41e18bea00a4430412789be0ab429b880c823b00a461c40dd81ba04743db40dd805243cc2fa80dd051e040c46e811d024e2994014805311e6147c1e2891d02fe1efc0f090b30f4a25f497c8d931142219c4f641e1824e0474147810301ba014c28f8a65095e1a4a093c1e1024e04748f94127851a078401480a101ae17d406e89b1024d0786090828f023a00a43468a63243d04b671b812d0c9d04ee2358664823b037410f81e10206014c0f08103043e020c09d878d01ba17d446d811d034e164e3e69030843f04ec0c682870276063401481e10d1e03742fa8593051a035c1e68b3e83c304ec147818c827700a409d868f043e15a42d9827f0052087c3a8813b0d1e03742fa81e10142164c1e68189030e4b5c01545b38052087c3a8813b0d1e040c06e85f5023a23cc41687eb1f9215ec43e83cd021218dc44e835f0c260364123421f843e020c140821f0276040c3e685f501ba236c01485fb078a05fc48e421f850e00a409d868f01ba17d410f828d167e0f342c9421f8bea00a409d868f051a087a09dc0dd180604ec147811c82770374601828f0f3a00a4147875101ba300c30040dd81ba00a42d9813a8f6f00a434694a68353384c32640dd8f6e037413f81a88f6f048406e47af96860caa3d1c3b500521a3c9e99131024d14561d788070aba14541ca466d852a25322f0c4bf096e3efa2d9c0dd00aa0a1c06e41a9820e00a434781030eae02840c18145131e15f40cc88710bc1037601480dd0cda1d4408e87a3100616cc01488f307560524346818d020e26948fc8c7d0432355c12381a909ce24941f1800c8b6722e401480a1137616ca08ec02902391e8e06e866d0f3b0a2401487510e0f00a4346818d23fd16ce014875110e200a434682051e0606f49d785b3186519b6336828f076a17ea349ca650f962ca454e466d851a0a3c314c0290d1e02840838149030517ee01488f28b2700a443e41a3851a0a3c06b40f9a54e06640df866c81bb02046b3815b005219ec31c8c310ce9020614781028053068c04080dd0206014c0d1802901ba0f142c986931d5603e40448595828a061a2c9c1a300aa02022b6c43b09d233ba286c6b50d661d74a1f41a3810200a42fa80dd020614341438693020e140c46e891f18a2384c13f8d830346164a286c0dd010200a414385030bea15b4286892118a2384c62e8b9f1562314c79984bd01ba040c0408029026613dc46e8e25023613f43a38543089a2da45978bc90b2a16342c782d08adb03742b68693021200a41de8081031209fc6c145af877a10ec22c8d831f79143606e81030bea143446e8081005224746288e13050e041c13f869323e6360c0d1cc4f033e068a2cac0810ca6193c3ea883f0bf515b614380808a1b03740408029050e140e08386931d55107e3ef8c4f2532)) (q (ReplayFast.packedGroup 6 0x17c78182851e9e3b3412181f128b10dae01484eb09e2049425e80eb08222b7c56e8ae11e6635bc7098e2706a60dc41b586f10f4a1ab438c858b1d7a17042b3927e8f4b00a40758f3306ae34640928e6f0cde1e4c3cd82a51b76166a378c0290b1e2acc6f6864f0de21da437a879b1b751e8e3fb8397043643247668f4f03ee5162383c029051203ac08686a700be0194038809108763c0c1428f4f048651640cd81f11bde11f2048c4bd0a862e5c5cc8f331ade19bc52986ad0e32024493f46a7805212f4075841115be2b846d98f331ade389c5cd8fc124420d5c2a1874702a2385c6e38c93163a5424154883b0ace16342e1468d8052380414484bd01d6043427c867b0d0e359c30985c908760e5c239854322a605a45cd8db324c9184e0e094250c26331233dc02909f212f4075812511d648d4315806500e219bc5ac8b970706150c3a381511b0919be0148f331a320d4c73783170f264f22315c4f9082218ac6d98b9b0e8d197e7098d910c9e3e54519465596b22d746b78cab0c5118e61c1838512b6523231bc0290aca158c720462d8a86506c891462b80520494475923508222b7c56e8db31ade36445cd854302a218a60148ef30f362db4519899513f91806014861b1de517ee0df8e091d2117266b392b11cb60a14834457b855a31621cec3371c120f9474889831f550cde266821b1d220c365238ecc829f14dc805410d821a053c147826d80520c340d5808300f6146c1d780eb04da1cc4490902921f6314c62e8c551e6634643d88e2714a605ac87485c5022601045bf9319087633d491e821b0da22b1a186c28f14fa40a20a7c14f05120e741478600829f0a241ce814f066e0c342bd8289073a0a3c78182851e9e418c12185c90fd6066454090bd25750cde144839d066e053e1478755109a0b54492814e866f0a3c086857b124231745cf8c531ade0a241ce84bd066e13a42968543150217ea19bc0290af60a241ce85d90c5617245408a41121a1a84314882c86070c0c19b83968af70a3c1d9861505120e74676862b124a066ca108cc51816081c8d583390af518ae8ac814f0c53331423e861383e25082300c7b3136a138c6a58925037e11f4605814e8bff09e48b487b885ab21343aa819b23561b0416a45fb8b9211043c694931e9d17d66b3815b04f1053e2ec91ab029e086471c941304f117663d687a11f924ef466288f48b9332f44da45b384364d6412045a7805229b42ca87b31fae08743508d35251116563d982468afb20fc195439d873a148414785a704361eb47a78fc91e3d15ee72d91af03360864121828f1e9e0704581439d85120e5a1afc82904950b567a78e38821b0e9c700810d03561f9c16c835f10ae216416a839d06220a242708e5b065e358a16ac3a70caa0a2416a435f874e0ab4157835f124a42f48d0435f9bca24941d382af217a46ec1cd89090c722f9c54c410d805238041d38ee911822f9c1af8d63021a22521afc4df06bd0e76144847286bf0e9c492839d1bca3822183cebd1d36268a180c78d04950b6e4fa8a3283c300a42f489c317f5074601487310aca349c74d8ea4831b00a446f865e82ff00a430c861d0c9e3bcc6b78bdc82b313bc5158a271c2e25044cf8a53193627f209fcbdb188e33fa08ed40713ad043e15d83a4820f2244a51410398fa165207ec963148903764668ea1138632ea06cc35306ae0a9444340a7933a287c4fe409192d22682040c6e3255d00a601480810d1a03742fa8091014e037c083810f1e2200dc06c80fd0106116c03c830111b233747658c5d18a2315433387b11ae236445298a7502d6038488182fb188e049454f8d0116625204946893f0d5e1f4c8ef40fd81fa0c1c05340fd814e047408340d9805202040538f110b4a041c06c830102b2322c671818d0242180206cc029014e041c04080d905121d4a06cc091014e03740148f110b4a03f4040862b1cb2036413f8d6681b3020401480a71e22169406e80910c561a3431693c6814f02040c680290d1a17d40bf80d90206029c3d180530cce3f242d982db14e9029e040802902fe1a340908667104202442fa80d9010200a4180810319ba314470988d9010605fc3df818d0d1a3f243f5857b0faa18dc30985e5014e478432540d98102063401481d103c2036413f907081b305fc040818d00521a342fa80d9027e1fbc3f48a5d0d6e0b6e2bd86a6827f036404081e103a2024406e85f5150204fc1e68a1505b504fe0e8808103c2063413f813e81b302040f0810302fe0634014868d01ba17d445f8a810fde1fa435b857b0faa18dc3098cd501b24f4c1af824683c304840e8c10302fe02040c680290d1a03742fa86670fee3f243f58a810af61f5431b8a15238a184a081c17f0102040c0908d6682ff020401481d102fe0c042be81e102421e8a2bec02901020634346817f105a338c38881d10bea0c0446c883101220374041845b043a5084123818b0aa6151c2fd8fb3123233040d78c5d0a072c040f5417f810200a42be850303a20244040818d00521a3406e85f50cce05fc4168ce30e8a0874a108247080e0c3c0d68009142a2a049d3815f188223ca281c0810052140c2bec57d04fe1d4a2bec081031a00a4346882c8a0702040c680290d1a0474416814919c626942ec8c7c83a302040c680290d1a20b401480810d1a) (q (ReplayFast.packedGroup 6 0x349c74d85be8a8b00a438c879305ca10ec25e862c814f00a43cd879311be23943de863717de188c6868bd3196a24f45298c9d014d0cc6172828907660434198859b02b623fc2a2459b87660b9414483310c4e12f408680df10ce2b7c56e8db31e6635bc6c88b9b06ae218425e87bb09ea21c42cd8ef290e3162c3ec8dec8f7700a42a1815108821eea2cdc0290f361e4c25e84ef09ea166a433c3b306620b94144810d01be05ac430c11315521512211c0291cde216465a844109ea259c2114627821a037c4658545022600ac0b58711198a11f456e8ae10ebe06bc71385c702b6164647288df24e218da2a2c02922b20e840668ad323560a147938278866300a417284bd05120ecc08680df08760e5c239848704362ec49ac854510da18cc198886102d62b6456f8db31a3235bc5cd86271402150c2b1859090c300a45d88113023e3cec76e87bf1f9206bc35c8e1909ea216438c927117722f3c75e900090b300a47798bc11cdd18ce014821b019a1274569811113064cdc758454580520b94144847317620e5c243843b097a0ecc08680df0f1a1e4c3cd8abf093a0cc42a28adf15ba2b846d98f331ade36445298b9b06ae150c27a86330d5e166c70b811f02320a8454f46338e3225943ec8f588b3700a43578e8b1c2e27f415185919452166a2a2c289072e11cc3c68abf093a2ec41d9810d01be05ac297caa9237912263198e828663232c47288df237a05ac56f8db31ade2e6c2a184f5144e27f449e91cc85cb04340858f5f217a0b5c1988614821b0a3c112810d078e0b9423d8905243a3b0424484dd0b4d122601489051fae1a8429788db1ace03ac041807b0912431c2588c5318ba31442ac8d190f623644274833b02d6044c08b84090f1a3d3c9c286270dc6159c2b181f9239634f2297cd67120a14ba244c029120a3f5c3508d6701d6020c03d88db218e314c62e8f331a3235bc3d88353067605ac18b811308121e347a7862714021b8c6814409920a20bc29a8d350a8a28fa172c029021a089404183c700f61cc417280eb1242314c62e8c551e661ec47138a53067605ac2e385c50bf2045c2b28a8b1a022a7c58e8d53062a0c64a4e930110750b96014822501061cc41e3810d00f60eec76084d921f629d446d892118a631746288c551ade1ec45588d911c4e294c2e385c50bf2164417284890876155c2048f80891326844d1896312ce25043ea8489091652841bf8383022e45223eacda109810b9646d8ec10776020c5028a01240625044e389c5224610ec223855716d249dc1724591805204341128083078e43ec46d807b0f1a1e4c30e8247067605ac10d8125022e33d40038d3d0aae2ebc2c884e9298510262bd88c0878f0f1c53e921c844b0a3c112435d824a249a1a6c62700510b561fb8356850704940148add1c262b7c68c883b0bd2264431186250c9e1bb49bd422586ba0d34086828309d213e41128a631fae1ecc2d3877f0812352a112c029069a0d74086828309f2298c7eb86a1051211fc3aa82d504490a0e1ae87d509620a0c144847f1d221722141c029069a0d743ea84b10b4e12d425e810d0d4223740928fd7123e298c6298c5d18a234643d88ab11b22249c1c2828908fe1d5442689b523561e347a780b30dc60a0c2088859059210844af8a33168e270c1944859805212d425d84bd16d228ec5a285632a3e0ca242bc4e31a9637bc20447d580520d741a687d50f6629b453d86a11ace0a2454847d586ba0d3408686131ace0a2423f8755109a172416a91ab037e3a446fa94408c2700a435088dd024a0a247eb891f0eaa298c6298c5d18a235bc5588b9f1b220e142a18151082e117c4e3929914021e34851435d8c2614f4014834d021a248462e87b118a63ccc30984f109f213a41ae8289073a03ac1a9833b06de05ac038816907ce36121cec337072e0e72309c35d069a043430987b3051226d46a58467037e1722309cd671242314c62e8f33173e0a2430984b1097a26d474888570b924ac441283971cb6479c8a946138052150c21d85c9038206fc2fd8f4f01d60f441ab82930ce2396c0f68e3886bb00a41a6810d0d421f5427484f90fee0a24309827b1d9a11f4068821b02be0e5c1ae47d580521f54086834d1c6e31745cf8289024a2ac449387b111ba1ecc4da84b109ca150c3a380eb29f20c5c2268fbf0b9a10423eac029069a0a2435087d5096212f442bc9b51e9e43fc540839d1622204610d83968fab00a41a6810d024a38dc62e8ab1124e31446c88b9f18a635bc46e82890a861d1c21d81510f760e7435394f9062e17347df439d809217ec704839d136a37bc8b88f4e8f7748d4314434d869a34a2346ce1716d230ac5e685fd29dd0d363468a71069a359c34387a58f6620c21a6c68d069a0a24383c7b3136a01246a5434d80521a343d9870701d604340928a7109f223ac91a8289136a112c2588d4b0826119c0df863f0e22331423e875f284207ec3d2842d00ca01c43dd8543089a36141c18b591e660d34149893906211eee0148b95173236ac7138383070a0c5c8a48d3d23211e96014812509f223ac91a80eb08222b745708db31b56389c5cd8f0907060e142a18319089a2d945958ebd05a218dc56247079ba21a363468d288de329dc3aa93ec8d1b3804144868d14ce53d43fb8289021a1c1c27487a306d6) (ReplayFast.packedGroup 6 0x299c3fb84890642017c03d806500e2108c7af924b012213a43d1828504f10246669804914ce024421d8f03050a3d3c831824520be4e9c49c84048847108c0de922289130a24a7a4321821a0c84274836b1ebe0a24211d2550f4633146054321821a0a243538f5f011a06f4186cee51bde0b92167c02105120b3c02f830d02d253d41ef847303363a8c182893708090c361678021021a037c1868321081f00a425d84b509f223ac092923500ca39bc5ec8bcf17a632d45588e1314a632741c285410846180c20787d30ca1108e392893f1a4e27ec4cf89c301f9103e014860317de193c7df85bb29290c8608680df00ca13e44758125246a0c3418ec85908821512186c02909f223ac092923500e201943c9879b0d5e180c54f831d096a12ec0168ca71956346470d830c863b00a427c88eb246a0c742a1874702a2195470b832107050c760148b97172a3464709830d8c4616e432742e588fa3be411c822d06190b3e08680df00420a2406384bd0cf6359c343831d059e0b9408983b3198a1d2410e93bd081e09d21d9cd670fea509411a92de85cb13e40b58adf15ba2b846d98d6f1b56389c5cd8a05070a150c3a389991cf645b2167c0291ace037c27c82890f1a1e4c3cd87f50e2233143a4821d07660b3c172811326d6103e0df81f10a62126c18242e5897a05ac56f8add15c23ccc6d58e2724420e1473d82e487670a246628d6716e23b4c60787e10766044c93b827926d600440de81bf001e40f429843b389f23c3c0b58add05ca3644661431d8052031c33d84bd09f2043406f88cb11c2239c18e919f0c4a1794905816b15be0b946b78f3c863b00a408680df05121e343c987f50e7a33143a4821d05ca05ac08991c726d606f460642e5805212f456f8db31e6634645cd8fc106a6150c3a3831702a21a32167c029097a037c1449441277a0444089801102d62b7c5708db31e66389c5cd83530a861d1c0a88e211b09031e086828902163d7c01b81bd018e359c2e490a502b3454c1cb40c7805213e408680df024a23ac208862b10e22b7c56e84b5097634646c88e6f005b00a43c9879b13ee1abc4468a328043008447e852d14ce1fdc52a828900921e8c2ec882f0e7a21bc4c640218766043406f82e5051212f401684e9124a11cc0cd81590042017c0328ee31d463c0c83181af0e220c143af8ee705761854444852f0c5a110416780c710b10b3e0b3923482b32494239815b11fe359c34385c90cee06f40e08c0c804300a4016892507ce13a417284bd0512043406f8159004221b416786a912ca1f644388d971c32047c08c89c7088206cc7df42cf859e110442c840f0cad0b3e2a185451736047c6d9816a804300a4010871912ca162c3ec8a39195232ac7138e1b1edd0086014879b0f2612f4144810d01be1abc5f78aa115e62c2c0ca83310a8611045b68e17081e05ac070811f04262a7c69e82cf0042108c18e93d516dd008649e82a500422fc2211cd0d1d2e450c5198c3f1955103e56f8add1ade3644314433180521e4c3cd86af097a2e5c5cd8f331a3236cc1ab816b01c2047c3688a9f0c460a942f4848882b300a4016892507ce13a417284bd021a037c47288df02b221b441d8b27233e4004000811f05522b940b5415991be23941728289005a24940cd847307ce13a408680df06621c644b2858b0fb20564220840f023e04640d98d0d1f7e24f44e3921a836700a42c58afd1a0206cc2b385a2881f00a40b58add15c2384c7138f6d0c990566014810d05ca0a2401684e9124a0f9c239819b06621e6c3c988df11ca12f406f854302b22e5c41d85cb1e66346459383570c46159c154433180521e6c3c988df11ca12f406f863717de343449e815908822db44fe8ca1193a1ec465a816b0c86188a0acc029127a1e6c3c984bd01be18b42a18711172e2e545cd8e8d1d0a2e246d980b3035e0a94207816a805b0b9425e82890766043406f833100be01940ac8f03050a418c2fa875f0fd63ecc13c8741035e044c85e8711005a0c4430a82bb111214bc2cd80c70845166e4b2858b0fb24302063c0290f3601c403284bd021a037c3578a9f018e05442208e1709de0c6c1a98b4b1a4a364464e8628818f12f431684ef018d14be0148065097a23942978423200225942c587d9196a1be2297c07100ca12f429789650b161f649388b7918ee32a44d0853f214114be014879b11ca029c5f786370f7a05442208d0d0c462db449e8cb521390566014833100e2019417284bd0512043406f843b072e11cc243821b17624d6431981590a5e059c2a2871912ca162c3ec92350ca6264c27a8bdf0bd62de40038af7036515160148e6f10b22f6427a92128a5f0b941448bb10766031c38c89650b161f642a2852f0ca515165ef8e1b14a632ac7ac40c780521e6c3c9807100ca12f408680df0f7a1abc5508b0b153e085408c859b0a8613d41678e8b1c2e031c2b294ef05462f5c5f940c780521e6c3c9862713fa328464e80c71c361512313c0290f361e4c4e18a2314522ab48a1865117c621522cdc029172e2e5468c8ab71c2653bc2a2c31f2286193a0acc02905ca0a242398bb10876019425e810d01be23940ac900117b232d45cf8c9d0a8613d48b6415980520b9414484731762237c472843b00e2019425e810d01be029c38c858b0a8a13d40ac883b0aca))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c6998b2908ae0a2409087530cce2de46888937125222240c98b97172a2e645cd8b9f1e6634646b78d911672294c6d983571f4a1c5c1a9829906260e1c1e7806305de2e3c54f85eb0636269431185cb157603f45d1838d0c562b244d086eb1b592e3e5d5883b134a23944b18cc30c762fe21e7c2fb02d60aec6874387897a13bc27a8aba832700ec25e845716f203ac2a184ef09ea2aec56f8b3717ba31e45c5816700de018c5c785eb145e16240c9805f0ac2178a0c9c4bd01d6412427a84ef097a115c5bc812101d60a240c9862317b22d547d283531c2e4e4c1e7883b0df20e1c4ce4b8f800e37148e48b2b16d20bdc94694d6957735bc3d7838d108b3ccc3d783571f4a1c5c4229322832703ac25e845709de13d43d78adf17ba2e2c0b3806f00c6064c2f58a2f8c9a28bc3274193951637148e48ae916d2264c1ab89410caa2d3c0c98aba971703ac0b580e1023e47247cd4b898bd2188a3d7cf331a323e941a9862307ba20fc2f487ae96f303ac27c88eb024a150c5cb8b9517363ccc6d58db306ae0e14177841096df0424a12882d03823c0c77c819b046212042128ecc903b1d4c3fe8e91038620745a5c27b254e42f259fc05116c12ca61478a671a6604843334b0b8ea6325c4634aff9c1206fc7ba84ce82ab14b47af8155011e06f492641c38136396485e81c2899f06fc2678dc095f7429413d944122f52bce3d98a711a664c3a01dc03b19452b9e1cb8f7e95cb0d1417b49b5988a1aba2eec6270b53179c30f43a788ae12cc981403b851e00ea19ac1c11df10b7e402819906690b6678382450496396410e8f5f187648a213ec3a705b20e8a100d13f2779033e307862717dd00ee2ee87b305be04841448753158a0494a31803b02d6037c07588c50bf613940ce850b215216547e4808f043a0a1435b842b0b521c3a01dc5dd05be048414487b30ea61e4427c8ac500be00ec25884d119ba3dfc62e843b242500ee02f85dd05be048414487b3158a1d4c3c8946309f22374092803b08ae0f4c66e89ff00c6389462e82bd15622e7c1c185430626122c04284c507ce033c1008f5f037a4b6410240cf8bf64a9c17040858972361201dc75300be04243d98791158a26d4100827d09f223740928cdd112a31745588385070600ec18b80850022044410c8f0b019e09d40ce81c1037e1adc81c853085bf1ecc2ee812105120b7c04d8e59217a28542718d4b124a1c1250ac2191e16291c0cd8f3a85bf1d4c16f84e31a9613444928dc11efe08bc9ac42df8ea61ecc3fe8201124a066c16f8ef884031d4c08482e5037a07040df8f5f142a086c10e83e504021ada084cfc9148e06740844ad9905e2b560ce90f894331a046b385f5260a20b22eec4dd14321774147812129ca1ecc53a8ad515b21fdc4178ce3043a27745df4ad9824a020c03c845b1c1a31746288c550f6235c47098a5313fe05ac7f18bdb188e038c4c68007043a2ebc671859d105e1efc2574ad594e61ecc6998667106220d46018bd48bbb0a3c09087b314ea199c76080eb208a1772093c3bb024e3e02569ca9f062e354a50cc28f024206ac50c4acd89ba05b453983b70a3622f2145c28b010528665388d3302da0edc28d88bd14324c3a562c681158917762ee882e958b1d4c3fa4abf8d021d4ca1e42d985b21f9a55bca750d02359c90b8ab590661e7c67147d18b421c3a184c30922cd00a63e880289567532401441c7838e00a20a8c1510051222e445802892bf257c014454d8a9a00a2554d447005109261248028951f2a3c0144a99971200a2440c881005115562aa80288c1f183c01444a7894e00a254bcb8b0051180e30180288db31b64014433d867a00a22fcc5f900511c5e38b80288da31b440144a45aa2e00a2110c221005128ae5698028944f534c01447bd8f7a00a250fd4b30051286e8688028942b551c01448c9919200a2105c20b005127fe9c1802893d73cbc01449bda9de00a24d8d22f0051269e9f780289323264401449a5aa0600a24c9cfeb005105760ae8028931b4c340144985aa0e00a2488cf6b0051242e776802891eb4ff401448f3a54200a2462d4cf0051230675d8028917f468c01448b9a75600a245bd3dd005122ce9ec8028912b4ccc014488da1b600a2437cf9d005121b6737802890cf40cc0144861a02e00a242ace7100511eee80080288f3741fc014479990da00a2308c61100511e5665980288b07160c01446a18d4200a234fc69f00511e4e69c80288e971d2c014478f918200a23b9c8c50051044608880288df3301401440b1816200a2353ce8300511a3675a80288cf727fc01446198c3200a2075c0eb0051185e30b80288c37186c014461d8c3a00a232ac79b0051158e2b180288c671e5401445e78bce00a2315c7930051189e3c7802881cb039401445ef8bde00a22f5c5eb0051038e07180288acb159401445ed8bda00a22f8c5f1005117a62f4802881db03b401440e981d200a22b3c567005115c62b880288c4b1e64014461f8c3e00a2311c6230051172e31280288b4734f401445878b0e00a22cdc7d30ee515166c8943924e114be472858d28dd0c863d987f7105e01241908cc51a960dcc6f74021804233c2190c7b3059e20bc39e8d9f13050b3e3d987f11f923c9c6cf819d148e20447d340918052179c3e98e988043043406f8021059e) (ReplayFast.packedGroup 6 0x4840aa438d919e17a432741558e2201bc052815501be03ac57383e3043613349e5850b048206641c69179214a454c0f7908e871b055406f806f014a1c4457380eb099a0f8c285878d090e3a8c0718193010600ec14783370bf63d3c27489251bde0814371812511ba10ec48f8c5318ba314462a8a951a322ac45cf8e131b22294c1ae83850a8612ec1818bfd0ba224fc30f899d0bd2108474943038bce1f4c4e2859b17050556388819300de029414781550d022b146b3878d1242314c68c834d0ac2178c2d0942482ab0a3c388819300de00ec4908c5318a2346470981550b96188c31586550ba22ff437386e505b2236432541558326020c01d892118aa294c6288d911c260a3c388806f014a179c0aa878d0caa2ff41c686e30dca1ba416c8a8111b220bc51887eb13e6418c21d899c82ab179c0c9803b124231545298c511c26314c6b78d19051e1c44037834d0ac21af42e88bfd0dc61ba405280831e9e055449d82d915024f8c0ce86e085b3029457385210fee1d04406830b12060c0a0aac99d140a10ec25881090e8101be01d81931242317462a8b011ae2294c0aa845b00f20bf417d82d922be349c4d1893f0cd20484037466981c603a407582ab163a2c945458af1008604b60cb81ea80df00ec0c982d9051e248462a8a5302aa116c4d1893f1a4e01e40968c5d1ae21ec46298d1902d60a240898fcd14d6311c11e85e50b96188c315806f286508f66b38681237e5094982823c8caf25041554155825a064c4908c5514a6020c22b815501be03ac09082d91342258414785ed8d021d4c6b385fb0fa2509216cc193024204b4388828f0d0250fc6b38985284905560418457025a064c01d892118aa294c62e8d7118a635bc68c828f02422b143c6834d0b9601bc0aa90991a4e268449f857717462eac5d385ed05b23b4a2f6c76f0bda28045c3896b118505560c9892118a63464096828f02422b143c685cb069a1af4096803b03260a3c0418457124231746b88c531a322b143c6834d00de055416cc6e31e9d05565fe87330ede2ffc5d28a26825b064c01d892118ba35c40aa808308b601e417e829305b2037c07584d9025a0ea4252c5370f1d106e3de82c70d4d04b616c80eb01d2038c0c9803b124231746b881550106116c03c82fd18aa294c5ed8fe312be2a7c5928bb7025a457c69382aa825b064c394871d0f7a167409642d982aa00ec0c9828f124231743d8808300f2048422d8c5514a635c46298d1900c605ac08981250232146c16c878d0c56195420d8c470fee29ac13c9305105d106e28d808308b60bec15d82fd0d5e2a7c881801f053e0ea43118d311b320e6c3538a6b17ce212448742d982aa020c03c81930076248462e87b102d604640318d7108b60bec62a8a5318a634641a685cb00de3ff42f482ef153e535441d41558076064c147892118aa294c6288e1318ba2e7c6b88c531e66115c144812102aa03ac25e84a50cae47bc1a985430c5619542478abb083a106c4d082fb17fa059c37286e70c9a194c2f485eb11aa221a0aac4570076064c147892118ba2e7c3a98155150219a43c6882f1f92067416c84b11c12150c6e084e909f2023c7af81c28cd300ec0c9828f02aa23645408457124231545298c5d173e2ac46298d6f0cae08ac33486eb2132349c4d0896512c6259c778916d0d4e230c5d588808dd7195c0c988d900760a3c4908c511c26314c3968bfd0e6627142f386eb17fd19a606f85fb0cce1d4c0c9803b1242315452986b9127e3f249f1899d0cd22584492870f0336173c77c472d82ca37da115c0e901c613e4092854325864bcc25a93f882ab0a3c3a987f7045614b433486570f1a51640aa881d03862bfa334c75301be070c2fd8b4a8caf115c0c9803b124231545298c5d1ae21ec46298d19069a172c2f5806f00c60bbc54f90991a4e2eac808406380c6195a037c06f003e0bf2177c6bd0bd62a7c3de8bab0dd215dc49e899c8457115c01d8193051e248462a8a5318a2384c09288dd094a08ac31586550c360e34096865113421bcc6dd422b894a038c0c9803b124231743d8812513fe2ac446e92f308ae0a3c62a8a5318a2384c6298d1905de426469389a1127e08ac35685e7025a187c4278c290aed08ae49f8125045626443778dba845724fc46e81251e021fec11584af0dde3a2a177c19311ba04946288e1318a600ec17786690d56179c399865117fe1dac375cba5110119a66288e1318a635bc68c803b032617441c6861f127e17a450289fb096a230c55e44a5832600ec4908c5d0f6204944ff88dd08ae0a3c62a8a5318a2384c6298d190822018c2528ab30b96179c2f58a9f1756174484c8d272021174635e838c894b064c01d892118ba1ec42088063024a27fc55888dd25e6115c1478c5514a631447098b9f18a634643158655071a42648af8d2713f2150c2758b69174e37141e7c5eb13490e365fe82ef8dca1b9c257428b938627142fe423d8cea09d45a886690949064e0c9828b14fa34cc0b68666832734bc0c9828f047a048417743878ea6309a177cd1111fe34cc6b3815b0cea19dc45585a50ba21cb449b943c847b115c0c9803b1bfe12f4075828f1a662ca460184f91ace150c5cb8b991e662ce4910871706a60c5c8e8805f00f233045b78ac5284a08f419a41939a5e00ec6ff84bd01d6)) (q (ReplayFast.packedGroup 6 0x1e40908009006601b41448a6d0ea21ecc4178fc91fae06741f78e3108d6175c6a5810882a7249413e4079851e048400481ab0066020c55b812510fa01e4a31816a819b00cc6f54009806600246e6409d9a663f5a047ca771fad0026147800900661d440908289011e1fdc3bf95231e9e25f40e0870f0b9e3c0c77c8477046237bc864408f80da027400488d9123a317462887b115622e7c7098d9100c6023c09284f908224bcc1c289ff05e20b042a184b50976230c7df809b917e2edc68087d90b3a17ac327408f80da002404e88d9123a31743d8806300661d44144812102a6055404d808f1cb242f410c815f0fe23f247a7819d04863a147af80cd037e09c41ea90e505ce0e6a0afc75102aa396410c809b217a09d40e085df284905567bf9399040e14847e48a3d2779054e21d84771176249410d935902a6291c78f8eb082a7121c46c891d18ba2e7c6298d191e6612c426687170a8647bc7d2835709ea3efc8e48ba9079d032625e8356813b0a3c00480330ea21a041449055287e04846b394250b420704958870f1cb226ac895406f97623cac23b86c0801300cc041806d00f20a3c12e8dfd00660a3c48287511e46002428e81210fee1dfc3b38f4f08e22a749ff821b072609e2004c06d010601e414780331912097448288d919ba314c62e8c511e6634643d88d9100c605ac07081210226199c004871723de0d4c54f8a9317562d0c4d285e90c820cac24791368013146c6448905010612c42ac8465153a086c733827903a6206c0048111208d01b6019887c80772a7c5d58bcd007617f2030c153142d00ce090803280771aac31589c5144d00ce03080eb01be01b40378193007607bc1dd84d91d82032453f81270d02359ca208557013a33d410d898d04f209044138f4f214a00cc96d40c9851e0322052c77d19c5018601d80610c4a01b46b3878d0d0220b467187390e8a3f34052806f03260554540815f123a314c62e8f330f622ac40f38113047a0b66303880c83cf08746b3816b00be102c9a68fb302ae073c1ef846108663e7c25884d90aa6217a0aac03b00c21894036878d0d0202941448fb680c301b4052806f0076064c0aa81ef02be24746298c5d18aa0a3c68c87b11562294c2e585e5047a044c0ad90a502d6004403081e503ce0c0443185f10bde0b62180c9a11346259c4b189410d4618e20afc8cb26c6236c1d7851b205242ac59d8ac71bca12a467a931882ab01b40f7828f01cf29ac7e640c994d6156a036c12103de01bc0c9806d11b2247c62e8ab101921e3407380df01d605944c683bb09b2086c1808cf506ce155a073c1ef0076032432a862b0f1a064c03688d9123e31545298c5d0f62314c68c8f3318a2029403780e705b205ac0898125061e0ebc28d8b7f1bb64c6467a821b03a6399c12380090221039e41c8e1311b222242f481e10c460c4c07383af0a36439408990bd0ca200443ec943281cf04944c8832502d61f6496740c9832600ec03688d9123e314c0f780a500de03245d4815501ce037c075895f09b200dc0af874f061233d2073c8d9123e31545298c5d0f62314c68c8f331566172c2f385eb05b205ac0898125023e0ebc28d830f1a022dfc2b8931917de10ec62340c9814a064c01d806d11b2247c6298d6f1a3231440f7806f171a032419a80df01d6039c187874f217a280c67a40e783de029407584d901d2038c06f806f02be00dc07343358076064c0f7806d11b2247c6288c531a3235bc5c680c9168e029462a8a5318ba1ec4799806f1566172c2f385eb05b205ac0898125023e0ebc28d830f16fe4c6421d8cf52246121c177832b003e0d42187c51b075e1d3c67a846119490b660f281e72245057e07583bb01be0a3c093855719ea1184236821b131a074c12087ad0b2e057a0aacd6f0076270c2f4815513f5039e0f784d900de0eec0c98b47007601b446c891f18aa294c62e8ab1014a0494093855719ea121c194835d0702141407394d8819323644e185e9240607844fd85cb0916250407584c080db07bc052806f0076147c036878d0c4a29ac3fb9029105e338c3a2873924aa08749278279039e057c06483df061d01b60f780a500de00ec0c9892118a6317462a8f331a321ec4529828f14d640a42ad812501d6172c50f816b1f82179c2f5806d00c207940f38863153e268c6488bab127e276451341ef8512029609080a482ab24fc44040a582aa064c041806f014a00ec16c878d0c5618943a98ac50b362b9c48f848718a631746288c551e6635bc5cf8e131b22294c0f78a81105e1efc3f887eb0212418c258843b0a863d6427a84af14462d3216cc193010601bc052803b05b20a3c3a98681157e2a046b382df066a509216cc193010600ec4908c5514a6314c6b78f33051e1d4c0aa806f014a2b9c24386e5127a25040f78a8105b2480c07e89a10876081c78193e485b300ec0c9806f051e020c4908c531e6607bc05281550ea635bc62a8a530dca2b9c243859b18a236447098a950a7a0b6c18184af27bd07be052875315ce086c1f180830fee149416c90c925960e7413c8f4f01d612f444a83d106ae090c14981ef0ce11b9604189a3140a10ec25e8c0b040a17467af85fa85b714f416d459b91ba236416c439d95ce086c292839d277e4b2a257c06f0326259437786f3095e0b663a982d882ab) (ReplayFast.packedGroup 6 0xf441a98747052619c418b8d85087611cc2e68775054648ec0b487590db907be0968121017e0a3c004892118ba35c43d8808d0fee14b40f7807d08ae0bec0b582bb02263cec9de827904f60f841ef86b10d661d2410c81bd1006508c30889ed0d42243433c886514ad07be090808d0a5a04b41478009124231743d887f7021a07bc0b5811319a63cec9de827908e61d243d682331f4d07be0908009021a0234296812d017e0a3c4908c5514a6389c62e8b9f18a635bc68c8f330fee017c032807105ca06f40e08f5f1e9e12f40648353062607bc350882d0e221dd40fb84411faa2c7415485650d2e26f432a826b0c0507de69389a10a860aa4247841d28c107be296890d1762056c2fa8399043a4502096c289017f0484004808300f61cc405f80df021a116c49081d118ba31545808d7114a60bec17e915f247619a205fc00901061cc403d8121011a147c490828f18a6317462a8a6b0fee34643d88b011c4e294c0b590e90bf21714089856304f209ec0d780bf24ee2bbc063845b22be04b2063c21b0012043467a82330f9502fe0208a6b0012020c398902908b626844b086f314aa1b44486408d801202fc0468a8114fe020c03d8731018e048408680df03de236c9518c5318ba314462a8d190f6236447138a53067605ac87485f90b8a045c2b2856324ee340454f81f325323a7ca4e8505134607d64a08b6883e71bb40fc937b0b9507be004826d0e9d079e31581158bfa188a046c009022a020c490828f18ba31543d88d711c4e048483686a1011a01f422b82fb03ce1e5c7f19097057e12d425d81f683cf0454041808d08ae0024147812120da1a8405f81e71e56056c0f78a971d0a07047a741ef998a07d4310408d80120454041828f024241b4350892118a63ccc05f810d01be172404681bd038206fc7af8f4f01920f4454b829303e619c2046c11501060234220812102a2002408680df051e248462a8e2718a236446298d191e6602fc6b3815b0b9206f40e08f5f1e9e12f40648a9706a60a4c38881f3198a1d2429f82770ebe4ef415885e50b9626f432a82a9163a36b46e38a4b12ca271c4698a32811b045404181210012043406f892118aa294c6288d9118ba2e7c3d88c531a320a3c05f923d011a236c27c833b0a8612d425e84bb005a3d7c43681bd0b91023608a808302420024086828f124231745cf80bf03ce023472d8f5f019612f42a184e90bb217d43508fd283cf002408a892118aa294c91d923d02420a3c6288d91017e3c0c1428f4f20c62a5c7e9875f0e221a848918b730bea23344e18c1109d21f8451b41158512031c0048121021a037c398807b20523b0446d891d18a6317462a8f330f62389c5298fc102d60cec2fc85c5024a045c6808a9f293a2edc91e8bd11341031e22d8114817f002421d8121017e2a0453f854b010601ec398811519ea043410d80df2546314c62e8c551a321ec47138a5302d643a42e2923d022601040f740bf824210ec00481e70106248462e8c550f6235c47138a53247a0a3c063807d05f602fc3cb8fe3212e0afc25a84bb0d2207de7df815d12be045c0b540bf810600244908c5d1ae201f421d82fd05f631547138b9f0f62314c68c81f707ce066c1fe83051fa22a5c3508f4f02b645f42748543096a12f405f80e301d2395c70185c3163a08ae2b282aa817f1e34004816b270a0d3401f80bf0ace393a063c1210012043406f81e7072e121c239843b0106248462a8a53247a31446c88c5d173e07dc27c8543097a12ec06388db005a103c0b441f780122ec449286a11fa207dc23e41e7851210ec08a828f04550456004807b03a21cc44908c5318ba314462a8d190f622c046b88e2714a60bec17e90e90bf2171491e923b22be52540228e7b0cd22db40b581e7022a2334a32422b8242002403d843b243a40a467a810d0a92236c10d80df123a314c62e8c551a321ec47138a53067605ac874923d022607be368934c83cf002403d85c50bf20bec17e80450cd205ac36894bb1cae02f405f8bfa838744fc974419384f22cfc76640e7a3261dcc4a989511132377c3c292c70d6d03363d9919312a21dcc87c88990b5633ea036c3fb0aed00ce1a993730b95002600480eb019a0a3c036800901d6037c019875114c6039c09086670efe3d3c14485fb1622357410d85cf11763dfa073c03300da298c0c9800901ce048428f81e70ccd064e147806d00661d4453181210a5a1fdc4178f4f12fa307c1278a5513ce33da036c03300da373204eca770139049e23584771176382449285b280db002407580e901be00cc09381931806236c27c891d18ba31445588b9f1c2636440368289051e05940e192f3070a4b0c11582c112be05446398fbf03de22fa0e1c7571f9a359c34085fb0bda509495889ab1cb23c0a0c9c28f024e002407580df00661d4414481210bf6064c290892511763eaa0c9c75103860cdc45d8154824f0a3c019800901be03ac0c98c0311b6049c48e8c511b22384c62e8ab101d21d444828fcd1fa2049473b81e709d23e04493838525860f9c4ad82c112be22fc6368fbf03df1f6413741e7920a03ac26c808301be15642388a9d0436263412087ad10361a3c0d6412789b211ec1dd81270aad064e00480eb00660ea41478f2282bf254c50d400980663734147800880f328cc3b58a388013))) (q (q (ReplayFast.packedGroup 6 0x56c6b38687018219da0f7c02f054d0086090802f00120084090802f078d06ee53394f482d3159c155415d946a27d44cf410d8c6e171a063c5b90c45030642d941e811b0edc28e88fd0aba22f46ed84d509b210ac2138dd7149e22a45ab407196d2287c615402f811a00bc06f80eb09ca01c40638121051e1ecc2ca80c104961ff410c821b0332066c1e982e106820adc29b40c1851201c6147802f011a03ac272807114be04843e5851f018e020c06f80090f6616543fb88c51f6e1e4410e84010d421b5424186b708523eec47840718106031c22d807100121cc4017808d01d6139406f80c11c1a0a3c62a8a750f661654529821d0436268c49d89ee818f00bc06f800902420432038c08d037500be0468009018e0a3c09082890f6600bc52e879120da1cf466286a1043a277416f824300cb367c5df402f80ca031c01783d3011a0a3c3d982890242115c004807d0f2e3834258869118ba31543d88d711c4e05ac19d82fd1fc6425c089811705260fc40ae92bd1f7e121c03885950a6e40246b140719ace3d7c08581bd15f609d4298821d045a10946628fa6805f0234063828f0f660a24090802f0a5a1e444c191a508f900be004806500fa154404680c7051e1ecc144812100ca115c004807d00e2248462e8c5118aa35c45cf8d9114a60bec17e9103007e00bc3508119022223640b4411188ae0e9c8e484ef0a8500be08987b31ace3cac5d88e4f07c20f7c27180b30a160c141228a2b02224a9c1ad8263005e100c37093bc80e3044c04680c7051e1ecc144812109ca1ff450a8f5f037a01c446588d91ace3cac5d8830506e63be40278679116a1842038c0c700ca115c004807d124231746b882fd05f631545298e2718a236445cf812105120a3c04687b309ca1ff47af803700e21a8408c816903de09742a184e909de260c8fc86b904d709ac14d83f71a022cc4a40426b96d2385c5978dc518d2520414f894e84bb14f41f8856b098907be00490a30c8e53c20b4c4f512ce52549848a3880e3031c0328457001248f41448121051e02343d984e50ffa3d7c0de803700fa153c6b38f2b176213a418283e706e6150c0b38ef91d0a13140278403091a28cc4b08963251a1c3c59886b7176a1b842cf85610b850196063808d001207bc090810d051e0a2416787b300e2236c27c8065123e314c62e8f330f622e7c0b58411022601e40de81c1037e3d7c6cf83d102d20d5c2a18293087619c472d81ed1e0d05a600480c702420a3c14481ef021a023403888db09f2247c6288d9118aa294c0328c5d0f6210440b382cf02d6044c03c81bd1ebe045c19d8e2718a634642a092bd097212cc0ae8d011c2e20dc4b1856718d22674670834c82cf11044b3899d247a268451c8a330d7e1dac5b98c110fc101e60ac85c880e329741904065801202344908c511b2231745cf8ab102ce01c403288db09f20e0c0b4811b062e340464880791b0a4af4226854280f3259c03c886882d313e4004808d021a0a3c144805f12423174558816711b60e0c7128c5514a62e7c628807100ca1ecc1678f5f037a3b940b486a1105a1c446629495043a07dc2a1844d0c7216344b1865e83ef15042458693134507be063808d0012048408681ef051e0a240d281130aa1069616787b3034a3cec72d84e31e2507be0048121021a023402f807b051e1ecc16781a502b642f43508199105a1cf46cf8304834b0b3c79d84e303360c14751412d99f6293449940c7851e020c063845b011a04840d5800900f604b45e18e270f6235c462a952902d504b6090808d018e29d426e8009208a1e94350812d0a3e22f4a9585850f961dc43d9808308b606ac398807b0bf217141108589034a246c62e87b1160235c40b5833b05fa044c08b827b1a0206bc59281eb07ea0aaa0d2c8cb0ff22954308842b0cf2120c852810b034904b604180c708b6023409081ab00121cc403d8e0d18ba31543d88d711c4e294c0b582fb0bf2171491e81171cad031e147808d09ba04840418a750f663b0409680c70f963dec6898cf4825b023409081ab0012020c398807b11b624846298c5d18a231547998d190f623644713816b067643a42fc85c5022e15942b18d01153e07cc5928d5306320dbc6618d0c817f29d4735408d8012023409080bf1242317462a8d711c4e294c0f780df01d203ac112807d08ae0bec17e812d1fc6425c15f895f164a31cc89a871912f2267449e8656825b02fc14781ef01be03ac090812d0bf600244908c5514a6089422b923b18ba35c403e82fd05f603a40718e2718a2384c6298d6f1a3202343fb852d1c7a11f413d86a1022620b4a12878d0dc607dc2b2825d055612ec810425d80122c745938a8b0b1e0b1c1c6883a83ef00242e1861f008a1ef20f7c009017e248462a8e2718ba2e7c6b887b103de0cec0fb807d08ae0bec7f1909702d610441ba81170a8607e60ae887283ef002405f892118ba1ec40f7833b025a04845cf8c531a323ccc147808d021a07dc0b584110226045c0fc8def07ce11cc2e481bd1ebe12f47e083530e8e48847df8d851796159c0f3834c83f31fdc2ba93bd04f2396c3a4821b15cd07de0908009021a04b4147808d00be0c340b3800900e2017c090810d011a02fc1478921025a012462e87b103de0cec62a8a5318a2384c5cf8c531e6606f47af84bd0192) (ReplayFast.packedGroup 6 0x3043fa94230f1a09c42e584e924262f62060c0090e221d242e28e270561020647f86871ace056c33a83b70a364cd49a688ab1eb500060178dd10242030407480df005e02045338001004207bc22b800900fa03e411b8289042241b414d818d28b24f8c3c68b11043208c477c907d040213a46f7854307ce2e5c5cc8d6f16721a5c17e82fb05560afc4af8b24831b084423e92cd031908de000802f0242020406080f903de037c53384b105120844836829b031a51649f18b110432086c1188e851df241f41008def07fe24e40a7418d904a28fc662417f85fa205c17d40f994ce1fdc3438a611fa220c47a786ff0dfa23ec7d140c181f200040f78009004201f406084111b662e6c017808114ce04843fb84570512150c108829b09d209c423e8ecd28b20864118907d1df103e601780f91ba105a6004807d0e32394a07cc021000207bc004807d08ae03042088ae116720bec15f8fe305fa294c7138adf1a3200bc0408a67024212d440b87bb0e221e34a2c40c1805e0204533848903dd0206000802103de115c004807d005e13e4040812511d648d47ed82c1057a0afc06080e301d2371407c8543172e2e646b78a531ba248ec8b6862b1da503e60108001001207bc040812500fa13e422b88eb1fb60afc060895f057a00bc4398dd081830024092807d09f2115c4758fdb057a48d4208809115ba2b846d98dab1672294c5cd838305fa150c24583f11f7e131491d8bee810304840f78001005e359c343808101be0a2410894f504ee03048528199284233143fa80f91f1e009c32c821b046e24dc0a74081805e1a1c0908009004201f40f78457000213e41448211089609dc060811302d62b846d9808104f903066b3827b22a609d4298821d084a331435b8b0304621fd2040c4b50976115c004807d1672389c52982fd05f6425c7f1923d057e230c5b48bb71646167c2e1856502d1000601081ef08ae0484017800904da06340408a7114ce030410882771f92000406f816502fe2f7c5cc8c9b0a8613a427a84ef04e211f47d98337217a3e3c35b86e30c0228bc2c4858f0e1e257c21592ff1f7d0006017812104da084413b80c10102299c538818d004200040f742778e9206740548ef8842306f42e840c184da04845d884df04210206136802f075a0084090829b1f92020447e852d14aa39fc1388dd1217a066408594210bf60cdc66286b7254e27b45c987211eb90206090802f04da0a6c7e480c1031a00840f784571ba20ad406f81650bf605fc5cc8c9b0a8613a427a847d27c60204417417f81d2038c004807d1672389c52982fb247a09dca5585c30c3a18640bf8ef311be239464e86371c361f4c326427787ae0f6c13b42b5805e0484010826d1ba207bc14d80c1031a000622b800900fa0004158cb9915c2150c0b584e9022609c214dc7490f5a0674054882f1b82382408442719f924ef2000c457001201f459c8a5305fa0bec91e923b000209c44a0829d08360a6c2c7811f00c62b746d98e13173628bc2a1429b88ae294c91d923d29022cac5b8862b063909c600081b30012115c529923b247a01f459c82fb05fa389c138800500c609dc6d984ef04fb2e6c2a140018366002422b8a53247648f403e8b3905f60bf471380010006159ca6e82d316560c7431582b484e300243de8249023252ac68085c3164a08aa124c00902d62b746d98e131736150c2778a2f16d2163492341b38012115c529923b247a01f459c82fb12ce13d4162899d0a8624f45ca8b9b155a36446d98a35146619240b5418d84da00bc01081ef08ae002403e8121096206cc5388a67097612d40c6821184da04840f78021005e092400441b3896209b4090802f04e200bc09080c103de12c4136802108ae002403e8dd1097612d40c6c1b301be038c07481650ffa1e347a786e304ee2f7c6548bd3193608444618fbf16d22bf4578895f168a2c8c0db81910b1e0c9c13e82fd166a2cf48d4839f058e170c2b2818d107509f6004807d0556159449e85c313f62eec5b687250d9908460b284b50976115c004807d12ce08442c782c305f62cf46d88d71073e31fc29785c3133a186416d864d11be1f4c31b421181d2038c004807d0242257c6e28b2515de2c1c0c8821104fa0bf459b8db118fe48ec4ce87bd05363b4a13ec0090556159449e861f133a1ef4a7b8c7884ef002403e8b391c4e294c17e82fb1c062c741558565127a170c4ce8967295506ce29e8457001201f409084bb096a09dc6548bd315c2018c0b5811904fa230c7df8b090366340410885670df2188c5f78e8b0bd21c9432a8307118220ea13ec1190012259c13e85670c46190c3208a3884fb259c00481211a0237145928b07042209f459b8db118fe48f491d899d0f7a3b4c4fc829b93ea1f4c5c2427d801201f417e82fb05560b143dd85650caa18ac2ed8ed284ef12d425d853d08ae002403e8b391c4e294c17d923d247609dc4618fbf16d22db43578b2f04fa047c08c82d31a02159ca6e427d8c56179c3e9816b01222b7c56e88df11ca222c6c891d284ef002422b8a53247a01f459c82fb0a7a259c162899d13f227d43a58bd9179e1ec46c8816b05b6192451a424991fe056c6b38f2b0d0e19d41828b6f0766058c6f1824884e323f429689831ba251647a78b93283d09be30c85c284db0a240f740c191fe)) (q (ReplayFast.packedGroup 6 0x6a43aa8121042208ac49281f3217a3e3c0858126845711dc7d541f380021d5409082711dba067410d92e683df00043aa81211e562ec423b8e84836701ec0048121044a06a4000884d1ebd06a6144807a82ff0fac18a845e82d300442c1409994da1ecc3aa882f08fe02620afc3530b96287c2be40e381c60f747df8b43111e257a0adc4771a81055e3aa8a631a8211dc4a98b6a81333e2c9ca80992731039e07389db0ee5024618c8d5280f70a3c000886b00020244537807b0242281ca95847b09ba1ecc7f7815f1f010246000886b119201ee147807a810315ec624407b8012020c03d8001120a02040908c891d4e0f0426c8fd70d42024446d815702b6246c21d8151088631746288c550ab22ac46c88e2709d205a407481e902ca17141c184c72942256c72241698012236c48d8c551c4e31446c88c5d0f62314c68c807b02d60cec0f481170b8e17e42e2856324ee2a7c0f9929916d1055e09080090002241475383c109b20d842d340919ace24147eb80830a3e1f2c0488471153a055c3308cb116c23b1a0adc001120a048475383c100123f5c35084d901023224041807b11b6246c79b8c5318ba314462a8d6f1ae22ac46c88e27185e3f8c5ed82fb02b6038c074895f000e2c945d7816909d23e04a6183e70456170a0b4c0e301d237140048001120a3f5c3508d67010601ec2ac809108ca2a740ab8487043632c40e78b69131a1b8c1f8878d2406269a0adc0090102000448281211d4e0f0464488db123631547138c5d1ae21ec46298d191fae1a846b384d9010601ec0b58113022e0db40488f8107ce056c3c6882f0e22171c2fc82210c2e0374a39415b801223041a685670d950246482855925c64d32040c3bb0002241423d8ffa805f06f46058d49045a1b548bc827480030a3c00040218f86083a000c121005e0024010807d000203ac04087f714ce02440ad845702fe1ecc3d287910d0e1c44092841115ba2b847098b391c4e3df40b4933f0b8a158c0d48cc50ebe36ec4c8914283530a240ad417f8042056c22b809101020004075800900fa0484017828902220dac0dd415b805e020453381210fee020c28f815b0f4a137449c88bc82b7008422d80090e620244040800101d601f4090802f01f204940b58adf15c23ccc59c8e2714a63f040bf4091805e020409088fd0a5a02440ad8d4d0f661e441448cc482b70084017812100020204048845714ce03ac004807d051212f40ad82b10e921eb4a2c415b80420004004807d005e0484040809108ae03ac25e8f9b052e0a240dd8fdf11fa299c2968e7f13821fdc52a89611672389c52982fb02d248ec4d0841b0e2251643c68ec50b950246533808c8103008400080eb001201f401780810122115c27c8289022229c4a7a812511d610448cd8add15c236ac59c8f7d1e59044625e8f9b1fbe150c14a8b9717323ccc59c92211f8250da048c08100420004075800900fa0484017808314fa116c04881110f6641144188687024a23ac0b58adf15ba2b847998dab16724382088c0910042020c22d8081000203ac004807d1556044409288eb02d621c456f8ae10cde2ce45ed4111824200040178a7d010203ac6b38687022220c43c6938a8123020c010845b024200bc53e8081000203ac004807d012241143d28687024a23ac0b58add15c236ac59c8e771e1212ac7be8fe31c2e0a0a048c08300121cc40408021000203ac03e84b702220494475816b10e2024456e8ae11b56389c5298e770aa90446010808308b604840178a7d000203ac004807d1ace1a1c90b8e6d0a1a1e347a786fd0e024ac4058811302d62b7c5708d191672172c057d097252a17c4231408180420004004807d015e115c0d981ef01022e64570854309ea13bc5c540c18ace170a040c1ef0102000401080af08ae002403e87b3024206cc0178a7101d62ce471382fd1efa49e417d8169052e08dc060882f0f7e3f2435c841b0352047c08c811104d634045ca84ef1662364489d82d281830024144807d0182056c2f594aa846f0084000800900fa02bc22b8b3905f6294c14480810f6600bc5388121082652546a58711021107be0408001015e1ecc090802f14e212c41448109198a260c1b989248213042441741b3815e00bc04081210d0e0a2422540af805e02045388121076e146c361408180420004075800900fa02040578457097a3e6c0d98b9915c2150c03180e109ea13bc8e441b380420004004807d015e115c07584bd1f360a5414b8fdf01022ce47138a5303660bec0b4923b083607bc0b5824903522b742c780430fa6384c2e185910c9d07be01080811c4e05a40578001097a03ac0d98b39001201f422b8f9b023e046418e8331022106a6004816b04922b742c781a882133f240ce81090ffa3c2c515415b801201f438880c11c9252ac08c8248815f0484000802101d6002403e802f010629f41db851b0e62116c057855d117a12c46ed8f9b084e10a414981ef1c4e056c99f827b1d9a158485e822f046600d20f7c0eb169e2b841a9874302d5056e0908fc90d721efc0178a7d076e146c45e8ddb08260084041845b0012000407584b1155601f40e8873101022ce471382fb0b8a4a4484494ab0836216408c80a71d3102060908001004203ac004807d005e23fc0ad8d670d0e19dc33a85890bca020422b8289097a) (q (ReplayFast.packedGroup 6 0xefc23d855701023e02093c00111b6020c0d383bf0b26321a092c001020a0efc74388bd1f02144420083ff029d0486332810b854e0004258806f01d604141df808311b6047c03e811700fe247c22d81d11b4a314462a8f370582389c14983f10a6e358c085902b06262c7434481e1170d047e00088db020a0efc02985090d12247c0c4818518ba044c8698ab10706009c30640eb800204141df80eb00a63b047fb882904cd04666e38b1d0215045e00083bf120a3a9a085c07f0e62116c0e885f905563cda084c44720ed03ae00086891146406ca6f406f800212c41df806f0292146c65b8d31015603a653f82a6815700041df81050292060402f81850e9e10ec28d8d31196e020c03e80e10406208c414873119ba09ec1258c5d035e062c281406f8cca32241538001077e041407087df010601bc03d807f0e62116c0e888d919ba314462a8d9114a602ac91d8e9e81c300040a68689030901ee0008699226501be000810509620efc755816d00de21f4126869f00f501be0008fe702da0efc0418a7f00c601bc3ef88d90e62245c6288c551b22294c0558a371472270c4e289c712ce53fc22987d4815713a4280850719de1f5421d8fb880fb000434c902c80f7000423d83bf029a2d8c66680b70622312416b90250a6d01be00080a30d32353c0c440638002053434488a2801335bc6fc4001851e048400081a90eaa00243da813b1e9e07041158def21960f92004c1210352000403786f114ee002408b807d00f602ac075806309f2104409288eb15be2b744388f331b563c2497992c307060c5c8e480c90f662a443df8fc91d321ae40ce8e3102d21ef2031c00100de03840318d7681c300040378121011e06a43aa881b1e9e070411580e880c700040378a77022e06a43aa8121015600245488fc9033a018c0aa863f02c609940ee4063824200040378a7703522a447e486b90f7e02ac3aa81090216023c3788009022e01f4075843b117635d47ef8487093a049c08c8b4f16a62ce477a816b01c2018c08991c905ea0aec1cd892d0749046605581210352000403786f1022e01ec07580c91f4a385c08c88df11ca20ea08cc1210352000403786f10012045c03e80ab01d604648e4811f0b1e37b208cc1210352000403786f10012045c03e80ab01d620fc08c8e98824f06a400088bb090e045c0858009015603ac03d807d08763f7c090806f0de20f5c27a8543172e2e6c7998d6f1b660d4c38b80e100c637146808c65168e2534945832a821700040378a7703521d54055812100f612c425e87b3021101be00081a90eaa0484004806f14c61ed4a9186a10f5a3d3c0e087ff12fa08ac32d81c280df002408b80ab00fa06a403d80eb1242314c62e81271e661ec46b88b9f097a3e940b591ef016a01bc7e092210676284443d406f80f602ac0d48009022e049c25e892118a63ccc075807d18ba1ec40b580b523de0d4c0648d6f1a320484000810b0f1a3d3c9c28a4514021b8c03785e70c86158c9c6410b80f6002408b80ab021606a409384bd1242314c79980eb00fa31743d8816b016a044c1a983130e2e47bc7d28d6f07aa00043aa8121034a208c3508f3b1e5607bc1f08477037a3dfc175816304c607765158242834b01ec05584bd022e00040d4875501d604843fa91f900c61ae46e28d0118ca2d1c4a68faf13f9045e00081a90eaa048403d8009044a11fc01581170fee1ed495d86c11e9d045e0008d2900f6045c27c81210352000423f875501560024112884d235603ac1e8812711b612f448e861318a6359c2e494411e6607040df80c91e9e14c4149849b289219c208bc009024206a4000847f0eaa21348d58d290216045c41186a100de06943868c48834b30340044117822e01ec0558121035200043aa8009044a11fc01581a51a52055402f80eb0766337446c853f18a631746288d190f6236440b581b30c824e1485141b3838e28dc51c89c70832117a08bc0ab00f60024090822503520004694810b0eaa11fc01581a5097a045c41185ff09d205960ee8542822f01ec0558121035200043aa8009044a11fc01581a5097a34a40aa805f109a46ac05980eb0766337446c8c5318ba314462a8f331a3235bc3d88b9f1c2603241a9816b0a86123c08f84e909ea176413890a30d72045c5b482a307ee0a8433d89fd1a02270c5118b3116f9045e0048b451b8a0cac2b38b88821700040d48755024200248368a970d4201bc7a740e9924a3cec76690bd04364ab2055c001015622c2071c6550c561aba055c1b3024200040d487550216045c10881270456248462e87b10156037c12480e900f6248462e8b9f142231446c88ab1000213e446d879702ca071c71280e307060b0415f89c72532256c5198c6d0dde25da055c00102421d54115807b001201f4208816b1ace4ac408981f304ea454c6f7821d117614c41ad8f8f1d0a10c4055819d009e3d5a08bc10b000206a43aa8121036601ec25882110456049c25d84b5022e037c11b8249827637bc19b83e4846f248462e8ab101be01ec1e9800900fa13e446d887902ca0af4071412780021d54090800914da1ecc54b4117800204843aa822b001201ec03e892118ba314462a85410a7a1ec46b88ab11b22389c17d8fe30d220cec0b582bd06f2044c08b88c310e607cc5db8d011bde530c060410b8002) (ReplayFast.packedGroup 6 0x3ea21bcc00126cd0dbe00093a486db0004960436b80024ea21b3c001273d0d86000939a86bb00048ed435b8002434a19dc0011d550cde000910a866b000489243318002408a193c00120310c86000906a861f00047e3430d8002409a184c00120550c1e0008c848603000445142eb80023fda045c0010115051e0008146828b00040a242df800238ba0a5c0010295050e000814285b700041f642cf8002362a043c001010d03fe00080fe8587000457541058002041215ac00107790ac600083aa854f00041e2408980020222050c0010141028e00080a282f300040bc42a380023baa150c001092d0a7600086888537000434c429180021a12147c0010d390a26000869a850700043454175800205d20bdc00102f509f60008d6484ef000429c409f8002027a136c0011c9509ae0008efa84cf00046c140b7800202da124c001076108fe00083c8830700040c141858002061211bc001077d0896000898e828300040a042038002337a0f9c001077107be00083c283bb00041e541d7800233320e1c00107690536000814c829300040a441a9800238aa0d2c0011ad9067e0008d56831f00046f9418980020fe2077c00101dd04de0008136827b000409e418780020a420bbc00102ed05c6000817082fb00040be416f800205ba07ac00101e904e60008138826b000409a40978002025a049c001012502560008094830300040c0416b8002061a0b4c0010311059e00080b7065e0eaca93415188ea2492074c001001603a406b41278ac641e203ac07500d2340208cc5fd0c3e1594079c5631299005e63a883b12ee5402005c00100de002c0798625024e50d4395811909f20a348ed87cd11d6206460c8c17183635bc6c8854514a60fa40908ec32532259c7788a050f9a44ec4e286371a321cac5418625097605445b6874b002e4802093c00100160414079862500de046446d891d18a631746288c5b152a35bc5cf8d91041a0a3406981630e56206499287c90f8624fc35781270e8e3bca093c2db12ce230a069c4f90c4a1f341f481272276259c069416380020284a8d41278c4a1f341f48ec30c1e514c28741198002002c08280f300de0eac0a48181051a134c8908aeb01262494197821909be049a079c001001601bc08280f309f2046434e83c3286a080c9858ff7190a044c1f6814b00be115c3988011004a009c47581d11fb648d415e82bf029e12c42a18b951732384c6c88b3914a60bf48af923b055622fc58e87d31b59053e00081050482086c0a7411980de03cc27c800b1502236c0ae891918a631746288d6f173e364408c85430e8e116422686290a8a03da08cc00100de002c0798a8102ba236c48c8c5514a6389c6288d9109f212ec25a81630d1203dc0b381191fed057600086990ccd03ce0008105001601bc1d5814900f602ac10188d9122e314c6288c551ade3644529815d0a8a058c0aa80f282c7236448b8c510a8a31545298d910976150491d8a3b12ce0b6c4ce415d80020414005806f09d214f427a84ef0a7e134c91e87311de61dd470b80e282ab11042268628815300040a483ab0d3a409c0c280a9204a3f240258d6c8017199400541519a4e03f40ae412191c247da069c4bb22d9002e000806f09f6002c34e83c3020a080c985811300be048407490eb047640646c180930166034c06887df11d6115c91a8fdb05820afc09384b10a862e545cc8e131672294c4c8833d05fa48ec6214127800204148d682e0824b00040828d630482092c3d094b6824337fc005c06f09f62a04074800b11b6245c62e8c511562384c6c880f70fbe04cc0c78c6f22762644a2f8e25124e259ca50841f05a2045e5968b4281ef00043449054801700040378a8101d203dc08284fb01561f7c46c891718a6314462a8d6f1b2215147138a53146e28e44e189c5138e259c78281171d3e2fbc5b68a9910e61dd414e86970e2230d43c6882f00160664a0c87831cbd045e00081050e4a48ec2aa85ae81ef000434c8fcd01020284838819f047d03a613f806e8157000408283ab01c1020600083ab01ed01be0008083077e01bc0558625034e136408280e9022e047c53c812111b6049c040891f00fe314c62e8c5518b635bc713820d240644f450085c50b8e20643768a290c6e0b0443c412180020efc0a48cb681d302ac08b80e9023f000426c83bf1a62049428d41178cca02aa085c1511f7103ae938929103ae311a055c00100de0efc04184d9020a042c055807d022e0494075873114fa116c03f88db1b4a074448f8f3705820af46298c5118aa0a4c6b78a530a6e358c8b6923b20560c4c3158d2103c21a22085c2a70002041426c83bf0106047c64480f701c21cc43ef88d9122e314462a8d9114a6042c32a862b0242151451b8e9f17de271ca4e8d268243000426c811f077e041407087df021618ac46c8c8901ee245c62a8a5301061cc427485010a0e33bc21d8c47215d042e00083bf020a038446c8c8901ee245c62a8a5318a236446298d6f00de020c34b8a052406280449f89c51d3e15b4a7f41038f0e09d207bc0010d3201ec07b8103204901be1538001020a020c08581a70c4a01bc25888db0242049453f81270102247c03f8c5d18aa316c6b88e27041a17e42e285c70442206437685630f9a1f0c99d8ed3164a2ecca3382c1057e167a040c001020a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20b438889a12246259c910860124111356529923d24762ce45008a051de6270c4e28aad1e0a0af484b8d2111ce16ec5fb44d387c653d2266c29d14ee3f3a229c7a11a690f8e49b83c88077002c6b78a011386026c79987171a32037c15183530b9600dc18b803a84a70a740f9814d11fe0f5407080f50546013402784851eca22ac33941418776026c005829d04a60f341ea827f058603d40a04253877613ec00584bd01360a7423980f715021d544908c5318ba3ccc68c8d6f173e150c21d8449087a114c08c878d105a3e2c3f6819d2732368c12982c307c6139c7854119801612f45008a05240627144e38fbf1b8e2f2c62f803301ca0462229c29d0eaa50fc0a680a108a61c8c895447384fe0eea217c3530b96031444343bb82da020c04d81e300fe002c4908c5318ba31447998d191ade35c45588d910956037428488db185e387c1dd87171b0a22dc1a9837f0532039478092090c36480a1ddc8db0a12002c25b85e11c2e079c4fb80e30fba28da0f3c54d0b962acc8b785671a01037604d800b124231545298e2718ba35c4629808300fe0a740e180e11e460f5407a82a308b6440c39884a7188e0eec01b82fb2976395c18f85f101b906b61548b211685026e217809b01d30a0c11f84c0813706b423984f9085e052c0f38625013638345428c5318ba35bc5cf828d1402150c13389c70876071c01780e92732244c22f9179277a1c2492c8413043a07c4298849b048103a627c8e0d18ba2e7c2a181c70c4a314c6b78a01138e281446d87470d2e24fc8ab80e888e710bc0a581e7035a0a3404f8267054600bc0de839708e6086c16e402f805e0a8a217c66503cd09ae16b82a283cf06b404d800b053a09ac6b381ff09f21304196823f1c1a236c6298c5d1e6634645588b9f03ce150a196c17904ce022405b809504325104958842f0a62073c1f0849b0d620cb20f3c1c70876052c0c1849701be0a8c064922106a600dc0178317087e25646c28bcd003e079c55944c182960f5404483ce84d70a74135823f07aa022405b82a3028305040c243d582d205ac0a382a28607116439884fb1402270c4e2862c84d7002c0d681ff09f60a7404d8e0d11b6314c62e8c511e662ac45cf8d9104fe150c07b8267038e2a0424b845f0366105c12b8e2483ff0a7412480e10816073604482a2835b026c0058083086a0a9c037829d050618940d380970296487453f81ff11b624746298c5d18b634646b78ab1041a0e2450088190f7e1f2451480ab02f6022405b821928824ac428b8547039e1e4c12341a3854e460c98c40e9922e52e474f409b801612f4041806f053a069c3128283054e078c258809b0296487453f847b03fe155c46d84e90a2e24746298c5d18b63464558820d10321efc3e487c3015605ec04480b704324ac48238793039d02ae0c0879505460d342e5803722de168a04dc00b097a025e041806f05020a72037c2a707aa03d415180b7028e05aa01cc1050309005e01c84a8801701bc00b800b0345005e00b800b1161005e03780ab09f2002c06b88db04d6247c62e8c5118aa35c45cf8d911c4e073422a85430976025c03f8c2f25223f8c4618a3b002e1c9c110409780de02ac46d826b123e31745cf84f90016035c0e684550a8612c407481050536026c0c1808b012e0f1410c81ac813712ec27c88db123e317455892c318a23644709811305b6389497980110582230c04d8872839b01bc05584f911b609ac48f8a9518a236440e68c5d173e03a462a8e271562041400580d7056a12bc252805f011202dc04a80b3043206b4258854303d24a442e390890b4507363158302835b090412386db035a3d3c1f083df0a620732257c2b50302044c16d8927055e0c4c5e384b11ac5129614d80a302d109ae08280ab11b601bc27c800b01ae0a74135845501d2052c0c1805f094a1e5c48f85b518ba314462a8d71156236447138fe3185e230c5db94c30776170c38d8565002d12960a5823d078a182c695426b856a0cc405b81688157002c45882b10016035c03780e90292020408280ab0302236402f803908aa337479b8c5318ba314462a8d6f1ae22e7c71382fb25220aec252854309d213d4277826b07360c4c5f381e1121e212426189c5095e0884a7d84c0898728044fe80e307ee385a252c06f0016035c22a88d91e6e0a4c25884a4858b39ec16284c18e4e2db2257c63720f22ab20d0c8510842068201cc149016e059c49282ad09be075a000c001007112a60008e34892f00043184489800218ba23ec00121c50056000801483ff00040ff41018002040223ac001144110d60008434839b00040e6400d8002003211dc001047511ae00084c288a7000497b41e38002078a223c0011419110e00089868863000439d441f800230d2208c001155d103e000898080a70004029440b8002543206bc00101ad0fee000943487f300044f443f180022b421f7c0011d7d0fb600094d087d7000489043d58002537a1e9c00128590f460009418879f0004a2143cb80024f4a1e4c00122250f160008c7c87870004a0a43c18002505a1dfc00121d90ef60008b9087770004a2a43b980024e421dbc00125a50ed6000918a8763000483843af800245421d6c00126bd0eae000939c8753000495943a780024b821d2c00125d50e6600093a0872700049d943818002) (ReplayFast.packedGroup 6 0x116c5ed80050016172c1a68a1f0bce448c231807305dd0f1e1e5813d05b60f1407f816886ab070c1aa838b1e46020c04d807f000a236448f8c551c4e4a44529873102122a9475e8da521124624071438b838600ea1aac1c3000a2364005891f18aa294c7138c531a32314404184bf00763c8c398908901d6042403d409b8106001404d86250f9a069c40c8c19183a305c68c8d6f1c3636441aa8d2f07160f8c69483bd8016189450089c3140a44f400288eb0f9a1a5c4a083c7127e03b48a18e9f077a194a1f1c38b000a0a9c04d87cd0c4a020c0d38819183a386c1aa816d1a5e305c6c88c191a32002c25884bf1cd629e41e3834b07c624f454c43e3800a23ac00587cd0c4a206460b8c191a32307470d8d91097e0f1c1a481e12532306c52980fd146227d44cd43c7800a23ac3e68625155223042b385631d3e21541dec505026222fa1c5c005054e026c3e686250106069c40c8c1d06aa05b469781df183235bc68c8c1b182e002c0a4902914f20e2c06f87950912017c75e93788717294c002908901d621b21aac00501360a2e3e686250106069c968409b81360f1c04d82a701060a2c079847b120a3ed2145c2a7094a0374126c0ff05b504de15491970aed03ce39880050016236448b8c5318a231547998d191ade389c529908901d617e4084810b00f63bcc32a80e316da2c9c54f8e1724fa039418d82a906a901ee25b807a81bb0a6c051816a81370a9c04180050fbe026c029816d1e4600ec46c8731122e314c6288c551ade384c7138a53211203ac2fc81091de6195407187bd153e02d6094865081370a9c0418005001612c425b84bf049a014c0b688d900761cc448b8c5318a2315468c8e2714a64224075810900f7178470b854d01c621b201dc29b00f60f2c07f822480672a4c56b81368053270c89140058136002c0148625000a00cc25e828d00761994057838b089210f420a83b31ade280405a87130e3e2db205ac03301360e2c224843d001600a431284bd007600141468665015e10541d98d6f1402271c70b8c69179a3efc5028f330e2e346406e84f901e62f0c7138ab11836206499d8a250ac6251c796861f016a0a2a079c22101e6171a1d9c0dd09f2002c25e8b3716b22eec60c8ca7076632845aa83bd0e261c7c40a8b6d024229246b98ee118da31cc2a6877717d10ef600587170c4a20642e385c50f921f0c2b189b10d5e02d40208a9e87673064312913d1402271c70b8fbf07661c4c40a86f6876730645dd88190b8e158c99d438b8066001404d80290c4a002c25e828d0cca02bc27c814b00760a0c2a18b97173a3ccc68c8d6f041a44f450089c3028204643e487131031050625e8543172e3ccc38b8b991672044407291d08233017c03588f306a60d3418b85a281bb13e400584bd0c4a1cac22b85431a462e5c5cc893d1ade1352057c28303e60c841de80f5058500ee0028dcd0016026c0148625000a00cc25e8665051a058c0a5840f09f2115c01d8d788067001414180290c4a026c005808302da069c0f181dd10d6052c03f818507aa0f3c06f80ff009a013c3cd8f290ac64e2c05785cb17b234645aa8fa5006502be22d85e50e5e20646118d71015d00ce59b8c19212e455c40c40058052189404d800b01ba050425e828d059e24846298c5d1a3235bc6b88ab1173e44f45009203138e00cc46d8797142213e422484151c2e3efc0f38bcd000a0afc2fe82f906fe0d1c2e54033813600a40a0800b01ba0a34167892118aa294c25e8c531ade44f43129203071628044e38a051e661c5c62d820d18ba2e7c68c803301ca0f8c2a183b309ea28a4035811910322a7c4a5845c87c7026c01481410016037414682cf1242315452984bd18a635bc89e862524060e2c68c8f33089210f408c43b3813600a40a0800b01ba0a34167892118aa294c25e8c531ade44f43129203071631745cf8d711a323ccc17e8543052a13d408c438b8e56115c89142cf82960a441e483cd1e5602841e185a5037a3be402e874d07163bda0a0c09b001600a43128083034e078c490807f18a6317462a8c5b1ade35c4713820d0956171c40c85630f924cec0a08c2f16da178450041418052189404181a70136002c0f1892118b6083440c807f18aa389c2e385632676319c3df822118ba35c42558c531ade037428d81c328820b3c235821b14fe2a744a685570962281206ec6650053026c00581410052094c26680dd097a13e422b8543172e2e545cc8d6f1b22294c1d9923b247a129c26a862b16e22fbc60787e10d050ece14e83e30ccd0e9e2d085d3284903762668d6702960a7404181e303ba14341ea83cf0b6a013c05840298282359c0a5829d005203748368a810eaa50941d983a681bb002c01484bd013611543cb809b0052115400584bd0282359c0a5829d01ba248403f8c5d18aa2e7c713854309d20694a2085f5043a02c42c4870b0b8a1c44a1240dd9ace052c14e866707922a043a8943f284a168433b80b107225102014c09b0016050414e808303c60374490807f11b6314c62e8c551ae2389c52984ab185e0eec22d8da50e62129c91e910317b652ec2e38d85241200a42f885a2877724147eb4141853a026c00583bb097a13ec0a08253099a11cc22b8543172e2e545cc8f331ade364452984d3094e48ec91e84d50f1a18ac5f786830f7e)) (q (ReplayFast.packedGroup 6 0x1b6036804100fe00a422a80f303e60a3c0058005097a1cc409f8149030a0f3c06f80371f362aac14a81d1063a18ac07180a7153e0b142a1862d172a0c7c0f042c589ea1e720e8d2911d36311a079c029001601b40028041097a23644908c5318ba31445cf8d9103a203cc14582c70f1a195431582c50a86061c224843d16262d945b889c70fb228da162c1490eaa13a427782c504e21b7c4aa819f1e760b0c77c81bd04ca0f4400742c780da0104079828b03a2002c014892118ba2e7c6298d6f000a12f45008a05138e24ec1628543030e112421e8b191f7d0b160a48755097a13a427a82710f5a0674370819f0ac20b0c3d787b91df2037c457428b801600a44908c511b22384c62e8b9f18a63ccc00288d9097a13ec3ef8543146e2294224843d138e23d42c7812f0ca503ce0e8800b0052248462a8a5318ba2e7c6298d6f097a115c079923d0a8613d477980e31636061a0e8c00b0052248462a8e2718ba2e7c6b88c531ade001446c84bd08aa01fc79b854305f64a44255829909ea13bc26182c522d501b6036828f00f501b60058029097a001446c891f18ba31445cf8d9100da025432a815509f61f7c2a18a371472071c0d984410d490556133809f054606f4772892505c903ce00288d9001600a448f8c511b22314c6b784bd09f6523c0aa85f6812b001446c800b0052247c6288d9118ba2e7c6298d6f008212f45008a05138e03ac06f83eb013e0dac3ef8543147226540d9406d800a23640058029123e314c7998041027e052403680f30f1a01ec0a8817b011202dc04a8219033e091c50e8407124a06b20a8c149049212f42548795054603241a982d705260c4c1888151073501b60028041027e052446c800b0052247c62a8e2718ba2e7c6298d6f097a280450289c7127601b403d80eb01be12a404480b7043206b427489250a860f9c21f81e91f7e42242a641ad83a63b7413c8469086e208c40f89be827f09fc01440eb897a247c6298d6f140a346479988c1156603240af856707ee06b203dc249067603d415180b7028a05aa036c00511b2002c014891f18a635bc25e830301e501060148041051a1994050814900da07cc144816a80db0104312800b005212f403d8005051a19940a480a10f9a2a1446c891f00da314c6288c5b01be35bc6c8820d140a44f440c87110d7e03ac39b86e30dd248fc5bd81bf09d21ee49a382650486066c9ac87a881d7002c01484bd0c4a314c6b78a051402316c1068c5d173e00143e6845728a6150c27a8ef080f734bc0518249000a01043e68625001600a425e88d9123e0a1c6298c5b02921e547998d191ade0834554887d0192514c3078f47003e1b62020c04103e600ea020c029001601ec14d84bd000a236448f8c5318ba31445cf8d9101d61d4402080a1027e01b43c68655214607442a18a37087a271c42241d1897a13d4277884480db001446c80290016247c6298d6f1a323ccc25e8a01140a271c036413f801600a425e88f306d608942a18199189501b638b91ef1566057c363806c808303ac3a8807b001600a425e800511b2247c6298f330e2e31447098c5d173e0a6c22a854304fe13d4277813f0f1a19548518845114a186c3258651008204d68018134827f00a400584bd000a236403d891f18ba2e7c22a854309de13d41b58c511c2635c46298d6f1e660a6c5008a29114a04fc06f818300be4c5c17d84ab05324724163916a827f247c6298d6f140a2acc363884481d70014014800b00f60a6c25e8457150217dc333407b8052092404d807b1a5d0376124814901b9026e21d8f3104920a6c3a983210056037203dc00511b2002c014891f18ba2e7c25e854306d60372014c1d102da077403d802914f23f6203dc1d103ba04fa014c00500521f343128083034e206460d8a53183a077c60c8d6f1a32305c04d800b01d604248af908900f63bca0e8c005051600a209fc16d005b0a241e34029813600140058029051e00b409f81d100a6023a0edc5650532264a0e8c867110904fe014828f14fa0bbc333402d805229f41478083000a04fc435802d0f1a20c441a86fb0eba414436a819f08d500b6041809b005204fc03f8005005a0774147845b0e620744691893f03b6280464e8c951936077c529908905de03ac08488590292037c0c242ef805205b20edc9c3138a448c8a18e9c827f077401d402d805229f40ee84b1117a05b428d40298136020c002800b11b2247c6298c5d18aa3ccc6b78d711562389c1aa802d0e2e0764014807f252230bc255813f1402038c54f8e1709fe4b0a09fc07f2522271c5b688f50e4e3922014c00b0136001446c891f18a63ccc1aa802d03b21c5c62a8a5318ba35c4041829b00521e3432a862b0ad2116c09f402983b60a6c016835500520eea0ecc0e5062e0d4a014c00511b2026c005891f18aa294c041845b188e31746b88c531ade28049018ef3138a271c014846303b22b2a0edc35500a60012016c355000a236404d800b123e31547138c5d1ae2314c68c8c51010612fc016807f252230bc03d82bf1c9204c45ed81db28e900b600283550016014c25f84b711b2026c48f8c5514a631446c88c5d1ae2314c6b78d191e66020c14d83bb08b6311c177802d01c6141470b42ef8106026c22d8bdb001612fc25b800505de0d2c07682f7057a22e2177c0830136) (ReplayFast.packedGroup 6 0x2c014804109f2001447584bd026e3ccc04a8b951736384c6c88a951c1a08fc69484a5078e037c15187df189e523c1ab803722360a943de4095812a04dc79980a3053601b40058029008213e400288eb097a150c69781c7123a31746288ab11b22125c70b80e30fb228e44b2887c812b0a6c002804111d602545ca8b9b1b222a54706823f1a520f1c4b387df23ad02560058029008212f43a3887c80db002c014804109f2001447584bd00da02540798f331ade1c5c0ec8a01140a270c4e3809d172a2e646d58b39258623d48e481c712923c0417b409d801600a425e80f31ade28044e380411e66076404a806d000a027427c88eb0a86115ca2e844911ea0afc2c78131258638945af828f14ee2f8c41987bf0ca503ce04a806d000a02740058029008213e447584bd166e2d645cb8bdd18a6329c96185431c1a115ca2e8449082a0a3c53b88330f7e048494c88bf000603b40ed887a812b01b4002809d001600a402084f911d612f41eb843d14220af43cb8b97172a2e641478f331a3235bc6d58b390e2e07645008a05258639dc4e189c51b8a34040898c6525ea0bdc08c82990d5215144a6406d800a00a402084f9001612f404a8d6f06060b545ca8b9b1b222a54079806c85ab002c04e80951e66346401484bd1ade281450089c505aa03b418189c70082076400284f911d6150c0e38b691b8a04c418e845f1a5207a448e8c551c4e422218ec0050052010427c88eb001612f491a8ef285ab002c01484bd06ae0fdc16a4303801600a425e80951ade28044e28a051a323ccc002809d008213e447583d705aa037c1778b951736364454a8e0d051e34a41e98697127e1f7c74f42ef8826002c014804109f2001447584bd0a861d1c21d843f082e34a413387551c4a4e647518205022604cc13883e509363a4216ac00b005212f402081d9000a13e4475835711820d342b3856305522c745918dad15163194098923512990256002809d001600a402084f9097a2e5c6298ca7012a150c70681c7051e08fc69480f308b2328464e826716aa32d40b480df001600a402084bd2716371c58e879906ae0d342b382a8842f002c014804109f212f443b854281e73bcc8b687d92275027614d800b0052010427c800511d612f407981371e6634646b781d9140228144e289c705aa06c406f809d0a8610ec22a945d08920284102820711ea0f740d7819902624b0c58283b716be085c3ef8b0d04bd02760058029097a010409b8f3303b21c5c27c800511d62e545cd8dab152a4b0c70688f5128225246be809c83631c5c7d290fd03610b560058029097a03cc09b8d6f140a010479981d90e2e346414d84f9000a23ac21e8a11057a2e545cc8dab16724b0c73b837f1516044c5d181b101be0d1c0c1805f05e906c61a68d0529f903ce14d800b0052010427c800511d612f405180f3026e3ccc68c8d6f140228144e189c7003e037c0768183094a044c11f8e25123a31746288ab1173e384c4938543068e071c45b8e1729420b3441d8653128e1f645b6401f85aa007a09bc00b0052010427c84bd172e314c2a18e0d10ed03ce051829b001600a402084f9000a23ac25e83d7012a3ccc68c8d6f140a007c06f84a5030608fc089891d1c4a317420b9212803f0d5c1a688430d8e007c09b4095801600a402084bd172e314c3a3806d9c1a34a2020c00b005212f4002804100da18943e68095063a06c407980e505de0c0c7998d6f227a280450289c3138e0cec2a184491c2e2da447a8c69168a0cac1a78299129a1aa438f86f71c52392219dc00b005212f40368625060635bc50082ef01e60014020866502920a343e68b9b173a2a541068cdd103207cc389871f0f2a2db40f683e712490c0e177831d036200a40058095000a01b43e68625008212f45cb8c19194e150c40c924508921c4c38f8b6d140235cc5248a35193a31c461590d7196a15942d442ef801603cc072831d036200a404a800500da1f343128041097a0f5c1ed843d0a862e5c5ca8b9d1e6635bc6c8820d227a281492288190e261c7c6d686f718be2d244a6832b207d03ce18e81b10052002c04a806d0c4a001402084bd067603cc6b78d15060503ce0058005005201040368095063a06c419d87cd0c4a306465382ef10321124389871f01e62db4524874a8677189425e83db087a150c5cb8f331a3235bc0af8aa9140a2d0c2b18c2128010c760368005008200a4005866502920a34274831d01be07b40d488f30d3e07ca0f6c2c3012608641f88279038207b49a3819e863b00a427784f5001602540368625000a12f4181853f05dd0c0e7998d191f4a52440af42ef801602540148041000a12f4036862503b61f3459b8c1910321c4c38f80f31552172c2b382e58b7a0b1e20d82fa81e701b4020871f0e2600a400580950c4a12f45ec8cb516aa32747d29410812b01b431280f3058e06c404a8d288363001403687cd0c4a01040058029097a1cac40c8c19182e34646b78d911402281434b9245227624fc8b68d0d155a49c40d8854d0f750b1e079806d0c4a00a4274836b09f613d404a8d29000a01b43e686250082002c01484bd0e56206460c8c171ade3bcc3719271035e09ca079c029051a01b6079828f03e601b4190813f8546051419a40a782920e841cd8edd08663d2a036c0f3051e00a4036827f011d))) (q (q (ReplayFast.packedGroup 6 0x24940a48de507ca086c76c411984ce092420f82b90231002e0058029800a33c2005c00b049200140148149035601ec09b869f051a028c0d483ed05463b9416e87b7046608d49214137800a00a40d5800b051a0524124826703520fb4151802f1dca204416e409b9c2e26d2014c6650015005e2f390a6801700146788017000a00a400581ff11b2337462e8c51173e364404d8a6d026e05240af85430f6605540a981670f7e14d449281ad89c6286a0b3c0050f6610ec53d8a6d147228dc4b089c1246626fc44e8d35103e40320afc137000a026c536801709621ecc50d81538f660524536895312a224947e48534826f001404d802903fe337462e8b9f0016092409b854304fe10ec03d82670eaa081c62480cb054605c467c889f05ae121209bc1ff11b2002c00b8005005233746288d910fbe28dc4e0809b14da092425887b31b7a254c13f82670eaa11fc10383c10572032c08cc26b0621026e00b8005005207fc66e8c5d173e314c799800b049204642a1843b01361164133813702921e5422283568113001451c8a37092a022209bc0050052005c0ff8cdd18ba2e7c00581190a86116413384410136113421d8c511b22314c68c8f3311b209243ef8a39146e022424a8353069e037c149831101960b5c8c3408996d20224591883911260d4c090c34f01da0aa208cc017000a00a40ff8cdd18aa294c7138c511b22384c6298d1911b2002c124803b0a8a02d43ef87d302aa116439889a30212268484492bd12c615343dd86c517dd02d625984b9000a28e451b8967257a02242f489cf0c962fbc2c785630a9a188a044c9671c2e324c07e89d70aca1d942d440638bd602d200bc0051ba2005c002802900160924031808909c20ab40eb80b719ba31745cf8543087621743f3408980c600140148089020a1ecc272824b04fe032a079c9631f7e03f45da8565199d005e03184b1000a00a408287b30496032c13f80168197066420f40a98af23d7c04f40958c6a2682044c14902a501b62b28ce08083389c52985bf0ac626d2014c24914ea00a428a8d75100d002e124800509d2002c014836b09f60104124828f089609dc0b58d2d016e23e41a180cb001901062748005049200a427d806d008213bc1b5800b19ba314c6288c551e6634647098e27015202243c68a6d00da236406e85350f7e3f243f888a512a20254189835301da186c32586510b1e04d204ac24907420e6c87288a11bca30b2044ca6d14f6384c124806d11b203740aa87b30a6a1efc7e488a50d72254404a8795011202dc10c81ac812b236404a815f143e2304356858b0e362d0c5a3842f0cc601d473d8bf48153001412484e9005214fc002824909d200a427d80dd001601b466e8c5514a6389c6288e1318a63ccc46c804106d602a41a983132a4d030e16286ae8153092406f80e501da1e541f5805f0e62171c4d090890c3228b409a8650812b057c1a685cb1686158c2f38b7280db0924070829d0bea102c06580b68083001412484e90a7a00a653a855d269211841ca400b89d2092400584db2691002e274824906d613ec054806302ce12a47af82d7074500160058005005212f402088eb09f201b431287cd0cca367414689c7012a030c5088543089202745b4841507663ccc38b81d91b8a034e2c78131296a4b0a061c095001600a425e804109f201b4312800511d61f346ce89c5172e2e545ce8f331ade36ac6c8820d0e2e076450292c313c620646e286e90d7e3b4a04ec0a10876115c3ab8207040a06640de82db0546060c0c083cd05110256036802900820254706809d1a52001403687cd0c4a01040058029097a1cac40c8c19183a305c68c8d6f1c3636441de4095801600a402084f9097a317404a9212813b0a2411f8be0812b01b40148005008213e414687cd11d6314c6288c5b1ade364410680d3036501b604a806d0c5619540058029008213e400288eb097a02740618b97172a2e6c7998dab1c262a5438b81d9258638346e2828f1da61f642c585450ca604cc04740c3812a01b43c6800b0052010427c800511d612f42a1845708aa104471b828b18a631740c38f3315622c4c38b81d92586001a04ec09500da18ac32a878d001600a402084f9000a23ac25e81371e661c5c0ec809d172a2e6c6d58d91152a4b0c7068dc51da61f6451c89650ea20e4a04ec29b012a002c014804109f212f42a1821708761154a2e83cd01420f2c0158168812b01b43158655001600a402084f9000a23ac25e8095013a2e5c5ca8b9917363ccc6b78e131b22294c54a8e0d051e34a42a280c301e625044fe89c30452032406f861b189e0f4a079c0e31b2218ac32a8029008213e400288eb001612f45b68e1713fa28cc18a81e11e09030e3c68029008213e400288eb0882259c5198a3913e6428c388899e813b001404a806d001600a402084f911d612f42a181c7013a03cc694891d18a6314462a8e131c4e046430e861b189e030c133845f0eaa121c57340c383ca030a08ccf33038e3f0470b845f01c6079494840f3813a00a400584bd008213e42a1843b012a116413380f31c1a0a3c11f816902d630f415140f3838e00a402084f9000a23ac00584bd18a631446b78d910a8a18a204ec029001612f402084f90a860014475844105de10fc20b8d2905463894099884c812b0a6c036862b0caa) (ReplayFast.packedGroup 6 0x1446d80410112024427c80bf051a099c06b847f07da33741028d4918a63174628875703323ccc5cf8d910d3e0b6c4f188f3002a150c1a98357083205fa00ac00b008200140148089012202fc146826701ae11fc1f682050eae337462d820d0f9a1c4440c863318a2364476188db13c631547138c5d156248e43af84f9097212cc0b3831902360dfc09584210029059e4eb8d5f1ee102fe0448029000a02fc133847f04d502fe002808900520714002802901120244005804119ba31745cf84f9017e12c42a187b318a2364453688db02ce1efc227882e838b1ecc53689511f9226cc41740bf800a1ecc0148089017e29b450d81178f6629b44a88f7b1f92087433e40bf800a02245368029020a13943d98595043a086c69a89e113dd0226020800b11b6045c48e8c5318ba314462a8c5b1e6634645588b9f1c263644713820d017e13e412b87cd051a278c661860f12ce2594145872b016a20640ec85430c4e113400a8b71011239d459581c48517278c4b289670f9a183c27c8cc3042e150c22689971032189c5b886af175e385ca0583150c360d4a12bc029000a1ecc12b826704d6119c1cb8d4b0a16086c523836084d70fb43d98285040a3c9c1d54257800a1ecc00580bf09f200a446d8117008224746288d911c2631745cf84590a8612c40e9829b02be085c3df90a319c61d1410e85951f3e05bc1f083df2271085e25984b909f200146618ec31472259c4b281e1a57a385c5da8c93002e502a0e9c8db123a31745cf84f908b2150c25984b918aa294c7138c511b22384c5588c531a321cc42a289a30212422405a92bd1c2e079c3e986c51369057e14d83c6817f002c46d81170082247462d820d18a2364462e8ab10052001404182a709ba02fc3e689f10c1e20643c6862702be13a47c08b7b07ce259c4b1896517de2cc47df83151cea07161bf813105a1057e15380830aae33d4236846104363e7c35881598d6636e415041178052002c00282b5022e0414272847d05b60664157814e822f010400588db0052001408b84f9051a0414272859519ba086462e80b715622e7c2574117856a0104014800b000a136c76082eb017e1a7c0518105030204f416d82af0a6e358c509834104360ee2020c029000a052c020811704ce11fc1f692590409045e0028029008201d41468091854e11ec7c14075853a29ea020c0290296002c00280410106099c04883ed015601d41028d49033a06648b19179277a1bf48a992b10a62003c21681c480eb024401480410106002c27c88db00ea247462e8b9f000a0fb4055872b18aa294c21d83970a8648f44d084870972258c13540ab84ce052c1df8163005e0a8c17f85a500b902460148041029600146b3829d012235643fa8097998a08741d5409184ce07040ac8f0280eb052c15a810508f90106048828d012e024422c800b09f200a40a588db000a359c14e84c10f660cb441681830e220a8c07a80370156143449080b118a6317462a8589173e389c52985c50a8617e462389a1021212e425992bd010a08a402080750be2225a055c14b047a0b6467140918016025c014814b11b6001415384351cc21cc453a891d18a631746288c5518b63ccc68c8ab11b22389c529820d0bf2045c04888130f921f0c055805f016e171c2e280b32942168a048c00b14722064307896312ca189c5f78ed3164a2ecc66785650c6e18740484117800a13740848029054e398453a800b09d213fc2ab843b19ea118462389a31342086c51681d31032183c01b86271da6371404d83f303b1025e014814b012e0a3414e8300812f0ad4014814b000a3b040828181016e086450983b88053025c01440f3800a374204cc10502d1025e04b800b0a12001446d8217022e19943d981e1123a31746288c5515622e7c6c88e2714a6057c3df87df0fba1f5c12b8099053a3894a7c811b105a1c44a4a8229089a0f740798c8d101508a62a189a1097203ca0afc00b11b6045c10b866503c224746288d911c2631745588c530a1200146378a3712c208a43aa847f14da02644df813300c6517c49d8e25098e163c210815f22920a9454c42298016025c10b81170cca078463788db123a31446c88c5d1562314c68c8f3304ce1424a478cc312ce08a42a0844d132e0a2c0998089124d0a2e00588db123a31745588c531e66099c14e826b062a39d41a9811311e509ae4b3800b11b6247462a8e2718a2364462e8ab11f7e03cc5618bb50236530c667800180021712114cc6f12ce236c48e8c511b221424661948f146e384c62e8b9f1562314c68c8c55000a19943d98543097212cc05a92bd053a2ed4a6180410e221c94416943f17de1fb43b294e1006e079a020c9671c2e389c07989cf0081078608b82170016236c28480050f661d4c14d8203105a1efc0f0813319ba31bc7128c5318ba31444b1896712ca2ac4709811b00c6517c19e94a128ee3aa48a482a5128615c442341e185361d4c13383c9287e1fb41859062822f085c133800b11b6025c2848005056a041427280d70302044c0f0891f1c4a31746288ab11c2636441c183131ac61f9c157884906b61f7c031945f1d8605cc637858f092a259c16881170651078604b828703c1085e13f809683c3041415a84a483af0a7419341b38b4a3d7a0afc38507060b44449944a812f002c0298096826f)) (q (ReplayFast.packedGroup 6 0xfb409f409780ca010c00287b30292025c05883ed027e07840ce819b0b01078677c819f058504fe3108cc48163002c0108cdd18aa294c7138c5d1ae2236422b800500fe1cc479b85c704420bec724909913420fdc2b19408812f010c0a480650016008400287b308ae359c14e8921105a317462a87111ae2389c529923d012e020614e807f0a1a17e42e282fb0b12395c05980b080cb010c00287b30042002c14d815f00ca0f3408283b9043a086467183c5105a09a40c140658536010c010800b000a052403283ed0ea602845b78ef90472060a032c00b004200143d9804300ca337462a8a5318a236447098c5d173e314c68c88d901020a6c22b8c47027e150c25884b9096607843e990a30e22338c08490990136087436286c70b2a037c1a641e1804212cc25c800503c104fe0058021000a1ecc021806519ba31545298457188e31447098c5d1ae2314c79988d90102052414d930f09d204fc0bf91f921461ae407e8295095606e61ab805f01be060a07ec021058a2edc07e417f99c6208410e8278827f14f401040fd8d5e179c07e8837281503f6634800b0042115c00286af129e179c4ce8963281501960a4815f0536359c5628a19047a20b41c88ce3019e18241e24043800a1ecc005802108ae13ec021853300ca03f41478a71106a20c479087bf0df604fc475813320a2203c04a875d0f061e044b08bbf0962352c6cf854304862e540fe81f11b56124421c413f800a03f4538802104fe03da07ec00b0042010c27d8457000a236c3cb891f1c3e09fc62e8c51161e35c45588e131b22523c07e83cd044612cc14e83d500be0b0c059932681fb12c427d80050f66002c08283b9049608240ce819901fa1f7c09989911d86097c979833d091a44ba07ec29d1f160d6c41681fb0305019601080050f660a6c0328a7104fe231a032c0650042002c0218005079a088c1e44065800a374400287b307720824010800b008613ec22b88db00ca1f7c0998cdd1c4a31746288e1f0bee0af45878ab11c26364413f825f0706018c4c8948f0372122c1948b4115ed019600284e50f66041412580650ea6067448a406584fe0082021c0050f6605fc1078043051e29c412981f3106a20c437d90510d6e1d743c1878100ca0c82021c00b0042083c0bf84fb08ae24846298c5d18a2315468c8b9f1c2636445298543247a010c3ef88d90169010e010820f0016115c27d817f124231745cf8543096612e462a8a531ae2314c68c8f33000a0a740a68139041604fc02188cd12f603f46329360827f26f49fb88c10ec64dca09cc34b11e6017c17e40438042083c005845709f605fc4908c5d173e150c25c84b118aa294c91e8c511b2235c45878c531a3200143d9820b027e04e44b3803700d64af415182fb17de091c021803f0fae2572105c7250ac64264362834c82730084005845709f6248462e8b9f0a8612cc25c8c5514a648f413f8c511b222c3c6298d19027e259c07e92bd15fa2b6c5f781b90fae273c12681390416097a126c31f0bde225a09fc02109f6002c22b8005147226743eb929281c30a7409f80e0841f002c01080050f660ac408284e5049609fc0cc819b044a0b840c0832f058505fe01084fb0016115c002803b010207cc0bf88d90fbe33742fb8c51097212cc7098d91291e078689d8a39146e259c0f0417f807607cc010800b029a09fc0508c63019f0a6c0c180cf0545040e14c8d050aca2fc2027c2b10292359c14e833101c20c347af804f00964f1c08180b0819f2a34488402180160014041845b019e05fc0d3802103ba29cc0b68acd09ba3e1c01688bd00fe13a47c0851107ce1004201824d04ae07243c687a71dfa09ac3e688eb1032025460c8c23183a306c4b18d7103be294c5ed8f7d0bf2171c4d18563041e4a4a135c02d02960a0c1ea83cf0b6a013c40080b08393072412242578016020c01081dd02fe05b4016807f000a2b340d39097265a0422126c02103ba00145398f8702fe05b426e88bd1f02100c21284e90016020c0d3845b0dc61f244b28c2d138202fa022c00519450086041817f034e033c005845b000a24846298c5d18aa35c47138a53188e268c08489a112c6093403f85c50bf2088425582fb0b8e0114010424d8106033c0bf81a70016116c4908c5514a626846238c5b041a31447098c5d1ae200140f188d905021f340d5860f011220645ed86271d52192c2f487bd00e64bd20bfc0830016001453a817f03ba0a3c26e87b31f0e4d24418842509060f8420084031f5a27ba0bfc00514ea033c005808308b605fc0d588db1232315452984dd0f660574398824c82ff033c005800514ea020c22d84dd0f6605fc398892118aa294c126c9a3038b24ec50d417fa9ca059e029838a819f00146e8800b0106116c00280cf034e059c0d588db123e314c62e8c551ae2389c5298bdb188e268c08489a112c605fc03f85f904423cdc2e383f70043158c9498627004105fe005808308b6001406781a702ce06ac46d891f18aa294c4d08c5d1ae22f6c62d820d18a2384c11b81010f9a183c40c878d0c4e110c75481130ca5059e0028665019f041426d823714ea4d243d98de91f0d02fe90c89a081230a3c53d4089819e2062020c26708760624102819922c60b6c37d847d045a0d82014c23f07a60056126816a8017001467880290016) (q (ReplayFast.packedGroup 6 0x8453782370cca35a2021c4db046e29bc14e855f197226dc54e40218016008422b8043008a13e402e87cd11d60134395809512ce258c4b2806503a6268c0408543172e2e545cc8b9d1e6636ac7098b39041a4b0c30788190c4e026c7699279128a01dc346812b1b8902060328043009a1cac010804509f201743e688eb0016115c04a896512ce4af40448c19183a305c68c8e1b1b2202d2032c0b101e50136002804d0042002c021828d07da02c4016828901420194388836d040a3be40c18401090208b42128edc80cb013405883fb008a017447580430f9a008427c800b08ae0014040806503a6268c04a80bf0a862e5c5ca8b9d1e6636ac7098d91041a4b0c761860f103202243138c9101363aa41ec80170c9502fe010804509f2010c02e87cd11d6002c22b809512c6013405883fb010201940e989a3097212cc95e80bf1c2e02244a18841136a306468c85dc817f12e425992bd1c2e2ed4044883b183a17a470d940a80cb020402e8021008a13e4005804308ae1aa4356896507d232bc6548b9f14a601942a14081808a017447580430f9a008427c800b08ae259c04a405d809a02c40228021000a052c141808107da01743df92b104f6454c13a82c30a620b7c212926c80bb02c4026805d01020d7400580430e560a0c0a58021008a13e422b811d017e074c4d1813f0a862e5c5cc8b9d1e662ce4106860f1032189c04d8295037249e209fc04300ba1cac005802108ae0114058808106ba13e408e80bf03a626844b189a3000a12e425992bd1c2e2ed40448c69184630745cf81df0452333c41c8563129d02fe08e80b100ba02041ae800b00861cac010804509f2115c00286ad12ca48f404a80bf190623845cf8543097212cc7a8411d81620174040835d0016010c3958021008a13e422b800507b60af44b389a1012a02fc6418c8111c2239c6b8820d05ee206414c8627023901760588283009a052c022800b000a0204050816307da0f0c2d2805d027e2b8c1718edd084e49b209fc283107a23dc488409b8042002c0228457000a026c9498315207d02c6010804509f2002c021845711b6247c62e8c5118aa316c5cf8d9114a608342a180b10e5642644d083f312ce04fc3e68ec30c1e20642468627013504fe005802108ae010c02288db123e315452980b10e5626844b1896709f231745cf854321320fcc91e8c5b041a389c09f8fbf176a022499d8563199d04fe026814b0042010c005804511b6247c62a8a5301621cac84c893b08ae13e462e8b9f0a8612c46288d91010200141f68a87090e123451b87bf04f609d49588531043a0b0c212914f13dd02c6010800b08ae011427c804311b6247c62e8b9f0a8631446c88e130102001402683ed014204fc3e68ec3091a02c41f482170e22259c26292a7040a0f9c16d8481084e109413d82730e0a1c0ca5740b18042002c22b804509f2010c46d891f18ba2e7c2a1804d010204fc3e68c511b223b0c2468c5b041a31545298e13000a42644d083f312ce02c4262413f82c60b3c0824045809a010c005802108ae0014022872b027e07cc04083ed015e1f346e881a909d2149c4928d4b07ce066c0e481d103a6268c4d0896303e230646118c1d1a322e7c0ef85431c924af42a6874b13d618cc03241f18c1e2064044878d0c4e4af412592930a86037c5cb8f331a09074e6418c81173e08342a1808925790746010813f03e6010c0268081015e00141f681a917c2149c6a5892506e614843718efd0d6e255c49a89ee8393010c026813f03e6020400283ed015e06a427487cd00160114395802108ae0f6c4b389a1012a02fc63f8c8111be23940ef820d0c1e206431389d7191a2dcc612858b036b15942df41a982923b7491281ed125e06a209fc00b008a010c395804d0042115c00280811242317462a8c5b173e389c529820d134248f44b3896301fa04fc2a192bd176a022499d85630f9a333a09fc00500860134022808101fa002c01084570e56248462a8a531342259c91e8c5b041a31746b884ef145a02245988fbf052a49e417b806b251903f60a482b1020a139401c80970d3e0b0c7958f1c808b03f4022410985324a4a07ec04d0292010c010800b000a02041f680a1124231746288c5518b62e7c7098a53041a025c16780b10e224a9c91f8ef9040a066c4928f3b09021c0c3828427295d02c602187cd0c1e2364005802108ae42644d0881912ce258c4b2862716e201945d78543281603f44a286a6812f04141b7408180420a3402140658016008422b84b90966026a026c6650087002c0108457000a1ecc0218065051e29c4579844b0f4a3f447908dd100fe1efc3f58fc91ace074435c86d50da6013427c88eb012a258c04084b10a862e545cc8dab1b222ce471392c31d863df42fc8c4d02563cb2040c081048901360a481f3030a05ac1e780ff009a012c04b85210a4e352c4f740978292067c76e83790103086c0e44065808600143d9800b0042115c032809709f2236c3cb891f0962317462a8d711562389c529923d01024b0c0588187162a2c6457c81b515964af408283b9049642a4285821d033a0664043814326ea37a413840b18016236c48f8c5514a6389c6288d9118ba2ac401084570f2e13e4002807f0e62074c0848f370b8a07dc12e8647124d02063d9814b1ace0a7441687110102) (ReplayFast.packedGroup 6 0x31e04d800b007e00cc3e6806b00ee031c40c871f0b7a1ef430f40c7806600fc3e680050c66189c7698d5f1b8a04ac4c840919ae22ac404840c385ea0d141bf40c187da0dcc384822a817f026c01f80330f9a02042c5871312e62dec6548cab195a389c70d820d0163192c40c86170b7d026e0108dcd012b00840058055007e00cc14680d7012a1a7c04d83cd17c1026e0058095006600fc34f80810f9a008402a828d01ae33746288d91146e2dec62a8e271c2631745cf8d7118a63464799805d000a052404d843b089210f420a80b1016a02fc24a834f06a60a4c47981ed0a4e24946a5895323c502fe70b8c9318ea005c06040b58b161c4c2e240b18a82015204dc00b012a00cc01f869f01021f340108055051a035c66e8c511b2228dc5bd8e1318ba2e7c6b88c531a3200142a18139097212cc04d8e17192631d400b864b0b16030204dc03f0042002c02a80330f9a020414680d719ba314c68c89eb012a31446c88b7b1c2631745cf8d71084225c44b982fb0e9601ac03b863316e21ef463680c0812b0204019803f0f9a00840058055051a035c66e8c511b2228dc5bd8e1318ba2e7c6298d19000a01741f680a10eae4a9c10282db087622ec2a18487043612e476e8521079a1e544f580951c2e324c00b864b0b961bcc31987c4812b00fc010800b00aa00cc040828d01ae337402e800507da1d5c05092a705b6081445d821b1dba148462e8b9f0876150c6288d9116f62ac46b8842101232b941bf40818122017402a836b09d200fc0198021000a0fb40f68edd244a0202048c055051a00fa040d2c5040900fe010800514da00fc3df80810f662a42040c081006600fc3ec87d300160154002805d0042024446c8a7b0536247c62a8e2718a2364462e8b9f1ae2115403f812701620bec5b889c118da28cc210885112ed020601f87bf00ba01540108005034a02043aa81c1071d02060408033007e1f643e9800b00aa001402e80210122236453d829b123e315471384551e6e01fc0938295018500fe0058055000a017401080910066236453d829b123e31547138c511b22384c62e8b9f1ae2314c68c803f147228dc4e08095016202d404d8c9118e6030400b83db017d0306325858d12ee10f4210854305ee0bec1a580c6816b00cc002805d0042024446c800b14f60a6c48f8c511b2200fc51c8c551c4e384c2c586e912de192c72493ad0bd617a42b38565153502c653684550a8612c43d981171b790256019800500ba008404888d90016015453d829b123e31446c8803f147231745cf8d7101ae115479b807f0a860bec210825c807f002c02a800500ba0084048803311b229ec14d891f18aa389c6288e1318ba35c46298d191e6613e427a84ef0102025401f809b257a3efc29f88a50e2e0a5417b94ab05fa194c0358134813729ec14d8c01013601ac2c78e490b86158c39a409b8eaa29ec14d8a6d0a9a21b43c68a911f920fb40ce81e0807f389c2c586530c9617ac01f813500ee030201fc5e90b16389c0358e49007e170c37482fb0aca185c30c8bf70a7610ba04ac91f18aa389c6288e1318ba35c422a8f3700fe049c17d829705320a54948841b16d219443258b2f007e1634169408180aa0dac27c84e90016001402e8021012200cc46c8a7b0536247c62e8d7114da035c158845500fe0bec15d8e8f0f66054c27283b90a6a1e0c4f7405d8cca00840028d7700160154010805d01ae001401987df09f6236466e8c5318ba314462a8d191ae22e7c7098d911c4e018c51c8a370406020404d80b1016a025443683db0a9a31cc05fc9771092220a05ac7650d76516a058c58f025e517a04dc0330fbe018c005805509f6392404d84b313a6150c2d184150b8d026e019800b1c921f7c031805509f6001404a87650b46171c03b8415152634042a18c8d257a005c21092510c450256019800510da03b42a68c91002e192c30f858d0ac615946264081806623643ef858b08de1ba44b7864b275a04bc30b86190f75017613f805580660084002808314de015423a805d034e1f3466e8c5b09ba083440c878d012a30dc0408471153a1ac410d8f9e812b020c02e81a700661f34002802114de015423a8cdd18b6083440c878d18a2364446c84dd09d23e0451b8953138236f2040c08300ba069c01987cd000a0084537805508ea337462d820d10321e3426e8c3708ca11c454e821b02b23e7a03ac2371d4d0176002802114de01540418a0714f605f426e87b3022e16546de889b0945015602a803300420014029804d94de070c0218f6909ae3f12021ca6f09964d22019c021000a010c019866502960fb492c805d1dfa01340f0822f2549019625883ed00ba3bf4026405d829649641d7880107520812026c14b24b2111c0f082a3045a06748bc83808067010c1468032808700cc010800500ea09fc14e8a6d0eaa32e2019c02100160014041886b14de078c03f80431242314c62e8c5118aa316c7998b011ae22ac46c88e27041a12ac02281a70bf208842e385c509ba0c3c2b188db050230bc026843b0ab213a479694a100663614072835105da0dfa026c00b010600840028a6f034e0c3c617828111b612ac7f18bdb009a1f243e186c91d5a07aa026c021000a29bc1878083034e002c40c861d1dc215cc7c4404594de0a7439f404380420014021800509b6))))) (q (q (q (ReplayFast.packedGroup 6 0x31745cf8ab118a6346439889a3211226842fc89f9008a14f425780b701662a4c56780ee81530014175829d0fee14b40a480a904f2116439889a112c229546c98903095a1e244f640f383320892075c91718aa294c91d8e2718ba35c46298d19156623042e58567012a1c6417240959c92025206cc9f901c61c6484c40c3800a001c061828f04fe034e82f8f4f0f421fbc98840c9940a280449f9404818f281443682c91d15030e05e8042818301bc5e38293019102f6a87878e813712d42a084bb24761abc3c78b491c2e2224165832904b618dc05c8622812b01144d040818246139a037c33d00de150c0e384411c2e3a2c0718a0480df096427986510c361bd2031c27f04ce245c62984bd1e660d5c1498063090e0e5c1888de505ae0f940cd918680c709fc25e891718aa389c6288e1318ba2e7c6298f3301d619540318543038e110470b8b6901c62b04000406386a6096412a80630ca605cc23786510b1a163c06c87bc80031c642c5846f00024eb2029c00704fe0136082826707d6032c20f8145055e049410f9186808b1eec4b4886c80870014003829b04fe2c2a005c5e913b1001e002800700160114026804300a629ec3fb817702fa1ecc2044043800a29ac02185190a260e5454e855e801700140038a6b00161fdc28f80331dde05dc0be948b08f1002e037829d0016014c0e1406f800a001c5358d370016070c02984531f95002e0028eef000f0014535800700161fdc28f805d09ba1ecc45e879102ee05f413c827b04960874380908a80bb00143fb8a6b0f49005e002851d038622f2005c00b00a6005a02ac005054e415a00bc005000e29ac28e81c3117a157426d83950856109c6a3890916ad001e002800b14d6020c00b87f70a3e063c019828f0536245c6298c5d18aa35c47138a530bf24224085803f00aa116c03f923b1342349c9488ebd185e3cdc4b089791b2631b458f89c116e22fa4003824d05550156002851f0fee29ac04182a7086233d42308e6b093e1284a5682a0807f001428f81c3075a052445e827b07fa10a487a4033800a147c3fb8a6b01063edc41986cf00661adc38086ff1962093a019c0050efa1dec010c1931b25005e0b68005001629ac041801705361cc448b8c551c4e294c8448053205214740e1845b00fe22f475e8ddb0826369489a82d3154231d200bc00b00a6001404180170e62002c48b8c551c4e17e45298c511c26314c7998a6b0a3a070c45e855d096210ec4d089611be23d3c81484d91bb620c403f84130f7e171445294ab1b49005e0b3800b800a29ac3f9829d10621ecc002829d14d61fcc418883300de1b3c041818f03c61d7437186fd04fa002c0b680f88017001403f845b123e369462a82bf05820af47138a53226a44442e24005800a0084019805500ba00fc00588eb11b207cc14683ed017e03ca005c081006600fc3e6805d00aa00840058005051a026c05f809501a6002c010803300aa00fc3e68081000a026c02e828d017e025400b80d7017a2dec20a843d08920304428858d12de030c5ad8b5f1672389c5f182f90b86192c14b85630f7903060058033007e026c00b8415018e030471480b4818721442c6837f23ba361459e8567073e170a060c0c1001600840198055007e1f34002809b00ba0a3405f8095002e035c20a843d018e02d46ea80c2818f03040408033007e1f34005805500420a3406b809b000a017405f8095002e02f451b8b7b087a11244bb8c6d18e62d942a689d113a62fa45f7863303b5030e2c58713016a192c40c8bbb0c364da2060c0550a82005a05ec415087a11246538caf1e6635c455892c30a824774176834f062a0c5c47a4017800a008402e800b00aa00fc01987cd01020a3405f80950136035c00b8b97172a2e645ce8b9f1e6636ac7098d911672389c1068b7b2586030406180b1018e21441bf838505ee0c5405e91c8818f25dc6368c730a9a48840818be88163162c38980b0818700cc040800b002e2e546d580050042017402a803f051a02fc04a92c31b222dec5cc8b3901ae4bcc210897102560dfc18c898905ed030601980810016005c5ca8dab000a008402e8055007e0a3405f8095258636445bd8b991672035c25884b90966030495e8e17026a045c63a829717020bda060c081006600fc3e68017172a364451b8b7b173a08345cc8b391c2636ac5cb8d19000a008402e800b00aa0a3405f809501ae10844b980c7018502fe27180c0802f026c010800b00aa00fc01987cd01020a3406b805d000a150c25884b90966030405f92bd1c2e324c63a8095022e000c6578b7b146e25dc00b858d17ca192a001c4b31ae22ac49618135000601dc94a4135a57a0214680812b0705045e002802100ba002c02a803f00661f34040828d0182025470b8c9315e22da41f6809b01ae1b8c354858b1dfa065422380df054600dc08b864b17ba2f945ef8d1915622a3c4de8f53023b04ac6804117813600840058055007e00cc3e6828d01ae00142f580171a02472476180770ace2a8a04ac055007e00cc146800500ba0fb404a81f301e724940d440bf800a008402e800b00aa00fc01987cd01020a342a184b101820fb404d80d7082602fc1f2821b07f20fc429082bd01222f646118caf16f628dc4b88be5018e0bec7ed8b35026236ac1bf8319069227ac3dd86331abd) (ReplayFast.packedGroup 6 0x13ac2a1402b800a245c62a8a5308ae48ec7138c5d16021cc403f87751b4a07ac73d8333032e445489a401d800a0074533802b017a2972018c0fb073100ae0af8005003a29745338007006213dc015891718ba314462a8ab1173e384c529827f00a2115c2a184bd096a12ec0eb813308de389419e92f300c74434a384051800a001c00e8a67006213dc0158a5d122e31745cf827f18a2384c5588c531ade3ccc1338051097a014c099846f29f20302029c29d07a901460028007003a299c01884f70056297448b8c5d173e09fc1338c5514a631447098ab118a635bc68c81050132075c0c088291056208c0998927223211bc712833d0136150c3a3843b040e081443f819d00a221246d48161048e035470493750f1627044fe927d1d16266419192748057001400e8a67000e00c427b8a5d05360f2c48f8c5d173e09fc3a980a1013205a425e802b0876150a018c005003a297453380070076245c6298c5d18a23ccc6b88b9f1c2600c422b8053097a150c13f812901c1014e002801d14ce001c0188457122e31746b8810504fe08ec414882b008608940ba81991b8238241254043800a04140c0805f05860bf417d832f05260aec6b1839b09be3502018c005007600745338a5d000e07fc03d88291056014c031827f01be099c06582070496090c24f8396803b001401880430fee007409ac28f0f490076002803100861fdc0228007003a1ecc3d28791053a1c4409a83b5198904d6002891f18aa294c7138c5d1ae211644d189a1026a01fc79b8c2f05f6088473d8127226a0fdca07894e826b001449d813502a606b46f74153800a258452a8d9313b6202209ac4e5020a0ee46de82191ec602dc6b18181055e0b6a022c29b156a03ca00ec005000e010c3fb80310a5a052413c827b008a06bc09f84590e6204d43d9821904361e4438086b70d72051403f8f37123e317462a8b011c4e294c0f585c7044242641fa801d1c5a253a0a2c005029214b405b84a90546041416b91590736240c19f413f800a1fdc296814904f654bc52881c121b104d600286b50d661e7c3ae8790808700c4003804302470a3c13f80d1800a417c3cf87ab21f24c42021c0070086115c01880d109ee1ecc079891f18ba09fc5588b9f01ee150c09984b125e60e0c001831309160414262824b1ac60f9c0cc82b681e7001414d8ce881a3010c003845700621ecc01d891f18ba2e7c08180f7022e04d42a184b101a2092c079812281a312e425880d1027e4af2091c005024504fe48f8c5514a631746b88c531a32115c06f82a301a200dc6338139084207144ce41398416115c17b82fb05320a5c4a790990e3216f43de8622826b00c4021803b0206045c07b8007123e31447098c5d1ae2314c7998457025313cc27682590a7a095445286530e2e163ca5591c905ed048e0c0824b03f62b62068caf1123e31545298c511c26314c68c80df0546082c01b8195151e340409480d0822f00143d984e5020a092c0ce819921f2089441781fb0301040e13f80068187001414d875313520ec2021c03119e200c40038043020613dc48f8c5318ba314462a8f3315622e7c7098a5304fe099c3d980f7026638941c1833d08de030c27e81170a861d1c5e3844d1c2e3efc14986af06ae1c942b1854d0b1e4eb208bc00504ce1ecc0618317057603dc25883450692048c0c0824b2232067408b90f903fa20ba091c0050576099c68c80ff054600dc2d18623022e10ec1cb8d131276268c4ce8a990e4a214435341178622103450d41038086001c13f804d2a1e1dca077c00501de352c2688de52a1e242484340ef80f603bc11281710332092a077c00507d603d415182d707363664481833f1eb6277c5df40d1867a11bc5f740c389ca04141dc81810496034466d83631b7902a600289088093161c2f14031818600c402480a902b9037600287f71d9a086c12740a9800a1fdc14788311e9e1db493d40a5800a2944766407d800a1fdc14788310a5a052413c82350309012600384571232314c62e8f331ae22e7c024815d00fa12f438b81d90a861d1c275929500fe01ac0c38dc5162d01f6002800702ba0124082804f20da08440c694591e9e2c4410c823105863be2027c005123231545298e2718ba35c422b873100fe3cdc2fc82210eea3f8c84b82ab1aa244d2024c0050fee14b40a48279008a232400287f70a5a052413d8007123231545298e2708ae013c108873100fe3cdc2fc8e49044226843ba8da51d7a0aac210903705a5011600287f7053620cc05288308063030c018828f04ee07340144031800a030c0038045097a01f40ae892118a6317462a8f33173e389c52981d90e8e00c42a1843b08b2099c21182851e060a8c7a7847d07a20b6a018c005015213a427580dd0092099c21187a305460a141f78f0308fa19c47a782db0062090a06ec7310bf242243ba8cfc81530a74260407d800a001c25e87f70a5a052406e8279123e314c62e8c551e662e7c52981550432116439880b70a861dd44d08795083a463c4834045800a030c3fb800705d601f414e891718a631746288c551ade2e7c7098e2714a602a407784590e6201142a18775211226842fc874709d213ac4b08b691c2e364c6e289c1025617ac50086510c9e1bb407140ef800a041417587f704ce06341ce4045922e315452981051c4e)) (q (ReplayFast.packedGroup 6 0x1429680b902a10036002804f0fee000453182b501320414060846919d63824292821b04f200340c982db1b260abca8840c1800a041404c82b505d61fdc5318c490af637bc05c818102860b6c15785370622382417495131142364a05cc0b702ea3b5a04cc005056a14b40a48c49000a240c9f540719a6e1eb47a790f92509013e0008103008b0014531847f0eaa099c9cc8ea321f220bc3d98f4f0f4225f46c6401da5221c4469a90890b8e1d7c2d14001800a000452e80710fee04d400280710fee0114027800708ae000452e801d123e317462a8b011ae2389c5298099079a1ecc3d284e5020a1e4414e824b00561c44844818b00fe3cdc84c822103d6049c617929107ee2bd204cc005003a01140278007123e31545298e2718ba35c403884570002297409f82b10e6201fc84c82211342369409392791cf6253c210940f226901c6002800700022974091804f000200740038071079a1394082827f005501c6002801d008a013c003891f18a2384c62e8b9f1ae2314c799845700022974158810301a203dc0be802b096201be0948542809f00140008a5d008a0074003823f04920ad448d8c5318ba31547998b9f1c4e294c02787f70f661e943c8829d02fa1c4438384590bf242244d189a11276258403781d90e8e150c54f8dc509d213ac5b48d9314aa0fdc4a289db06d20d3c424931a80df12c450d404f800a007411f82b5008a246c6288e1318ba2e7c55880070492000452e84f704fe034407b817d026611bc27e8385067a00ac25885430e8e11345b28fbf16562fbc3928563275a1634a5082d08057001452e87b30496067487c882f198a277466d8dbc80030014022801d000e00043fb809908ae00ac533828f03de07cc07c8fd11062346c83684bd0f1a3d3c691807f0dc61c0437f893d127e03742748543022205045ca8b9b01ca03b42f48319180e36ac3ad837e8057001404c80010fee001c022801d0056013c1e68051020a0844a108cc51df20db40f083a91e9d00ae0028007003a026448c8c5d173e314c799845700021fdc022852d02920ac413d8279097a06bc10c821d0e2e150c01582011e7607040df81bd05861eb48a082a307fa142a031c0050fee0a7407082c3010e3ce2000c005000e011400e800108ae018c0f781f3097a13dc2a18b97172a3ccc2538dab0e2e3cb4099827f0375018e0228001000e007413f806f079a13dc0828e1f00c60a740384063800a246462e8b9f08ae13dc2a184bb096a31545298c511c262ac4099846f25e60e1419e806280e3246462e8b9f08ae150c62a8e271ae201c40c1805f05863f8c84b80b303f101c648c8c5d173e115c2a18c5514a62ac46298d1902260d6c9798383002221cc4618d0101b2031405c85ca80df0014003801d0002246462e8b9f04fe31447098d7118a63ccc0228457056212f42a184e902521fcc14e814d04fa243402dc67500b6017c16182fb01b6043a02dc3c311e6016c9374001800e0074022823f04920ad427b84bd1236314c62e8c511a3235bc5588b9f1c26150c3a381c700020a74099846f09fa0e1419e806f1c2e038c063400189ee12f448d8c5d173e150c0e3874704fe099c62a8e2718a2384c5588c531ade346479984971c2e2da47df8ac100e204cc0008385067a038c03780c680e300145e68c931236314c79981d918ba2ac46b78d1900e2044c1ad811b070a0044a848d01059a20ea038c1d9078623cc01b922103ce3714315856702290116002807114ba0014022898b01e501c6002829b003a001c04c80710ea6028406087f71066299c028809b16de37041e68e0881c3052c16f93bf04f50306002807101421d4c003809908ae0a6c00e8b0b14ce24646298c5d18a235bc5588b9f1c2603041e684f7020a150c0c184b1096a044c97983831186324c065833d266203844168ad5049503863c68f4f13f61b8c74540cb800a0a6c5858a6701421d4ca1f8147130a5382060c005000e007404c807105362c2c533891918ba2e7c62a8a5318a2384c6298d6f08ae0ac425e8543245613b42798259017a2aec329806f0de61b9c4d040bd800a028414d838704f901c600280070132115c14d801d0206199c533891918a631746288d191ae22ac45cf8e1301360f3408280710a8602f408983750306017c6d240bd800a0a6c081866714ce0074003809901360f34082891918ba2e7c22b8c531a3235c45588c511c2601c42a184e9019613ac3a38c5514a635bc3fb80c10e22338c05e89a313421d7c1c686f31d15032e002814b0aea0f140c1407181362f6c14d8007096212d425d80cb01c2060c02f83c51fc630bc17e80b3043221cc1238d010f1a006414f807081c30014003811305b64bcc008887317522ed46098d010bd6193c32886ed0b3a1f8c3b088370d5603562bb861e81970014258829b0cce1fdc0a5823d03060f142ba82192562182452182471ad61c2c7ff409b800a1fdc2968149013609e410c83c480930c2c002875301460a6c1028207033a066487c882d1e9e1c2c02440c1a84a20b4371878d0dea280450286510ed63a2a05ec71119c6042c4d089a30ebe385c49e8e8b12d220ea04dc0050536199c3fb818304f605fc15181cb2849026600e823f11920ad2028c00519a6066416d404f88ae245c62e8b9f1ae2314c799804f00fe12f40ec8c2f252a) (q (ReplayFast.packedGroup 6 0x24846298c5d18aa34646b78d71173e294c2a1923b096a12ec00e85651a4e24f43888719133a2a64416910d0f1a0bec460861f13f601ac3b780bb1885007646880f120822c9c009c2fb05ee004c1554017800a001c04180011196005c01f801d14ba030c3d9892118a6317462a8f331ae22e7c01d845700560a642b28f7d17d601ac49d8945143612c46a5854323de104c27680e511e900ae002803f000e020c00088cb002e007452e80c30f6600ec22b892118aa294c62e8b9f1ae2314c68c8f3301ee235446788911076319402284b1096612e40158e1701be0a8c1058037129e04e4210899c808b150c27694a3052a0d3c02e83568077001412480ef0a52148c6a58397009d00760038083007e005c00084bd003a115c02280bd1242314c62e8d6f173e150c27684f300762aec34b861d25350116002803f003a001c0418457002e12f400088cb1242314c62e8f331ade129c6b88b9f0a8613a401d87f3053a053402d827c8077233c4488050803b001400b8007010612f401f800103fe0924467803b1242314c62e8c551ade2e7c52980452476150c2768051003a224438c86972a1218aca154045800a020c4908c531ade233c25e88cb08761134220804f008a121c5b48e172a162242027c26704920f04a87841f044a046407a82a31dca015c7b2404584ce09240408082807f00140038a6300e21d54022829b009e1ecc01f882f117643e44a88d12809f001c02280710536000405c88d5119e020c00b84bd1242314c62e8c551e662e7c027854309da01a48f782990aca03941a78beb065625245a294a280d313b425e8c2b29460a547d2834f00bb0394443404f802e001c04184bd008a01c414d892118a63ccc38b8c551c4e31447098c5d1ae235bc05c800111aa233c21e8415009e47bc14c856501ca0be4a5585c2809f1054041843d089212f438b8d0d170e30ac6008c5f16d2010c097858f1c92170c35e8735129a1f6c502804d8c2e1932021c54d1a020c6c1a9403f800a001c3aa8a63294a055c027882f0b5a43e200bc005000e0ac400b8a5d022d005e00380d701060ac4026845703ae08ec000892118ba31546b88a53008608940ba8011007e1c446938016807f066406b8083040e37042408e090566049200bc8cf11aa2e1c58e892118aa294c62e8b9f1ae2115c4d0915f003a0aac2a181a105ed001e0028001002e1fdc0038a6b007e237414e803380660172003c005002e0004465800711ba0a740a58fff0b1201bc04c8069079216941e682a30146060a034c7311242314c62a8f331c4e16fc2e285f90aca01fc03480f121be15345938ad28133001400088cb002e001c46e814b053a3ffc3fb810503060e9c00280011196005c00388dd02960a74082818300de0bac19b850d0b6a023e44e861080df001400088cb053a0cdca918d370ef234d2003c005002e1fdc00088cb0a5a052413c806f08b2026c10e821b0e62023c4908c5318aa35bc7138a53134225844258a5514ae29744e089ed097a349c5008889115218ac47683a1000e01fc124408f800a1fdc0a4852d04f2086c10c809b04f600044658105056200e40c08d99028a012c056843316c20094704835f14a901be00287f70a5a052413c80011196298c73f8a550f1225f469a86b70f5a1dfa00bc0050002232c13f8a6b002e23743f9829d1f9620c47a786ff0dfa242c4538cfa802f001428e81c3002e157426c8ddb0992109c2158dbe80a300142768c8f29462504a758a04803b349c3ba8106803316dc30f400d800a31244d689e519f5001e948810c800300040378007051e023a003c00101720014037800114c6001c3da80510f663d3c36081c112fa11dc6f780dc800f0014037800114c63f5c00387b30f2234d410e89dd10ae4d42003c00500de1fdc0008a63000e14b40a4853504f209ec7a7821b03962d841274007800a0004531806f02ba003403f8007123a31547138127252231745cf8d7118a635bc68c84551e6e2f6c7f18c2f003a1dfc3c68f4f013200643de861f0aca030446188730d5e20ec68083251392225a060c543140227046aa401d800a003403f8c551c4e049c9488c511c2601bc00087111a6a0074110875f025636ec346406f800201bc1478071800a298c038406f800a000453181030eaa01bc3f9829d106501be002800102061d540068a6300de030c3d9882f21f2254468988bb277101be000810301ae003400384bd123a314c62e8f3315622e7c38b806f09ee04cc96181d91422150c27e8d01199501be00280010206035c003891d18a635bc25e875514c601bc3c68f4f140a28044be893b138226fc0ad8c1e80df0014000810301ae0034003891d18a2384c62e8b9f1ae2314c79984bd14c60ec4060843b00dd030600280010eaa035c531800720be20bc3f787e921f2418c0ce8da302f6484205cc005053a298c7e7409992364ed4436404f800a298c6ac897d183e282c4df400d800234a4002804f0002298c006829d1fad00360008045000a013c0008a63001a3f5c04c87b30f2234d44ee885701990266002800114c6013c0ae8fd7001a001c3fb84bd123a314c62e8c551e6635bc5cf8e27013207646248889017213a42a181e903ca171c2fc90890b8a159454f858d107502e600287f701721dfc3c68f4f1402270460f40b9800a298c1b28d348133) (ReplayFast.packedGroup 6 0x324406b88dd123a31447098c5d1562314c6b78f330d3e12f424b8a0103b2168c2c78131071a2762010c04f0b7d005e0418011800a007400880330a3e005c402814b04f600840ee82831e7e06140b580590baa008c056402180020014008802108b6007400b88050066147c0a5827b035e27c4012892103c6317462a807f160235c47138a5303d600ac25582fb024e17144d081970842214c3798ae918d625e2012c0050002007400b88050066147c0a5827b0022040411b8105023e13640c08a5f0aae012c0568429004a073c3c9824a8043001400e8017100a00cc28f814b04f229944358075043600ec54e8fef0ab224842588ddb18a625fc6b78df91b25005e0008005003a00cc28f89f1002e29a40ee855d117a223426e8ddb099210a4215924f004220643df8f931b2623bc4f64021800a00040108033003a147c00b8a6903ba22f426e867f111a12c4008802d00fe023422d89f11832308c4378d6f1ae203940768a01264e272c8e84017800a0004008802108b600cc4f880171242315452989a31276009c52f84dd00721e3450d4039800a000400880170042116c4908c5d1ae200cc00e802703562f6c52f89f118aa294c4d08961134600ac62d820d18a63464799851f10321efc3e087c71f26364c4ed8369109200e454f831701ca4fdc43040398d5e1b1c4a18052804f0004013802113e2004422d80171242315452989a318ba35c40158c5b041a314c68c86251a4e24fc40c87c10f8e1abc76986d9174e03942bb8a9f0c3e019c16340278002001401089f10022116c00b892118aa294c4d189a118ba35c40158e2718a63ccc03f80b51d7a42240938f7d05f612ac210897918da31cc5e28b65129e12dc021401780020014010801108b600cc00e89f1023e297c31280270d3e005c46e8e3700d2317462a87c10f8e35c452989a11346457c693893f00271abc5f78b2718e6441c00940278066136411b8105003a00e4186830905b6009c29b4021800a000400e80330a3e27c4532807500aa21ac01d8eef061e2374010805700c601a425887bf0ab2016c2328279054205bc3c9904680430004002803314ca21ac18788dd003a01d401d89f100421efc034d03100010086002803314ca016c010406390d6270402b891f1b1e280202dc0050066007410d8a9d0ecd015e0028a0880ab00cc02a886a8043001400e80330a3e008202ac0050002004403f8033003a299403a89f100760c3c46e8e3718a6317462a8d191ae2389c61784ab0b8a171c2fc9089044202d4093858d1b0a1ef443080e50a9a168c7df8d0d13aa225a029c83b0bd2187a027c63b0c3d0126324834506f9005e002801d0a5a041400e801102920ac40c083c501160cbc10c80a68023001400e8033002220140a5805a80230014000801d0066015431282a70a3e27c4024801700a6314c62d8f331ade083440c87bf0f8e015c02d814305b60a8c008805d0962013a02ec001000a1894502869714020e244a0893f17de324459282a9069e0c54998405b800a0a9c28f82790432086c05b8cf5030208cc2ab4057800a00044f8801d00660154153862500a6316c10688190f7e147c08284d9009f155c67a84610436013a029c0050066124c71b8049800a00cc153801d0a3e0524024907b148236640d1846d026d014632989910be5013e1238793054101260028249029214b413c821904360512022c0010cba1c5c0ec8a9e807f1894651403d800218942df861f0b1616343de89471a1900ee000800514ca1e34312888d01cd00ce1468000803b19940004017800a3bba003c9d9191a315c1ee4001800a0004465800714ce0a3c00b87f7106220cc00e90ff26221d543bd812c803b0014003828f002e299c3fb883310620004465801d198e1bfc5078cfa803b001401f803d0076001c147801714ce1fdc41988310066000402280f902ba3d3c47187010dfe007427480dc808b0014003828f002e299c7eb403f800a001c533828f002e1fdc41888330d9e00044658d2f0c2a34a444d875d0dfe33ea01ec005000e299c14780170fee20c441986cf0002232c6ff88b11c0222143ae8b931ba100ee0028017000e299c0f9807c802f005c002800714ce0a3c069402b80e6440a00ec45900fe050200bc00704fe05b2003c001000e020c00b801d11ba0a740a5802b00760f3419a83ce8077001400b8001003a23740a5829d0fee001c1338079037a0f0a015c005000e000400e88dd053a232c00b814b1ffe1fdc01d8063005637bc258819b060a04141d29424807706cc0b1402b802e000400e88dd00de001c041829d05d6115c490806318ba13a4909401d800a001c00b87f70a5a052413d81bd038209e41008f3b0432086c7a782a321521d2416183fd044d005e00380830002005c46e84f7053a00ac00e84bd007600f422b8164807b001c000801711ba099c0298049000a001c000801711ba00ec14e802b0106007425e87f309ee24846298c5d18aa3ccc6b78b9f1c4e294c0ec85430e8e113401f85650d2e24f43c6862b0caa2a6441682a50e22266c2e385bf007a1bcc67f403f81e22c9c70b831502423f0201dc005053a1fcc531951c8057001452e80d0803b000400b88dd000e075c15a80d71196007405080cb019d0076002800701ae000400b88dd03ae0ad40418457053a1fcc27b88d111ae)))) (q (q (ReplayFast.packedGroup 6 0x2bf437b858f00d60afc0234057800a005c0008015000e09443328055097a008c0218031172e2f7460c8a1110323efc70b8b690e26003c37b81db0bce35fc2a6405580220014012813b017e0ed41f68def07ca1c240f0866b1d0901460028499129650aa023c1b7008e308a00cc0190c9900c600080050022001c0f988fd004619942968149074200c445d821b217612741fc917b1db900c60008011000a199429681490402001c47e81f307424e6416183391c0d008e0038d2880431db473e401f852e264a00ac01d000e00440f78931060d003e4c892d500a1001e00880050002005405080070c4a0082003c00500220054050801d0026005c01188dd001e247462e8b9f156235c46298d6f1a323ccc00a8007097a28140ec87471282007c22b854309d623d40d882bf02624a5c17b401f802e00040088007001e12f401188dd123a314c6b78a05127e250462e8b9f0e8e1a5c68c8f33003a0054050801f01da00c4388871515ce121c5b486f5174e0352018c0170002003c25e802311ba24746298d6f140a00547998d19003e03b462d820d000e01a43e3805c804700140088017003a005405080070a5a05240128201099e1d341038ef9037a0a8c1f5848107fa0ffc12582410dae086468e400f800a004400a80a1001e008600e8013876a30ec01c400f802e004400280150142001c082801d004a025c46e891f18ba2ac45cf802100261c446e082071df2382424081bd05e609041ff826104320804007857f0069004e008801700020014003801d002a028404b88dd123e31745588b9f0042115c62a8a531ae2349c4d1806922be268449f87c10f8e004a010c017000a004400a80a1012e23740128105056a12bc23e84e905b6133c1578e09029d006e00280110a5a05241b782b106ce00c413d40158022005c000869f003a008c012801b00421e34312819f0586012c1e6801504d9012e0088025033e0b0c1f68d4908ce0e5c6a5925a8043000400280110036007401280070046237448f8c5b041a31547138c531ade3464799872b1032009c3df87c70042099c2b3804b07da3b946a48def072e086c766404b802e12f402e401b80020074012810500361e3431294cc804b00440ce80248037000400e869f05d6006c00b8001000a001c395802311ba247c62d820d10321f1c3e08c5514a6115c4d090991c4e39246288e1318a6346404a80210ac615942d1861917de4a4c095864f18e60f5c2c689788037005c00080070e56008c46e891f18b6083440c87c70f823154713801d0d3e0bac724845714a631447098c5d1ae2314c68c915f2476349c07580211da6006c2d18619164604ac32782ab0b720bf2011c0050022005c000801d000e1a7c395807b0a5a052422b8201033a24846298c5d18aa316c7998d19173e389c529820d21322684011878d0c4a067c07e82c311e6015446a88cf00ae12cc25c804b0b1625b466b8b690aca2242025c0050022000400b80070d3e01ec00e81491242316c106872b0a5a314c68c8c551c4e008c31283ed04f61efc22b8f3318ba2e7c5299099134203f4100819d0f1a067c16188f300aa235446780570a7a12e40c18edd046639246b8808903e2319c0254057802e150c1ab83531a0a107414a848f1c85015600880050002005c00e852d0292001c395869f00f624846298d1918aa389c62d820d004618941f6827b0f7e08040ce878d033e0b0c07e88f30c4e115c52989a11c9231447098c5d1ae23ccc35c80b101121abc633802b09724af4025c421027100ae38b88a5153d008e00b8001004e0ac45f040078002012c0088017000200ac3ab80a10046035c576801d007212f402a88dd079a027448e8c5318ba31447998d191ade2e7c7098a051422150c27581b10f2a044c02b87c10f8e001a02bc0010022206432886530d7e179c373873680ab00440028757014214b40a4804f040206749cc8ef9117606f413282a3048226ec4d78d2b1206381201cc01107da00e40128ef8800f005c0088005013a028425e8a01140a28442a184eb03621e5416d8199000e014e2f483190c3e158434a404f800a004429681490f7100ae000802b00971994021c001000a0044312878d076a0fb438481e100720092015c001002e004406b80231242316c1068c551c4e314c68c869f004e1c4c00e802b079a09b401dc0df054600dc436402b800a004406b80231242316c106801d18a6346462a8e27004e1c442968149040200e401587bf04f21ee410c82c2807300440ce86b107da3bf40f0402b8002005c00880d70046248462d820d003a05246298d1918aa389c013871f0e2631447098d6f1e661a7c25e8a01140a1c5c01588d5119e1d2c07288f300be00e42f389cd0c3e1594448888718ca19b41a7403980021c7c3898ed30c6e4832015c001002e004406b84bd0e2e1c7c38988a50066179c3de806b005500ce74a861e8057000400b801101ae12f438f87131da62fbc6e28c670b1e5004137864a804f000472488190f821f1c010886d01ca168a011c87d000a0044000826708fe4e6401387110e12008c31286650769009e0088001040e1994012c011000a066489f82db2575008e000800500221a7c03d88dd123a316c1068c551c4e314c68c847f04ce206433287c10f8e008401183b507da48e2011c0010022005c002856317de) (ReplayFast.packedGroup 6 0x5c00787c10f9e0064003823f04ce002c39580230062328464e8c9b173e32d4529874700763a2c4d1801700220004003823f08fa04f4012800b00823a240e082612672090a018c0050191008e01280150016238c18c80231d1628146508c9d16aa32d4910805305b61e52011c01709e22ccc3a3400f8032001c0078cf08043012c1f68def1dfa0fbc40890c8801f005c000800b0e5620646118b9f0e8e307470d8c191ade1a5c502800f03e900660028001000e08fc47e8665000a0044296809f22b20a8a005c0071b9a00140008017002a001c128866500aa12f401180430062006440a87c10f8e002c2758315004204ac09886410c92191c2d1861f17b22f4c5588b9f1c4e0dfc2a182f10b8100860028001002e00c400a800b062a13ac00c8815000e09443328055097a008c02180211e6634646b7871703b20d3c500829913963c041be8b5b16ba389c60e802680430014000801700620054005831509d6006440a800704a2199402a84bd00462d645cb8bbb06fa0e0c2a182f10c8a1712005c0050002005c00c87c70f82205400a800704a2199402a84bd004600c4010858f00d6002c5088b95173236ac71385c1003e04c4979401f91c623a431b400b802e00040028015006219940218023000e094402a80190f821f1c00f8f331ade12f45028051140234647df8e1717de324c2b1800a8043000400b8005002a001c128866500aa12f4021801f1ade28040188f3303b2008c38b8d1900321f1c3e08d010b463244005c00b0c3d007e0008017000a00643e387c1002a001c128866500aa12f4011804300622e5c5088021025604c432085a30c3e007c5ec8cb51a022d5464e8c9109323efa010c03300220004002800704a219941f38def00321efc09d83e5043600941b0824109420082019c0050002005c008800704a2199402a8031002a008c25e8b97142200643e387c11f7e2c2457e8bef042a06dc2b1801f006634042a68d850bd62ae40ec4033804600c42c7806b057e2a9a00cc001002e001400a800704a2199402a84bd0046010c0188019025604c401986a90d5a1c4c40c8c1918463ccc6b78b9f0e2e28145088d011922319c24c8e11116d00ce00b8005000200c400c81310256005400382510cca015425e80230086011c1ed83d9007a179c4e68a011c0e328464e8c9f11122d5465a8e1b041a1c5c45b8819153e0a6443a8032807b00140088001002e00c400a8047062a13ac1ec8019026204ac00382510cca015425e80430b46007c6808a9315162a7c5828ae90dee1abc10981911832307460b8c1b0e3e2dd45b38d1903be272c01e401f802e00040028015000e09443328055097a008c02180ed003d011e0008017000a00c400c81310256005400382510cca015425e80230086011c35585e700ae3ccc68c8d6f0e2e187c500805b1a023d1c4e483d708920a546398d0d1e020bdc4ba88e90b1a51e202bc0050002005c0188019026204ac00a800704a2199402a84bd00462cdc5cb8a112392015c224854306ea0bda02bc017000200140088031026204ac00a800704a2199402a84bd004623d47df8b4f15e234040ca8a8e808f005c000800500620064098812b002a001c128866500aa12f401180430b46011c7998d191ade1c5c30f8a011a0217a4a014047800a005c0008031003204c409585a3002a001c128866500aa12f40118043172e306450886f723922a7c0768992803300140008017002a001c128866500aa12f401180430062015c02384eb062a006402e8713103230646118f3315622e7c1a7837d05da150a00cc0170002001402b8047002a001c128866500aa12f401180430bce27345008c9d193e32d470d81df041a0064013405d800a005c0008031002a015c023831509d6001c128866500aa12f4011804300ba3ccc6b7871703b20d3c500829913963c041be8b5f17c608340078359103101760028017000200c400a8057008e0c54275800704a2199402a84bd0046010c5ac8b9717762f7460c94f906fa150c4c8881911d20bc4176834f0c6e2d4c2e18bd70c7a006202bc0050002005c00a800704a2199402a84bd0046010c0188449052a015c389858b103230646118c1d1e662e7c70d834f0a860dc43294057800a005c00086650046005414a8449000e094402a84bd008600c402b86ab0bce01747998d191ade1c5c0ec861f14023d1c3ad82f7166a2cf4709820d0032206202ec005002e000400a800704a2199402a84bd0046010c0188b37172e2f7460c85430c9a194440c85bb06ed015e00b8001000a005400382510cca015425e8023008600c402b8f331ade01445024057800200143328023002a0a54003825100aa010c0188bdd1832264440c871f1da62dcc0078c8d0aca25242288beb1935011e0008017000a005400382510cca015425e8023008600c402b8f331a3235bc38b81d91402016c02387131032308c60e8b9f1c3628444c88e171579016e0008005002e005400382510cca015425e80431402281401180310d56179c4e4861f1e8e253462f8a8b1b8e01ac21e84f10281011e00b80050002005400382510cca015425e804300ae35bc50080230062011c27882bd14222e545ce8dab041a0df440c93310e3e50aa023c005002e00040088015000e09443328055097a00c402b8f3303b2008c7df8e1711ea)) (q (ReplayFast.packedGroup 6 0x141da40a780220eaa052c0032561028e0088360814300146f7409f8006004492c409d802230ea04dc003000a332204cc0051f41025e0028250812b00045f08016812700440028a50812300446a4408d802206f2045c0111dc9022600280031009021e00180051c790216002852c810700142954081800a39f203fc00305bd01f6001814a80f70044043407980220b0a03bc00514b501d61e6801680e7004477c40718022081a037c011014101a60028cfa80cf000c0028f3e80c7000c148405d802e2a24000405b8022099a02bc793000101560c4801680a71cac000404f800a276a026c71f000101263198000808f189c00040458966005a020c713000100fe00881be807b112400b403b88ae005a01bc625000100ce2a180168063335c000402d8022024a015d099002d00a640c8000804f000c30540238006182200fc0030ce9006625e8016802b00440018017000200740098819001e052c06b8007079a24846298c551e6635bc71381d90e2e0e24502800b0d521bb42e2805f00d61e5468094268027001452c8054801f0074006c011000a000c23f8267100a0094103870913722404006400b800a000c8f687e50ac6303c5d6892118a63ccc68c8d6f03b2187c8b98a00800f007400280030022201429685750586013a001c001000e000c01f8017000e000c00a800b097a328a005c01700220004002801318462e7c60c8d6f1e66305c0038003051202840058015003e0a1c3a3802d0052003c00c809d140a28043a68c3b0a8607644a089c1227e1d7c10e84e909d623d476680a51d1616640d7892b0f8e295c4b0871116ed007e003800303e600740164013802e005400e800f003212f438880128033005c008800700060a240508029004a002c1038ef91b8212040de83fd054650c41e140138022000400b801500160074007800700060a24050802908ae00b40f988191a461f043e3893f127a004c2758543172e2e545cc8f331b56294c24b89a111c6515a009c011002e00540078007000600b40f98289014200a40058e8b09e21d1c5cb8b951e6635bc6d58031008a0c640988de0801f001400880030142004a001c01f001e306c001400f802e00043138633002a008c25c84bd0032002c00784570e562ce452989a11346009c15e896d02120bda013c001002e002c00784570e56294c4d18e270c4e18cc00a8023097212cc25e92bd1c2e00ac5f74003802e000401386270c661e3400a8023097212f4258800b001e115c3958287004a092c06f82a3006e000c5e18bd9190626844d1803312da4a4c11089bd00ee1ef2019c0170002002c00784570e561e3401184b1050e009412580270006320c4d18bc3002a204c25c84b3097a385c0f8802b98d2162c0da8ce0804f005c29e80228007005c5588d71054600dc01180190016003c22b801500060af484b809105ee01dc47188e905320d14686811d06f9000e00b8d7116aa0a8c01b80df002a008c25c84b30032002c007845700062da447188e918563df49fb80770109007e000801700460064005800f08ae0054395801f1832308c60e8c1b1a3235c40ef8a531c9202541a5854d05ee0af495e401f8002005c01180190016003c22b80150e562064013853d0f821f1c01582bd057e4af4001854d0c8a007c459402b802e2ac46b880230032002c0078457002a024402482f68047000400b80190016003c22b80150e5600ec312802307b213ac18a8543172e2e647998e2714a61c5c0ec834f1c92268c680829918ce3382011c033002e000401d86270c660064005800f08ae00543958023172e2e647998e2714a61c5c0ec8e4913423714769858b12d225b42df861d1dc1008e00b800100760064005800f08ae1cac2a1802310262f0c5f2802b0b1602c42df837b009900ae0008017000a002c00784570e56008c64189a313422f0c7248be50076005440980190e8e189c319862517de1abc6398fbf12f2251447481d51f3200aa01dc0170032002c0078457007613ac2a18b9d173e0834013403b807600ce0198c228077009c019cb9f0045009e000800b001e1cac00a8bc317b2009a011c017002a003c00584570a8600643a38b551ae20764011806b264d008e0ec91c90c0900660008005001e002c3958015000e07cc47e8033090e00742968149004a008c1d087bf003220643c68625033e22b419f4019802e001400a803309660074296800711fa07cc0a48d9905760e84189800b001e115c00c4033800200cc3328017002200140038015097a23f40f9803a806700040088005000e23f40f980150066189400e803b8a5a05241f683a11dba22b47ad40338002005c002800711fa07cc005800f08ae0054395801d0a5a05246cc82bb00461efc40c8c23183635c45cf8a5305ee150c4d08295083a241a011c0050022052400388fd03e614b46cc83a1002a3cec13c827b07be3d6c0de82e6803330646118f331ae20d4c17d805f0f29003e0008665000200440078487072e0064003823f04ce002c0128ae71a9207040de81bf26720a8c1f284050a15003e00b8015000e003c25e8cf0801f0004007878d0c4a1994025400f803200cc0074021800a00441338020801f000401187c7001d00ce0028011000e08fc1338113026611f401282a301fe06f47728d491bde0e5c10d83f08047001c67880110002) (q (ReplayFast.packedGroup 5 0x12c01c821900aa09ec04380910e2213a4050800d1aea100c1f3800b1242317462a8d71173e294c019802b134201140079293017e4afa007c003000a000400e80c3001a022403e827b09d2009402a804b015a00e404e80a7043202446ba80a10806002c4908c5d173e00cc022871118aa294c4d0802b1c4e0f9c4b686f31c2e00c4634806c8017000c0028931124601dc00f8dbd009e1842004c0490001001e0238000800b00dc00040038f1a0006001801d011200040548085010e001405780c31242006402e8c5300120202002c08501520224158801b00c201e2000c01d00fa000c002800d000e000c0028aed00a624840148c5d18aa35c4713800100be016c03c85c70b8a00ec05985670dda02d417d4001800a000c00e800d124231545298c531a322bb4029802900fa000401d807513421e5437780170b961da405e400180060074006808900fa002c00c8001014600bc10d80ce8017030c045802080030014001801d001a248462a8a5318a635bc576805300520094044805d140200044e0800b0dc61bbc4d0843b00aa01c404980b104c6090a006c02501120414069800d001e020c70480cd018a01cc05886ff00ae284c5078cf900d1003e0068105004a022403e82790172034413d821b007e38241f280cd05661b5c01a400d820a022403c821901920292003c06300de03541e1808d0155001600e808900fa000c49880670b12009406b803b000a014c04a800700be00b403c81790b8a034410c8bc309d209045cf84b10065001e00e808900fa248c498801f00fe03d40518787011d0016498807d00de026c1e140038006307454a801d018e003400280d51b990016490800480070074001800f000d000e06380190005003e00780c7002202dc03a8dcc8023004c0638005124231745cf80cb18a63ccc0ec87171ae235bc68c8011009a01045008a05002a008c0608dad00a22a7c62f82bf00d615ba011c04d018e27243b789cd0c3e16f42b291d1007a37ea00ac76b0179001603e808900090046044807d002a00164988923012e004c00f8067002201e403d8023004e001404c401180fa022405d83c300b2027c03940038022000c03240178416005a06bc00301d102ae0018011015502be0088003015d035600b801100060b3a017c011000600ba069c0110006058a030c00300c10346008800315f5033e0088396819b00442854005800a16c2065ca11002d032600893a2818f004406b400187120002062c01105e5030e00883ec81831bdc00040bf800a443205ec003000a47b205dc00500224aea05cc011277902de0088003077d02d60018e5681634ce400040ad8022) (ReplayFast.packedGroup 1 0x3a000c02180008007000c002800700f200740448219014d001e00280070012000c00e807d0112029c01280c3015a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700469 : (runProg 6 (evenMask 217) (s700469,get4 s700469 0) p700469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1354 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  intro h14 h16 h24 h40 h64 h116 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u9 := Z3894
  have u73 := Z3895
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2426,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z613 u80 80),(R (R Z3182 u54 54) u64 64),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u89 Z1317 89),Z3730,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1900⟩,⟨⟨Z162,(R u116 (R Z2676 u114 114) 116),Z162,Z162⟩,⟨(R u16 Z784 16),Z3312,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1442,Z3863,Z1442,Z1442⟩,Z2061⟩,⟨⟨Z285,Z2827,Z285,Z285⟩,⟨Z1021,Z3439,Z1021,Z1021⟩,Z1569,(R u105 Z2200 105)⟩,⟨⟨(R Z400 u80 80),Z3034,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1171 u24 24),Z3587,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1756,(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z61,Z2467,Z61,Z61⟩,⟨(R u78 Z653 78),Z3223,(R u78 Z653 78),(R u78 Z653 78)⟩,⟨(R u25 Z1356 25),Z3763,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R Z1946 u40 40)⟩,⟨⟨Z185,(R u113 Z2718 113),Z185,Z185⟩,⟨Z900,Z3328,Z900,Z900⟩,⟨(R u89 Z1480 89),Z3879,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2079⟩,⟨⟨Z308,(R (R (R (R (R Z2866 u24 24) u40 40) u52 52) u54 54) u64 64),Z308,Z308⟩,⟨Z1056,Z3491,Z1056,Z1056⟩,Z1593,Z2235⟩,⟨⟨Z500,(R (R Z3077 u52 52) u64 64),Z500,Z500⟩,⟨Z1198,Z3620,Z1198,Z1198⟩,Z1796,(R u78 Z2359 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u49 Z2530 49),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u78 Z718 78) u80 80),Z3245,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1401,Z3791,Z1401,Z1401⟩,Z1992⟩,⟨⟨(R u1 Z211 1),(R u118 (R Z2781 u114 114) 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z943,Z3355,Z943,Z943⟩,⟨(R Z1521 u14 14),Z3908,(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u41 Z2121 41)⟩,⟨⟨Z330,Z2959,Z330,Z330⟩,⟨(R Z1094 u81 81),Z3519,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R u16 Z1618 16),Z2258⟩,⟨⟨Z545,Z3105,Z545,Z545⟩,⟨Z1242,Z3658,Z1242,Z1242⟩,(R Z1840 u40 40),Z2384⟩⟩,⟨⟨⟨Z146,(R u113 Z2613 113),Z146,Z146⟩,⟨Z761,Z3295,Z761,Z761⟩,⟨Z1425,Z3843,Z1425,Z1425⟩,Z2013⟩,⟨⟨Z250,Z2802,Z250,Z250⟩,⟨Z981,Z3394,Z981,Z981⟩,Z1544,Z2169⟩,⟨⟨Z352,Z2999,Z352,Z352⟩,⟨(R u118 Z1137 118),Z3543,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z1712,(R u41 Z2277 41)⟩,⟨⟨(R u16 Z578 16),Z3140,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u89 Z1273 89),Z3684,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R u116 Z1864 116),Z2404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2430,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z618,(R u118 Z3189 118),Z618,Z618⟩,⟨(R u89 Z1321 89),Z3738,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1912⟩,⟨⟨Z173,Z2681,Z173,Z173⟩,⟨(R u16 Z794 16),Z3316,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u25 Z1448 25),Z3867,(R u25 Z1448 25),(R u25 Z1448 25)⟩,Z2065⟩,⟨⟨Z289,Z2831,Z289,Z289⟩,⟨(R u116 Z1030 116),Z3447,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1573,(R u105 Z2210 105)⟩,⟨⟨(R Z405 u80 80),Z3044,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1177,Z3598,Z1177,Z1177⟩,Z1765,(R u105 Z2321 105)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2475,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z660,Z3227,Z660,Z660⟩,⟨(R u89 Z1370 89),Z3769,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R u118 Z1953 118)⟩,⟨⟨Z189,(R u113 Z2725 113),Z189,Z189⟩,⟨(R Z907 u17 17),Z3333,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u89 Z1490 89),Z3883,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u41 Z2085 41)⟩,⟨⟨Z315,(R u116 Z2871 116),Z315,Z315⟩,⟨(R Z1067 u17 17),Z3498,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1597,Z2239⟩,⟨⟨(R u78 Z504 78),Z3084,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1229,Z3639,Z1229,Z1229⟩,Z1800,Z2366⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u78 Z722 78),Z3252,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1405,Z3806,Z1405,Z1405⟩,Z1997⟩,⟨⟨(R u65 Z221 65),(R u118 (R Z2786 u114 114) 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z953,Z3368,Z953,Z953⟩,⟨(R u78 Z1529 78),Z3914,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R u41 Z2126 41)⟩,⟨⟨Z334,Z2964,Z334,Z334⟩,⟨Z1103,Z3525,Z1103,Z1103⟩,Z1637,Z2262⟩,⟨⟨Z555,Z3113,Z555,Z555⟩,⟨Z1246,Z3666,Z1246,Z1246⟩,Z1846,Z2388⟩⟩,⟨⟨⟨Z150,(R u113 Z2617 113),Z150,Z150⟩,⟨Z765,Z3299,Z765,Z765⟩,⟨Z1429,Z3849,Z1429,Z1429⟩,Z2020⟩,⟨⟨Z260,Z2806,Z260,Z260⟩,⟨(R Z988 u81 81),Z3412,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1553,(R u41 Z2173 41)⟩,⟨⟨(R u16 Z364 16),Z3007,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1148,Z3559,Z1148,Z1148⟩,Z1726,(R u41 Z2287 41)⟩,⟨⟨(R u16 Z584 16),(R Z3152 u121 121),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u25 Z1289 25),Z3699,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1874,Z2411⟩⟩⟩,⟨⟨⟨⟨Z35,Z2435,Z35,Z35⟩,⟨(R (R Z639 u9 9) u14 14),(R u118 Z3193 118),(R (R Z639 u9 9) u14 14),(R (R Z639 u9 9) u14 14)⟩,⟨Z1340,Z3753,Z1340,Z1340⟩,(R Z1922 u97 97)⟩,⟨⟨Z177,(R u49 Z2698 49),Z177,Z177⟩,⟨(R u16 (R Z799 u14 14) 16),Z3320,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u25 Z1459 25),Z3871,(R u25 Z1459 25),(R u25 Z1459 25)⟩,Z2070⟩,⟨⟨Z296,Z2835,Z296,Z296⟩,⟨Z1036,Z3469,Z1036,Z1036⟩,Z1582,Z2223⟩,⟨⟨(R (R Z480 u9 9) u14 14),Z3052,(R (R Z480 u9 9) u14 14),(R (R Z480 u9 9) u14 14)⟩,⟨Z1183,Z3609,Z1183,Z1183⟩,Z1773,Z2332⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2485 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u78 Z704 78),(R Z3232 u64 64),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u89 Z1380 89),Z3776,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R u118 Z1966 118)⟩,⟨⟨Z193,(R u118 Z2764 118),Z193,Z193⟩,⟨Z923,Z3339,Z923,Z923⟩,⟨Z1500,Z3893,Z1500,Z1500⟩,(R u105 Z2101 105)⟩,⟨⟨Z319,(R u118 (R u116 Z2878 116) 118),Z319,Z319⟩,⟨Z1072,Z3505,Z1072,Z1072⟩,Z1601,Z2243⟩,⟨⟨Z532,Z3090,Z532,Z532⟩,⟨Z1233,Z3645,Z1233,Z1233⟩,(R Z1815 u97 97),(R u78 Z2370 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u49 Z2590 49),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u16 Z727 16),Z3260,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1409,Z3826,Z1409,Z1409⟩,(R Z2001 u40 40)⟩,⟨⟨(R u65 Z231 65),Z2791,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z960 u17 17),Z3376,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u78 Z1536 78),(R u105 Z2145 105)⟩,⟨⟨Z341,Z2984,Z341,Z341⟩,⟨(R (R Z1118 u24 24) u54 54),Z3531,(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,Z1645,Z2266⟩,⟨⟨(R Z564 u73 73),Z3120,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1251,Z3672,Z1251,Z1251⟩,(R u116 Z1852 116),Z2392⟩⟩,⟨⟨⟨Z154,(R u116 Z2662 116),Z154,Z154⟩,⟨Z769,Z3304,Z769,Z769⟩,⟨Z1433,Z3855,Z1433,Z1433⟩,Z2025⟩,⟨⟨(R Z269 u14 14),Z2816,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z997,Z3418,Z997,Z997⟩,Z1558,(R u41 Z2183 41)⟩,⟨⟨Z383,Z3017,Z383,Z383⟩,⟨Z1163,Z3568,Z1163,Z1163⟩,Z1730,(R u41 Z2294 41)⟩,⟨⟨Z595,Z3158,Z595,Z595⟩,⟨(R u25 Z1293 25),Z3706,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1881,Z2415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z2456 u40 40) u64 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u78 Z646 78),(R u118 Z3204 118),(R u78 Z646 78),(R u78 Z646 78)⟩,⟨(R u25 Z1345 25),Z3759,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1931⟩,⟨⟨Z181,(R u118 (R u113 Z2708 113) 118),Z181,Z181⟩,⟨Z896,Z3324,Z896,Z896⟩,⟨Z1471,Z3875,Z1471,Z1471⟩,Z2074⟩,⟨⟨Z304,(R (R (R (R Z2862 u24 24) u52 52) u54 54) u64 64),Z304,Z304⟩,⟨Z1046,Z3473,Z1046,Z1046⟩,Z1586,Z2231⟩,⟨⟨(R u78 Z496 78),Z3068,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1192,Z3616,Z1192,Z1192⟩,Z1783,Z2343⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u49 Z2491 49),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u78 Z714 78),(R Z3236 u64 64),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1392,Z3783,Z1392,Z1392⟩,Z1977⟩,⟨⟨(R u1 Z200 1),(R u118 Z2774 118),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z934 u81 81) u114 114),Z3343,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1511,Z3902,Z1511,Z1511⟩,Z2117⟩,⟨⟨Z323,(R u118 Z2882 118),Z323,Z323⟩,⟨Z1084,Z3510,Z1084,Z1084⟩,Z1606,Z2254⟩,⟨⟨(R Z536 u9 9),(R u116 Z3095 116),(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1237,Z3652,Z1237,Z1237⟩,Z1822,(R u78 Z2374 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u116 (R u113 Z2603 113) 116),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u16 Z734 16),Z3291,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1413,Z3830,Z1413,Z1413⟩,Z2007⟩,⟨⟨(R u65 Z238 65),Z2795,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z969,Z3386,Z969,Z969⟩,(R u78 Z1540 78),(R u105 Z2149 105)⟩,⟨⟨Z345,(R (R Z2993 u114 114) u121 121),Z345,Z345⟩,⟨(R u118 Z1125 118),Z3538,(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R Z1655 u80 80),Z2270⟩,⟨⟨Z574,(R Z3131 u57 57),Z574,Z574⟩,⟨(R u25 Z1257 25),Z3679,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1859,Z2399⟩⟩,⟨⟨⟨Z158,(R u116 Z2672 116),Z158,Z158⟩,⟨(R Z774 u80 80),Z3308,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1437,Z3859,Z1437,Z1437⟩,Z2029⟩,⟨⟨Z277,Z2820,Z277,Z277⟩,⟨(R (R Z1012 u24 24) u52 52),Z3425,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1562,Z2195⟩,⟨⟨Z391,(R Z3025 u57 57),Z391,Z391⟩,⟨Z1167,Z3577,Z1167,Z1167⟩,(R Z1737 u33 33),(R u105 Z2307 105)⟩,⟨⟨Z605,Z3177,Z605,Z605⟩,⟨(R u25 Z1298 25),Z3719,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1891,Z2422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2427,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z614 u80 80),(R Z3183 u54 54),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u89 Z1318 89),Z3732,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1901⟩,⟨⟨Z163,(R u116 (R Z2677 u114 114) 116),Z163,Z163⟩,⟨(R u16 Z785 16),Z3313,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1444,Z3864,Z1444,Z1444⟩,Z2062⟩,⟨⟨Z286,Z2828,Z286,Z286⟩,⟨(R u116 Z1024 116),Z3441,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1570,(R u105 Z2207 105)⟩,⟨⟨(R Z401 u80 80),Z3035,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1172 u24 24),Z3589,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z1761 u97 97) u114 114),(R u105 Z2315 105)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2469,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u78 Z654 78),Z3224,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨Z1366,Z3764,Z1366,Z1366⟩,(R (R Z1947 u40 40) u54 54)⟩,⟨⟨Z186,(R u113 Z2719 113),Z186,Z186⟩,⟨Z901,Z3329,Z901,Z901⟩,⟨(R u89 Z1484 89),Z3880,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2080⟩,⟨⟨Z309,(R u118 (R u116 Z2867 116) 118),Z309,Z309⟩,⟨Z1057,Z3493,Z1057,Z1057⟩,Z1594,Z2236⟩,⟨⟨Z501,(R (R Z3078 u52 52) u64 64),Z501,Z501⟩,⟨Z1199,Z3632,Z1199,Z1199⟩,Z1797,Z2363⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u49 Z2531 49),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u78 Z719 78) u80 80),Z3246,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨Z1402,Z3792,Z1402,Z1402⟩,Z1993⟩,⟨⟨(R u1 Z212 1),(R u118 (R Z2782 u114 114) 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z944,Z3357,Z944,Z944⟩,⟨(R Z1523 u14 14),Z3909,(R Z1523 u14 14),(R Z1523 u14 14)⟩,(R u41 Z2122 41)⟩,⟨⟨Z331,Z2960,Z331,Z331⟩,⟨Z1095,Z3521,Z1095,Z1095⟩,(R (R Z1628 u24 24) u64 64),Z2259⟩,⟨⟨Z546,Z3107,Z546,Z546⟩,⟨Z1243,Z3660,Z1243,Z1243⟩,(R (R Z1841 u40 40) u52 52),Z2385⟩⟩,⟨⟨⟨Z147,(R u113 Z2614 113),Z147,Z147⟩,⟨Z762,Z3296,Z762,Z762⟩,⟨Z1426,Z3845,Z1426,Z1426⟩,Z2016⟩,⟨⟨Z251,Z2803,Z251,Z251⟩,⟨(R Z984 u81 81),Z3395,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u78 Z1545 78),Z2170⟩,⟨⟨Z353,Z3004,Z353,Z353⟩,⟨(R u118 Z1139 118),Z3553,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z1723,(R u41 Z2281 41)⟩,⟨⟨Z580,Z3141,Z580,Z580⟩,⟨(R u89 Z1277 89),Z3686,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1866,Z2405⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z633,Z3190,Z633,Z633⟩,⟨(R u89 Z1322 89),Z3739,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1913⟩,⟨⟨Z174,(R u49 Z2692 49),Z174,Z174⟩,⟨(R u16 Z795 16),Z3317,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u25 Z1452 25),Z3868,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2066⟩,⟨⟨(R u78 Z290 78),Z2832,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u116 Z1033 116),Z3449,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z1576,(R u105 Z2211 105)⟩,⟨⟨Z459,(R Z3046 u121 121),Z459,Z459⟩,⟨Z1179,Z3601,Z1179,Z1179⟩,Z1770,Z2326⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2478,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z670 u73 73),Z3229,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u89 Z1371 89),Z3771,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R u118 Z1956 118)⟩,⟨⟨Z190,(R u113 Z2726 113),Z190,Z190⟩,⟨(R Z908 u17 17),Z3335,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u89 Z1491 89),Z3884,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u41 Z2086 41)⟩,⟨⟨Z316,Z2875,Z316,Z316⟩,⟨(R Z1068 u17 17),Z3500,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1598,Z2240⟩,⟨⟨Z505,Z3085,Z505,Z505⟩,⟨Z1230,Z3641,Z1230,Z1230⟩,Z1808,Z2367⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u49 Z2586 49),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u78 Z723 78) u80 80),Z3253,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1406,Z3808,Z1406,Z1406⟩,(R Z1998 u40 40)⟩,⟨⟨(R u65 Z225 65),Z2787,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z954,Z3370,Z954,Z954⟩,⟨Z1530,Z3915,Z1530,Z1530⟩,(R u41 Z2127 41)⟩,⟨⟨Z335,Z2965,Z335,Z335⟩,⟨Z1112,Z3527,Z1112,Z1112⟩,Z1639,Z2263⟩,⟨⟨Z556,Z3114,Z556,Z556⟩,⟨Z1247,Z3668,Z1247,Z1247⟩,Z1848,Z2389⟩⟩,⟨⟨⟨Z151,(R u116 Z2659 116),Z151,Z151⟩,⟨Z766,Z3300,Z766,Z766⟩,⟨Z1430,Z3850,Z1430,Z1430⟩,Z2021⟩,⟨⟨Z263,Z2807,Z263,Z263⟩,⟨Z989,Z3413,Z989,Z989⟩,Z1555,(R u41 Z2174 41)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3008,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1159,Z3560,Z1159,Z1159⟩,Z1727,(R u41 Z2288 41)⟩,⟨⟨Z589,(R Z3153 u121 121),Z589,Z589⟩,⟨(R u25 Z1290 25),Z3701,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1875,Z2412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u16 Z2439 16),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z640 u9 9) u14 14),(R u118 Z3198 118),(R (R Z640 u9 9) u14 14),(R (R Z640 u9 9) u14 14)⟩,⟨Z1341,Z3755,Z1341,Z1341⟩,(R Z1923 u97 97)⟩,⟨⟨Z178,(R u49 Z2699 49),Z178,Z178⟩,⟨Z883,Z3321,Z883,Z883⟩,⟨(R u25 Z1464 25),Z3872,(R u25 Z1464 25),(R u25 Z1464 25)⟩,Z2071⟩,⟨⟨Z300,Z2836,Z300,Z300⟩,⟨Z1042,Z3470,Z1042,Z1042⟩,Z1583,Z2228⟩,⟨⟨(R (R Z481 u9 9) u14 14),Z3055,(R (R Z481 u9 9) u14 14),(R (R Z481 u9 9) u14 14)⟩,⟨Z1184,Z3613,Z1184,Z1184⟩,Z1774,Z2337⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2486 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u78 Z705 78),(R Z3233 u64 64),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u89 Z1381 89),Z3778,(R u89 Z1381 89),(R u89 Z1381 89)⟩,Z1968⟩,⟨⟨Z194,(R u118 Z2768 118),Z194,Z194⟩,⟨Z926,Z3340,Z926,Z926⟩,⟨Z1502,Z3896,Z1502,Z1502⟩,(R u105 Z2102 105)⟩,⟨⟨Z320,(R u118 (R u116 Z2879 116) 118),Z320,Z320⟩,⟨Z1076,Z3506,Z1076,Z1076⟩,Z1603,Z2245⟩,⟨⟨(R Z533 u9 9),(R u116 Z3092 116),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1234,Z3647,Z1234,Z1234⟩,(R Z1817 u97 97),(R u78 Z2371 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u49 Z2591 49),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u16 Z728 16),Z3261,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1410,Z3827,Z1410,Z1410⟩,(R Z2002 u40 40)⟩,⟨⟨(R u65 Z232 65),Z2792,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z962 u17 17),Z3380,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1537,(R u105 Z2146 105)⟩,⟨⟨Z342,Z2985,Z342,Z342⟩,⟨(R (R Z1119 u24 24) u54 54),Z3533,(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,Z1647,Z2267⟩,⟨⟨Z565,Z3121,Z565,Z565⟩,⟨Z1252,Z3674,Z1252,Z1252⟩,Z1853,Z2396⟩⟩,⟨⟨⟨Z155,(R u116 Z2663 116),Z155,Z155⟩,⟨(R Z771 u80 80),Z3305,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1434,Z3856,Z1434,Z1434⟩,Z2026⟩,⟨⟨(R Z272 u14 14),Z2817,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1003,Z3420,Z1003,Z1003⟩,Z1559,(R u41 Z2184 41)⟩,⟨⟨Z385,Z3018,Z385,Z385⟩,⟨Z1164,Z3570,Z1164,Z1164⟩,Z1731,(R u41 Z2295 41)⟩,⟨⟨Z599,Z3164,Z599,Z599⟩,⟨(R u25 Z1295 25),Z3708,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1885,Z2416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2463,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u78 Z647 78),Z3207,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u25 Z1352 25),Z3760,(R u25 Z1352 25),(R u25 Z1352 25)⟩,Z1933⟩,⟨⟨Z182,(R u118 (R u113 Z2712 113) 118),Z182,Z182⟩,⟨Z897,Z3325,Z897,Z897⟩,⟨(R u89 Z1474 89),Z3876,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2075⟩,⟨⟨Z305,(R (R (R (R Z2863 u24 24) u40 40) u52 52) u54 54),Z305,Z305⟩,⟨Z1050,Z3475,Z1050,Z1050⟩,Z1587,Z2232⟩,⟨⟨(R u78 Z497 78),(R (R Z3073 u52 52) u64 64),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1195,Z3617,Z1195,Z1195⟩,Z1784,Z2346⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u78 Z715 78),Z3237,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1394,Z3784,Z1394,Z1394⟩,Z1988⟩,⟨⟨(R u1 Z201 1),(R u118 Z2775 118),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z936,Z3349,Z936,Z936⟩,⟨Z1513,Z3903,Z1513,Z1513⟩,(R u41 Z2118 41)⟩,⟨⟨Z326,Z2946,Z326,Z326⟩,⟨(R Z1090 u81 81),Z3512,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1607,Z2255⟩,⟨⟨(R Z538 u9 9),(R u116 Z3096 116),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1238,Z3653,Z1238,Z1238⟩,Z1827,(R u78 Z2375 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u116 (R u113 Z2604 113) 116),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z738,Z3292,Z738,Z738⟩,⟨Z1414,Z3831,Z1414,Z1414⟩,Z2009⟩,⟨⟨(R u65 Z239 65),Z2796,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z970,Z3388,Z970,Z970⟩,Z1541,(R u105 Z2150 105)⟩,⟨⟨Z346,(R (R Z2994 u114 114) u121 121),Z346,Z346⟩,⟨(R u118 Z1131 118),Z3539,(R u118 Z1131 118),(R u118 Z1131 118)⟩,(R Z1656 u80 80),Z2272⟩,⟨⟨Z575,Z3133,Z575,Z575⟩,⟨(R u25 Z1261 25),Z3680,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R u116 Z1860 116),Z2400⟩⟩,⟨⟨⟨Z159,(R u116 Z2673 116),Z159,Z159⟩,⟨(R Z775 u80 80),Z3309,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1438,Z3860,Z1438,Z1438⟩,Z2057⟩,⟨⟨(R u78 Z281 78),Z2821,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3427,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1563,(R u105 Z2197 105)⟩,⟨⟨Z392,Z3030,Z392,Z392⟩,⟨Z1168,Z3581,Z1168,Z1168⟩,Z1749,(R u105 Z2308 105)⟩,⟨⟨Z606,(R (R Z3179 u54 54) u64 64),Z606,Z606⟩,⟨Z1314,Z3721,Z1314,Z1314⟩,(R Z1896 u33 33),Z2423⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2428,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z616 u80 80),(R (R Z3184 u54 54) u64 64),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u89 Z1319 89),Z3733,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1906⟩,⟨⟨Z165,(R u116 (R Z2678 u114 114) 116),Z165,Z165⟩,⟨(R u16 Z786 16),Z3314,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1446,Z3865,Z1446,Z1446⟩,Z2063⟩,⟨⟨(R u78 Z287 78),Z2829,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1027,Z3445,Z1027,Z1027⟩,Z1571,(R u105 Z2208 105)⟩,⟨⟨(R Z403 u80 80),Z3042,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1173 u24 24),Z3591,(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (R Z1762 u97 97) u114 114),(R u105 Z2319 105)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2472,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z658,Z3225,Z658,Z658⟩,⟨(R u89 Z1368 89),Z3765,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R (R Z1948 u40 40) u54 54)⟩,⟨⟨Z187,(R u113 Z2720 113),Z187,Z187⟩,⟨Z902,Z3331,Z902,Z902⟩,⟨(R u89 Z1485 89),Z3881,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2081⟩,⟨⟨Z310,(R u118 Z2868 118),Z310,Z310⟩,⟨Z1058,Z3495,Z1058,Z1058⟩,Z1595,Z2237⟩,⟨⟨(R u78 Z502 78),(R u116 Z3080 116),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1200,Z3633,Z1200,Z1200⟩,Z1798,(R u78 Z2364 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u49 Z2532 49),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u78 Z720 78) u80 80),Z3248,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1403,Z3801,Z1403,Z1403⟩,Z1994⟩,⟨⟨(R u1 Z213 1),(R u118 (R Z2783 u114 114) 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z945,Z3359,Z945,Z945⟩,⟨(R Z1525 u14 14),Z3910,(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u41 Z2123 41)⟩,⟨⟨Z332,Z2961,Z332,Z332⟩,⟨Z1100,Z3522,Z1100,Z1100⟩,Z1634,Z2260⟩,⟨⟨Z547,Z3108,Z547,Z547⟩,⟨Z1244,Z3663,Z1244,Z1244⟩,(R (R Z1843 u40 40) u52 52),Z2386⟩⟩,⟨⟨⟨Z148,(R u113 Z2615 113),Z148,Z148⟩,⟨Z763,Z3297,Z763,Z763⟩,⟨Z1427,Z3847,Z1427,Z1427⟩,Z2018⟩,⟨⟨Z257,Z2804,Z257,Z257⟩,⟨(R Z985 u81 81),Z3397,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u78 Z1546 78),(R u41 Z2171 41)⟩,⟨⟨(R u16 Z355 16),Z3005,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u118 Z1140 118),Z3555,(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z1724,(R u41 Z2282 41)⟩,⟨⟨(R u16 Z582 16),Z3145,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3688,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1871,Z2408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2433,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z634,Z3191,Z634,Z634⟩,⟨(R u89 Z1323 89),Z3750,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R Z1918 u97 97)⟩,⟨⟨Z175,(R u49 Z2693 49),Z175,Z175⟩,⟨(R u16 Z796 16),Z3318,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u25 Z1454 25),Z3869,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2067⟩,⟨⟨(R u78 Z291 78),Z2833,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u116 Z1034 116),Z3465,(R u116 Z1034 116),(R u116 Z1034 116)⟩,Z1579,(R u105 Z2212 105)⟩,⟨⟨Z475,(R Z3049 u121 121),Z475,Z475⟩,⟨Z1180,Z3603,Z1180,Z1180⟩,Z1771,Z2329⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2483 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u78 Z702 78),Z3230,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u89 Z1378 89),Z3773,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u118 Z1960 118)⟩,⟨⟨Z191,(R u118 Z2762 118),Z191,Z191⟩,⟨Z920,Z3337,Z920,Z920⟩,⟨(R u89 Z1492 89),Z3885,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u41 Z2090 41)⟩,⟨⟨Z317,Z2876,Z317,Z317⟩,⟨Z1070,Z3501,Z1070,Z1070⟩,Z1599,Z2241⟩,⟨⟨(R Z509 u73 73),(R u116 Z3086 116),(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1231,Z3642,Z1231,Z1231⟩,Z1810,(R u78 Z2368 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u49 Z2588 49),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z724,Z3258,Z724,Z724⟩,⟨Z1407,Z3821,Z1407,Z1407⟩,(R Z1999 u40 40)⟩,⟨⟨(R u65 Z226 65),Z2789,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z955,Z3372,Z955,Z955⟩,⟨(R u78 Z1534 78),Z3916,(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2143⟩,⟨⟨Z336,(R Z2970 u57 57),Z336,Z336⟩,⟨(R Z1116 u24 24),Z3528,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1641,Z2264⟩,⟨⟨Z557,Z3115,Z557,Z557⟩,⟨Z1249,Z3670,Z1249,Z1249⟩,(R u116 Z1850 116),Z2390⟩⟩,⟨⟨⟨Z152,(R u116 Z2660 116),Z152,Z152⟩,⟨Z767,Z3302,Z767,Z767⟩,⟨Z1431,Z3852,Z1431,Z1431⟩,Z2022⟩,⟨⟨Z266,Z2813,Z266,Z266⟩,⟨Z991,Z3415,Z991,Z991⟩,Z1556,(R u41 Z2181 41)⟩,⟨⟨Z380,Z3009,Z380,Z380⟩,⟨Z1160,Z3561,Z1160,Z1160⟩,Z1728,(R u41 Z2289 41)⟩,⟨⟨Z593,(R Z3156 u121 121),Z593,Z593⟩,⟨(R u25 Z1291 25),Z3703,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1879,Z2413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u16 Z2442 16),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z641 u9 9) u14 14),(R u118 Z3199 118),(R (R Z641 u9 9) u14 14),(R (R Z641 u9 9) u14 14)⟩,⟨(R u25 Z1342 25),Z3756,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1924⟩,⟨⟨Z179,(R u49 Z2700 49),Z179,Z179⟩,⟨Z894,Z3322,Z894,Z894⟩,⟨(R u25 Z1465 25),Z3873,(R u25 Z1465 25),(R u25 Z1465 25)⟩,Z2072⟩,⟨⟨Z302,Z2840,Z302,Z302⟩,⟨Z1044,Z3471,Z1044,Z1044⟩,Z1584,Z2229⟩,⟨⟨(R (R Z482 u9 9) u14 14),Z3056,(R (R Z482 u9 9) u14 14),(R (R Z482 u9 9) u14 14)⟩,⟨Z1188,Z3614,Z1188,Z1188⟩,Z1775,Z2340⟩⟩,⟨⟨⟨Z87,(R Z2487 u80 80),Z87,Z87⟩,⟨(R u78 Z706 78),(R Z3234 u64 64),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u89 Z1382 89),Z3780,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R u118 Z1969 118)⟩,⟨⟨(R u1 Z195 1),(R u118 Z2769 118),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z932 u81 81) u114 114),Z3341,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1504,Z3898,Z1504,Z1504⟩,(R u105 Z2106 105)⟩,⟨⟨Z321,(R u118 Z2880 118),Z321,Z321⟩,⟨Z1082,Z3508,Z1082,Z1082⟩,Z1604,Z2246⟩,⟨⟨(R Z534 u9 9),(R u116 Z3093 116),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1235,Z3649,Z1235,Z1235⟩,Z1818,Z2372⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z2600 u52 52),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u16 Z732 16),Z3262,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1411,Z3828,Z1411,Z1411⟩,Z2003⟩,⟨⟨(R u65 Z233 65),Z2793,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z967,Z3384,Z967,Z967⟩,(R u78 Z1538 78),(R u105 Z2147 105)⟩,⟨⟨Z343,Z2988,Z343,Z343⟩,⟨(R Z1120 u54 54),Z3534,(R Z1120 u54 54),(R Z1120 u54 54)⟩,Z1650,Z2268⟩,⟨⟨(R u16 Z571 16),Z3125,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1253,Z3675,Z1253,Z1253⟩,(R u116 Z1854 116),Z2397⟩⟩,⟨⟨⟨Z156,(R u116 Z2664 116),Z156,Z156⟩,⟨(R Z772 u80 80),Z3306,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1435,Z3857,Z1435,Z1435⟩,Z2027⟩,⟨⟨(R u78 Z275 78),Z2818,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R Z1010 u24 24),Z3422,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1560,(R u41 Z2185 41)⟩,⟨⟨Z386,(R Z3022 u57 57),Z386,Z386⟩,⟨Z1165,Z3572,Z1165,Z1165⟩,Z1732,Z2300⟩,⟨⟨Z600,Z3165,Z600,Z600⟩,⟨(R u25 Z1296 25),Z3710,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1886,Z2417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u78 Z648 78),Z3211,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u25 Z1354 25),Z3761,(R u25 Z1354 25),(R u25 Z1354 25)⟩,Z1942⟩,⟨⟨Z183,(R u118 (R u113 Z2713 113) 118),Z183,Z183⟩,⟨Z898,Z3326,Z898,Z898⟩,⟨(R u89 Z1478 89),Z3877,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2076⟩,⟨⟨Z306,(R (R (R (R Z2864 u24 24) u40 40) u54 54) u64 64),Z306,Z306⟩,⟨Z1051,Z3488,Z1051,Z1051⟩,Z1588,Z2233⟩,⟨⟨(R u78 Z498 78),(R (R Z3074 u52 52) u64 64),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1196,Z3618,Z1196,Z1196⟩,(R Z1789 u33 33),Z2357⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2511 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u78 Z716 78),Z3240,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1399,Z3787,Z1399,Z1399⟩,Z1989⟩,⟨⟨(R u1 Z206 1),(R u118 Z2776 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z941,Z3351,Z941,Z941⟩,⟨Z1515,Z3904,Z1515,Z1515⟩,(R u41 Z2119 41)⟩,⟨⟨Z328,Z2957,Z328,Z328⟩,⟨(R Z1091 u81 81),Z3514,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u16 Z1609 16),Z2256⟩,⟨⟨Z543,(R u116 Z3098 116),Z543,Z543⟩,⟨Z1239,Z3654,Z1239,Z1239⟩,Z1833,Z2376⟩⟩,⟨⟨⟨Z139,(R u116 (R u113 Z2605 113) 116),Z139,Z139⟩,⟨Z739,Z3293,Z739,Z739⟩,⟨Z1417,Z3832,Z1417,Z1417⟩,Z2011⟩,⟨⟨Z244,Z2797,Z244,Z244⟩,⟨Z979,Z3392,Z979,Z979⟩,(R u78 Z1542 78),(R u105 Z2152 105)⟩,⟨⟨Z348,(R (R Z2996 u114 114) u121 121),Z348,Z348⟩,⟨Z1133,Z3540,Z1133,Z1133⟩,(R Z1657 u80 80),Z2273⟩,⟨⟨(R u16 Z576 16),Z3134,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3682,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R u116 Z1861 116),Z2401⟩⟩,⟨⟨⟨Z160,(R u116 Z2674 116),Z160,Z160⟩,⟨(R u16 Z782 16),Z3310,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1439,Z3861,Z1439,Z1439⟩,Z2058⟩,⟨⟨(R u78 Z282 78),Z2822,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3428,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1567,(R u105 Z2198 105)⟩,⟨⟨Z395,Z3031,Z395,Z395⟩,⟨(R Z1169 u24 24),Z3582,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1751,(R u105 Z2309 105)⟩,⟨⟨Z607,(R (R Z3180 u54 54) u64 64),Z607,Z607⟩,⟨(R u89 Z1315 89),Z3725,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1897 u33 33),Z2424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2429,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R Z617 u80 80),(R u118 Z3186 118),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u89 Z1320 89),Z3735,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1911⟩,⟨⟨Z172,(R u116 (R Z2680 u114 114) 116),Z172,Z172⟩,⟨(R u16 Z787 16),Z3315,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1447,Z3866,Z1447,Z1447⟩,Z2064⟩,⟨⟨(R u78 Z288 78),Z2830,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u116 Z1028 116),Z3446,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1572,(R u105 Z2209 105)⟩,⟨⟨(R Z404 u80 80),Z3043,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1174,Z3594,Z1174,Z1174⟩,(R (R Z1763 u97 97) u114 114),(R u105 Z2320 105)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2473,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z659,Z3226,Z659,Z659⟩,⟨(R u89 Z1369 89),Z3767,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R (R Z1950 u40 40) u54 54)⟩,⟨⟨Z188,(R u113 Z2724 113),Z188,Z188⟩,⟨Z903,Z3332,Z903,Z903⟩,⟨(R u89 Z1486 89),Z3882,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2082⟩,⟨⟨Z314,(R u118 Z2870 118),Z314,Z314⟩,⟨(R Z1063 u17 17),Z3496,(R Z1063 u17 17),(R Z1063 u17 17)⟩,Z1596,Z2238⟩,⟨⟨(R u78 Z503 78),Z3082,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1228,Z3637,Z1228,Z1228⟩,Z1799,(R u78 Z2365 78)⟩⟩,⟨⟨⟨Z113,(R (R Z2548 u52 52) u54 54),Z113,Z113⟩,⟨(R (R u78 Z721 78) u80 80),Z3251,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨Z1404,Z3803,Z1404,Z1404⟩,Z1995⟩,⟨⟨Z218,(R u118 (R Z2785 u114 114) 118),Z218,Z218⟩,⟨Z946,Z3363,Z946,Z946⟩,⟨Z1528,Z3911,Z1528,Z1528⟩,(R u41 Z2125 41)⟩,⟨⟨Z333,Z2963,Z333,Z333⟩,⟨Z1101,Z3524,Z1101,Z1101⟩,Z1636,Z2261⟩,⟨⟨Z548,Z3109,Z548,Z548⟩,⟨Z1245,Z3665,Z1245,Z1245⟩,(R (R Z1844 u40 40) u52 52),Z2387⟩⟩,⟨⟨⟨Z149,(R u113 Z2616 113),Z149,Z149⟩,⟨Z764,Z3298,Z764,Z764⟩,⟨Z1428,Z3848,Z1428,Z1428⟩,Z2019⟩,⟨⟨Z259,Z2805,Z259,Z259⟩,⟨(R Z986 u81 81),Z3399,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1548,(R u41 Z2172 41)⟩,⟨⟨(R u16 Z358 16),Z3006,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1142,Z3557,Z1142,Z1142⟩,Z1725,(R u41 Z2283 41)⟩,⟨⟨(R u16 Z583 16),Z3146,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1288,Z3697,Z1288,Z1288⟩,Z1873,Z2410⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2434,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z638,(R u118 Z3192 118),Z638,Z638⟩,⟨(R u89 Z1324 89),Z3752,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R Z1920 u97 97)⟩,⟨⟨Z176,(R u49 Z2694 49),Z176,Z176⟩,⟨(R u16 Z797 16),Z3319,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u25 Z1458 25),Z3870,(R u25 Z1458 25),(R u25 Z1458 25)⟩,Z2069⟩,⟨⟨(R u78 Z293 78),Z2834,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u116 Z1035 116),Z3467,(R u116 Z1035 116),(R u116 Z1035 116)⟩,Z1581,Z2221⟩,⟨⟨Z479,(R Z3051 u121 121),Z479,Z479⟩,⟨Z1182,Z3608,Z1182,Z1182⟩,Z1772,Z2331⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2484 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u78 Z703 78),Z3231,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u89 Z1379 89),Z3774,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u118 Z1964 118)⟩,⟨⟨Z192,(R u118 Z2763 118),Z192,Z192⟩,⟨Z921,Z3338,Z921,Z921⟩,⟨Z1497,Z3886,Z1497,Z1497⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z318,(R u118 (R u116 Z2877 116) 118),Z318,Z318⟩,⟨Z1071,Z3503,Z1071,Z1071⟩,Z1600,Z2242⟩,⟨⟨Z512,(R u116 Z3087 116),Z512,Z512⟩,⟨Z1232,Z3644,Z1232,Z1232⟩,(R Z1812 u97 97),Z2369⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u49 Z2589 49),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u16 Z726 16),Z3259,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1408,Z3823,Z1408,Z1408⟩,(R Z2000 u40 40)⟩,⟨⟨(R u65 Z227 65),Z2790,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z957 u17 17),Z3375,(R Z957 u17 17),(R Z957 u17 17)⟩,Z1535,(R u105 Z2144 105)⟩,⟨⟨Z340,(R Z2971 u57 57),Z340,Z340⟩,⟨(R (R Z1117 u24 24) u54 54),Z3530,(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,Z1643,Z2265⟩,⟨⟨(R Z562 u73 73),Z3119,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1250,Z3671,Z1250,Z1250⟩,Z1851,Z2391⟩⟩,⟨⟨⟨Z153,(R u116 Z2661 116),Z153,Z153⟩,⟨Z768,Z3303,Z768,Z768⟩,⟨Z1432,Z3854,Z1432,Z1432⟩,Z2024⟩,⟨⟨(R Z268 u14 14),Z2815,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z992,Z3417,Z992,Z992⟩,Z1557,(R u41 Z2182 41)⟩,⟨⟨Z382,Z3016,Z382,Z382⟩,⟨Z1162,Z3566,Z1162,Z1162⟩,Z1729,(R u41 Z2293 41)⟩,⟨⟨Z594,(R Z3157 u121 121),Z594,Z594⟩,⟨(R u25 Z1292 25),Z3704,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1880,Z2414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u16 Z2448 16),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z643 u9 9) u14 14),(R u118 Z3201 118),(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,⟨(R u25 Z1343 25),Z3758,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1929⟩,⟨⟨Z180,(R Z2705 u54 54),Z180,Z180⟩,⟨Z895,Z3323,Z895,Z895⟩,⟨(R u25 Z1466 25),Z3874,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2073⟩,⟨⟨Z303,(R (R (R (R Z2861 u40 40) u52 52) u54 54) u64 64),Z303,Z303⟩,⟨Z1045,Z3472,Z1045,Z1045⟩,Z1585,Z2230⟩,⟨⟨(R (R Z484 u9 9) u14 14),Z3062,(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨Z1190,Z3615,Z1190,Z1190⟩,Z1782,Z2341⟩⟩,⟨⟨⟨Z88,(R u49 Z2490 49),Z88,Z88⟩,⟨(R u78 Z707 78),(R Z3235 u64 64),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u89 Z1383 89),Z3782,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1972⟩,⟨⟨(R u1 Z199 1),(R u118 Z2770 118),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z933 u81 81) u114 114),Z3342,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1509,Z3901,Z1509,Z1509⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z322,(R u118 Z2881 118),Z322,Z322⟩,⟨Z1083,Z3509,Z1083,Z1083⟩,Z1605,Z2247⟩,⟨⟨(R Z535 u9 9),Z3094,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨Z1236,Z3651,Z1236,Z1236⟩,Z1820,(R u78 Z2373 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u116 (R u113 Z2602 113) 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u16 Z733 16),Z3263,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1412,Z3829,Z1412,Z1412⟩,Z2006⟩,⟨⟨(R u65 Z237 65),Z2794,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z968,Z3385,Z968,Z968⟩,Z1539,(R u105 Z2148 105)⟩,⟨⟨Z344,Z2991,Z344,Z344⟩,⟨(R (R Z1121 u24 24) u54 54),Z3536,(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,(R Z1653 u80 80),Z2269⟩,⟨⟨Z573,(R Z3130 u57 57),Z573,Z573⟩,⟨(R u25 Z1256 25),Z3677,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1857,Z2398⟩⟩,⟨⟨⟨Z157,(R u116 Z2671 116),Z157,Z157⟩,⟨(R Z773 u80 80),Z3307,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1436,Z3858,Z1436,Z1436⟩,Z2028⟩,⟨⟨Z276,Z2819,Z276,Z276⟩,⟨(R (R Z1011 u24 24) u52 52),Z3424,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,Z1561,(R u41 Z2186 41)⟩,⟨⟨Z389,(R Z3023 u57 57),Z389,Z389⟩,⟨Z1166,Z3575,Z1166,Z1166⟩,(R Z1736 u33 33),(R u105 Z2303 105)⟩,⟨⟨Z601,Z3168,Z601,Z601⟩,⟨(R u25 Z1297 25),Z3716,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1887,Z2418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2466,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u78 Z652 78),Z3222,(R u78 Z652 78),(R u78 Z652 78)⟩,⟨(R u25 Z1355 25),Z3762,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R (R Z1945 u40 40) u54 54)⟩,⟨⟨Z184,(R u118 (R u113 Z2714 113) 118),Z184,Z184⟩,⟨Z899,Z3327,Z899,Z899⟩,⟨(R u89 Z1479 89),Z3878,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2077⟩,⟨⟨Z307,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z307,Z307⟩,⟨Z1052,Z3489,Z1052,Z1052⟩,Z1589,Z2234⟩,⟨⟨Z499,(R Z3075 u64 64),Z499,Z499⟩,⟨Z1197,Z3619,Z1197,Z1197⟩,(R Z1791 u33 33),Z2358⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u78 Z717 78),Z3241,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1400,Z3789,Z1400,Z1400⟩,Z1990⟩,⟨⟨(R u1 Z207 1),(R u118 Z2780 118),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z942,Z3352,Z942,Z942⟩,⟨Z1518,Z3907,Z1518,Z1518⟩,(R u41 Z2120 41)⟩,⟨⟨Z329,Z2958,Z329,Z329⟩,⟨(R Z1093 u81 81),Z3515,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R u16 Z1612 16),Z2257⟩,⟨⟨Z544,Z3101,Z544,Z544⟩,⟨Z1241,Z3656,Z1241,Z1241⟩,(R (R Z1839 u40 40) u52 52),Z2382⟩⟩,⟨⟨⟨Z141,(R u113 Z2612 113),Z141,Z141⟩,⟨Z750,Z3294,Z750,Z750⟩,⟨Z1418,Z3842,Z1418,Z1418⟩,Z2012⟩,⟨⟨Z247,Z2801,Z247,Z247⟩,⟨Z980,Z3393,Z980,Z980⟩,(R u78 Z1543 78),(R u105 Z2153 105)⟩,⟨⟨Z349,(R (R Z2997 u114 114) u121 121),Z349,Z349⟩,⟨(R u118 Z1136 118),Z3542,(R u118 Z1136 118),(R u118 Z1136 118)⟩,(R Z1658 u80 80),Z2276⟩,⟨⟨(R u16 Z577 16),Z3135,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u89 Z1272 89),Z3683,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R u116 Z1863 116),Z2402⟩⟩,⟨⟨⟨Z161,(R u116 (R Z2675 u114 114) 116),Z161,Z161⟩,⟨(R u16 Z783 16),Z3311,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1440,Z3862,Z1440,Z1440⟩,Z2060⟩,⟨⟨(R u78 Z284 78),Z2823,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1020,Z3430,Z1020,Z1020⟩,Z1568,(R u105 Z2199 105)⟩,⟨⟨Z398,Z3032,Z398,Z398⟩,⟨(R Z1170 u24 24),Z3586,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z1753,(R u105 Z2313 105)⟩,⟨⟨(R Z612 u80 80),(R Z3181 u64 64),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u89 Z1316 89),Z3726,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1899,Z2425⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700469 ok700469)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s700469 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925351) (lf 57349) (lf 57349)) (node (lf 14832607381) (lf 139105067245789) (lf 14832607381) (lf 14832607381)) (node (lf 12819292327) (lf 3490125) (lf 12819292327) (lf 12819292327)) (lf 936861435992506508)) (node (node (lf 9731907717) (lf 16846282987) (lf 9731907717) (lf 9731907717)) (node (lf 30239321546759) (lf 141304359002337) (lf 30239321546759) (lf 30239321546759)) (node (lf 11658900734477227950124) (lf 3441009) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 745559)) (node (node (lf 25839664226311) (lf 202317723713644) (lf 25839664226311) (lf 25839664226311)) (node (lf 1053944579064422538) (lf 3293453) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 106115691421873) (lf 136903762043081)) (node (node (lf 12147925125) (lf 66528440393785) (lf 12147925125) (lf 12147925125)) (node (lf 106114751783081) (lf 3440943) (lf 106114751783081) (lf 106114751783081)) (lf 48933166948361) (lf 69825498701915))) (node (node (node (lf 9463472261) (lf 7449927751) (lf 9463472261) (lf 9463472261)) (node (lf 87421577519247) (lf 69826975227999) (lf 87421577519247) (lf 87421577519247)) (node (lf 11511308769138242404404) (lf 3424597) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 12322920488879339945998)) (node (node (lf 2885902347) (lf 68727060930637) (lf 2885902347) (lf 2885902347)) (node (lf 1035923583082487942) (lf 141303956119745) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16980091053) (lf 3342711) (lf 16980091053) (lf 16980091053)) (lf 102762974726248130400518164)) (node (node (lf 87420906365067) (lf 68727597867109) (lf 87420906365067) (lf 87420906365067)) (node (lf 11068532865973856010252) (lf 3326229) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 46734412161093) (lf 6241869899)) (node (node (lf 14429708439) (lf 16712114393) (lf 14429708439) (lf 14429708439)) (node (lf 8855301943827497320616) (lf 3473719) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 14564335817) (lf 105785658228184424664186910))) (node (node (node (lf 4764852231) (lf 16712081639) (lf 4764852231) (lf 4764852231)) (node (lf 6509813777) (lf 140204578889919) (lf 6509813777) (lf 6509813777)) (node (lf 9150449853405433594024) (lf 3318163) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8191291231262545068174)) (node (node (lf 24740152582155) (lf 62129856700463) (lf 24740152582155) (lf 24740152582155)) (node (lf 12416524455) (lf 3293443) (lf 12416524455) (lf 12416524455)) (node (lf 69823216672815) (lf 3391869) (lf 69823216672815) (lf 69823216672815)) (lf 5973401623)) (node (node (lf 6420178585566483398790) (lf 139104664461493) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637770743823) (lf 3277089) (lf 34637770743823) (lf 34637770743823)) (lf 125908377215173) (lf 14967070875)) (node (node (lf 101165137297544) (lf 13946306040904549089338) (lf 101165137297544) (lf 101165137297544)) (node (lf 3825639445) (lf 3375425) (lf 3825639445) (lf 3825639445)) (lf 129206509478091) (lf 140202699579551))) (node (node (node (lf 22541129293831) (lf 1117024664420122824) (lf 22541129293831) (lf 22541129293831)) (node (lf 99517413531813) (lf 70927023808577) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819325083) (lf 3424613) (lf 12819325083) (lf 12819325083)) (lf 132505178579145)) (node (node (lf 9731940485) (lf 132507191861423) (lf 9731940485) (lf 9731940485)) (node (lf 58827831894059) (lf 3408135) (lf 58827831894059) (lf 58827831894059)) (node (lf 140200551866527) (lf 1409068) (lf 140200551866527) (lf 140200551866527)) (lf 16577650839)) (node (node (lf 114910844559501) (lf 13798732086666477617206) (lf 114910844559501) (lf 114910844559501)) (node (lf 105015240155279) (lf 3457321) (lf 105015240155279) (lf 105015240155279)) (lf 47834057990151) (lf 139103053766861)) (node (node (lf 14698143899) (lf 2072701) (lf 14698143899) (lf 14698143899)) (node (lf 16443154597) (lf 3342663) (lf 16443154597) (lf 16443154597)) (lf 51132458688525) (lf 141302345490641)))) (node (node (node (node (lf 1106053) (lf 7852564549) (lf 1106053) (lf 1106053)) (node (lf 120958896783500) (lf 1153060609606975676) (lf 120958896783500) (lf 120958896783500)) (node (lf 16577388711) (lf 3440975) (lf 16577388711) (lf 16577388711)) (lf 1695823)) (node (node (lf 13490004101) (lf 16846250155) (lf 13490004101) (lf 13490004101)) (node (lf 56628540203047) (lf 141304358969537) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685107373) (lf 3539313) (lf 12685107373) (lf 12685107373)) (lf 1794263)) (node (node (lf 43433863553039) (lf 17248952559) (lf 43433863553039) (lf 43433863553039)) (node (lf 59926403964965) (lf 3293455) (lf 59926403964965) (lf 59926403964965)) (lf 141300197744817) (lf 136904298930389)) (node (node (lf 14295408773) (lf 13872528070710259515448) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607919) (lf 3162419) (lf 132504104607919) (lf 132504104607919)) (lf 1477229061188665352) (lf 53332690001951))) (node (node (node (lf 10000375941) (lf 6912794663) (lf 10000375941) (lf 10000375941)) (node (lf 122606218076303) (lf 115457138711704186634747998) (lf 122606218076303) (lf 122606218076303)) (node (lf 136902151184567) (lf 3178841) (lf 136902151184567) (lf 136902151184567)) (lf 114912858300559)) (node (node (lf 9597722763) (lf 68726792429613) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174565) (lf 9482770506747171569856) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244511) (lf 3449251) (lf 35738356244511) (lf 35738356244511)) (lf 14564368533)) (node (node (lf 96216999387271) (lf 66528306044981) (lf 96216999387271) (lf 96216999387271)) (node (lf 95119232770189) (lf 3277079) (lf 95119232770189) (lf 95119232770189)) (lf 46734143692805) (lf 8255168603)) (node (node (lf 118208171532423) (lf 9445854497302812229816) (lf 118208171532423) (lf 118208171532423)) (node (lf 8855301943827363070096) (lf 3309881) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 50033081294923) (lf 123710025195679))) (node (node (node (lf 9597689991) (lf 16711999657) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 9445881521099734106302) (lf 1351717) (lf 1351717)) (node (lf 8254890043) (lf 3473761) (lf 8254890043) (lf 8254890043)) (lf 8781650092016033906830)) (node (node (lf 42332338626565) (lf 69826438291535) (lf 42332338626565) (lf 42332338626565)) (node (lf 12416524453) (lf 3375365) (lf 12416524453) (lf 12416524453)) (node (lf 96114251522628260181950494) (lf 3506557) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 7986667591)) (node (node (lf 1187857) (lf 1117027413064843444) (lf 1187857) (lf 1187857)) (node (lf 61027123585063) (lf 3227941) (lf 61027123585063) (lf 61027123585063)) (lf 125907840311429) (lf 9224371956933029609626)) (node (node (lf 118759605059720) (lf 139105067163867) (lf 118759605059720) (lf 118759605059720)) (node (lf 3557072917) (lf 3506497) (lf 3557072917) (lf 3557072917)) (lf 129206375243915) (lf 9371954918371161129118))) (node (node (node (lf 40133315338245) (lf 1117024664419893416) (lf 40133315338245) (lf 40133315338245)) (node (lf 125906229469349) (lf 70926889590897) (lf 125906229469349) (lf 125906229469349)) (node (lf 16845856923) (lf 3408231) (lf 16845856923) (lf 16845856923)) (lf 132505178579089)) (node (node (lf 13758505101) (lf 140203773452495) (lf 13758505101) (lf 13758505101)) (node (lf 10994736881380318601226) (lf 3522823) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 140200551768223) (lf 1671244) (lf 140200551768223) (lf 140200551768223)) (lf 66526963769431)) (node (node (lf 936845489248256140) (lf 140204444672215) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 131403384971431) (lf 3244331) (lf 131403384971431) (lf 131403384971431)) (lf 118211393167559) (lf 139103322218709)) (node (node (lf 102815008776331) (lf 68727732019293) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228325431) (lf 3457353) (lf 4228325431) (lf 4228325431)) (lf 59928551661581) (lf 141302345441489)))) (node (node (node (node (lf 1089541) (lf 2007269) (lf 1089541) (lf 1089541)) (node (lf 4228112411) (lf 1153060609204125884) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558569) (lf 3162451) (lf 35737953558569) (lf 35737953558569)) (lf 52232104534031)) (node (node (lf 7379454313395251101828) (lf 62129722712141) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10847144912193109417990) (lf 141304224751857) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953559221) (lf 3277173) (lf 12953559221) (lf 12953559221)) (lf 5973385285)) (node (node (lf 25840603750407) (lf 141303419363505) (lf 25840603750407) (lf 25840603750407)) (node (lf 33538124849165) (lf 3457297) (lf 33538124849165) (lf 33538124849165)) (lf 141300197695665) (lf 16711885013)) (node (node (lf 47832446984199) (lf 16712130805) (lf 47832446984199) (lf 47832446984199)) (node (lf 132503030833321) (lf 3309875) (lf 132503030833321) (lf 132503030833321)) (lf 14027399367) (lf 69825364451407))) (node (node (node (lf 13221666949) (lf 1892551) (lf 13221666949) (lf 13221666949)) (node (lf 122608365592727) (lf 115457138711701987074490430) (lf 122608365592727) (lf 122608365592727)) (node (lf 12953526453) (lf 3359067) (lf 12953526453) (lf 12953526453)) (lf 131405666967695)) (node (node (lf 10403045515) (lf 69826572574827) (lf 10403045515) (lf 10403045515)) (node (lf 10920724715757726105608) (lf 3162371) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 69823350956087) (lf 3162491) (lf 69823350956087) (lf 69823350956087)) (lf 16443416773)) (node (node (lf 113811198713999) (lf 68727329169461) (lf 113811198713999) (lf 113811198713999)) (node (lf 792728653582860428) (lf 3244315) (lf 792728653582860428) (lf 792728653582860428)) (lf 55530505150469) (lf 8255135771)) (node (node (lf 12416376981) (lf 69827377979451) (lf 12416376981) (lf 12416376981)) (node (lf 168229171806260) (lf 3473723) (lf 168229171806260) (lf 168229171806260)) (lf 50032947060747) (lf 140202833862863))) (node (node (node (lf 10134610055) (lf 16175112361) (lf 10134610055) (lf 10134610055)) (node (lf 29139809902597) (lf 9408965512754617893054) (lf 29139809902597) (lf 29139809902597)) (node (lf 8254873643) (lf 3162467) (lf 8254873643) (lf 8254873643)) (lf 114912858316945)) (node (node (lf 9887797105876965343236) (lf 140203907735787) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1400875) (lf 3457285) (lf 1400875) (lf 1400875)) (node (lf 106115691372719) (lf 3408255) (lf 106115691372719) (lf 106115691372719)) (lf 14564384967)) (node (node (lf 1224988445433233416) (lf 69827109511255) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328850567594852390) (lf 3211559) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1026937276964839556) (lf 68725718605901)) (node (node (lf 50029859659787) (lf 140204578791611) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685090997) (lf 3195205) (lf 12685090997) (lf 12685090997)) (lf 1053955576194228362) (lf 6510338141))) (node (node (node (lf 9740205138888510980100) (lf 7315742763) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 810742502202318980) (lf 70926889525313) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 68723839311931) (lf 3539303) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353681)) (node (node (lf 112711552835717) (lf 9372026984762366017742) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431499) (lf 3293449) (lf 102815948431499) (lf 102815948431499)) (node (lf 9371806279240076607646) (lf 2031736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 66526426865737)) (node (node (lf 46732801122309) (lf 140204310323415) (lf 46732801122309) (lf 46732801122309)) (node (lf 8781442908838841073806) (lf 3375405) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 118211393151111) (lf 16980386013)) (node (node (lf 10403094669) (lf 68727329366077) (lf 10403094669) (lf 10403094669)) (node (lf 7986470967) (lf 3244363) (lf 7986470967) (lf 7986470967)) (lf 12249124496039062568972) (lf 1153045214564909264)))) (node (node (node (node (lf 2483134469) (lf 16443547813) (lf 2483134469) (lf 2483134469)) (node (lf 6375858207) (lf 69827243728959) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023605) (lf 3293523) (lf 66524816023605) (lf 66524816023605)) (lf 61029271330831)) (node (node (lf 2885787659) (lf 59930564993069) (lf 2885787659) (lf 2885787659)) (node (lf 100616656707719) (lf 141304224686273) (lf 100616656707719) (lf 100616656707719)) (node (lf 16980123837) (lf 3211639) (lf 16980123837) (lf 16980123837)) (lf 7852499029)) (node (node (lf 81604190059559036492267526) (lf 16174948529) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11068316684945203691532) (lf 3195157) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1153027620231151792) (lf 16711885001)) (node (node (lf 1252047979033059334) (lf 16712130777) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 106114751733905) (lf 3473717) (lf 106114751733905) (lf 106114751733905)) (lf 14027399365) (lf 52232641437727))) (node (node (node (lf 1006706695) (lf 16040911015) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459926) (lf 141304358953151) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526441) (lf 3162463) (lf 12953526441) (lf 12953526441)) (lf 122609439694991)) (node (node (lf 13624369291) (lf 62129856897103) (lf 13624369291) (lf 13624369291)) (node (lf 1333096278779002888) (lf 3227907) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 34638576082975) (lf 3277179) (lf 34638576082975) (lf 34638576082975)) (lf 1761367)) (node (node (lf 96217938911367) (lf 139104933028053) (lf 96217938911367) (lf 96217938911367)) (node (lf 1433647) (lf 3490079) (lf 1433647) (lf 1433647)) (lf 11953940565911115702276) (lf 16846135515)) (node (node (lf 14564139159) (lf 69827243630683) (lf 14564139159) (lf 14564139159)) (node (lf 12483739828) (lf 3326269) (lf 12483739828) (lf 12483739828)) (lf 58829174300683) (lf 122610245034143))) (node (node (node (lf 13355901063) (lf 16712081609) (lf 13355901063) (lf 13355901063)) (node (lf 55528894341157) (lf 70927023841377) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685107371) (lf 3309923) (lf 12685107371) (lf 12685107371)) (lf 132506252353743)) (node (node (lf 112709673787531) (lf 132507192058063) (lf 112709673787531) (lf 112709673787531)) (node (lf 32438613270539) (lf 3522821) (lf 32438613270539) (lf 32438613270539)) (node (lf 140200686117039) (lf 3539327) (lf 140200686117039) (lf 140200686117039)) (lf 16577716439)) (node (node (lf 114908697059465) (lf 66528440148023) (lf 114908697059465) (lf 114908697059465)) (node (lf 91277957943849737030778894) (lf 3326247) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 43435608825863) (lf 68725718556749)) (node (node (lf 1270064576834289691) (lf 1144052860663447738) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12685058213) (lf 3211591) (lf 12685058213) (lf 12685058213)) (lf 51132458688581) (lf 123710025212113))) (node (node (node (lf 110510650499207) (lf 8255266891) (lf 110510650499207) (lf 110510650499207)) (node (lf 1368103) (lf 70926620958785) (lf 1368103) (lf 1368103)) (node (lf 68723839311917) (lf 3506539) (lf 68723839311917) (lf 68723839311917)) (lf 8855446076609906933904)) (node (node (lf 17043571204107) (lf 9372022478413690945710) (lf 17043571204107) (lf 17043571204107)) (node (lf 129204361715851) (lf 3522827) (lf 129204361715851) (lf 129204361715851)) (lf 4362592313) (lf 12691900403601495457864)) (node (node (lf 1243039680132456452) (lf 1117028512710705334) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 97318524526761) (lf 3506477) (lf 97318524526761) (lf 97318524526761)) (lf 1646665) (lf 16980353229)) (node (node (lf 14832328845) (lf 114852675792889672658419772) (lf 14832328845) (lf 14832328845)) (node (lf 12819308727) (lf 3375437) (lf 12819308727) (lf 12819308727)) (lf 112713566560397) (lf 876647))))) (node (node (node (node (node (lf 90117) (lf 15705358564) (lf 90117) (lf 90117)) (node (lf 103364428988556) (lf 139105067049149) (lf 103364428988556) (lf 103364428988556)) (node (lf 12819292311) (lf 3539277) (lf 12819292311) (lf 12819292311)) (lf 990906280989769868)) (node (node (lf 92918464454789) (lf 16040943819) (lf 92918464454789) (lf 92918464454789)) (node (lf 56628540153895) (lf 141304359002305) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557187757) (lf 3457393) (lf 106115557187757) (lf 106115557187757)) (lf 185823505596500)) (node (node (lf 43431850270727) (lf 1657395039200723052) (lf 43431850270727) (lf 43431850270727)) (node (lf 1417261) (lf 3326221) (lf 1417261) (lf 1417261)) (lf 141300197744829) (lf 14564384969)) (node (node (lf 14295408773) (lf 66528440164409) (lf 14295408773) (lf 14295408773)) (node (lf 97318524493969) (lf 3457327) (lf 97318524493969) (lf 97318524493969)) (lf 1477229061188665412) (lf 53332690034719))) (node (node (node (lf 10000343173) (lf 7449927719) (lf 10000343173) (lf 10000343173)) (node (lf 105014032031895) (lf 69826975227967) (lf 105014032031895) (lf 105014032031895)) (node (lf 11511308765289750364200) (lf 3359063) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 12322920488879339913230)) (node (node (lf 5033385995) (lf 68727060930605) (lf 5033385995) (lf 5033385995)) (node (lf 1035927981128999046) (lf 141303419248833) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 9298023808194401697964) (lf 3375481) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14832836821)) (node (node (lf 96216999387275) (lf 68727597867093) (lf 96216999387275) (lf 96216999387275)) (node (lf 103915728511147) (lf 3162391) (lf 103915728511147) (lf 103915728511147)) (lf 55530505183301) (lf 8255152219)) (node (node (lf 12282159239) (lf 16712114361) (lf 12282159239) (lf 12282159239)) (node (lf 8855234388183685070992) (lf 3522871) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14027399305) (lf 105785658223678075989245982))) (node (node (node (lf 2617434119) (lf 16175128777) (lf 2617434119) (lf 2617434119)) (node (lf 6510092319) (lf 140204578824415) (lf 6510092319) (lf 6510092319)) (node (lf 1531963) (lf 3375457) (lf 1531963) (lf 1531963)) (lf 8781587041621250719886)) (node (node (lf 42332338626571) (lf 69826438324303) (lf 42332338626571) (lf 42332338626571)) (node (lf 11342766217) (lf 3318163) (lf 11342766217) (lf 11342766217)) (node (lf 69823216672799) (lf 3416479) (lf 69823216672799) (lf 69823216672799)) (lf 6376054855)) (node (node (lf 7600770206283894702214) (lf 139104664330421) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61027123585067) (lf 3293473) (lf 61027123585067) (lf 61027123585067)) (lf 117111478853765) (lf 16846119115)) (node (node (lf 118757323341960) (lf 140204713140459) (lf 118757323341960) (lf 118757323341960)) (node (lf 7852204085) (lf 3408193) (lf 7852204085) (lf 7852204085)) (lf 113813212455051) (lf 140202699514015))) (node (node (node (lf 40133315338247) (lf 1117024664420122792) (lf 40133315338247) (lf 40133315338247)) (node (lf 95119098552453) (lf 70927023743073) (lf 95119098552453) (lf 95119098552453)) (node (lf 16845889723) (lf 3506533) (lf 16845889723) (lf 16845889723)) (lf 114912724066449)) (node (node (lf 95117487743109) (lf 140203773485263) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827026554891) (lf 3424519) (lf 58827026554891) (lf 58827026554891)) (node (lf 105015642808479) (lf 1425454) (lf 105015642808479) (lf 105015642808479)) (lf 9076798002144061472918)) (node (node (lf 114910844559497) (lf 13798705064517816729654) (lf 114910844559497) (lf 114910844559497)) (node (lf 131404458762415) (lf 3506473) (lf 131404458762415) (lf 131404458762415)) (lf 56630151012359) (lf 14832853197)) (node (node (lf 12550627467) (lf 68727732084845) (lf 12550627467) (lf 12550627467)) (node (lf 16443154581) (lf 3375433) (lf 16443154581) (lf 16443154581)) (lf 59928551710733) (lf 123709890961617)))) (node (node (node (node (lf 1138821) (lf 7852564517) (lf 1138821) (lf 1138821)) (node (lf 990895282450497676) (lf 9445872513900345000124) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 16577388695) (lf 3457359) (lf 16577388695) (lf 16577388695)) (lf 52232104534087)) (node (node (lf 11342585993) (lf 15772246187) (lf 11342585993) (lf 11342585993)) (node (lf 56628003266567) (lf 141304358904033) (lf 56628003266567) (lf 56628003266567)) (node (lf 139100906021037) (lf 3178869) (lf 139100906021037) (lf 139100906021037)) (lf 14631485652)) (node (node (lf 25840603750411) (lf 16175194321) (lf 25840603750411) (lf 25840603750411)) (node (lf 33538124898317) (lf 3375377) (lf 33538124898317) (lf 33538124898317)) (lf 106115557171377) (lf 15101272277)) (node (node (lf 14295670933) (lf 113643749955258445950812216) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849681) (lf 3195187) (lf 132503030849681) (lf 132503030849681)) (lf 1477229061188648968) (lf 69825498701903))) (node (node (node (lf 11074117765) (lf 13208400242012120989734) (lf 11074117765) (lf 11074117765)) (node (lf 122608365592731) (lf 115457138711704186634747966) (lf 122608365592731) (lf 122608365592731)) (node (lf 12416639145) (lf 3211609) (lf 12416639145) (lf 12416639145)) (lf 131405666967751)) (node (node (lf 10403029131) (lf 59930162339885) (lf 10403029131) (lf 10403029131)) (node (lf 22542605918217) (lf 9482770506746634698944) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956091) (lf 3473785) (lf 69823350956091) (lf 69823350956091)) (lf 14832804037)) (node (node (lf 113809185431687) (lf 66528305913909) (lf 113809185431687) (lf 113809185431687)) (node (lf 97318390243469) (lf 3293463) (lf 97318390243469) (lf 97318390243469)) (lf 55530236715013) (lf 6376087579)) (node (node (lf 118209782210711) (lf 2056315) (lf 118209782210711) (lf 118209782210711)) (node (lf 450613) (lf 3326265) (lf 450613) (lf 450613)) (lf 58829174317131) (lf 123710025162959))) (node (node (node (lf 10134560903) (lf 15503794345) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 9445881521099733975230) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341803) (lf 3490145) (lf 4228341803) (lf 4228341803)) (lf 114912858317001)) (node (node (lf 42334217707533) (lf 69826438291503) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416589993) (lf 3416479) (lf 12416589993) (lf 12416589993)) (node (lf 106115691405487) (lf 3539325) (lf 106115691405487) (lf 106115691405487)) (lf 7986667543)) (node (node (lf 1140973581) (lf 1135041811574325428) (lf 1140973581) (lf 1140973581)) (node (lf 61026049777679) (lf 3260709) (lf 61026049777679) (lf 61026049777679)) (lf 1026937276964864197) (lf 1810525)) (node (node (lf 118759605043336) (lf 139105067163835) (lf 118759605043336) (lf 118759605043336)) (node (lf 7852171301) (lf 3522881) (lf 7852171301) (lf 7852171301)) (lf 129207314800843) (lf 9371954918370892693662))) (node (node (node (lf 40134925950981) (lf 1117024664285675688) (lf 40134925950981) (lf 40134925950981)) (node (lf 99517413499013) (lf 70926889590881) (lf 99517413499013) (lf 99517413499013)) (node (lf 9224227824150619963546) (lf 3424615) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 132506252353737)) (node (node (lf 112711552868493) (lf 140203773452463) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 3178761) (lf 102816082665643) (lf 102816082665643)) (node (lf 9371810785588751548590) (lf 1687630) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 66526426882121)) (node (node (lf 936845489248256136) (lf 140204444672183) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 131404458746023) (lf 3260715) (lf 131404458746023) (lf 131404458746023)) (lf 127007486189767) (lf 15101305045)) (node (node (lf 120407194820747) (lf 68727732019261) (lf 120407194820747) (lf 120407194820747)) (node (lf 3825655847) (lf 3490121) (lf 3825655847) (lf 3825655847)) (lf 59929625468941) (lf 1013431976714764496)))) (node (node (node (node (lf 2483101701) (lf 1876165) (lf 2483101701) (lf 2483101701)) (node (lf 6375596059) (lf 2089087) (lf 6375596059) (lf 6375596059)) (node (lf 66524816023607) (lf 3195219) (lf 66524816023607) (lf 66524816023607)) (lf 61028197556239)) (node (node (lf 1138699) (lf 62129722712109) (lf 1138699) (lf 1138699)) (node (lf 100617059377319) (lf 141304224751841) (lf 100617059377319) (lf 100617059377319)) (node (lf 139101174472885) (lf 3309941) (lf 139101174472885) (lf 139101174472885)) (lf 7852466261)) (node (node (lf 43432789794823) (lf 132507191877809) (lf 43432789794823) (lf 43432789794823)) (node (lf 59927477723173) (lf 3490065) (lf 59927477723173) (lf 59927477723173)) (lf 869299194305118384) (lf 136904298930377)) (node (node (lf 1252030385236402182) (lf 136905775554745) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 106114751766673) (lf 3326259) (lf 106114751766673) (lf 106114751766673)) (lf 114912455614601) (lf 52232909873183))) (node (node (node (lf 13221798021) (lf 1892519) (lf 13221798021) (lf 13221798021)) (node (lf 122608365592719) (lf 141304358985967) (lf 122608365592719) (lf 122608365592719)) (node (lf 136902151184565) (lf 3391835) (lf 136902151184565) (lf 136902151184565)) (lf 122609439695047)) (node (node (lf 11476787339) (lf 62129856929871) (lf 11476787339) (lf 11476787339)) (node (lf 1333096278779019300) (lf 3187075) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 35738356146207) (lf 3187075) (lf 35738356146207) (lf 35738356146207)) (lf 14295802005)) (node (node (lf 96217938911371) (lf 13724918087123332661300) (lf 96217938911371) (lf 96217938911371)) (node (lf 846773498580123788) (lf 3277083) (lf 846773498580123788) (lf 846773498580123788)) (lf 55531042021381) (lf 104576584825608357357895706)) (node (node (lf 14563860629) (lf 68727732002907) (lf 14563860629) (lf 14563860629)) (node (lf 1499317) (lf 3522875) (lf 1499317) (lf 1499317)) (lf 58829040082955) (lf 123710025097375))) (node (node (node (lf 11208351879) (lf 16711983305) (lf 11208351879) (lf 11208351879)) (node (lf 55528894308389) (lf 2105473) (lf 55528894308389) (lf 55528894308389)) (node (lf 8254873627) (lf 3195235) (lf 8254873627) (lf 8254873627)) (lf 123709085573321)) (node (node (lf 9887797121270128132100) (lf 132507192090831) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 32438747504683) (lf 3482023) (lf 32438747504683) (lf 32438747504683)) (node (lf 106115691372703) (lf 3441023) (lf 106115691372703) (lf 106115691372703)) (lf 16577667287)) (node (node (lf 97316511015053) (lf 69827109511223) (lf 97316511015053) (lf 97316511015053)) (node (lf 11142328842320922066958) (lf 3227943) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1630279) (lf 53332555767885)) (node (node (lf 50031738740763) (lf 140204578660539) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416622757) (lf 3260741) (lf 12416622757) (lf 12416622757)) (lf 1053962173263995018) (lf 6510338137))) (node (node (node (lf 9740205152082650513412) (lf 8255299691) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1026915284316102788) (lf 70926889394241) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 68723570860077) (lf 3359083) (lf 68723570860077) (lf 68723570860077)) (lf 8855446076609906966728)) (node (node (lf 13758734477) (lf 8855513644349823500462) (lf 13758734477) (lf 13758734477)) (node (lf 129204227498123) (lf 3326217) (lf 129204227498123) (lf 129204227498123)) (node (lf 1581121) (lf 2064508) (lf 1581121) (lf 1581121)) (lf 66526963769417)) (node (node (lf 151736094466052) (lf 140204310323383) (lf 151736094466052) (lf 151736094466052)) (node (lf 8781505959783715651726) (lf 3391789) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1035941177416278150) (lf 139103053717709)) (node (node (lf 12684845205) (lf 68727329235005) (lf 12684845205) (lf 12684845205)) (node (lf 3691307031) (lf 3260747) (lf 3691307031) (lf 3691307031)) (lf 12249124504285601153036) (lf 1153045214430691536)))) (node (node (node (node (lf 4630618117) (lf 15369543845) (lf 4630618117) (lf 4630618117)) (node (lf 34636696870927) (lf 69827243663455) (lf 34636696870927) (lf 34636696870927)) (node (lf 66524279119913) (lf 3342675) (lf 66524279119913) (lf 66524279119913)) (lf 12322920488879339946054)) (node (node (lf 5033271307) (lf 68727060930661) (lf 5033271307) (lf 5033271307)) (node (lf 100617059360903) (lf 141304224555201) (lf 100617059360903) (lf 100617059360903)) (node (lf 12685058221) (lf 3252619) (lf 12685058221) (lf 12685058221)) (lf 7852433477)) (node (node (lf 81605370651179753903570950) (lf 141303419117745) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11068532865973856059428) (lf 3227925) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1153027620231119024) (lf 9150593986187843240136)) (node (node (lf 10256777044239291965446) (lf 16712130745) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132504104607913) (lf 3522869) (lf 132504104607913) (lf 132504104607913)) (lf 114912455598217) (lf 69825364418591))) (node (node (node (lf 2617319431) (lf 16577781959) (lf 2617319431) (lf 2617319431)) (node (lf 999903581552459918) (lf 141304358887647) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 136902151184553) (lf 3211615) (lf 136902151184553) (lf 136902151184553)) (lf 131405532717199)) (node (node (lf 13624500363) (lf 62129856897071) (lf 13624500363) (lf 13624500363)) (node (lf 11342766245) (lf 3252619) (lf 11342766245) (lf 11342766245)) (node (lf 69823216705583) (lf 3309947) (lf 69823216705583) (lf 69823216705583)) (lf 6376071255)) (node (node (lf 113810124955783) (lf 139104933028021) (lf 113810124955783) (lf 113810124955783)) (node (lf 34637770743847) (lf 3522847) (lf 34637770743847) (lf 34637770743847)) (lf 117111747322053) (lf 14832853147)) (node (node (lf 12416360585) (lf 69827243630651) (lf 12416360585) (lf 12416360585)) (node (lf 1482805) (lf 3211583) (lf 1482805) (lf 1482805)) (lf 12175328519691929477130) (lf 140202699612319))) (node (node (node (lf 13356032135) (lf 16712081577) (lf 13356032135) (lf 13356032135)) (node (lf 55528357404677) (lf 70927023841345) (lf 55528357404677) (lf 55528357404677)) (node (lf 12685107355) (lf 3342691) (lf 12685107355) (lf 12685107355)) (lf 123709085573265)) (node (node (lf 11610988683) (lf 132507192058031) (lf 11610988683) (lf 11610988683)) (node (lf 58827831877675) (lf 3547567) (lf 58827831877675) (lf 58827831877675)) (node (lf 140200686117023) (lf 1179664) (lf 140200686117023) (lf 140200686117023)) (lf 14967038103)) (node (node (lf 114910844559503) (lf 69826975162455) (lf 114910844559503) (lf 114910844559503)) (node (lf 97318524510351) (lf 3375401) (lf 97318524510351) (lf 97318524510351)) (lf 47833655336967) (lf 123709890977997)) (node (node (lf 1270064576834265098) (lf 1144052860663316666) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12685058197) (lf 3227975) (lf 12685058197) (lf 12685058197)) (lf 59928551710789) (lf 141302345490653))) (node (node (node (lf 11342520455) (lf 8255266859) (lf 11342520455) (lf 11342520455)) (node (lf 30239724216359) (lf 70926084087873) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570810925) (lf 3285391) (lf 68723570810925) (lf 68723570810925)) (lf 8855446076609772716176)) (node (node (lf 25839664226315) (lf 1974385) (lf 25839664226315) (lf 25839664226315)) (node (lf 1053944579064430763) (lf 3178765) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4362575929) (lf 123709622509769)) (node (node (lf 1220741) (lf 1144050110474928310) (lf 1220741) (lf 1220741)) (node (lf 106114751783085) (lf 3522861) (lf 106114751783085) (lf 106114751783085)) (lf 48933166964805) (lf 9298167940976811344076)) (node (node (lf 14832607387) (lf 114852675792889672658288700) (lf 14832607387) (lf 14832607387)) (node (lf 12416639143) (lf 3391821) (lf 12416639143) (lf 12416639143)) (lf 121509793849485) (lf 194620672491620))))) (node (node (node (node (node (lf 90119) (lf 1876069) (lf 90119) (lf 90119)) (node (lf 120956615032972) (lf 139104664395965) (lf 120956615032972) (lf 120956615032972)) (node (lf 16577454263) (lf 3359055) (lf 16577454263) (lf 16577454263)) (lf 990904631520952460)) (node (node (lf 110510650499205) (lf 16040943787) (lf 110510650499205) (lf 110510650499205)) (node (lf 56627600613383) (lf 141304358969585) (lf 56627600613383) (lf 56627600613383)) (node (lf 12953559227) (lf 3482023) (lf 12953559227) (lf 12953559227)) (lf 1761493)) (node (node (lf 25840603766799) (lf 202318730371182) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538124898341) (lf 3211535) (lf 33538124898341) (lf 33538124898341)) (lf 106115691389105) (lf 16711885015)) (node (node (lf 14295670933) (lf 66528305946681) (lf 14295670933) (lf 14295670933)) (node (lf 132503030849705) (lf 3506479) (lf 132503030849705) (lf 132503030849705)) (lf 12101460469257547055112) (lf 53332690001999))) (node (node (node (lf 11074084997) (lf 7986798663) (lf 11074084997) (lf 11074084997)) (node (lf 122606218076311) (lf 69826975096895) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115288719529) (lf 3424599) (lf 106115288719529) (lf 106115288719529)) (lf 114912858300615)) (node (node (lf 5033517067) (lf 62129722466349) (lf 5033517067) (lf 5033517067)) (node (lf 1035927981531652230) (lf 9482770506747171700960) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1564735) (lf 3408249) (lf 1564735) (lf 1564735)) (lf 14564368581)) (node (node (lf 113809185431691) (lf 68727597867061) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318390292621) (lf 3211543) (lf 97318390292621) (lf 97318390292621)) (lf 42336097181701) (lf 6241869851)) (node (node (lf 14429642887) (lf 17249018073) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320592) (lf 3178809) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7969930299079227113608) (lf 123710025195727))) (node (node (node (lf 4765048839) (lf 16175128745) (lf 4765048839) (lf 4765048839)) (node (lf 6510092305) (lf 140204578824383) (lf 6510092305) (lf 6510092305)) (node (lf 4228358203) (lf 3408225) (lf 4228358203) (lf 4228358203)) (lf 8781650092566125297806)) (node (node (lf 42334217674763) (lf 69826438324271) (lf 42334217674763) (lf 42334217674763)) (node (lf 97318121808009) (lf 3326211) (lf 97318121808009) (lf 97318121808009)) (node (lf 69823216607263) (lf 3441021) (lf 69823216607263) (lf 69823216607263)) (lf 7986733143)) (node (node (lf 7600842263877932630150) (lf 1135043461982748884) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 61026049810447) (lf 3326241) (lf 61026049810447) (lf 61026049810447)) (lf 125908377247941) (lf 14698504347)) (node (node (lf 118759605059732) (lf 140204713140443) (lf 118759605059732) (lf 118759605059732)) (node (lf 4094074917) (lf 3440961) (lf 4094074917) (lf 4094074917)) (lf 129207314784459) (lf 9371954918371161194702))) (node (node (node (lf 40134925950983) (lf 1080990369708572840) (lf 40134925950983) (lf 40134925950983)) (node (lf 125905692598437) (lf 70927023743041) (lf 125905692598437) (lf 125905692598437)) (node (lf 12550758555) (lf 3539301) (lf 12550758555) (lf 12550758555)) (lf 132506252353741)) (node (node (lf 112709673787525) (lf 140203773485231) (lf 112709673787525) (lf 112709673787525)) (node (lf 10994520702001000833034) (lf 3457287) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 140200551833775) (lf 1572928) (lf 140200551833775) (lf 140200551833775)) (lf 1777753)) (node (node (lf 792713258540826760) (lf 13798732086115580952630) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 131403519221903) (lf 3522857) (lf 131403519221903) (lf 131403519221903)) (lf 12027736550504451858438) (lf 16980353243)) (node (node (lf 14698111115) (lf 68727732084829) (lf 14698111115) (lf 14698111115)) (node (lf 9002857885867424645268) (lf 3408201) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 59929625468997) (lf 141302345474265)))) (node (node (node (node (lf 1138823) (lf 6778560549) (lf 1138823) (lf 1138823)) (node (lf 120958896734348) (lf 1153060609606779068) (lf 120958896734348) (lf 120958896734348)) (node (lf 9076653869361651826838) (lf 3490127) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61028197556295)) (node (node (lf 13490069641) (lf 1126030764498567338) (lf 13490069641) (lf 13490069641)) (node (lf 10846928735012546469894) (lf 141304358904001) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 16980091067) (lf 3195253) (lf 16980091067) (lf 16980091067)) (lf 1744981)) (node (node (lf 43432789794827) (lf 16175194289) (lf 43432789794827) (lf 43432789794827)) (node (lf 59927477723179) (lf 3408145) (lf 59927477723179) (lf 59927477723179)) (lf 141300197728441) (lf 136903762026697)) (node (node (lf 117110136283269) (lf 13872528070710259286072) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751766697) (lf 3227955) (lf 106114751766697) (lf 106114751766697)) (lf 13490512069) (lf 53332689936415))) (node (node (node (lf 13221601413) (lf 1958119) (lf 13221601413) (lf 13221601413)) (node (lf 105014031999119) (lf 115457138711704186634616894) (lf 105014031999119) (lf 105014031999119)) (node (lf 16711622839) (lf 3293529) (lf 16711622839) (lf 16711622839)) (lf 131406606508239)) (node (node (lf 11476770955) (lf 68726792233005) (lf 11476770955) (lf 11476770955)) (node (lf 31338833174537) (lf 9482770504547611443392) (lf 31338833174537) (lf 31338833174537)) (node (lf 35738356211759) (lf 3506553) (lf 35738356211759) (lf 35738356211759)) (lf 16443482325)) (node (node (lf 96217938927759) (lf 68727329300565) (lf 96217938927759) (lf 96217938927759)) (node (lf 6936768500368374268044) (lf 3326231) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 55531042086981) (lf 8255135819)) (node (node (lf 963870386419851398) (lf 69827377979499) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 483381) (lf 3359035) (lf 483381) (lf 483381)) (lf 43435877294091) (lf 140202833862871))) (node (node (node (lf 11208302727) (lf 16712081637) (lf 11208302727) (lf 11208302727)) (node (lf 24741763391493) (lf 9445881521099197104318) (lf 24741763391493) (lf 24741763391493)) (node (lf 4228341787) (lf 3514795) (lf 4228341787) (lf 4228341787)) (lf 123709085573325)) (node (node (lf 42334217674757) (lf 61029808201775) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879653513) (lf 3424517) (lf 11879653513) (lf 11879653513)) (node (lf 106115691405471) (lf 3359103) (lf 106115691405471) (lf 106115691405471)) (lf 103367511432038939215052822)) (node (node (lf 1140973577) (lf 2023543) (lf 1140973577) (lf 1140973577)) (node (lf 61027123585039) (lf 3309861) (lf 61027123585039) (lf 61027123585039)) (lf 1026932878649892996) (lf 53332555817037)) (node (node (lf 1269787) (lf 139105067032763) (lf 1269787) (lf 1269787)) (node (lf 7852171285) (lf 3547567) (lf 7852171285) (lf 7852171285)) (lf 120410416439435) (lf 9371950412022486253726))) (node (node (node (lf 40134926016521) (lf 1925227) (lf 40134926016521) (lf 40134926016521)) (node (lf 125906229502117) (lf 70926889590849) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548349) (lf 3457383) (lf 1548349) (lf 1548349)) (lf 123709085524113)) (node (node (lf 11610988677) (lf 131407143362735) (lf 11610988677) (lf 11610988677)) (node (lf 96218878664843) (lf 3211529) (lf 96218878664843) (lf 96218878664843)) (node (lf 9371810785588751483038) (lf 1835104) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332287332425)) (node (node (lf 936845489248239752) (lf 136905775440055) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7010555477762724118670) (lf 3309867) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 113812943986823) (lf 139103322218701)) (node (node (lf 120409073901723) (lf 68727731888189) (lf 120409073901723) (lf 120409073901723)) (node (lf 7986421815) (lf 3539273) (lf 7986421815) (lf 7986421815)) (lf 12249124504285601153092) (lf 1153045214564942040)))) (node (node (node (node (lf 4630585349) (lf 1876133) (lf 4630585349) (lf 4630585349)) (node (lf 4228112399) (lf 69827243729007) (lf 4228112399) (lf 4228112399)) (node (lf 66524279136297) (lf 3227987) (lf 66524279136297) (lf 66524279136297)) (lf 61029271330887)) (node (node (lf 1006739467) (lf 68726792478797) (lf 1006739467) (lf 1006739467)) (node (lf 96218610196615) (lf 141304224751809) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559213) (lf 3342709) (lf 12953559213) (lf 12953559213)) (lf 5973385237)) (node (node (lf 43433863536647) (lf 17248952529) (lf 43433863536647) (lf 43433863536647)) (node (lf 59926403915789) (lf 3522833) (lf 59926403915789) (lf 59926403915789)) (lf 9445602264933595545776) (lf 15101272265)) (node (node (lf 1252047977422446598) (lf 141303956299993) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 132504104607917) (lf 3391797) (lf 132504104607917) (lf 132504104607917)) (lf 14564270279) (lf 69825364451359))) (node (node (node (lf 7231862348606289805445) (lf 16577847527) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 141304358985951) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416622761) (lf 3473755) (lf 12416622761) (lf 12416622761)) (lf 113813078204559)) (node (node (lf 13624270987) (lf 62129856929839) (lf 13624270987) (lf 13624270987)) (node (lf 1333088032240467976) (lf 3195139) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 69823350956079) (lf 3219847) (lf 69823350956079) (lf 69823350956079)) (lf 16443416725)) (node (node (lf 113810124955787) (lf 13724936101521842143284) (lf 113810124955787) (lf 113810124955787)) (node (lf 846771849111306380) (lf 3293467) (lf 846771849111306380) (lf 846771849111306380)) (lf 11953868503918762827780) (lf 14967087323)) (node (node (lf 12416376969) (lf 68727732002875) (lf 12416376969) (lf 12416376969)) (node (lf 1532085) (lf 3178813) (lf 1532085) (lf 1532085)) (lf 58829979639883) (lf 140202833862815))) (node (node (node (lf 13355835527) (lf 16711983273) (lf 13355835527) (lf 13355835527)) (node (lf 55528088969221) (lf 70927023841401) (lf 55528088969221) (lf 55528088969221)) (node (lf 94905178124558541550600218) (lf 3228003) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132505178595529)) (node (node (lf 9731940491) (lf 132507192090799) (lf 9731940491) (lf 9731940491)) (node (lf 25841543503883) (lf 3490053) (lf 25841543503883) (lf 25841543503883)) (node (lf 140200686117047) (lf 3473791) (lf 140200686117047) (lf 140200686117047)) (lf 14564384919)) (node (node (lf 114908697059469) (lf 66528440279127) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142328850567594852366) (lf 3260711) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 47834058006599) (lf 68725987057749)) (node (node (lf 1270046982769172490) (lf 138004481663163) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 12416622741) (lf 3293509) (lf 12416622741) (lf 12416622741)) (lf 1053962173398212746) (lf 6510321753))) (node (node (node (lf 9731907719) (lf 7449960523) (lf 9731907719) (lf 9731907719)) (node (lf 1026919682362613892) (lf 70926621089889) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 35738221977645) (lf 3391851) (lf 35738221977645) (lf 35738221977645)) (lf 8855378520966094717072)) (node (node (lf 7527046280383705464964) (lf 9372026984762365821102) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816082649227) (lf 3391755) (lf 102816082649227) (lf 102816082649227)) (node (lf 35738356260921) (lf 2080894) (lf 35738356260921) (lf 35738356260921)) (lf 12691792317210438565960)) (node (node (lf 151738241949700) (lf 140204310192311) (lf 151738241949700) (lf 151738241949700)) (node (lf 8781505959783715618958) (lf 3440941) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1035945575462789254) (lf 14832804045)) (node (node (lf 14832328853) (lf 68726792364093) (lf 14832328853) (lf 14832328853)) (node (lf 7986405415) (lf 3293515) (lf 7986405415) (lf 7986405415)) (lf 12249124504285601103884) (lf 843877)))) (node (node (node (node (lf 4630814725) (lf 1892455) (lf 4630814725) (lf 4630814725)) (node (lf 34636696838159) (lf 69827243663423) (lf 34636696838159) (lf 34636696838159)) (node (lf 66524816023593) (lf 3375445) (lf 66524816023593) (lf 66524816023593)) (lf 12322848423038629232654)) (node (node (lf 2885804043) (lf 62129722662989) (lf 2885804043) (lf 2885804043)) (node (lf 127005875364007) (lf 141303956250849) (lf 127005875364007) (lf 127005875364007)) (node (lf 139100905971885) (lf 3277175) (lf 139100905971885) (lf 139100905971885)) (lf 5704818709)) (node (node (lf 81605370723237347941498886) (lf 1153054011731607728) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11068532857727317475340) (lf 3277077) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1153027620096901296) (lf 1794139)) (node (node (lf 10671546503) (lf 17249018101) (lf 10671546503) (lf 10671546503)) (node (lf 132503030800529) (lf 3359031) (lf 132503030800529) (lf 132503030800529)) (lf 14564270277) (lf 69825364353055))) (node (node (node (lf 4764803079) (lf 16577781927) (lf 4764803079) (lf 4764803079)) (node (lf 999903581552427150) (lf 140204578889967) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 16711688377) (lf 3244383) (lf 16711688377) (lf 16711688377)) (lf 122609439662223)) (node (node (lf 7453250302387237781643) (lf 69826572574799) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716705222823) (lf 3260675) (lf 101716705222823) (lf 101716705222823)) (node (lf 69823216705567) (lf 3342715) (lf 69823216705567) (lf 69823216705567)) (lf 5973401671)) (node (node (lf 113811198697607) (lf 136905641074869) (lf 113811198697607) (lf 113811198697607)) (node (lf 25841409253391) (lf 3211553) (lf 25841409253391) (lf 25841409253391)) (lf 125907840344261) (lf 14967070923)) (node (node (lf 14563844233) (lf 69827243499579) (lf 14563844233) (lf 14563844233)) (node (lf 4094107701) (lf 3244351) (lf 4094107701) (lf 4094107701)) (lf 12175328519692063694858) (lf 140202699579599))) (node (node (node (lf 7305658333200028598407) (lf 16174882985) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10773348927599102173188) (lf 70927023808625) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16845873339) (lf 3375461) (lf 16845873339) (lf 16845873339)) (lf 132505178595473)) (node (node (lf 13758472331) (lf 140203907735759) (lf 13758472331) (lf 13758472331)) (node (lf 58826892337163) (lf 3358983) (lf 58826892337163) (lf 58826892337163)) (node (lf 105015911243935) (lf 1294366) (lf 105015911243935) (lf 105015911243935)) (lf 16577650887)) (node (node (lf 97316510998665) (lf 69826975162423) (lf 97316510998665) (lf 97316510998665)) (node (lf 105015240155303) (lf 3408169) (lf 105015240155303) (lf 105015240155303)) (lf 56629748359175) (lf 139103322218715)) (node (node (lf 10671579275) (lf 1135045110511911098) (lf 10671579275) (lf 10671579275)) (node (lf 16443220149) (lf 3260743) (lf 16443220149) (lf 16443220149)) (lf 42336231399437) (lf 123710025179345))) (node (node (node (lf 13490004103) (lf 7181262891) (lf 13490004103) (lf 13490004103)) (node (lf 25841275035655) (lf 141304359002361) (lf 25841275035655) (lf 25841275035655)) (node (lf 11658630518499585720364) (lf 3375473) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 712789)) (node (node (lf 43431850270731) (lf 1657395039200723052) (lf 43431850270731) (lf 43431850270731)) (node (lf 1053937981860438154) (lf 3244301) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8657575997) (lf 136904298930391)) (node (node (lf 1482901) (lf 2039929) (lf 1482901) (lf 1482901)) (node (lf 97318524526737) (lf 3359023) (lf 97318524526737) (lf 97318524526737)) (lf 40136939708425) (lf 1826911)) (node (node (lf 12684796045) (lf 114852675792889672121417788) (lf 12684796045) (lf 12684796045)) (node (lf 12416639127) (lf 3440973) (lf 12416639127) (lf 12416639127)) (lf 990906280989769924) (lf 1892581))))) (node (node (node (node (node (lf 141837671120900) (lf 7852630117) (lf 141837671120900) (lf 141837671120900)) (node (lf 120958896783508) (lf 1153060609606975708) (lf 120958896783508) (lf 120958896783508)) (node (lf 12282290327) (lf 3408207) (lf 12282290327) (lf 12282290327)) (lf 990906280989720716)) (node (node (lf 11342520453) (lf 16846250187) (lf 11342520453) (lf 11342520453)) (node (lf 30239724199943) (lf 141304358969569) (lf 30239724199943) (lf 30239724199943)) (node (lf 139101174472891) (lf 3506545) (lf 139101174472891) (lf 139101174472891)) (lf 1794261)) (node (node (lf 43432789811215) (lf 202318730371180) (lf 43432789811215) (lf 43432789811215)) (node (lf 24741897609229) (lf 3244303) (lf 24741897609229) (lf 24741897609229)) (lf 141300197744825) (lf 123709622493385)) (node (node (lf 12147925125) (lf 13872528070710259515480) (lf 12147925125) (lf 12147925125)) (node (lf 106114751783057) (lf 3522863) (lf 106114751783057) (lf 106114751783057)) (lf 1477220814650114056) (lf 69825498701911))) (node (node (node (lf 13221568645) (lf 7986798631) (lf 13221568645) (lf 13221568645)) (node (lf 105014032031887) (lf 69826438225983) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953526455) (lf 3473751) (lf 12953526455) (lf 12953526455)) (lf 131405666967755)) (node (node (lf 80396297311661228071944203) (lf 68726792429645) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1384489) (lf 9482770506747171700928) (lf 1384489) (lf 1384489)) (node (lf 35738356244527) (lf 3424633) (lf 35738356244527) (lf 35738356244527)) (lf 16443449557)) (node (node (lf 87420906365063) (lf 66528306045013) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915460059301) (lf 3227927) (lf 103915460059301) (lf 103915460059301)) (lf 55531042054213) (lf 6376087627)) (node (node (lf 14429905047) (lf 17249018041) (lf 14429905047) (lf 14429905047)) (node (lf 8855301943827497287824) (lf 3211577) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 140202833862875))) (node (node (node (lf 79187223900077411688054791) (lf 16711999689) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 158336117096464) (lf 9445881521099734106334) (lf 158336117096464) (lf 158336117096464)) (node (lf 4094124075) (lf 3440993) (lf 4094124075) (lf 4094124075)) (lf 8781650092566125265038)) (node (node (lf 24740152582149) (lf 61030076637231) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879653541) (lf 3350935) (lf 11879653541) (lf 11879653541)) (node (lf 96114251527134608856891422) (lf 3473789) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (lf 6376054807)) (node (node (lf 7600842271574514024582) (lf 1135043461982748852) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34637770711055) (lf 3178789) (lf 34637770711055) (lf 34637770711055)) (lf 117111747289221) (lf 16846119067)) (node (node (lf 972878684649324680) (lf 140204713140411) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7852236853) (lf 3473729) (lf 7852236853) (lf 7852236853)) (lf 120410282221707) (lf 9371954918371161194654))) (node (node (node (lf 22541129293829) (lf 1117019166727536808) (lf 22541129293829) (lf 22541129293829)) (node (lf 99517145063557) (lf 70927023611969) (lf 99517145063557) (lf 99517145063557)) (node (lf 16845856939) (lf 3359079) (lf 16845856939) (lf 16845856939)) (lf 123709085556881)) (node (node (lf 11611021453) (lf 131407411798191) (lf 11611021453) (lf 11611021453)) (node (lf 10994736881380184383498) (lf 3490055) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 140200551833759) (lf 1638472) (lf 140200551833759) (lf 140200551833759)) (lf 53332287348809)) (node (node (lf 936828446616682632) (lf 140204444672231) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 96218744414351) (lf 3195179) (lf 96218744414351) (lf 96218744414351)) (lf 12027736550504854511622) (lf 123709890928845)) (node (node (lf 14698373275) (lf 68727732084797) (lf 14698373275) (lf 14698373275)) (node (lf 1499191) (lf 3424585) (lf 1499191) (lf 1499191)) (lf 51132458639373) (lf 141302345474257)))) (node (node (node (node (lf 9262121092) (lf 13134604257418382180388) (lf 9262121092) (lf 9262121092)) (node (lf 1302559) (lf 1139548161054572732) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 3539279) (lf 1515577) (lf 1515577)) (lf 43435743043599)) (node (node (lf 13490266249) (lf 68727060930667) (lf 13490266249) (lf 13490266249)) (node (lf 10847144912192706764806) (lf 141304358772929) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 106115557138605) (lf 3228021) (lf 106115557138605) (lf 106115557138605)) (lf 6241853525)) (node (node (lf 43433863536651) (lf 141303419363537) (lf 43433863536651) (lf 43433863536651)) (node (lf 59926403964941) (lf 3440913) (lf 59926403964941) (lf 59926403964941)) (lf 141300197728433) (lf 14564368585)) (node (node (lf 1237015) (lf 13872528070710125068344) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 3277107) (lf 97318390276241) (lf 97318390276241)) (lf 110514274869385) (lf 69825498701855))) (node (node (node (lf 11074183301) (lf 2023655) (lf 11074183301) (lf 11074183301)) (node (lf 122606218043535) (lf 115457138711704186097745982) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115288703145) (lf 3342681) (lf 106115288703145) (lf 106115288703145)) (lf 122609573945487)) (node (node (lf 13624254603) (lf 1957999) (lf 13624254603) (lf 13624254603)) (node (lf 31338833158153) (lf 9482761497348356702400) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356211743) (lf 3539321) (lf 35738356211743) (lf 35738356211743)) (lf 14832803989)) (node (node (lf 113810124972175) (lf 68727329300533) (lf 113810124972175) (lf 113810124972175)) (node (lf 846773498580123812) (lf 3162395) (lf 846773498580123812) (lf 846773498580123812)) (lf 46734412128261) (lf 6107521051)) (node (node (lf 10134659209) (lf 69827377979483) (lf 10134659209) (lf 10134659209)) (node (lf 483383) (lf 3391803) (lf 483383) (lf 483383)) (lf 58829979623499) (lf 123710025162911))) (node (node (node (lf 13355786375) (lf 16175112393) (lf 13355786375) (lf 13355786375)) (node (lf 55528357437477) (lf 9445881518900173848766) (lf 55528357437477) (lf 55528357437477)) (node (lf 3959775259) (lf 3539297) (lf 3959775259) (lf 3959775259)) (lf 132505178595533)) (node (node (lf 9887652990688889487364) (lf 69826438094895) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200686117051) (lf 3383707) (lf 140200686117051) (lf 140200686117051)) (lf 14967054551)) (node (node (lf 1140957193) (lf 69827109511271) (lf 1140957193) (lf 1140957193)) (node (lf 11142112669538808283150) (lf 3326245) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1026937276696404100) (lf 68725987057755)) (node (node (lf 32437673615371) (lf 140204578791643) (lf 32437673615371) (lf 32437673615371)) (node (lf 93091568025198314593222676) (lf 3178821) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 129206509461643) (lf 1843297))) (node (node (node (lf 9740061023700435124228) (lf 8255283307) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125905692565637) (lf 70926889525345) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738222026797) (lf 3506535) (lf 35738222026797) (lf 35738222026797)) (lf 132505178546321)) (node (node (lf 13758472325) (lf 140203773255855) (lf 13758472325) (lf 13758472325)) (node (lf 129204361732267) (lf 3260681) (lf 129204361732267) (lf 129204361732267)) (node (lf 9371810785588483047582) (lf 1966192) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 66526963769429)) (node (node (lf 1220629) (lf 136905775308983) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 3326251) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118210990497927) (lf 15101305037)) (node (node (lf 981886983952621706) (lf 68727329366109) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228309031) (lf 3195211) (lf 4228309031) (lf 4228309031)) (lf 12249052438445024641036) (lf 1153045214564942032)))) (node (node (node (node (lf 1409392645) (lf 16443547845) (lf 1409392645) (lf 1409392645)) (node (lf 6375596047) (lf 69827243728991) (lf 6375596047) (lf 6375596047)) (node (lf 35737953542185) (lf 3277139) (lf 35737953542185) (lf 35737953542185)) (lf 52232104501263)) (node (node (lf 1812045835) (lf 68726792478765) (lf 1812045835) (lf 1812045835)) (node (lf 127005338443943) (lf 141304224686305) (lf 127005338443943) (lf 127005338443943)) (node (lf 139101174472877) (lf 3162487) (lf 139101174472877) (lf 139101174472877)) (lf 6241820741)) (node (node (lf 43433863667727) (lf 17248952497) (lf 43433863667727) (lf 43433863667727)) (node (lf 59927477723149) (lf 3178773) (lf 59927477723149) (lf 59927477723149)) (lf 1153027620231151800) (lf 16711950553)) (node (node (lf 1252047979033116695) (lf 141303956299961) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 132503030833297) (lf 3424565) (lf 132503030833297) (lf 132503030833297)) (lf 13490512009) (lf 69825364418639))) (node (node (node (lf 1105927) (lf 16040911047) (lf 1105927) (lf 1105927)) (node (lf 999886538786652302) (lf 141304358985919) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 16711622837) (lf 3490139) (lf 16711622837) (lf 16711622837)) (lf 131406606491851)) (node (node (lf 11476885643) (lf 69826572574823) (lf 11476885643) (lf 11476885643)) (node (lf 1333096278779019272) (lf 3219847) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 69823350956063) (lf 3244411) (lf 69823350956063) (lf 69823350956063)) (lf 9003002018649834291348)) (node (node (lf 113811198697611) (lf 139104933028069) (lf 113811198697611) (lf 113811198697611)) (node (lf 846773498580074636) (lf 3326235) (lf 846773498580074636) (lf 846773498580074636)) (lf 11953940565910847266820) (lf 14832853195)) (node (node (lf 14563860617) (lf 68727731871803) (lf 14563860617) (lf 14563860617)) (node (lf 1532087) (lf 3244349) (lf 1532087) (lf 1532087)) (lf 50033081278475) (lf 140202699612367))) (node (node (node (lf 11208417415) (lf 15369576617) (lf 11208417415) (lf 11208417415)) (node (lf 29140078338053) (lf 70927023841393) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819341499) (lf 3260771) (lf 12819341499) (lf 12819341499)) (lf 114912858284177)) (node (node (lf 95117487743115) (lf 140203907735783) (lf 95117487743115) (lf 95117487743115)) (node (lf 58827026571307) (lf 3514795) (lf 58827026571307) (lf 58827026571307)) (node (lf 106115691307167) (lf 3506559) (lf 106115691307167) (lf 106115691307167)) (lf 14967038151)) (node (node (lf 97316511015049) (lf 66528440279095) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142328850567594819598) (lf 3309863) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 56630151028807) (lf 68725987057741)) (node (node (lf 1270064574955216906) (lf 1144052860663447770) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 16443187381) (lf 3342661) (lf 16443187381) (lf 16443187381)) (lf 1679437) (lf 12987084341976450695256))) (node (node (node (lf 92918464454791) (lf 7449960491) (lf 92918464454791) (lf 92918464454791)) (node (lf 1026919682631049348) (lf 70926621089857) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 68723839311925) (lf 3457387) (lf 68723839311925) (lf 68723839311925)) (lf 8855446076609906966672)) (node (node (lf 1171471) (lf 9372026984762097385646) (lf 1171471) (lf 1171471)) (node (lf 129205167055019) (lf 3490059) (lf 129205167055019) (lf 129205167055019)) (lf 4362592317) (lf 12691900407449987498068)) (node (node (lf 151738242203669) (lf 1144050661371723990) (lf 151738242203669) (lf 151738242203669)) (node (lf 8781505959233624260750) (lf 3457325) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1035945575865442438) (lf 16980353237)) (node (node (lf 12684845197) (lf 114852675792889672658419804) (lf 12684845197) (lf 12684845197)) (node (lf 93696104730989123407757334) (lf 3342667) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 121509793849541) (lf 876645)))) (node (node (node (node (lf 78582687194285503361908741) (lf 7986864231) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 86441664369572064459407374) (lf 69827243532351) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11511056563710617616424) (lf 3391829) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 12322920480632667160590)) (node (node (lf 5033287691) (lf 62129722662957) (lf 5033287691) (lf 5033287691)) (node (lf 1035927981531660455) (lf 141303956250817) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16980091061) (lf 3309943) (lf 16980091061) (lf 16980091061)) (lf 7852433429)) (node (node (lf 81605370723245044522893318) (lf 2007157) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11068532865973856059404) (lf 3293461) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1613893) (lf 6376104027)) (node (node (lf 12282224791) (lf 141303956283609) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607889) (lf 3424567) (lf 132504104607889) (lf 132504104607889)) (lf 13490495625) (lf 105784551419033653416149022))) (node (node (node (lf 2617368583) (lf 15503777959) (lf 2617368583) (lf 2617368583)) (node (lf 4362330129) (lf 140204578889951) (lf 4362330129) (lf 4362330129)) (node (lf 16711622825) (lf 3293535) (lf 16711622825) (lf 16711622825)) (lf 8781650092566125297862)) (node (node (lf 1155085) (lf 69826572574767) (lf 1155085) (lf 1155085)) (node (lf 97318121824393) (lf 3285391) (lf 97318121824393) (lf 97318121824393)) (node (lf 34638307647519) (lf 3375485) (lf 34638307647519) (lf 34638307647519)) (lf 7986683991)) (node (node (lf 113811198828687) (lf 139104664461525) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026049810471) (lf 3244321) (lf 61026049810471) (lf 61026049810471)) (lf 112713432342661) (lf 16846151899)) (node (node (lf 14564139157) (lf 13946297033705294348346) (lf 14564139157) (lf 14564139157)) (node (lf 3825639461) (lf 3350935) (lf 3825639461) (lf 3825639461)) (lf 120410416455883) (lf 122609976598687))) (node (node (node (lf 1122313) (lf 16711753897) (lf 1122313) (lf 1122313)) (node (lf 10773348927599370608644) (lf 70927023808609) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12819325099) (lf 3391845) (lf 12819325099) (lf 12819325099)) (lf 123709085556937)) (node (node (lf 112711552835723) (lf 140203907735727) (lf 112711552835723) (lf 112711552835723)) (node (lf 32438747488267) (lf 3383707) (lf 32438747488267) (lf 32438747488267)) (node (lf 140200551866543) (lf 1376296) (lf 140200551866543) (lf 140200551866543)) (lf 14430036119)) (node (node (lf 114908697043081) (lf 69826975031351) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524477583) (lf 3424553) (lf 97318524477583) (lf 97318524477583)) (lf 56630687948871) (lf 15101305051)) (node (node (lf 12550660251) (lf 1144052309766652090) (lf 12550660251) (lf 12550660251)) (node (lf 12148056213) (lf 3293511) (lf 12148056213) (lf 12148056213)) (lf 59929625469003) (lf 141302345490649))) (node (node (node (lf 110512261111943) (lf 109412288176133265261412394) (lf 110512261111943) (lf 110512261111943)) (node (lf 56628003282983) (lf 141304359002353) (lf 56628003282983) (lf 56628003282983)) (node (lf 11658900736126696767540) (lf 3408241) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 745557)) (node (node (lf 17043571204103) (lf 1657395039200723052) (lf 17043571204103) (lf 17043571204103)) (node (lf 1053944578930204810) (lf 3260685) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 11806492703664705601592) (lf 15101272279)) (node (node (lf 1745045) (lf 66528440393817) (lf 1745045) (lf 1745045)) (node (lf 132503030849709) (lf 3408175) (lf 132503030849709) (lf 132503030849709)) (lf 48933166964745) (lf 53332690034767)) (node (node (lf 14832279693) (lf 114852675792886373586534460) (lf 14832279693) (lf 14832279693)) (node (lf 16577405111) (lf 3457357) (lf 16577405111) (lf 16577405111)) (lf 8117504253868195217548) (lf 1925349))))))
set_option maxRecDepth 524288 in
private def p700469 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x33345e18c4518fe2ddc5ff800f19ce337c09087d70bda0c6c27f89070de615ec1548cef19e2011c0e98a8519ea08465168a2f103e258a0e9c03713522104426857512f60a8c40188d103a608c43e18ceb022a338c1c5837483a708ec2748ce3022a33ac32e864682f305bc05f81cd040611b4102874b012e005c3af876f0ed61a2c674817919e229b40e983ad077610644928d9b042233743d78d99159633044ff88ad19c212246d54d9982de02fc0e682050ed61d7c3458cdd0f5e080c2368bc309fe068425282388423025c108823f019e22b44ff84ff1982330c5e141d3802e36640e9801702e605bc05f81cd040a1dac3af868b19ba1ebc0bc8cf114da1dbc674820308da1d2c04b8b1715662cbc0ea844308a636845e18acb198227f44568ce1093636ae1dc81ab0dfe08e46d4c3f90389368604b8b1715662cbc0ea844d19ba05bc05f81cd040a1dac3af868b040611b427f86ff0342367620781c483a705e46788a6d02de02fc0e682050ed61d7c34586b90ede33a44f084f3040611b43a58097002e084411f817319b6033c37f8b17060622b45598b2f171230440e981db0d06110c22986950d3a128c4fe83d11982072c565805f011a2f942c58ce683a729b439881d313fa0ec466084131596364e5e184fe82f305bc05f81cd040a1dbc674876b0ebe1a2c10187091b2605e452d8a7119ea33bc3d687f10ce2336c11f80cb19ba33840d0849b091208e40e28d9587f20ee20bccd95002e05e46cccafd15762c6e58d817282f336645598b89165e36546c9816f017e0734102875f0e1225f43b5868b13c2080c236874b002e367433f873102f22c7c5618c93100e33045658bc31b42084411f81d319b60ec427f8da7881e10440e58da58116337a403c9fb13fa201c4994da19b2605bc05f81cd040a1d7c384876b0d1633743d787f11b322acc597809713c23674397872b002e2ac4003876f19d2301c6d08cef0ce219643358cdb19d6339c0a58da38ab218726d0cc7f1b3f22844834d9d89e605bc05f81cd0406025c00b81d703b608fc22180cf0606128c1e883dd038a1b844d44d999b2a005c6cc4d959b2605bc05f81cd040a1d7c384876b0d1627842798203012e005c1d683bb1b3636746ca830314b6128c67a845d08ae35ea6cdcafb15fa2acc55d8b2f1636076c33f81749b2b365467783cd07820eec6c9816f017e0734102875f0e121dbc674876b0d16080c236874b1b3a032c4568cdb13fe19c466087f115961ebc5e18d9b19b936760b780bf039a080c04b801719c2033c244823f077233740d5842d038936561e6816f017e0734102876f19d2080c236874b14e222844ff8cc115962f0c6ca4d9b842213fa57fcabf15fd36561e0816f017e0734102876b0ebe1a2c101846d09fe12941088cdd0f5e36526c9c97d02de02fc0e682050ed61d7c34586b90ede33a4101846d0e96025c00b8a53153a2a1c3ed8cef19ea22846c88cbf19822b7c5658ccd1786364c1e0816f017e0734101846d09fe129425b8d9799ba36560d082389b27025c00b8d93075e12ac4d88d970cfe36545598d99962e05ca6cacb2f192e075c1098d949b2f05e458b8ab31822325c341872b1b2b28bc51688b712c5364e0b780bf039a080c236801702e6025c58b8ab3165e2e240ed81d507621cac4d784b7145a0fb427f4d9193fa27fc4d889af079a1a7c0ed8179165e32cc58b4d8f935220b440888029b1b29945388cf519e61eb46be4d8b8ed61a2a6c4c5190a3a133426984330771361e6c387f10fde1d743844d878f521ebc3848d7d0fe5361607180e519c222946744d838f6223bc098865b0c8d0cb61968ce09abf22bc45e8d5f06e535de4b5896912ce0ee43458d77100535d6505893b1aea35ae26f8d6a9b031eb46b04d7f9a06175405d83769ae727146b94d7d8ed21d743454d7b8f5a25a45254d75926e35d447589691491344e33687711a2535e63d888ef149935de1ed88130d6d35d649c89370d1623ac6b9c7a7149935c624f848d077135be47289c3149135b638487dd138a292a384c6fd0e1135ae27283b89ad324dc5084d6783ca08126b2c5250a42348e0038d230d05358e41885749ac325a43714d5f826233aa6aec7ef0fe61b3c3d387098e121a2a6adc1290246003a6acc2df02160d526abc85d19bd355641686030c0e220c40988029aa7352c66f4d51873a211448e88d11a9f21444014d4d90a6211c40148eb91ca23ac4014d4b90b633c26a4c921131d351e6428b769a8b27fc4c78d419a8233026a1cc87120935066618ca49a7f00d400744d989b2338a5fdccc317f534f61a982ab063934ee42788029a7326c44fe4d37923a33ba69accef11be2472699c843100534c6168831e9a5f31643fd4d2d85a60d5242fc85f19cd34ae3ad868a9a53201c40583209a4f2d34692c00715862b02691cc17157b31ec55e4d21948e33d268fc425085e0ee268eccc31889346e46a8ce29a3329dc4c74d178df61c1c3454d158d3224d2689c71315261fca688c5c10c05343e20581a112f1343635a83e31291342e3798986852f337c14b8ce29a13170c0074d078de6160a312c6050c4a181a682ccdf19c2099419b4d03816a1752680c6070c52181267fc335066e0d6c1804cfd8c7e191c05a85d299f722944834cf9931e261c1f6896499ef162c2c1803d0acd) (ReplayFast.packedGroup 6 0xec42118e3301ee04b4097815919c633ac0e582d31c261b9434a8b7d0f0a2b7c62187d69c6733c458f8ac319262c5c5598cf519ba08ec2748ce305a61a5433e8e3716fa2b7c5b88cbf1c6538de13e80371c260d4408a88af19d6291c32b864912ce15d234acc3918221a0c34a869f13fe32fc6608adf15962df46228e130fae04543d14e35806e33c427c874b081e1a3435186ad1352072c6d38967011a022c0b181590762108c1518ce71c6e38d4721c9fd08aa32fc6678bac9c6f0b441698ce309d20db234ec03719e6338445685d719ca13e4236874b0782103c676816f1c6e1dec38e87350e7238ec34e83eb0822337c045839d070607040b38cef19c608b407b8a4d115e39061ab89031c7f2df46678c7c8d3b33844568cf119ca13e423683c10762108c34e86831c7e2b2c5b98cc113fa27fc228893310160c6a71fcb7f17ca38fc0b3808d19ce1b9c71ec55b0b111a7615380371c76338445686950d3e1a744ff8cbf19822b7c5658b7d17ca38f471fc0f7025a338c1698e129c7b08ec2748ddf074138ee0b4816d1c73048455d4e37806e22b427c874b081e1a3435181cb1b4e020404683b10846003c673812102d238742288e35936e1a0c373855b0b122f945658b73198238ce18d89ff1c63093c4994e1d915a27f465f8cc115be2b2c5d68c7f08aa241c1698e1d19dd38be1c3839f19c633bc716c8bf11fd38ae38484291b85387e70889751c3d36de2698db69c533724670444d90821132713c45d08ae2922688cd1119d5353e677891d19c6353c66f4b3598822cd2712cac71929388e3358ce69c43115c1dc4d9587a2115c6ca4e1f8f5a292c22e8dc69b3336641ee89a89c3b0e2c6714e1b95be2c2a70ccc9912c537e60ed8df90d05385e2068e1599be0a4c6714ddf8b16377a709c27d069d2ae655c80069c23133c26a83b89c1f337c1308336965f21645974e0d90de2702705c8d311b2200a69dccef19ce33ac48e88d311b234ea704c48509220ee259bcac7166d381e5da84809c0b326c60a4e0391be35ac1b74e0185de37fe4288845100537f66028ccf17c537de6fb8ce69ba7235c6e94dfb99c2337c13183369bf3305464d8b309bef21646784df5996632c26f9cafb01a137c66268bc88cdf19bc673485f90be337a6f7cb89076137b668e89fe9bd72af40034b3995ae2ce246ec7bd11ba18fa699c84f1a65353e46d88d51a9d37a60e183fd0395379e6598b889bcb236c46a88029bc7023c66f4de1996a30ea6efc85919cd377650987c49bb71b8436c82389bb33124588cc8516212f2e56d8bca96c332145b04dd79b3233c26eacab318221a0a229c8d708a5374e46888029ba3333c5be40838106003a6e7c6850d121dea6e6cc851905372e67588dd19dd372624d8489077136ee0e281cb009606b2542ca8519e1312e6268c4a82f3320c6428bc6812f07340b780bf040a080c0bc8ce5092a33846dd80970482032c3b7cced0ede33a204bc16f017e0734101817919ca124424283b9040a025c3af876b1b7a1a2a6e3c7ad1496293c44089dc9b8b1c246e14b6595b62d926e1c96f1b3136f621381a7042536ae4fe8a2f1b4332fc6c8cccf19990f263848d9884271bfc0e2409799b636ec109816f017e0734101817919ca124424283b9092a338424c8cf308da08143a58097002e33b421383c901a236f46d5816f039a08143a5820308da1264679849519c2124424283b919da36f42eb84271b8607140e086e50d4602343bd86891b421c6c67a896b1b21370e0b781cd040a1d2c101846d093233cc24a8ce1092212141dc8ced1b7a22b4213840b1b2233c46e18dc50a3622b46d08cf50fae2a346248cef15a6320c4834dc5873e36d46774dc38dca1bcc0e5808d19cd36462eb8ced19e61d2c6c886e50d461dec39a87391b4233d45448a4a9b2333cc456874b1b322a7c5448cef19ea241c6c88dc198fe36fe6618cc09b7b109c0b7840309aa071467a86e51b4329644568da09b7705bc05f81cd040605e46dccce5092212141dc820516ee33726dbc75f0ed61a2c0d587af047102160428ce69b6b241c6d9c7d71b63320c6428c489b5f26ac6d6ca4b19e936ae5298a6f0a360e7c6774d1d9a3a33026d0cd9119822b2c62287d69b371df43c5823b025e33aa6ccc9a90d5a20444a54b7789a6067c2138239038a2c6e39a86a30d9e1a2a0bcc16f017e0734101820502f233cc3b887771ae21d94676868b0486091466e8cdb15fb067c57e8075024e070c367823695fb067c1e686cf047208dc1fc812103822aee040800e879b067c0e281c307f2020411a8121001d074e207841d1b4a07020bcc097002e05e46768243048a074c1e4cafd1b362aec1d68b1a83a7336c66e8ced14e62784279816f017e0734101846d040a1d2c04b801701a2033c2eb8303115a074c5598b1702e605d41dd83c1079a0f243468695094627fc3bd845d08ae3304663873515962b4c11d8bc318fe32945bb812d19c60c6c27f84b5068633d44818cef16462cbe4c78cf096472a145258a4d12ce114e468844d909a200a0e9c8ad0606175c66e8ced14e62784279846d0e9607345588b23165e325c00381d503ae00dc1d78443089e114c22686810e3a1cac3978197094627f43bd83b307a20f7465f8cc1198e1a1435181c503962b7c5658ad300be0204046808b15ba)) (q (ReplayFast.packedGroup 6 0x1d7c3f687ef0e2e33c452a8cf509b638d43a38a4d1496235c4898979084e146a71ac71719e2295467a84db0f521a2471a819f0372382428b4e7f8aaa188a71ac23909a6133426d83b919ea10c452a8cf10e2e1fc40e283e31cfd36de73b8cf31c6a3a0c34586ff03421fb47428e8902fa07d46db83b89d1336f41098e8788620ee2742c4cd03be08e2741ce7719e638d4385876b0fd938d63d787b50d1633d43858a5519e210f471a87f31cfe24f435a81c5033e08c41dc84850a2d3a062d485ad1ac939fe4d48841123225ec73ec4d30a3538d635786ad038a26a44208e349cef39dc6be8e7d0fe61fbc38587a90d1539f673e8431084e0ee424384cd1232146273ec6590cd639dc6be8e791cfa1c2c3ee868b1cfe067c1dc84931232147273fce791cfe070474083e307b62842740c3b909a6078411c4e7f9cf239fc24983b909a6146c11c823d071207ac02481449cff145c26b8a0d0e8e08dc02481450016024273ecd7d0fda1ea43458e7b1cf2067c11883b90926145a73dc17f038939e624384cd0a2d39de37f87af0ee21fb273ac16902da04840414e738ee61d843454e7182ca246c0b34e6f80fa0224007401799da33941228016963f2b0c58f4e6d9146241a735c5671cd3001c5ec8cb51569399e49d849d142139962aa858897272e4c3418ac71835398e5c783b09cc30ee46b8893b1421047e003811f156a32d45824d098c0e180c0138d0888a7114c67a4a4f949e33d255ecabd0761397e34e8205041a07846e4868b033e1c440e2485999de21646734e5d83d211aa04bc121012d396e4738ce296772b6c59d4ac5800e2b1c5624e598ab21622474c8e919e9395e55b8bd89cab138c1dc4e5387621fec5c78e5198f6315a727cc3901a1389671283b097132e245be4e25972638944994be98a72162a569cad317d1393627487c304792af60038abd171d0dce1b98ce29c9707741024e4991822412045c08b070638ea524ca4919e931663288e4295832b046208c589c8f1c4449c86b69c8b204c2a64d119a2233a2713ce2719e9379e6f38ce2981732146054e35833e25ea00bc0171c6a33b2721c12f02cd38ee09681649c1b27ec70689fe9c73311c71bcca917cd38d66728cdb081e05bc05f8205041a21741218cdc90bb116c0ee81e10d2a072c0e0819d0342067c007868b07721a941ec803490b3217442c8cdf083a33c200bcced19ca091400b429386f20dd41b9829305d60ee2608c539000e30445e7464f8c9e33aa4b4c96919e938ce3c58a309bcf2114428880307222354177836f05760cc2211c4230762379c5d24e1d9b222f026f6c64f0b8218026d8c3b1158e2e4a229c4531239369e22183b89963333c6024c39800e2bec608ccb315612e266678bc0963336c44814afd917a241255dce3b00ea05b2559c2ef19c51a7e3208cea802f33b46728243002d1a5603a8aba879b30e46dd4017881e33b4672816f19ba005c5398a7919e633c43bb87650d3d005e66d8cdd081e33940b780bf0d2a005c10181dd0e7632c457e8cf0878309e41ab4097824e003a041c0770105005e509874b0782339404b801702de02fc23681fb079a10742098cb102e6337c39a87630eca074c58b808b19d233cc0cf8ab31bda37245c4812d19c20ec467188ad095626c41698e42879b33b467881fb14261d2c1e0840f002e05bc0b98b1716322acc55b8ab117122e9c1e687350e6e1d8c3b28ce919e630440cf81c1046e01d471c4c118782025c00b816f017e372467080c5000e00dc456846d1426103c67284f918221b946d38cdf0846022c1f681c11bda04b4097822d19c633ac6cd88cf0fae28c46c88c429bdb08ec0b28457070613aa6d3c8ad08220ec44d88e431c3a0b4c671812d046e06dc0b24c11881e072c6d380810762003c4d88e4302420b4405e43cd8d3a2bf4345800d0d461ab41e689a9105e25ea34accdd19ca05bc05f869504061cec6588c1119e132c6207841d19be074c04581a1039630e6351868a982305bc101873b03ba103c57ec69d0d161a8c0e281cb033a2aea0d5c4e70f8206ac11c469583f633d466e83c1081e005c0b781730d2a2bf40cf84e7038a08e435187bb0d151a5667a8cdd081e33940b780bf0d2a25f40e9841d0342337c04581cb0d461c6c34587350e722c8c11685a102cd2c8e5258a4d106a343a34acdc91ae207ec66e840f02de33c434a8ce90eea1d8c34fc68b0d3b1c140d081c48d2b33c46708cf319ca13e458c8ab7174e2c5c5598ab108da33d466e874b0782103c04b801702de02fc2eb80c5115a001c01b869500be00e401d81c103961b9435187190ef6339c38e87350e72019466f8423075e1a7434f812f045a2c8c339469f963e2b0c6498b17156632c46768165073a33bc33986090d3e19f46f68c7f120d1a7671d8167073a0e0c0978cef19c633ac4608e408d2b175c6e78cf319c222b46788ce509f22c7c5618c9316322adc5d38b17156630445c4846d19ea33743a583c119da05bc34e8e350ef61c7439a87370e721a541d78da708221b9438c8cdf011630e4097885b0ce530e667385d7163e2b0c6498b17156632c46768165073a19cc304869f0cfa156c61c8ded959633044fe89ff13821fdc4994c3997ca162234fcc3918221a0c3d1869f1bda1f5a34acb19156e2e9c58b8ab3171233741e0840f02de) (ReplayFast.packedGroup 6 0x11b46e48495038a003c2a68cf507f63394207842d006e201440d8a5b19e23b64671837f06ea0db445782d1157d2b7e5f18584959f1284508458f811e3aac2c74ac386e2338a48ec39110a2382c48e48db8c82191c44185d28b1f05fc38587b30d6e167c2c7437786ee338a2c7c08f0f663b54525870b0d6e009c007804d009600dc28f8cdf19b61a34343805f19ce062c10681c51d8e1fcc3f581cd03be11b46e484a1092a103c1fc842d041e3a9c5298a8b0efa33cc6728cf119d633d476c8ce306fe0dd41b688af110a236c16883270baa200c2c7880519d22afe6938ebb15be30146118c3118e62afc5e28acf17ce162c2c386eb0c1e394255fc68d1c3a12ac1f381cd1d8624940a583b11d8a2e2c5c78b91156e2afc5618b2518ae30640c98ec90d06183c37589510d993aee5e08be317f23b0c2c3814b0c1e17bc4f785f09a4f0734181868d1d762b7c5858b5b1782054415c8ec30192030c1e58d2704bd3aee6028c310c46155c2aa8eba9db3042425a88cf09fe38745e0880515be1534602858f1daf169c3104a4b81ce292a76ac08f0f660124007802700461c2c35b4ed384f23b464a6840c9d8f0814106848903dd023e06d808f0315216e49089fe831705fc102408f81b6078c0478dc90772062c106408f81b602e4047858f8cca180a047c3b30d0e3b1c68b885b0cd61a1c68b80b9016202dc06d800b0f6605fc04787f30d6e15042c782750c8624441984ec780161ecc385817f1cbf391435b4a4b8ce20e5c0b4485b83ba036c3d986870d0a292c54587cd02fe1adc42d87ea94971ecc5258b5982fe1ada525c0db0fe6216e006800b0cd619c42a6809104ca3b4a3d9c6870d4e1ad43d98205041a37242448ed10cd619c432c866519d633a4525842d038a397c0d181ef0016216c0484a4b99b6339c24a8ce5094233cc2448dc908da1ad4353891f0d1a1a1c02f8cf116b229b43ff88051032277476981ef1d5a067c0e283ff07f23b045258cf51d862f0c5e28acb159e33046538eb713121a0c4a78c17157e315c3fd89ad112a27e2525c7b51516292a761cead14da1a1c0f7819f038a10ac66f84ff1d820fe41f381cd0d1a3b1c25a8adf19c60dfc19882d11daa26246528ca715962b3c6608b0f1d6e1a0c60b8abf18ae3b5c761877d143e08f44fc89fb01ee17ac0a84ed7918623243fd4ed5944a288c7614ed38016003405b809107220cc2763ca6d197e3adc651868d1d5a13fc7608ec713113b463d986b5041a1a9c3f98a9d1da13b1e4a78a190d0627e460b88951cef2afc73b4ec39d8230146188c6718e639442d68ea5129e155c4158623050a052c7618ec69c3b387427f4ed190222d62767c683164a3b3665a8c129d773a943108ebb11863a8a560c7fb1582001a70ece1d1d513b2e3be87ea9d6f1d444d789fa9d43176c7504eb387c209d25acc3dd0942251a563cac716b1394675d8ec91ca21a0a0cdc3b103362e2c65a8b249d5328bc51889ad135e37c64a8894f1d452df62aa8ea48f67008406d800f0092013402580e719b603cc67480bf0d6a1a9c02f807b00fa339c75887b31b9207dc24a83f9046a3acc67247b387ae103c66f800f006e1ad448f868d040e07346f88a5315462a7454b8a8b19ca33c42208cf3128e33d41f383f9100a3aa411e877d0f6633ac5be81510212338c1bf837506da22bc1688eb69be31ad4103800f006e1a1c6f88cdd03de08fc2308ce5072a14626f8c6a70fe6196467587ed0efa1ad410383d7081e337c48f868d03be1ed411583b919ea0f9c213842d19ca33c4765837f19c604240a88b7d962637c45be4ecb8d0e20444a38275141a0cbc44489de9d6f3b1c75b85ad1d853b1e7608ec50d06304c60b8ab7157e2d4462b8ec715be30146398ec91d4a253c2ab89891d7e161a764c61b0aae1fec4d6889510fd3b1e5ad8ca3056e262441382909d8b16a43a88ebb0bde30c46678bf89d873b0475b85a91ac93b062aa86eb131e162475fcad319553ade75b8ebb1d7a03f46b285550dd6186c4c78c05199e328a75ec6211c37054470d8c049d7726bc3a887329d6f30c46198adf1596328c603898f199b15ec30d4b7d94c22c2c5878adf159e2df46028ccd16be329c15b82b9131e262441386eb1d6e13fc25a84ab14460a445a88ab7156a2e2c6098c5307621a0c12982510ff6001c2da80fd0c413ade27b83c51d6e042446783550c42111c18280a510fa3ae61d882e7171a326c5b44eb799c60a445a88ab717160ec4237844919c228bc45788bd06ea3ad61bf8cee9d67336c11f8cdc9d5325f41eb86ad0d4e1a1c3428ea90fe62a5c40889469d6307140e5804b1d5f00840074ead881e107466f81cb1d5701ec043800e9d53284c66e86710cb2336c3e687ed154608fc6724ea78f661faa752c5a90b563a8e34187fb1ca3394460b4ea18a3e176435b891f13fd3a7e3da8a4c9d3b23044804e9b949a33d274cc0bf01960cde19b8ce09d2f22b4453825e9d2b20a42c44d4b99ba33bc6a58ce49d2722b423d83209d2309ec26083569d1f0b4c25d83549d1b0b541aa4e8b8906123c1dc4e899d06124c24383b91a3e39f2741c51d0a32133468f4e7798ae1fea71ac4d30852146a62acc550ff536de3d98cea9a9736dc21c839b0a3a146c26984cd09b60ee467a849319e629546a54db79cee33cc6db86890f52))) (q (q (ReplayFast.packedGroup 6 0x336a1d1c33911f60524153830307450e8615384f306720c0c47d83a084eb0a9c13a4273854e0c0c139486792fa15e4153886690c70a9c4be88fb10c517de2fb8ce88bf317e467446298c5233aa2e7c5cf19d517262e48ce88ba318242eb85d08ba7175c2e94d7f8c1235fc67145d58c1217522e3c5c719d117162e28ce88b9b173467545c399d2170c6754091829215e4153809081eb0c0c2eb814901e9050e3048149041e050a0a0c339041e05240a04145867218240a4814482cb059466d423b8476337211ec23d19b9059e0b38cda82d705ac66d46458c8a33aa2a8c5d70aa1153e2bc854e8e03339c3808cf08dfb33b437e8cf0835306a466e41a183423372192c32519c10cae1958ce0892b339424a8ce08937126c67044a199c21284679449799e6339424b8ce086470c8c67040ed81da3382075cce919b603ac670438f99c2337c1c78cda86f3338c670837919bd0e566708ce5072a33ba1c9cce519b60e4c670437b99c233941bd8ce281e333840788ce881c7336c0718ce086fb338466d837d19c51f363048a13041e1f320a3c3390c12083c0a343a5867223ec279814906060e921d3c339054e052447d84f3074d05a60b48cda82db05b466d4d8999e233746c48ce481df03bc674465199d2336c3288cea8c9b33a4676864d19d5037e67480df19c1036667480d919b5039667480e519b5198e6738cdb0cc633a2333cce919da199c66d466199de339c3308ce88ccb33a4677866519d919a66778cdb0cd233a2384ccf10e1233b22fdc5fb19d11da6676876919e51dde3bb8cf28ee333cc3b88cec9afb33cc6be8cec8fc71f8c676476199d21d84679475b99d21d6c67647758eea33a23b9cce90ee633ca3b3cce90ece33b23edc7db19d91f9e3f38cec8edb33a4676876d19e51d963b28cf28ec71d8c674477b93c21f3c2eb877a8f7b33d43de8cea8f5733ac3d58cec8f5b33d43d68cec8f8333d43e08cdc8f4f33d43d38cec8fb31f6467647dd8fba33b23e4c6090f9e284c10787c89b0f1f3c3048ddc8f8f1f3c509820f0f8d1ee666e87b919d51efe66e87bf19d51f0e6758cf50f8633723ddccf50f763372117c22f19b91ed66768cf50f6a3372555cced1b6e33723d7ccdd0f5e33b23d4ccdd0f5233b23f9c7f319d91fae3f58cec8fe31fc467644a389e6278418184a2955327843e784f311f6284c5554aa793c225f42798a1311f62a9a550c9e1142613cc3e7897d15512a2666e8cf119e6361c676438999c633941c48cee87030e04672438799ca336c1c38ce291db33c467a8a8919c9239e6728cf1154233b21cdcce519de0e6c66f439f99de336c1cf8ce48f8b239c4768802846b08f411a87410f89039e66d80e719c13ca624f817d076a1a1c3bb8943040e083435b80ab0a8639bc00781ef033a070a793cc47149b32a46534a47949a10145234f25914622943bcccf30ef233a211cc239039208f40588e6e8703337c1c08ce29e471c2c37f868a9e4301b438a8ce69e3f270c4718a4c9e3b1fc43f987ab1af93c6e3b687150fe53c660848e8e9e2b1cfc4ef4e1b9c36188a1bac36d06ea221478a4f17886610a41dc4f15905a23c2766c951129e15943418ecd17b12bf652e8afc9e270ccc16383349e2310d4787c17d03953c3649189211be13c2e54b8d7d0fdd190607b810719d616fc3204f098662143c19a4f0784fe09f45604b8791fe2b2c6448e9115b72b6c5c347cb90ae1f2a782c5690c813c0e6438cc1989a2c4a565c8ff18fe2b2c6608f0193fa27fc77fc9b1135e3bf6491892517253abe0548eae9a571d9c6954efb905a20bc5284ef98ffe20044314ef78cbe1fbc3f8875b1a2d3bd60b680e5012e05aa5c9cb9307613bce71f83549de30bac265836e90970124059800e8f97212c40147c98f921a243e54eef863e0c8416982d70496093c7294e87884e3a1a776c4a509663bae11a8cdc9dd30ccc2328202986309841f245199862347c24184cf0a31378628e8de10a353b9e2148e8a992f32cc64b4ee58f2a305e60b86829dc70f4c13a4237846e3372770c23919b93b7e55187f09d532954754408f8ed6023a42dc8a710b5235628f858a85df23541774abb9576337255bcab7156a2e2c003825107613b7648f86b69db727f476ccbff190a331a5f5c9ad135e3a8a56bcad717d50dc64c2858a85df0bbc1b84ec99cfa3b2248ec6591239352e5368d4a9dab12d45174ec99d163a0a73ec4251cf937862698e8a8f431a0c3d08de118253b1e2ab85889d87229c75dc5230be9397e3118dfd0b1139562ab85551b523a946038bfb0be539465fd8be49b9336fc5f24da98c422df43114d27845e08c41ba4c579862109c2188e8b1c221462618c51d0a36123c7084c058b5a16a42aa8d229417282c67946078c0e33a25f3c37519c52ac6558800697132e241aa4b8f801600340484b1582fe081a55fcce309ba39523d9c51919c9062e21684370771023e047818b0042003c07987b30e1605fc03e8e5e8cd705442c7cadb1629138e2aa86eb12a2161c75f898c8317062c0bf820c86ff138c671418b8316163c3f087e91daa023c6e4868702fe3b1c0cf8da90479062e2c7866519d21964675866b19ce3b545258cdb011e1ecc346868700be2b3c679870b02fe062c75586b70fda3b1c10681cd044a337c28f80270efa083c11581df0f6a) (ReplayFast.packedGroup 6 0x336a1cccce519b60e6466f439199c233bc1c88cde8a231444672450f8a1e33923afc75f19d916fe67485bf19d51ede67a87b719d51e9667587a519d9180e3018ce88bfb17f467445ff8bfe33a26aeccf519e235746764d6199e2358467a47ed8fda33b23f7c7ef19d91c56673871519d916762ce8ce68b43168467347038e06339a382c70519e11bfe37f8cec8df733b437d8ce69a2f339c68b8cec8e2f33c438b8cec8e1b33c43868ce68b2b1654673470799da1c1c673471399ce33b43898cf08e371f3c2bc897d0e35267e4cf8cf0932b265467840f399d203cc67040e999d203a466d415582aa336a194c32919c1036e06d8ce081af338406b8cda82c3058466d40e181c2336a0a9c15319b5035606a8cda81bb0374674475d99e61d7467645918b22339a489c91319dd16662cc8ce68b47168c673465799ce336c32b8cea8ca733b4675865319cd164e2c98ce68c5b18b4675462f8c5e33aa325cce919ce192c675465f99d233b432f8ce68cdb33b4673866d19b534366768e2319dd19566778ce70caa33aa327ccef0c9e33a232cccef19da1964675467199de33b43388cda8cb733b4675865b19b519be677866f19b519766778cdb0cba33aa48dc91b19dd19de3e781490bae182447d8676947328e467a4a35946a33d23efc7df19d928de51b8cf4933b267467849a5934a33c2281c50319c91f863f08cec8fd31fa46764915922a33ba487c90f19dd1f963f28cec8a1b143467249a7934e33c2519ca3319e928ee51d8cf4921324246774a8599de2a1467a4a8799e233b45438cf4952733c46798a9319d92a0667a8ced150233ca54fccf119de2a7c6724a9d99de33c454e8cec952333bc6788a9119e529f667a8cf114fa33ca54accf119e62a546724a8399ca33d45418cf294ff33bc67a8a7f19e5265e4cb8cf0953333bc6798a9919c92a366778cf5151a3392545ccef19ea2a2c6764a9799de33b454b8cf2953733946798a9b19d92a8e6728ced154633ba547cce519da2a3c67a4917922e33ba4a3c9e112fa251a557c97d1a1925de4be8a1312ed25164f0897d128921864be89e111f613cc3e78aae860715e44be88fb10c109c6153830304e109de18182769ab7338c6ad8cda87530c0c153814911f613cc1d4497b9b0a336a478c60911f6284c47848f3942625ea432c57911f60a9c43245758af215d22bbc6090aed15ce30485790ae50ce619c88fb0c1223ca47bc3390c12284c47d88f691d733d44758ce2929727844a5454d8bae15e42a6494992fa2522321c64319d535ce6798cf51ae633b21b7c36f19c535366788d4d19cd33f62eb8cfd19d535de6788d7719e927764f089dc93af278450989d69a07182468148f98672182450988f891eb0ce43048a1311f623d24ecc9e1142627624efca1313bd29465288cf49af733c467a8d7b19d935e667a8ce319d635e46764d6f99c633cc6b78cf49adb33c46798cf51ada33b217bc2f719c50bfe18182fe85f70ce418182fa95672acc670435b86b6338a179c2f319c10bb667082ed19c50bd617a8ce285f30be467142f185e2338217ec33906060bf2180c3390601283e5078cf2941328246794a07940e33ca1b5c36b19c50b061608cde86cf0d9c671436986d2338a161c2c319bd0a56671829519bd0a8e15382a286bf0d7c671435d86ba338a152c33905490a7614e8ce285330a6466f429b8536338a150c339054e0a8215fc2bf19bd0af615e8cde89e30ce41078a1309e10a7e1538339053d25e64be8978835b083c0d64d6b99ea35ac671444192fa0a9c2798440891733cc2458ce0890733842418ce485d7338c1758ce0890f33cc2438ce493a7274c67a49cd939a33ca0f6c1ed19b9135667284d519e908ae1158cdc8a0b141467245018a02339226fccf509be338a267cce5099e33d21b0c36119c5132e67184cb19c9134667284d119c513b619c820f142613cc276423184623372116c22d19b9089e1138cdc846708cc66e45098a123392283c50719c913be19c820f142613cc27744eb867213cc50984ea89d333d466e84e919c50dfe1bf8cdc89c333d42708cdc89bb337426e8ce289b7339466e84db19e9136667284d919e9135e6728cdd09ae338a269cce509a63372266cce5099a33726c0ccf119ea3604676463f8c7e33aa323c64719d519263248cea9b0733b467a8cdb19c6360c67545498a9233a229ecce90a7a339a2a2c54519d114ee674853b19cd151e2a38ce88a9715e42eb854a8a87150c673453f99d214fc67345418a82339a2c6c58d19cd166e2cd8ce6954b27844be87cf142623ec5524aad92fa23ec3e78a1309e62ab26afccdb1abe338a4d4c9a919e1144e2898ce48a37146c6724d7599e233d46718cf31aea33b267fccff19c10cbe1978ce0866b0cd46704a11942233ca506ca0d19e50cce1998ce09ad333c46b48cf28a3b147467245178a2e339228ac51519c919d630488fb0af2175c0a486748ce71f3c30485d711f615e433948698af225f447d82a710d119e63e781490c1223ec2bc867890d70a9c4be857911f621aa33dc7cf11f615e42eb81490cf50cc61988ce080ff339c03f8cde82bf057c66d415982b2336a044c08919cd0236673808d19b502160428cda8103020466d4087810e337a0aec15d19b50b161628cde9b6f378c673407799b601dc66f416382c6)) (q (ReplayFast.packedGroup 6 0x3382743cce51d163382567ccf3159e338228ccce519ea337c28c8ce09d0733846728cdd1d92337a48eccef19c2337c675891d19d939f666e8ced1d3e33d2177ccef19c20bbc6714d2799ba349c6714de199c233946f08cdc9cf3339466e8e7d19bd39d66728cdd1d06337a737ce6f19cd39ce6728cf31cf23372738ccdd19d23bd466d4e679d0e3392707ceab19bd315e6708ce518ae33d2695cced19ba3a9c6754b8f99d234ac676497d91f625f41538ef88af30a9c2bc8149171d37166748ced1dee339a42eccdd10ba336a1e6ce0f19c1083e10783cc93c333c44f08dc519d938ae6788ced19ca27847154e1f99ea27846728e1f19d9391e6788e4719e50a4e6708ce30526337a730ccf119e6399c670444d99de11346784de799de337c6f38ce09c9b33ac67a8ce31c9a3372684cceb1a1233a2041ccdb0106337a34ac69519b5392e7258cdc89e7336c66f8e7519b9005e3e784f3002d06ae66e81ab19e9396e6788e6119e52c8e67a897d164633726b1c5791ac537b66758cef1bda33a255dcabb19b5022e6718cdf19b6022c66e4e4399b633747218cea9c77336c6718e3b19b931666748ceb19b6316466e469d99e21a7466e4e2f99ca38bc66d4e4599d239cc6794e2399de39c466d4e118bae15e4722409799b6025c66e445399de114c6784d8b9b1633b26ddc20f1b7523766778cf511ba33aa6efccef1bbe33c2597cce7165e33ba5bbccdd16ee3392700ccef19c2338c7008cde9c1333947088cf49c0738246724dc799ea27846e38cec9bb7376c66e4d3599ea34d46714dc399e227846e14dbd99ca36f467643c993c233c41e48cec9baf27846eb4d9993c236646784213842633b26c7cd8f19e1366e66d8d9b19b937de6778ce31c0633d26c6cd8d19d9373e3e785d713c2373a0e9c1d319b523a64748cea91af33bc46b8cf49bc7396c67548e399d6238c67a48e599c6239467a4d1b9a3633ba469cceb11a633ba468ccf511a233ba4e8c9d119e9273e4e78cf49393272467949cb939633ca521ca4319e929165228cf4938733cc4e18cf4947b28f467a497192e233d251fca3f19e929065208cf492e725cc67a496d92da33c24b3ccf512ce33c20efc1df19b907860f08cdc927f24fc6794991932233c24c9c99319e125064a08cf2926f33c449b8cf294032804679422184423372112c22519b9088e1118cdc86db0db4671497592ea33d24b7c96f19e125ae678896b19e9127e24f8cf2927733c449d8cf29287250c679493d927a33c2248c49119c9276e4f08a1313b507be10781ee9a1f33744be8d0e833b067466e419f833e3372215c42b19bd18ae3158cea8ad7339c2b58cea92d325a467849c599ea271467948ef99d6338c4778cf4938f33d44e38cf289cf33d42738cdc89cb33d42728ce2884f109c672443999ca10e466f442d885a33c2218c43119c910d621a8cde886f10dc678443f99e210fc66f443399e210cc672442999e210a4672443d99e210f46724d559aaa33a24ccc99919e126864d08cf090a733c44298ce6908f339c4238cf090af339c42b8cde909333c44248cde9337266c67849a3934633c2426ccef109a33c2427ccef109e339a420ccef108233c2421ccef1086339a485c90b19dd1276679849d19c1123e670848f19c9124e679849319c935c66b88cf2893333cc24c8ce49407280c6794a05940a33ca285c50b19c912262448ce0891b12346794485890a3392689ccf119ce33cc66d8d1319d9167e2cf8ce68b2f165c673471999ce1c646784ddd9bee33ba137c26f19c10996670826519bd0b261648cde84db09b4670426984d2337a15dc2bb19bd0c9e1938ce084d709ac67042c7858e337a2d2c5a519cd215666f885519e1217e42f8cf0859f0b3c66f426199be0984670426399c2098c66f426784ce337a217ccdf085e3392212cce5084a337a68fccdf1a3e33926d2cda519b510ee6788cdf08763392428ccef10a2337a6a9cd5319dd355e6738d5719dd211666f884519dd35466778cf519b6354466f46018c0233a2302c60519d115be2b78ce680f3339c03c8cda80fb01f4673407b80f6337a03ac07519b507a60f48cdc83d707ac66e41dd83ba33721b2c36519c518d631a8cea845308a466e463d8c7a33aa091cce30246336a680cceb1a0233a2094cce30252336a095cceb0256336a092cceb024a336a318c63119d504f6675813d19c504de671813719d5048666d812119b904ce671813319b904e6671813919b9049e66d812719b904ee675813b19b904d666e813519d504b666e8ce3025a336a3b5c76b19d924e6678893919e51c3e3878ce68e231c44678470b8e1633b23d8cced19ea1ec4675456999d615a467345cb8b9633aa2e0cceb0b8233a2319c63319d518de31b8cea8c7318e4675463b8c7633aa313c62719d51896675862519d115b6673856d19d515c62b88cea826333ac671813119b5236667588d919dd372e6e58cf491c333ac67788e119c504fe6758ce3027e3372097cceb19b604bc66e48df99ea338c46f8cee82b7056c66d436386c6338a166c2cd19bd055e0ab8cda85970b2c66f438399c6337c1c18cda872f338466d839719dd0e366708ce5071a337a6c2cce11d6a338a48cc91919dd24364868cee870b338c677838519bd0e766778cdf073a336a488c91119dd0e2e6718cef0716) (ReplayFast.packedGroup 6 0x9fc15b50018092051a7eacfd506413d2e7a583549fff3fec384875f1ffb1ea43f74ffb8fe61fc43b5875f1ff31ebc3454ff79fe61c247fac75f0f4a1fba7f9c7f30fe21dac3af87ab0d153fc621484d51c12380c219851c8853146c3d984291c053fbe2d485ad1bf13a4e1df8e929fdb11cc169831e9fd7092c7494b9197220ec27f4cac517ed3dc602f8f709fcf07847704fe59c1225ac7f1ce030a2d3766084878b02a237643eb4fe18e6a1d041034fdf82fa07127eec6890d9e3f6e6908a4f08c627727ecc1e704113f5e35a8dba9cab39543114fd585722dce5b98cc316b937be6598dee956332cc5584fd38b4e1d227e8c4db149d38163418e0517e13f3e16b85bc9e970d5c16b8f4a9f9b072401181c49f971c5c3f94fc98f4a1a2a7e0c4cd1f813f1e24c851c9f8b07343a44fc38a3a38d4739849307713f0626983b89f7f17cc7528fbd849e0ae27ddc93b1c113ee6444846705f52d7e6548b5e9f6f20044334fb588b20c027d9c6030c0e222c05d83010baa119422c868704160cdc017881b9036153a5c1cc8517053ec60f98ee09ef709147bd4fad81ee0d2c322877d145d3e0e40a82749ef71d2c7c18a99092e28447d6832f066600ac1538f7a9f5b1d2c7c18497153228345088f7b1f2e002c05682a7066d3e0e3a587571f16125419983371ef63eb47d883010ffe222c30280331f053ec600580bb016e180c302820b0cc2206c7d7c6b30a9d3eb624a8fa988ca08227c5c75701e53dee3a58fa91ef62a6424b8f8b14193dee7d4874b0eae12540798f7b066d3ea67d487571f57125407983329f532a6424b832f059214727d3c61b1f4b17642c24fa387c2206413b4f9f89963e7a7d0c6470c861cf42e94f9f89a20ee27cec4d917cd3e6e5618be708be0bfa7ccc0b306653e5e444846706013e563a381ee9f272acc1994f919f0a003a7c7c0db01da003a194c2eb0652347c1674f8581b63e126fdc0ed1bf53abe0248eae9f1b346c444836e9f17222446d4f898d62153a7c3cd1f09a2145206fc0df1f0b0bb419940f181e237ea153c819054d3e0e13a83df04193b3e767819893b71814446854f0d0e276a7c0ca2913ca262a7bfc6e30d153df635986069ef70b2446d888b0c06245428e4f7985ee0dba425c36f10962f9a7bbc04b08193dd61d889bf171a326c65b4f73820e18827b8c06d1edf1c640e44f6d8c9a3dae45089029ed313a41bb4f6790720a8a7b2cf0312093d8e4e18d4c9abf22fc6af4f61914e20244ff4453950a114a7afc8bf12093d766e586469eb726bc4fe4f598f86191a7abce45140d3d5602c869e9ea71f0c3224f51815e1912641cc85190624127a7ccc316e53d3640a82729e970b547834f49952234da7a3c6df0aed3d163a389de9e3709141218f1b02d93d0e3d48cec9e831b6c6be4f3f848a090c79bc0751e6d3cf637287f29e7707741014f399356283a79bcf1115753cd60be8f229e6705f41064f3181de003a797c51f0bf93cb656d8cd896272c4c1908c4d16f13cae3798db69e53083405582069e4707741034ce78e1e339a790cd3711a2236a78bc20703c233b20c3c1871e2e127c11f84350ee205f4103820d03ba07846768eb09aab355469b4f1f92822e2a78ecd7d14213c5e12281869e1709847854f138eee1d9434541879b4a3c4c0c38f051e12236c78b8a97048613cc78dc16b01c2025a78bca09110234da789c2c3030e0ecc7898845054a014c0b54f158efa1e2c3234f13852a061c0b68f1181aa03840074f0b95660cba76ac8cf1da93c261eb83e1059d3c161e883d9059d3bee21a854a830f061c06a80e1001e0ecc6b8866f0ce236946a989151df610d40be81cb0a960b3c36a83e10e361ddc5084efb80ae0b042a5c17d0381061e3378da50cd20ecc0b2854b07aa0f7c0c382cf1ab6211402982a48a9705941d98d71076a080c106873b01621ddc0f7809704ce00d4428854a9df31aa41064ef783ba08ea77aca41140d3bc60f787b70e8a1922774c0e31ab53b9e47989a89dc7154c2c14edf909e379267ac56d0c8d33ce530894f146131b66428c6d105533ae2aa861a8e1b17d4290870c97ff32145ff4ca7994e32a46694ce3929e28a266ec0bf02c92e2e5048a110e72277a509ccb517160ec2435c6430c8a1b5c6b1470d8bea17cc2918ea48e031c04386868a90d302fc065877904111f3e43587fd10d11f163d9851d0996347a304cceb0f8a338a11aca130c121f3c11a8cdc99cf339c7948cf2948f291c67a423999ce08e466e4ced9e4633b2765cf2119d933c66758cf31e3e33d2674cceb19e63c746764ce599d233cc6768f1b19cd23ee5098f1486eb182447d8ce314260dd2670ccf11e2e339266fcce11e26337a764cf1119bd33be6778ced1e1633ca320c64119d13ace6708f0919c934ce6778d3319cd1f2e67387cb19bd0a9e1538eb29d6b0a9c7714eab99ca33847738cf0811f33bc670808f19d937966778de519c5062e0c58cf09c6b33c466e8e3519c93a266778ce51dbe33b2742cce519be33cc7448cdc9c173b2c6764cdb99ca3a1466e4a4b99da338466d8a4b19dd37fe6758f0519cd352e6758e0b19dd236e6778dff19bd05260a48d4b19d9175e67585d711b5374e67a8dd319dd3a9e7748ce09d3f3bec67a4abf957e3372618ccdf1862338272ece5d19b93a2e6718ce51de2)))) (q (q (q (ReplayFast.packedGroup 6 0x30966678c24975b333c5d64b97999e2e5a57ccccf15f12b666678ad890ff31d443f4c5198f221fa61bcc7710fd30d6639887e905731bc4154c3398e220aa613cc6b10553096633882a984731a4415480f98be203a610cc63101d307e62e880e983b31944074c1b98c2203a3fdcc5b0ff5305662987fa982731443fd4733986e1cca5d9cc330e652ec661a87328d9b309c3664baf984a1b325d6cc230d991a8660f86a0974730743504ba198421a82341cc1b0d052e7e60a8682973b304c3414455976611525cdcbaf08a92e665d88454972f2eb422a43f797460fda5cacba107ed2e365cf83f695f32e741fb43cf97360f3a57bcb95079d2bd65cc83ce95d32e5c1e743b1971a0ec2053caf9014d2b9e57b80a695cb2bd4053404795d2011a571cae7008d2b86572804695bb2b8c0234ad995ba011a56acae1008d007e56c801e95a32b5400f4ac99592007a566cad1003d2ad6566801e800f2ad400350459576035c34a904493b71ffc4ed4be9919a2fa270eca5b1c393eb61a38fac9f0329547c05093914e424a4b9c97309314176454905ca20b29f450349e18d122782715c6891c553b163c88ec49c3f0ecc70f50bd8d1242f277aca7d1419371e3448dc6947328e477a4f19919e3c627b6cf6d0cb135d653e8d749adb29f46b6414994a6052242ec1f310b9370e1d98dc2a0d741ac8564fe9813e3fa2825d04b208940fe1c9903ea0470de48114fdd8da63f727e1ca951f8533760658cdc99cb197c6724d9b8f1e366a785c3791e153cf63798f3c9f0f0edc7c351039b0a3e12880c78b1c15356625c8d589a1729d468550ff883a346284dca9b213542fe32690bea16f194c85b508f9506423a851c38121451f161c087c4a0930e3c8245039871e40e280bc37b202d3aae1bd8eaaa0170e1c80550fd91ce402a7f8c8ed1fe134ee32a8d3a8a330e3428c4a8995262a22741c38d1d0543ee0748c589c9b04fc72650f98cc234da745c37b1d1535765438d5c9b031bf46c04d73950235ca177cd8505dd353e1c28d4e9aa329fc6a84f3f81aa392a6bdca871af53c6e79f8f1a9b1b29ec6c650f789ae0dca87acabb01b21a52879c2050bfe078468150dd884e134c86e50f183be43be3e08d9692e7380c24289731492293c39f89dca1db43ac701842709a6146a875c7b30a3a13347334fd18efa1e2c7e84d1d9a3a3c02874c6230d9a30246548c24a1cf143428190dd1c05439609c800ea1c704ec0074f3181ba3cc2870c17f0d15437e2858e030a0243760cf840ca1b711a42428208a1b31dd43b1868aa1af05ec10250d5833e08f2869c4d7027e2f9a868c20d041205ec0ee800ea19f04d400750cd9d5e190a865c9e5145943262368e0307ce3c02863ccc713f1431639a868aa137426c674875d19d9430e4c282b8a18309ec15b50bfa1362e3c37f87ab0fe142f63d689711fb542ee5f885baa173271c50550b79fe63fd468b50b5849a0c72859c27d1bd542c65f380b305fd423e84f90ad09263822845d08b211d42be3a587d6a15b1ecc28d84871ccd42ae1fc8209041a11841ea83b8a1531ae434550a788721472852c4011c05428e80987c5084a380a5b3ccb516cd428624984870771427e28e87b308623822844c427211142766f8898ca1371fcc3f790998f4a33b284bcbe50b153d1e2d28f47038542562d281c302fe1542849c52310b63b642fa5091840e3e54505508f8a3a1ecc2178e08a11b17d4728858aa117380c212908989aa146a843c7f10ed61d7c3d6868aa10b1b442ba4e818be63a042fa50838a42162a780ca551e01420683e80e501b2356c83fc69502d541f60b6816902461a525f4c8c70ff631446598bcf17d141ee1248034a0f325342a986e2a0ef1acc10250758d0e1f3282bc4d920ae29245f380b308ce0bfa839cefd13f141c60e581c11e0a1b5414a81aca0df395c2968ecca0db404c73384cb090a1eca835c4d10996399c1dc84930a3941a63f787f30f4e33b2833c1bf04192c9e64d8b26a0cb116417f50639fe63fd467650618ebe1fba82fc6870e354176490824f0642203c5ba8ca918c1416e16b89ad118a28bc79683549caf1fec2b28e5718a5416613f827b1ca5404e28e90130a35415e26c836e97a731ec5e950559d223bba7f4c10701fe3fa42de50538012003407a820ca0a312140f7504f9d5e080a7fcc7a91ff141364d589fca08b05ac822816ca09701e40428097001e035c0b4504989e640e4822c0e3012d40f6822869502d640f40b6504781c6003a822c0d7024a05a260ccc190d05410e49289fea0831ec4323503f892a039c0b681691b4a020434a80b301620cb410183df04e940f6071812b001d40ee4d58a2ea07305ac0b480d7010540de6f08e67090613343d950358d9e1cf4345503382fe06c434587351dc140c624a839509ae144c733902f85d60cca816c17b040540ae1758e66a03333b40df875f040d405e80b8e6709064062814c9230a6d409e1018dcf0e76083a812c4950f65408e68f82971d1540862f985f50b5616b429185251581407e40682b8a03b125428e501b8b7a26b44fb4eaba02e3384755901989961eca80bc51d0a361344743501589ae146a809c4d11c05404637089a8a01f300c5bdcbcd16f54036151836ea01710a426584d119c2380c28e5009849e3f52803c5ff040a4016018854ea007) (ReplayFast.packedGroup 6 0x47e437991f70f16233c08490af0182031c8ff52018ffe1ff447c51ff8f16297c37988db1cbe21b42ac85570aaa2ae456287fb17e2248445491fd0fae31146248dbf181627dc31089af0b7547f63aa874f0d0542be75e81510b4e2c443018c49215d47de8fb8e0f00f604d40ee85c3017a3424631888521b20bec3df81a119b547de21c885123ee236a8f6c4391e62067403d81c1039231ec35491ed0d9e1c6a8fdc6a90e353c865468f20a3db10e403d819d23da07028fcca991d0947de6888ded23eb43643ba81a10a9e00c40e051f3901244828f8c245231d47be5e98c1685df0bbc46d51ed83e208da8f5c29502722f9a8f4c7870f022e4a8f3c1df0771479611e91e388c208da8f0c1f50381477e44391dd955e283a8edc00715622f645e785670fea253c8908986a3b3001c5a851d782fa0ee28eac5551d45474e0e0854b02f605fc13b854f059e180414a85c9001d47463a585fca39f09048c751cd8b8619128e5c6c912c921be517886f146102167388079010a44dc04b8168a39347245c786fd0f5e1fc28e4c7f30fde1ea438451c7905a219c3ff88f8a38b233c7a551c388ca0bfa8e0c4cd171546fe68d88daa1eb43d473846f998561be28dec74f1eb546ee3b691aea373232467951b7897a46d64d88a2e90df37c443d886ea36705b40b480851ab546c676f90f8a35f281c50685fd0d620f744a4518f81d2463c334917b02d946b64df8199165a32f28d5c1db235315945ee8b32a34f234c69951a58e8a08128d1c7a50e11468605a8602a33f442c2ff519d80ea05aa8cdc98f1e1a26328ccca070bfa28443a1919788ba277a8c7c0e9231d21be437831ea31f19a48c78168a32b461424a8f98a327385416751919a2211328c7c66902da461404080b50c02180c355918d9026153a8c5c0090016051a8c4c0310c0d461e54f8d37109a352a8c2c69502d9460e6f587550e9e305a67acdcb0f8633d28c0c24d064145fe2a3868aa2fb191c0278d08a2f719a46998079010a167c00785c90c0145e625484af22ef36c46508964a2db09ec8b64fb586623ed419b5175825e3d4a8b9c4790ef145c64668356a2df1a5403a81250b8621aa8b6c27f12c945ae0b681690246020a8b4cd3711a234ca8b3c24d057145965c787ad22c71bfc3f8516197a6398a8afc7370ba94576451915b94d2240a8acc7ad0f4e1a2a8abca8f20d1455634286870d4a1f343f5515397ea2db28a8c4971421338e692914f1a5e26bc671514f958a2fdc2dd514d98a6158c55c514b8dca16928a4c7f30fde1cf4384514780a601442064f77809a3dda885c049221545161b68373107223c28a1c939126e153a8a0c5691bfe1b3c2d2513f917622d4697513d938e283289dc295087201ec89cc815059d3236325856d191944de07280d9001d44d65bd8c88a267271434551319386330a897c8e911c6200a896cc19193e258a895ca95093210a4506851d08c63382894c05f02d9449e1ab82b716be2e02715c89f049e38aa892c12b024a003a891cd25158a34bc4dc8682a2431a6c29c47738ee6323a88fc9690f7a348288ec495066d446e4768518a23306940d1868b1fb3380c7ec83b8a22f380c106820902fa44560f183b8a0a308348288204a227239c384910ea2231e942df869ea21f1fcc65487f0a21b04ac09286012217009c007510982d205b40958125220f0214007510382d205b40928082a17b16944168f879026218a753ca6911362484715c8ff1836320270fc40f0395339629d85fc999f294c4834cc390aa21244014cb592a22632659cc19182e34bc12a8dea99531eac5c74c9b971e1a2c2a38606992f1a2c647c53b0c0d323632185bf0bf231dc2d2481b8066206a642c6a50c0d31ee004805100a63bec1678c79902a09da63bc70f0e061a2a63ac6d30d1531ce29d870f0b4931c62e08d4c98df259464b8bce98d7191c322804f0ae201642df81c7030a1a2a634c48f0799319e2e18c6298cb0dcc631888b0b860bfa631c6030c8a190c36b90d898c3125419b8e671d6a05ec7534973900225ca4f0c3b313c1317e1d98e2a98bb2a3c70f4c5b900242f20a4ca69029121760fb885c98ab2a6c6724c4187023e1a5dfc4a122052ee65df8bb897572efc5d54b45977e2d12581cbbf16052bce5df8af296432efc5904b4f977e2d3a5b7cbbf16dd2cb65df8b2c9833310460c4c3f988230fa616cc4118592fd66208bf497bf31045ef4bd598822f525a1cc4116852c266208b08960331045804af198822bc2595cc4116552fce63d8bf297bb31ec5ee4b4b98f62d2a577cc7b15dd2dae63d8b6a96ab31ec5aa4c53993631525cfcc9b173d0ec664d83b09573326c55c4c4d9936323a5edcc9b17b52d2664d8b4896a7326c5a94c15996a30525ceccb51739001e65a8006982732d46464bef996a2fba5e8ccb517a12f366598c1288ab2f3422a43f7979a0fda1e7cbcd079d029e5e680a6808f2f34023401f979a007a399cc4d0e652b9e6268ae695c731345714ad1989a2b42600cc4d180130366268c0c986f321461b4ae1990a2b82566cc851599309e6548c26983732a460d4baf99522eba5d0cca917412e366548b8c95d332a45744add99522b7255acca9156921fe661887e901f330c4074bb399862eca350ccc30d412e6e6618b9a95ef330c57b4ae599862b9261acccf1869)) (q (ReplayFast.packedGroup 6 0x28a44bf89faa4f736441aa8a2f05a226ac44652799a6621b46ee898d1e1a2cba93bc24d04962af293ac921115227fa939c0f7020a482c3235271919e04243c58a5f00c23bbc5b88b7516f232c46c88a4d18961f5c311875524df3b34936ca2913ca261a935c1fd0402180a934c2af1315499e16b8350a4cb067415252638f7e37fa930c24524b1497e07b8107157e0dca149cabf0525492e925820ca4bb26b4514525b86660b441aa5259848240da92bcf3121a149563558600a4a7155c2ac8d2f049e0ae415a83eb0521494612782b4a49f1eec3e08e450d1624e4503434986920ada3fcd18f048a463c3fc8a9f249b0904876524b8d3a4362924cabf02660dca923c23b1dd606846c35245900a3792921c17d04054906707800f02f6072a91fc55915b148f686c90d0a477067c6b850a58a3a429428d5239898a0d5a6f3cabf1bcd38061308e01066148de4a88a2ca46b138427383b89873098416740d39872034a919c01b0b1548c62528e09119e28c28e5c98d23961622917cb63057148b68ec8290a4570ae4914cb5f161d489e5a78bd6a44b185c2c45223898212ec73147f9a31e09143fc5221801e05ec0e0521f8aae160a90ec42b033e070290bc2091ae2139c0cf8ee0a2bf072c0e086d503591fe63fc918f0482457a909c513040648460ef8e66a41316246fe861c98d7249463551f58182031c56251f18a26380c0cf81c1039205fc0f991f50e35460e2aa855923053cce2818f331f81473e562824f0ff5457e48a90eca063135c0ce92089ef71e2c4678f190fae3a443a791fd1dfa36c4635c41b131d31a616b8e7698cb180419882ed22bd1fe663591f118d21fe463291cf0de63dec81851d1902a0cda7bdd18f02123dec036903714a62a343c588cf0fae125488e8c4f066609245b28adb05a20ae41aa840f1b7312942894c6b8ff231948f891cf206e447490884950a0e3f04136817d04d6352c101820d03ba08ac11390d9001e191c3688c6a98cb03cc3fcd1f118d2473c8e887f909ae319490d9213242e04e4099800f02f636e4101521b8ffe3eda90bceeb0342067c90d521383ba07840ef85d51cce180c0fd851298cb04fc63247f9a3a247c48e7918f21da2a348fb8a6b18d201b437987f902121e2c46790af1cbe030406385550ab22b148fe87d71892302c56986210b16169c8f647f9a3a2473c8f8918f23ee29ac8768c6900da1bcc3fc814b0182031c90b92118c6e484490981a1033e088490dd0d91c060822909c1350276003c0bd92132216151c0e0920b2433336c73352138c02181c31c9212a42f2a3425285030a0e3f041dd817d041a080c3a590d90456088c11386b9038a1b4432388af1a9620147a58b7f170236fc5af8e37240e09f489382b5082a485618883151e011fe68e891f1239e463c87691f718d201b437987f90c6e484407b8151161e38dc2c5851f0c02181c31c90d90342484e7708cdb03f6434a908cc630b7e170c90790d90d16181c35985470d4a0834007850d033a0712907c1a10f7e08f231bcd4b0c6e04ec31d81350c02152400746378c6e15142a4920b047608f40ee920d833a003a905c7b90f7e1a2a31bc6010c0e18dc86c81a104791fe65468a6b00da1bcc25285030a0e3f040be820d04061d2c86c822b0446089c35c81c50da2191c4578d4b100a30440a88b0b161e2c446e88e3718920d5c7a585890fae01143fc4c119f820eec2528a6b00da1bcc08080fb182231249058ad3240d47468f891cf1e6206748e884d7241304e490451d1817e47c48e7918f21da2a348fb8a6b18d201b4379920d02121e2c46781511d7a2c3c58885a71c6e31242c587d70a3e4742906d18f239e3cc40ce91f121da2a348fb8c690276482428185071f82152c0be804f241a190c32385fb0456081a906cfc10776129405f806d0de622bc6a58805241a05445858b0f1ba238dc7478e9106aa0d5c73182d71d2a39da906cfc1077612947988037017e29ac03686f301f630446248ad30b16482c5589207179e19f429c520b8de63124569858b1886364453585291d521e1c3fcc7810ff1482677581df03ee434e7338512982329ac37984a51f820eec60887d70f0e1e048698d25158a1a0c491920717ca2b4c6df8cab130e253c50b8d2f112e27da903c00717b234942c4858b23b6159c6578ca3129e20a45b28d9114560adc4d884151721434e12687f917ca2fb47a78b6505720ad420a827f067a0c6418e8473112e394a3fcc24d0b12162c2948c1717ba159c3fc894f10520ad45ad8b611ba232ac1a8909d130e0b4c20a8efc98231bcc3e887551d52334466c8cd31e9e2d9471b858b21a6093460850d3856a0cf418c89f50639319626b88e121a6319441983b703be0a8c8ffc19d1dd547de54c8f21a15a43ac26990a098d347c48e78f2108721254079851318d23f028fac6cf1dc147b628f8600a3a724944d889ad1ca53c868f891cf0de6463c7908a5f23f210e48f691d323ee47fc3c588cf0212017c0318069029e214490387d71892302c31085a70c0247d430152078212233c3c5874b0e9e180c30385a70a3e18846078c0915b638dc78c85830aaa47f459b8ac503b20b5405351d3a1da10e426b85131c0638540cf890923a548160ee8e0ea3a72f9c42888db0266383c8e9520391c2434a8ffd1cf23e23c8452f918f23da) (ReplayFast.packedGroup 6 0x1fe48c78aa3047e349a954d2a904194b4e6f7828115612ade55b8b5085df0a5417752cf800e0b7c50952c984ea355a956c9ad10e227f2693c7f910a21994693876f01e64b6495987eb011e05fc0e18fb3844a081273cc8330545349e3fc88510cca1dbc07986070c06251c6938fb306620ccc40d8e29011e1a940bf8de89a4f1c5429d92b2928f4b4c69548518ff219948c788511cf22a2c95f876f22ad21463fc8665231e214495f906c90a3463c3fc8aa30cca08fc3b792d9256605fc3438a97153a4ab469392d511b6214496785c92592383c35b8ec9128d4b563b792d50cca346c96d8de49a4f463c3fc8aa30cca08fc3b792d9256605fc34387eb25aa2a74956921b25b6379440188331a4e070c2bc8f9b0baa442c2fe52d98ede33b496c81e1026604e40078f3121ad4b6e3b792db25664b640998139001e3cc42a48606a5b71a1c2a285fd0c0e02bc2ea52d98ede1f7c67681e1046e06cc0ce92d79e62081296ac665027e23845558d2b0c8a4b4e2df8ceca57f08fc8e2d2bf1ff53ff67fe8cec9cf31fe433291c51a6e20b485f920111f2220c9694e759cf2380c73a52d3a55a1fe4332876f0fe635542fe870b005a153a8e2c7f9231e2a8c3b78a9708f212d411f8a9d14a64ab433291c511b6214496785a70b8217142e48109119e33b4959910102fe18847568c0f25a32f2c27f52cf8c0617f40168f310a9e067403d86a502fe070a8e2c7f9231e2a8c3b78a9708f212d411f8a9d14a64ab4332806d083a13fc5e08bc51ba22d7c52682b9056e0934127827b12124b3c08491c4a59f34ac3728ced131a263c38e85bf12a23c3477e92c5118a3a3a966c20d040a116c251500783c2401a965cd491a5d4b263b78ced1c1e4acc7648547157e47ac00752c78ab237aa962c0f7020a2aac32252c385ae225c4d6887ea58317fc31f85471f914afe676875b1ff94af64d689fca577471c69b52af9546199474487f30f5e2e3a956c7f90cca463c95692af047e1dbc38a92b98fd64acc3d7817f256e31cc0e18831033a15da95bc07d1cde4ad67988e4aa5673fe43f552b1935a28ba8ecd1d9051d4abe95687f90cca463c11f8aab0ede1c543f54fc98f563f22956c7f90cca2a8c8b4c76f21671c543f94dc59b8a1ebc3d48b8f1a2e1fca3fcd18f0ff219848599169048a2a32955c09315894aa622d81eea54f1e8c5cf8c3ca533003417c80a915860dcc8d8c401054542ce3fc8661216646c48c7824504824a9c6ab8d331086242494c52a7a0623cc2952c37300a60dba951c49108624a860be83e4a533135c2cf8e67084e0bdc87b836f02720a8a941c9af145149f66f88988a167463c8598245231e1fe43308d571a66213c12080f318c2167a92ec40f131949362b0895124ba453a8d7c9b1173543e65b28c4ea16742cc8c787f91bba34cc4278661048a2a6487c888111061de48d750b3a506233c8c781090f161fe46ee8d3310da355c3308245249a090493e80bf029e0304063859f1cce143485981df252b1d2c104459f8b3e17142e48c771cde07240e581a121c1167e30086030b3a167c86c81a1039142ce2078e672512110c5ae8b5b16c62d846df8dd11b22312c6558e9113c7278c23d830b1cc642cc1a9527da31e1fe46ab8ddd1a664a0c12288cf02121e2c52f92950b4e222c44386211d7a301c6078c091962302c03380611e9e36fc56d8a4d1886335478c8e9124fa278c3ea874f24f24a5e20d82af1cc60c6416a8dea93c7297c3eb86e90dde278a93ec46d08f6398c6f582d506aa2b9425281cd08d6434a4f1ce9124ea49f478089e31e954a568c787f90cc2355c6ee8d3310da4a0c1208a5f0f16042446792950e961f543aa874f0c0617f4798859d0b3e00dc0ce81c9081e49e46528caf1956328c7a7858f181636440a886230c42019c766914f14520b544f689e9063d4a563fc86611a66463c6ee8a5f25061e2c08492951aae21b4122924d1212233c60f84a50976130494b806700c24a6494f87d7188a31246218c471b7e302c52686230c4249fc236847b0a26398c2078deb0b6e49e293fc4c1097649fc93a892519c6398c2af8e76a53f017c26084bb119e1e2c52f86e50dd2169428f929d08f6398c6d88deb0d060b542db8621180e303c7a78adb06a609fc1558e7711520c7294ec4c10976233c82e8ce3194632fc78089e313f649f44928efd19aa398c6058deb0b6e1882671c8cf1ba232c46c886230c42395c671827f25370b541a95299894a377452f867f0dde248c3eb8c45188e36fc526927f24f211b42078512a52f233c084878b14be21b40a88ebd161a2c2c5878b111b7e37446c88b5f18921f5c37486ef252e11b423d85131b62103c34182b9056e16dc1269286a52f49d493e89ab17d6223413f82d106a5307e52f927b1616310c0a88c1f0fad4a562c686010bfa3cc42b790d8a49b49348c75293898a28c2948c5690b1a39142fe52838ff234cc2e0884f1a961984941918ea51734cc2e0884f1a961984941d2830c864a2c31f528f9cee2fac73189531459307e02f80670dca1bbc2d2851f251a2484454824f183d4a367a58f2d1d5149ee6e8927aa517090409a920b1cde31ca944c2b9056e4a1e1278f06a50b29344c352839a6615b42c68f311bd94a064928e52a4ff27ec50c898693c728644d789e30d06262420d8db0a4fb))) (q (q (ReplayFast.packedGroup 6 0xe2403688cf02121dbc7975337929e254c1485085906242128ccc76d221e1fbc3d587a50d161a9c3528a070bfa221c8cc53358ae24bac85f5333935a27e2998c9391ff14cbe1699058a65b39dc64e532b9aba2e3c3d693298dfa1fc2993c0691a494c966928cbb1a5e2704991c92113f14c8693b82b89e5f05443f787f3161e1df43728e371d7a162c2d38f2ea63f15c498ed2eb0cca45a298dc5710cca4c6697592bea62f092c20d82b8a62b040407d8dea8ae315c407447618ec22714503531384fe44b2988c1a900b94c3e2a98586a58734c41bb45718ece15c494fc24507114a460f881c0a4db1c44345522f833a0702866c9ab14193c7e4e28a0c8ae309142b845f98f82293a2b8c5f90ece0e6c97585711e3e43343bc8499141a271c73385170482136a860c4152181433608480bf00da05445878a4d16163644467878b0ef212645068a111356247c866843d1276145c1208fc0a19b1bcc52f898f145e103c25285169eb33f041dc819f04693c7e2fc877925d612645088f31048201f4330819d1ede34cc4279309155e070a2b8c2410ae1339629c8bcf0ffb37542ad8ab08ae317e497585711b96136c3e18cf11d36293c22689c7105e343c733926c8ae317e4672864f0ece0e6c1ca92eb0ef23cc406e8499033a04ec508922f24da1ff47398fc11d6224ec78f857099cb193c975926f1eb234cc4278ddd0b824a448668ce50c8631cc054814100a21de424c9309142207241eb894899cb1efc9058e4519c949be48687669eb3193c69985c1252218fa78fc8d31e3e352a2fcc767073617e41ca92eb1eb2090403680bf021205445858d9119623744937843d1e62067493684a509b63f04467878b14b23c641dd8e910c4628c4509929d8aae155470c526f80da02fc0848151162231245878a4d1c6e2d7c5858dd114d61bcc76385891e6215540ce8f7b09b649b42078e67056e0ae44c6844304f6092c8bb526d8a2e07f40fb81c11d5e3baa7bdca6b02123dea7acc5f904821d9c486864f07360e549758f3101ba067409d87fd245e3ac40e08ad10ae2013c7ac522f9cce14140ef8eea8ffb05fc0f885fba41608da2b8cf31027603bc2b886470c861efc90585fb0d521a9c3fe850b1cce338e0ef82068ffb06740e0804d0ffa219c139882f19c51ff63fe881512ee338e95190df191915c6418857100b6219c86c89770e36437440a881121be1aa495191e7040d32367e0851695a31c44382920b0d16078411b45f98ece19841208f31033a01f46999309038607240f885f902fe1414770930d13ab1f0434545f984823cc40ce807d0cc234cc98481c91cce110c20781c303e205bc3b3839501de0e6c4278273191a3dbc5358037017e4b0c639894525463f042d2851f0bf23b844ea8d870d722b343ea874f24d92b363b3839507362b443c588cf1a6621b4486810914d6198460f84c119c61bbc566929f253a3af423d85b715792b46033824d15a248ba566cd33183e130477e930f182e1a0c16a8db124ee37ac23d8af500ce2b32671c78b021229ac3eb8c4f1886311c2c78a4d02a235240338ce293ab1e2c46784431a661d9c486810914d60904330839b072a1c744ea888d05a24c3c3ea926da4de49b2987cd3314d6307c26092790dd21bbc77e86831b6211ec1258af51a8e0c6293cd2791e4e1f5a984cc770b8a4c22961c07d0b2a4b0c28281c8991b04ec646530d8f7607847f3805104753dbe21e819d00fa3dba985c921115249fa984c59d18ee1d8c2fe50cd8b2e4332983c1c31bd206b2982c7bb1fcd4c0e11e8eeb0f7607c463b81c2991b1d9c03e890d19194c060548144a5ff29344c652fd96aa0a4297dc9ad118628ba97cd2f5046a31dc55f81e125ef05f410352f5838608d40be8abea5e71bac65a52f192461bc44c7427184e20f641da89df141d4bbe55f8eeaa5db102415152eb922e1d9a974c77d0f221fac372919aa5cf15544a8862314624b966068cd6a5c7253c697488391062e42970cd4921394b7e75492dd919634ba96dcc19197626fa96ac319067a0aca938c19d038549be239847b02121e2c467875513ea27cc4f6927100ce49bc93f92d50982398c5c88db11bd62cac59a8c1905aa064c0ec895121d22b942af85b90ff549fe127880ea4e3054470d8b0b1d9a3644514526d919e1e2c084905d24da1f5c6228c4f1892310c6238f4f1b7e31942c78c0b149a463c96a81510c46019c93f526da0ba233c3c581090eaa4b5425d84c124da019c9378f4f231e37c494b898d0eaa04243c588cf24da49bc7a7918f1be2019c6558ca31816364467186231452157c4f49270a4df301c6528cd124de188a936c1511c362c2c5878ecd1b22293493652d5a51a3aa4033824d1593364456452c9846a1b3c11e52c38ade016402a824104694a1677d9234a31f0b5c44b831ea19723149614dd3a196261a6aac9871a4f329c5164c6592461a82468c24f0641220e16a8d2490a321447a58a21143627ec9428cc490a32dfc5c08dbf149a27ec3fcca17130d1d9e3fc866510a2349c69b876711c2346c6f28813102a4b546328d548ecf1fe433288511a4e34dc416918f25aa35543b388d111f24804442888306620ccc300803307b2153c96448d1a5aa21443fc86651a4e34dc6e988d110262054300833101763ed296ac85101e5463e3fc90bf1a4f) (ReplayFast.packedGroup 6 0x1a5403a8f3f03ba43440be9357248d22a63b385f7073e090c29a90d903421c144548d0382ae4d3c04b48a98ece17dc1cf85350eea1d8c1218ddd0cd20e5c013857102ce1a549a985c90899152612782b28a6b1d9c2fb839f096a299c1ce8669072e009c467878b25d615c429a86f3048622a43bc86030c0e4694342868918c6059c04b8d030a923eda631c695010217242a7881718c522a620e847909fe2f145268d4925e2387229ac7670bee0e743348397073e009c2b88535048602343bc81670c0e14fc04b4535883a12d453388cf0f1611e427f8bc317822f146c88b5f149a3b5451889af135a3c345188951131e1bbc60b8ea917a622a4127880f0572005429a4c5984823dbc62c849921a117de12285f69a2311bc5c845f78bee4bac2b8824109321de46468a0d1f82436c4f1ce670a2d17de122876712321d9c013810913c60e6c03685f7087a233c3c592eb0ae2090462c86070c06147c2d38621181238dc6468fc10a2e380c4268ddf033e1b947e68faf038932360be84910419316621e90d90d3a08040be8c8c93c737742fbc0270ece17dc12286f30212233c3c58395073601b472f855513c605445858b0f162237445268c491ef5278e3798109119e1e2c0368e5f0aaa296406080c723064d044f145f78cc215c43b38245072a0e6c2fb86070c0614ec29f853d04e6251412092a31f8234cc44588870b3e399c28581df08d52b360ef82088bef2964013878b0ece15c43308245072a3cb41cd874b21b21d8c35c8d330482167c0d08c77081e399c2858cdb03be1b5c101816f0376169428f85f713c62b340028061215d278e52c878b029e03044f14b2f9a6621b452c92790fae26bc6278c43188e2b6c6c88a4d1d2228a45978d49129e4a02608ce5d077118de62c84558b861a52013c0270c9e15c4688844d004e15c432786030b4e4bac6f68c1108aa1d9c1cf839708f212d41ce8a59083a1bcc27f8bc3178a432c526919b25e2352431b4ded8c9e15c430386031a2216fc63188170d6237b44a4844c9bdb318c1da83dd13be2832631ca07232e2842608c0270c9e15c48c880270c9e15c43b386071a22204c69988db10ce091441788330482437c868820d00123eba435c7bf025e062c0d091e3241d009e43580270ece0e7c327857124de11342e0934c95c3068434a889783ba08da435c0270ece0e7c25a87790ece0e741cf841d072e45cc53384ff178a293422a86f3131a254c9798bc31b7e1d2c327857124ea4bc4780889725c218de3c08e1d115e090c8b78c5888ab193c2b8926f1a6637b42e0853f224a318a0a0c079220d009e3bc84551bba193c2b8926f089a21346f685c10d56153c004800b004e43644358141241618fc36f86d1269d1156122928b0de629643a5864f0ae21d9c1ca839b048201b486c87750d721efc0d08cdb1cce115431b87d7188a313c6248c471b7e2d942c78ad3149a162c2c4851f0aa618048d785a702a2432c06080c72512476c20a92148c6f090486c81a114b2425c7e0850102fa071410186d1044e3c5222ac64f0ece0e6c2b8839504821efc0d08cdb1cce1ae403686f314b222bc6a58637100a12947e08501077605f40e282030da20734113869f0b4e304422a87d7188a313c6df8adb0b1e0d54748815106160c3c780445580da1bcc52c878108aa2b84893815104f60304063920688ab01b420a8455268e031c0a84c11829630429adc27506694d660c58fcca6af115c2515353a6a618029aac17b012d4d4e00581dd0242153c05e92470ffe117c17d5351831e070a9a7c17b03854d366318243025d319e0928c66a69738a410151a5a6961a540b380970a8e00c48d2868aa6973cfc2e390e0a693025c0ce8236a57f06a411e521584fa485415a51af821249ca84bd0d903421ae403686f30efa1e2c3c08ee1047a07340ee81f501ee04ec0e2800f0da2004431f85a708aa2b840a880c1257e32ac4c6919b144a28849a44ae1961a2c3c8658a4d23351156036841b082a4d1c0a880c108aa1a0c5628db109760b4c8d78b7f1c251156491909708aa12ec5128db114262e444c38b251a4a3294655819704fa432c9a58ae088ab425c4919207119623145108a1b1cee261c7318caf05a611cc22a5207a692481a84bc9231152149c93f9096a40f3d2c5bf8b81235e38dc6d88589240e4d2e2ae87faa6931fdc8658b7f1e954d1e5868b0f219638dc526858b235e36c47318efd0d06261c293894f1ced46be25d82d308e646ba5c9c9b1135e2e4a9a1c9af14593cb64678f191e5a4d124f1c0c70212233c9a18c4f195e332c66c934513c6130413d912693c74cf45ad8dd113c54d1625d91b4a68704244678b6515b60ae415b8f191d224cea9a0c8cf083610549a09339882a313c66c87d70dde260c99c84bb14614d060638109119e2d9456d8f191cc637ac13e82b5267f0c1c1a950af8212233c85781510dde2c2c5878dd11b222d7c78c8e9126724cf615c82b7267709f493b53398836260c6d88a29135e1a0a98fc92313ed4afe5b09289118a0b5c4d68897186d3cbe49c868a8ae303a497585710cca4afc79785710cca4bac98f932aa66b24e4508531fa63e1d9c1cd8f2f121a15c433292eb20d21db45c78c5b0f5a219c3f887ff1fb93cbe79780e8a637155c70d4f2fa6364c7c99a87670ae2199497580bf0736)) (q (ReplayFast.packedGroup 6 0x3d3c6c8831d06823aa23fcc23b0c8a1cec0ee85d287ef1fe446588c51cee488c3fc88cb118a39dc1fb87d7188a311c7a78b8d1fda398a1fbc8cb118a39dc4288a21143611cc4fb8e631996105413d83f68ff31fe425d84c11722349416a92691a7b1f5c6228c4f1e9e2b6c69e526f85560d4a934ca25143e27dc6658cc516f62934934831c8ff33d2c5bf8b81170a36fc5268c4b13ee1fe43eb5219915a2c3458891631b7e31244fb8a1b0fad48560d992099f1e080a8d1ce030a252e3620a827b12a62e328b1c8ad161a2c2c5888f4f17f636fc6e88c491fd63fb42fa8e910fae2e443c38c191dfa14bc4fb8a1f1e9545560fc81fb03ea077c9098e6704460712332c7870f02040407d80f7019608dc11d818f094a3f041dd85458a8a105413d89530ae32e545b090c08a8b22b429a8473172249dc6928c190a5e17d46018b7b16ca0c7419e82b48a6b3c046658b7b06423fb493b4027804e199429a8a9d0a8a15c28a4c249066915c62b891490c05388e3f791a30fe51bf637e87f10db21b6c0e283c907c626a229ac535004e19942a28571221e180a3b3cced0fe114d63b38535073a45541cf841d07160e5c01386650ae2294c5458a97096a11e427f8bc3178a293497885450c06181c2d3851f21964c2c71188cf25d23872711c5350a8a009c33285710c0616fc2e1869519da1fac31c8e22a2ab009c98e4535804e199498c8534a21f1fbc3f9873d19d9433e8c78fed063e0b5499250999ff61fbc3838ff8a0ef1cf43e650359b2226ac76a4fd18dca44027dbc051001d32163f79099221d21361dd83b88cd33e5c19a4637905e219a2fcc7af22c5172609d90ce86c33b841b082368a6b009c33285450a6a455a2cec7b10fdd14d62a28027154619942b885350b3a180c30387f30fde455481a459d8a8a009c55186650ae24abc3f78c851ff11516013876e8a6b009c55190be804f15c43b380270b3a24642a2844d109a18dc1c585f90a6a180c2e486070d2a19a40b3918b028e153c02887110d66070a334ce5d0e0a401a2fcc7670c6e17e42a28919004e15c486c87050486401a31bc2450bf3151422687671232243448b80270ae20e7c2fc8603110e090426d8a4912d6266c7f145f9a1b225a412084db0bf115163b38919121a245c2ce80270ae219a43bc86030c0e204c904839d10ce20044178fb70a8a175400580b920ee153a2a2d2090a8a1d9c48c890d0c6d2fa60b3817b224919a62a287671232243448b859d004e15c4904839707160e74334824317d2181c409886710023f42904c2450a8b1d9c48c890d122e16740138571072a0e6c1cf83890a8a1de424c8607142245ee409859f955e08322a2c2410b3e180c64685450b821f0c8bd5207856e0ae413f824f1a5d47d62368a10a3c712b413d8356a34b46445065197833e42828c8c9c713c5401e3e0910722dd3f46121841d0de611e45398be91fa225344b8898d1e2a32bc0b38b651796017c34a84ff056e0ae404984a7095a4cea7e8cfd11fb61f0478a868b02ce05fc72586949fa31a1c7db900697d31074379847914e61d2c86c86b903421f048b780f7012e340c00886d317d23f443eb8c45189e31246238dbf17962b4c526927509fe263c4c684a7095a24946f78a13179e326429c921f12c93f4620e86f308f229cc3bf86831baa2c845e781751fa213fc5e18bc1178a36fc6e88e3724ea14e47a586150b053f4620e8479094e12b477e8db1131e092c1e78cae97d3248c9788ca5195e36fc5e589fb09fe26ac2528a508cd319a43b3839f0c6f009c2b882430c6e45d2566d235149d27be0c581c492e7117456645458a8a3f4426d810900da1bcc53589730f821eec345868d02fe0814106822508da380c28581c507ce1a9430285a7110e29244a692090aaa15644f787d7188a313c6248dbf0b1e302c569927502a218840638be893df29ac4f791f523f927be08481511d7a2c3458788cd1e9e293477789ef130d25ce40084db1d36293c86d88871a1e399c302823d1dc2145c0ee81f3221607022a2cc8d09b645ec3e087bb0d1605fc725820d0baa25cc3028545100545ee26d8e9b149e436c1dc89dd08164c127e8cc8d09b61df47e88e9b21b6399c1dc8517081608f477081dd03e6051402481c08b3f09042cf516f95c2059a84bc1a1046d19860ce8ee08b8b248c67c459f89b643643e081a11dc2336c0fd89e28b3b1d9c84b839d0b3e19840138571122e24348bd8ddd1a6645bc30186070b92221c2e2853b0a7e1674007868b0c9e06940e181c902fa45fe1fc8440a2df436498481670486441e0d08d029f6f1cf47db50f3919a39da86fc097215f02340b35097848a167a7dbc7431a413ebe24d92349ef7077473781c2835706840d58ee11c52490c91a4c639d9248d477048a993ba29422cfc767073e009c54686610ae22434699859f0c06181c2e488870b8a14ec345864f09b6133c28081ef0411193e74d86d91491167e86c82410f82167c0d09218804f1d9c013929f071517de0ef818a8a6b193c2b89190804f4bac2b887670bee0e7c3348535004e090c4548ddd0c0e180c8d286850d121c140d08c631a06059a7b7c1151bdb09f41ab40278a6a17dc3348767072e0e7c0138571048622a46f68e5c9e2b025c0bd820521e607848bf4e5d8c0646943034ded8d1206843828d0302ce) (q (ReplayFast.packedGroup 6 0x3c1bd84d7092e3e3c0bd92129e5b2a6c3d9451599c22a5428a46658526347c61842c38a6a009c54c8dcf183e19941c48a5305864034819824109ae3cb48aa87f8a0671cd46c3500d8de61d2c3c587d7188e29346228bfb1b9e307c45680cb0bea17cc29185210b5616a46f8925d0482135c8aa8b770a250b0e54c85350cca0b0a7a8c7370ba50b0e0138dcf183e3d4412084390712480c26b82c323e13d461c482412406135c8aa813f10663bac0ce819f0545199612286649e1f383c8f04665804e2a6433283950a6a373c60f86f314a61d2c787878b0212233c3eb8c4918162b4c31086230b5216b42aa85591aca3c9c21c82411e5b45544464f2780da162a787c027153219941ca85351b9e307c120849522aa223428387f924161abc1018f8f027647fa3fcc4951dc219840d892088ccb2a6429a86f3004e294c3a588ad019619943c58109119e1f5c6228c4f18922fec2c78c0b0bea05442be86228ccb009c54c874b048214d46e78c1f12123c3c288839b0a1219940fa81c5044208940ce86470ff220042ba4f0f8a6a24240138a990e9609046e78c1f22aa2ddc33284390a263f040be8ec924463c9c1018f511c1d199606588ad0de6294c036908d0a46148433288cb118a34bc73b8db90fae31146278f4f16ca3fb47f590c11cc536e63c087871831199606588ad0de6294c036908d0a4a19943eb8c45189e3d3c5fd8b650b1e3fb47f585f321820544731809f020237aa332c0cb0482294c3be87810cca458c0a84c1f8d461c6a29ac2450a6921460d0934e90871bbc69145358a6a0e2442889091aae210c699824109ae307c8aa8b771e1e144c09c8e67084e0bdc8064c1f98ee1cd439d8fe716ee06e42894b2f82664392428c38911c234cc120813f09ae214487b915505ee2ddc8694535848a14d244bc135112d14d60138a530e962a646e785350f1604244678241122e24246ab8d33109e48ac0658f2d165e45545bb8c1f0a0e3c3c90c90330405307e28984a51f8205f410181cb1d62165c0578c1e965f009c0658d571a661d2c3728c770b2a2cbc39b873b081e307c5bb8db8a45748ac8aa888d0a0e10e46308f0f1f1e03b4757819d00aa4252915c8cf02121e2c529874b0dca1a8c63b87d7128a1cd46278c4918862b6c6058d910c464d1491581b90a0e3f9a915c495119e144c2528fc114620eec0be8c31129e254c4a88b911ede2f7c2b2521981524c047d6c00901e93c9e10180a91d613c3e11d8735248d2dde701820116ed14d612089090a6a0e546ab8843109e21448aa888d18c2109c7c7829f0ada04ec03e819d00b9223624a85131f8205f410180db1d612146351920b0c6514d60138a991212294c3a580cb122e355c29a888d0efa1ee49058c770d1a1aac357915516ee488c7018513081e399c2218a2110a224841278af70dd23c3c13d8953056626245b08caa9e1f032c4568f269443019c126922b02a12146699886d1aae009c4568a2100be16940e18553031e2142446cd3310da009c54c8dcf108625dc6ab8917019622b4529874b0c664554787813b026a0a84737800f21ce00440bd934f0406072c0c7802d081e399c2d284430aa62144490824f111a2bdc37486ef197e3c9e79389af13ee332c5bd8b651fd60c7415c8b9105aa01846924f279baa306458b8b9102ea2bd265fc27b12a613041598b6117292bd623d8feb1a8e2bd257bc7d71e4e3522446c7810f0e1f4c1278921115a466c6a28ca5195e11ec6df930b16ca27dc29682b304f62e4a428cd3310da355c01380cb115a214444686e90dde2bdc4658d2f1cee2f5429b85f518062fe45bd8d911fd6398c260928e95ef22b494684c115ee26bc65f8a2919a23d3c5fd8feb0bea15162a28b90997f22b44a7897f1cee27dc7318ccb18472dec7f54af79be2375460c8efd162e34bc5c8817504fe308c23d824b15ed28860658151161a2c3c5fd8b5f0bea1514903488d9a6621b46ab8027165e49e43eb88cb0cfe31146978bfb17aa14dc2fa48518fa622340308781019622b4428919b05aa32945628bfb17ee16f42f9488d8f0e1e040658151161e28845af86ef1832481a319cc770b2a1cdc31f45359a6621b46ab8917004e2a64456890914a61d2c07b80fb020248648aa8f0f0efa482c34686ab0d5e2ddc70182032446144c775840f1cce063c0ce81b508861694319888d0a6a248412789f7199632fc5b28d911f5a0aca29ac10101f6032c0a68534911b34cc4d589af111a49e405686e9001e305c0088deaa447141c11881c49e1f08ec32385071f82165c78752198d46165493950c3a1824cf269eca1713ed214606588ad144205440308d3d119634bc5ea88510fae31147a78bfb1fd617d481483f690a31e1c4288923183134f669e878710a23c3477e841504f63a442608b83172921461fb926908f62142510c8ad161a458c90c8bfb1196248c2fa8d2f0a8b2f5429b4535915a14d4465834b068a34bc692824d0a8a0c7420d8b7516be0ac229ac8ad14421f5c37490c3098249dc29a847b0a89430e7548cd119a63d3c5c68feb24ee1512510cc431442364493b895314511516456854506960d1418e8b7516be0ad22a2c8ad14421f5c3748545068e0d0418e8b7516f62d7c99c82b08a8b22b451087d70dd23aa42a28cd119b226bc6df8b65218627da510cc451886) (ReplayFast.packedGroup 6 0xd422f5c0270e961d5c9a0936715221a2c0f0921726e2482c39f85eb26e7054c50645eb8e964d740138205041205ec2368d71012e067c0b28eeb0716129446788830bd60d429b8d36f040a08240bd8d71012e067c11b521783c21eec90b936f9e2203849a4488385a6220a2f5cb7f1e9e0c642f5831aa6db03a42df86510c054d8e3739362a6d703a467d80e6a6d343644508764a6cf05fc38881caa6cb29f472d8d7122794d8e37286ed0392072c341817d02f62b146d8809308864d8600781a307714d7e22780a115794d7607384a104114d5e1db840312d6068c7889353a6a61ce439a8daca6a708146b38f950e8236b29a6c9fd268f351c66353418e0a07240e5933b834a069c99853398f1e1e346e548dd9a42221c46e533182fa05ec992c3b9001e110c0498abca63b1d2c7928db4a6331a5409080e9263248d40be8e4b21b21f04570531983ba08ec77587c1035e436472553098e3e1a5c34152eb8cce4ba65409068a57f1f0495f52e190fa16f48a982e8a0cb1d3434143fd9e463ac20a9cf131ae207dc0fe849902a60ff483292e1038941966b881f703fa1264789815307fa4194970c23f033d33be32c8ceea5ab03e46f552af914a240a832c1c11d5e091411f8d6f9e8608da1fec3fd07f235bc75781c3047e3b841228f429adf08fc775433f94fe35ba0a9cd7107ce128424c81fd03ee123423680bf01aa038478880e90d2a068c0e181c1081e062c1fd83ff08560fe40a992af067e356c7759065114a241463f8c891e9e2f2c18f84ff05a2090c25b836d1502058483450659ab64b841c58d1b20ca0db25cdc21509fd0cfe95786e5006e02fc5cd8eed1dd613fc5e18bc1178a3d3c6e88b5f149a0cfc085898f25aa34a4126927705a60d4418f88991e0d4abe5298a7714f229843389068973702fc07b809702aa0cfc5298a7914c241a219fc4b309fe2f0c5e08bc51e9e37445af835506ae0b4c16a827f1dde22ac7a581cf04861c520e7c06b2679054e372846d017e22bc95781cf14fe29244e28ced067e054c0aa8d36867f090c77541cf915e4abc970803714c2232c46284b5119e13fc8928bc3178a3bac7a78b5f149a3bbc455898d1cee1fec50a81cf067e0c2415941cf9e9e0c64126824b158a398c0e78b9aa5c3356c1c58be6a55f22bc4528a77255e4b844608eef224a3d3c7768d92a5c322946ad837719f60b4463f92b79e9e0c7a957ca77103e26346558dcd19f54a7e45f88bd027d063624c818ca51b0b4405680bb063e2294302528b89ae0e1c28d527996ae494a939c6b5142149a60a882b9056e00fc07e927707de254c51852599afa1fb2923c91f13110d863a38a0a831b063426b8a9b0a2e1dc41b05223926a26228aacaaf14210d8626b8e670653077c1388206831b0dd426b818d0a2e399c0ef8271040e080c3bb87650d1606847758361027204cc75786cf269e003a138c17b03622cbc775418d86ea14445418329070e0e048aa922314ea135c0c687770eca3c943458907034232242c7827103ea07140e086cf00be484e11e8f5981ee0542138c1a106c23bac367813902663f34007418d89ae484c138818d040e00a40bf817d01ea04cc056823b1dd61b6c905868b1eb21cfc235418d83be07740f081f101ea008401581c10342067c345818d077109c690984d701ba3cc40778139033a08f4775874103be07c40e08eb1256e0134367871b0d4e48ac86e83b907ca09cc3ff8270a45725dc41a8801201a0dda909c4d724260822911c4d7017e032c43487792427077c0f090d1041a323409c819d02fe0ee411e868b05361b6486e5211827e08f28ffcaab047547c633a91c395561fb28b1d3310fd9455626b83f3952a452a0cdc3f30086066a8a5c43d0a2d439636c86e1047927563dd89d4a1a724dc5044d87876e0ed4006813305ea49247b3836c98232ae458348398ada003a316c6ad129106364a1818d07c90dd61ba84d72422144a1bac4d706ea08ec77586db0a261ecc5418f2d036218b49058777040d18b67f08d8686eb135c3d98a950c5a2a0c529832906ea3cb407b813f027204cc3c58afd117a003c6448c7d190e434c2c78cb11896188c2a981df02f6484c798820710d23abc01686770e9605443eb806d229518b626b84390a250dd626b85130872135c3d98a83025a0ca441c8c1117ce2214806823b21a6135c0968be705ea41fc1ba862c982320e426b83290a2604b41fd8c111cf1403605b91c298230fec0068057009a3bac0b2846505fe0ee44448c109073135c3d98a830a2604b41b690f707f620e41518057009a3bac11e816502d618b48a2888103be0ee4608c3d718210ca626b849706f6403419490e506da43dc41c8f2d22aa144c3d983fb15060a8c0048057009a08f40b5862d228a1ffc75a832ea2ab40341bd90e521ee22bc26b832906da4964529890519122d9413c84970a26103c1598249065d43961bd849709ae0bac869502381ce0cda785c09f1589347e0128336982307e45074329a01a0dec24b84d706520bac68f851286530ca41bd849709ae0db487b8e15052e0a540078665100622047858c108ccb0994197432986f6125c131832f09ae098c8728021065238548118029092e0bac55983690772200c4a0866486530dec194836ca1cb0dec24b8336a0470a5c1bd82cf105a408a806c1330272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c28e805f225205ac3ee9393080608b402883db22bd1f760fe81c08bfb01b42f582ad00be103c2fe81c103921c5c20a841b1c5e1f74338839f225207f428e47dd80be01b40e081c91c5e1f741c9901c8fbb017c03681c1039238bc676871700ca01ac7fa865b0cce1f74452939b19122b6c83093a109b64c12830c65b272a4a2c9ba84a51fcd3fd67178ced0e2e01b4032806b237646648878c89070e2b6c44188bf1fea0d4c1a8939f01ee12947a1823c9c5f33b438b806d00ca01ac5298aa30fd21f7c54d8a8f20c2228c88783870a1238bc44188bf19122b6c1a884c51fcd443e830806d00ca01ac02f912902d600a46ad9125012e4e7c71f8afca0c301b402f8393207a44a40b5904515fa22f407180f71912356c5d4cadb247117f603685eb055a0abc02f840f17521c5c67681b3082a106c2fe8a5315461f943f48a9b151e41841c9912902d6038c06b8fb6a0c301b4032806b1146418488783871c5e220c45f84c519122b6c1a8510f80da017c894816b00a23c42830c06d00be4184096838702d5418645f88ff18fe3d3c9ce846d03c2081a2fec1b319da1c5c37f85fd033e3d0c67690610fc6078470182068bfb01b4247818f00ca01ac02f910f0bfa46ec32d8667114a4e6c6448adb27434e7c1c384d90a354e7e441811711820d4a9cdc9071d3a29a4835c38720d546ee3af9068a21f19c41cf851b02d6100c028915e8bfb01b4032806b272a466463f8c7d1e9e3fd445e879d27224e6c5c787ef221e1cfc2fe8fe108da4e722fec8a3140e17f440b91baa73b01b4032806b06420c6c05f8883070e44a29cdd39b1afa1fbc24c8fe0a7371c749cd846d1fc241829cdc8a514ba0c8456580c527331d64691519994ba241c57e88a511464662247c3930a3a123c9c95395a72a404e1c390129753017c20781cb02f62ea2862c7f3218a1fc29cac8bf098a196c3338117114a4e529c9c51d0a36115c20183b8975301b42f5805f081e072c032806b1752025c0be819d001e067c0d0840f1f820ee40f4823b1ff21ed435a939311ce26a49cbc82f11e54e4e20a841b26492ea603685eb00be103c0e582ad27262ea41dd841b11ce4e5c3f987f10d5e431636d90c4a72f239c338865b0cce4e5c2528e09080622f41dc84cb08ae045c28e8357072637444528c7d12014e5e28b817f1c0612642059388a72701b42f5805f081e072c1f3841511ce05f41dc848527254e564808e3f06ad4e4e28e8517070e0e7c1c98e0927261fcc3f88ff30ebe1b6c3e65393917e196c3338117114a3a4471f89009753017c20781cb02fa2ea29c6c51d0a2e13c41c34ba980da17ac02f840f03960194035817f26761a2c3af936126622ea424c8a9b04121fcc0b08fc6a6631e9c54787ec9753017c035806500da0abc2f5840f039605fc99d868b26c21d7c38e939314ae4cc40d18f11001e4e341048093114211b46928ac5120e2ea45c88c7f18fa320421089b1097a36fc6c88a4d13f227f44c289811246374c3cd8682a663380c99883b90412015c0288443017e03a40738b91114234944838c7f1e9e0c7416882d5070e132c1b6539380da19c41cf8aa3225207fc3f953918dd615544a88baca64b067c0ce9324a70f0684345538193521b84345873b0e821fb292cca9324b14dae6008c869e831c5c5498fcb1e821fc29b4c4b7096a04b29a0ca930eda3f2a2f5c06d081e17ac02f841d0e2e07240e5817d02f601ac0328411082e4d049b3868b26c21d7c9c7938727020abc9b59368a6c307940f39360a6d702fc07480e726d6229463f8f4f09f60c829c7c671153a1fca9b4c717271a1d7c104871d270e4da29c6c75f0cce1fac9c5c73d0c054da69b488a511424d729b4c46d0e2e241c63f8c7d1e9e2fec6df8d9126d24d74714840b0346003c0498d251bd62b145588c9317222fdc57d84a9019e4e2454389b113fa27e43ac8933182e1fdc291879b0be228bc45e85bca71326a4408894aa70f294c53293858f4e1fb29b4c8a508da0c8418d80c505a2220c6928d5b1722110c1dc84a30816100c2038a9306ee26a4408882d10c917ae20b841d08220abc036806500d6017c20782430bd629ec9a093670d1607849c293870382067c0ce8f11040608142368d711c521d2c9b48cfb18fe3d3c6df938386420c6c4fe80c527054e1e02f806b00ca4d049b3868b03c201b40be817b2702025c0e48eeb15a22afc339816702d60e840735385881e017c03580650822105c20e934126ce1a2c12181e10bd629ec156806d21b203a487d820502fa05ec04b84f926fe22f43c58905191231f456d8d91145e4e047758abf06ae0d44087938388a22af29c0c19f033a4cc29bfc7bb246a08ea9bec37d1c75411e06b9046a6f328344cf8a0ea6ef0674110800f01c605922f5c243082e107420882ad055e01b4032806b00be17aa9b1c12d1c763bac06b80e324194bbe0e081c90d521c1434545eb881e17ac9a093670d161c740f0936325de4ddc3b2873526de13e49bc839702ca025c0bd81c126f7080c0cf8e28a6ef103c0f092ef26ee4dec27c9378a6f70e5c073820526aa05929bcca73004e11e4456888306362dc45bc8dd118960d441a787d70efa18649b7865d1c854dde0f0921726ba4dc4533877d24161f5c6278adb096a4dd2977c38b025a38ec788819d0a964bba9bac8cf1106) (ReplayFast.packedGroup 6 0x111420d888306a20d4c25d8e631bd6043c04a93a50ca1111652988bf21222a549ce88a31fea0c6c1a88353077a111404a8abc9feb220c16a93a715621d5c6f943e9a52e123c52985fd00da17ac156806b00be4eac0b280f7226a24148308c8918fa321c56d8cb118960d4c1f48a9511da1314097878b0c42188c052857f26e90fa694b82ad226a017c03685eb2756059407b848f14a624146448adb06a641841f4840f1fea0194035841b11064eb289ac40f00be01b415685eb091e294c94b93ab02ca3fd48cb82af00ca01ac45f88c1150623b43288415083622849d68907226a4ea27fac0f7094a418445f88c11c1213547fa53ad892a144a9d5c06d01ce02fc94b9197091e294c2fe85eb055a0abc036806500d64e6c63f8c8918fa3d3c56d8d91273a105420d888301d24e96452831ca73b294c54a88ed114622fc848831d06420ef44415395a72a3a1a94bc40f00be01b42f5806b055e17f42479197252e404a9cac0e301ae1f740d1800e9c5f356c0948e2ea0270e1c24a80e70a26059471d84d11ab604a48095297870e294c02f840f247219cc4528131120e059463f8c7d190e02fc7888f4f1b22312c18e903106420b442368513094a136426884cb0f1e0ee42a5817d00ae072c56186e5115e18243eb8a2f146220143ab87530e9a21ec6f88a94a4730e1c074865102ca38ec07b8d5b0252048c3c6817b039607048af86e50daa100c98e851320a211b424c868711461c6c4838ff118fe31f464388bd1e9e32c462586230c420c843eb809b2305465e03685eb00be465c1c39129a25205ac8ccc0e11ab5465e03685eb232e0e4c0739128a32f123c52985fd00da17ac15682af00ca01ac02f840f232e2a0c47688a3082a106c483888318fe32247a78adb273a4ea423680e902ce03dc1a988c1224a05ec0e581c1041a1b5460f5197891e294c2fe806d0bd60ab4032806b00be22fc4828c7f191231f47a78adb1b2242448cb8a950836220c1a88353097603dc1d88167176e02fc23f9296a32f01ac032806d055a17f42478a53117e24146448adb18fa36448488c7f1b7e3d3c15788a3154a465c1de93a706360c843ab93a4a32f17ac1578421273a2e9c2398a12a1230fa41f68e9106a238cc9d58a309feb04bc892812b1c5f06048af4ba98a2e465c11e448f80da17ac207848f1c5e0e4c1c38ff50bfa0ab4157806500d6017c84880e902ce4e5407b8ba91182241463f8c891e9e36fc56d835706a612941f482d51106466428b4ba981ee03a487d8125224a04ac0bd81cb0382457c36a93a1076e102c20190d9114641444839353191222fc5d4509180da17ac207848f1c5e0e4c1c38ff50bfa0ab4157806500d6017c45292390a2e4edc8488a6f0eae241c63f8c811e9e2fec6df93a727520f9c1f693ad017e0c742fa82d505ae148c2be8d251a5e44fc61353b7894a230474e8c8915b60d5c07b811702ce3f049dacf11033a152a848c5eb081e01b47fa848f1c5e0e4c1c392390a2e129445285fd055e0194035805f212207042a5817b1c123f048928a63117e1e3c0b38907017e31fc63e8f4f1b220c8418e8a31077a0fb444150918806443c06a8f11033a069478993b50396081c23081ef07724244343871b12754ed6789817d27670ee491ec4631419443e0b38e4300a24494809c17b22bd123e03685eb081e404c207806d0bd6443c2478ff50bfa0ab4157806500d6017c91e8651114a48e428b851d080605840ad93ad275e38247e083b914c61e3c230845f120e08241018c7f0e963c4c98e817b17f606942c0800f0bda4ec62d380bca75f05f464681cb0daa3c4a9d6c4a5247222942fe806d0bd60ab4157806500d6103c5378757120e31fc6448c7d1e9e36fc56d8d91274e4ea41f69027117e3a445188351275702743c78007160a046a813c4db1c1205f48138c8ca753220c18d831d08e6031455e53a787860ef44ff5239914a17f42f582af00ca01ac24c8e0314de0f9c4838c7f1e9e36fc91c523d891e19cc46080e9272a4e6c63f8c891e9e2b6c9d088a3247a145c236832106364e9616a8e4ea47b129420183571c06045c0d0819d24794e8624c87790a2e0824646840308c20ee29caca6314de12643bc8517191a3822887cff50bfa01b42f582ad00ca01ac02f840f03820724372910f070e0e4c9ca85172742298c53a8a6f1c124bbc49d89c514114e8e2fa8e510b054e86252939b191231f46438adb1b22312c0be8e091f8222fc3c7835706a21f5c517809d022e0b4c16b87231a4a194465d8757137d4e562f58e0300be103c03685eb055a17f47fa910f0a02056c1c98387272a29bc24c539580da4e547a78c7f2737241c48288a5118219429cac3e700da17ac207805f03921b940e085fd055e019403593950ca2229491c8dc19b82241a9cac8c1120a31f46438cb1189611b424c81f311463bac18d878d022e0b543119375a3061f5a91cc46d114a0c6c4418499078646ee3ab89fea3332ac41e18afb08da1264451832113fe1d5c068510f8382147428d87dd07b6129422b81651c120ee407b8a6309a222fc830c3571c7e24127fac5fd00da17ac156805f081e009c1cf851d0a36129422b8e2f0cba3fd40e081c90fba0f6c37281651c123f041dc80f70f1e13444678357170a3f1c625875714b21f5a7fac40f0a3a12449c94e2f80da)) (q (ReplayFast.packedGroup 6 0x504e5ce8c2b0ded50463da87eca3ab155c8ea540f8d8a207c7515387847608f40f09386a81b29ac37487d6a817088c78982069a7b32ac6638d3d130d4d364d88473269a3fb241cc6450c8e173c41c5409a416191432385cb0ad21a2aa03ce03040550162e687450e6e03d41044fa1801a15b47d05403835e0ff2a00c757115a17d29ffc08d08894ff6788816899eb04ec67a4ef7826a3bda9bdc1af26f54fee3d2875f0fd54fe655587f0a7ef25443638a30a7eb08849a553f380123e3c78984a1041208340f081890d15344623a8d10a7e30e6c8fc53ef982e2f4c29b53ed8442080a9f5cfe70372067c7f153e9873a13ca9f3cc1919754f961cf816aa7c74f843f5875f0d154f863b587eaa7bf1d7c0f08204a7bb1d1410553db8e96461c10653d9949a2f1269dc3971a7521ce43989bea7af002478890d6a7ab05ec00580090d2a3c448af820d04060edc39d81eea7a73c440b34e19942638629e8c6ed0dce2e4c1088807182632629e7c46d279b039c1994e5980ca39629e5c61b0c4201042b24be9811a15b42b493071e222fa29e4d12502cd4f1e60c93c5997627029e1cfeb1a5224ca9e0c0bf02cd4efe5c892771a4a033419053bd88f242461cb90909f0b3e1434a53bb88ee2e429a1c47715793fa60618d2490eb3b0c07c80ff0bea17cc29085251d52349443a8d2f1fd2253c9a153b982fa3e7a9dbc4950666080c175817d1cce0ee42688512a74b1ecc28e83f927494eae546839b21153eee21e84991bf2145c7dd89a89bf325ac4b48f1326c9113e050844f1bf14ea612788ab063917f626185fca5ab03fc96a46f9973a1be29d2c45f09e14e7e3798f26a73b3a1c176832ea73718b419752e1814a4b829bac241043918b65048a0d07c22064316512b873e1b94379808d0cde42560b6906f82d63ede0e581c9005302a40148fb6996b32d4341482192a63bf22f5c9b11726284c2908ba70b160fa420f442f924a263a10ec42f004e0e7c89585eb212a2a64410821d122a41ba61bc9ad112a16ac4618c3680f305ac0b480791e214ce68848f1100f204ac0b551d3918a3aa2841c46d1c0612541f388ad1a3941be52f87570fae310c6c88c4915a6302c6228bfb201603dc6a5906f02da41f402f808d119e377c841506f81ee1d5c52f80bf1e22039c01b8129115a408426288cf0be617d471986230b5216ac4a8906ea01705a406a907e9a97049489280e12309347642d89fd23a627fa217c39f085e1ecc28d84271c0510be013839f0bd64ce484a8a5f22561294217846d0932380c24a83e709a222b48058d1d1a6e20b49cd8d4b109e1bcc3eb8c4526ea36fc95e539b94be23e4436937510421f5a9baca5f188a310c6df8d91237a27fc7868a309a3b297c337865d0de6045c3eb92e71a3910be25290950bd60e7c28e83f9085e4dd41dc84cb2736402e45788cf20154e6e1cf851d081e009c2f59339212a44ac410938394be1f5c57b8c43188e36445268ea91246263a9bac39f08621472217c3f9073e4dd41da842f07ae13c45c587ff1002346c69b88670cdd4dd61dc846314122834356881112914ce63a58757230e28347e387b308c6399a8c3c75709314256546839f2129420e6058ad3210636a2895c39f0f1e1e3499c8a8d201508762f5839f043a253c895421d873e0874895ca8d212b4224701909e843b17ac1cf821d10431bcc046866f02d605b4379866f011a1b940138f1101c20154028884f212908762f58a5f004e08746218ca3104240463ab87d690430e7c54c925d1f8d08762f58a5f1b22087454c906b11964a4a10ec5eb14be009c3ab87d71b2217ac52f839f1892311c5698a4d043a19748088a3111962084098816b00be162404650118cba0e7c25284c50262238483e8373015a41fa10ecd911962297c4648a311452130c25e89af130e3bf42af8bad043a188a805c65d1a6d377e291858a8e23229c44a87fa8bd7009c1cf90110bd61e3454f8ddd201610a408b8ff10f92233c8958a59087a147423684950922380c4569393080a461c94b86e50e221c143eb8ddf0d163114624805f1b7e302c0e089fd0c4207cc7e9c9ab1fa54a5e0e2919782fe4e226efca590f1a009c3eb8c45189236fc6058ad3237a188c3108e590aaa16b46ef5187873e2a7c214843d0a3a12449c985eb1bba009c808912b1fe2296480588cf094a045c3c68dcf0402012c0e086e50e22017c34a8da50fae1a2c0498c4f18921c7456d8c0b15a63dbc31185551bbf35946ef512b887a3f1a808c74b0eae44aa025c43d0a3a07140e5804b2726100c0d683dd202144d637385888bd70e7c2f55129822e3d2a6cccdcf183d17f625e8b908bd719748c344c78e2e36647e5448f872a2a3462b43e9881e017c035806500da0abc2f585fd091e294c1f4802715320e7c5468a9f0eae1054379841b098e1f5c6228c4918863d3c5fd8dbf1816364489a91290cba404c456919708e6398c6f585ad018a17ca8cbc8ad270544a6036805f225144d60138bbd1fea424632e903c9feb233c9a28e631bd6043c2d68620977b22b49d444c78f1e1e2c32e8445825e05aa1f4c48f14a617f42f582ad055e01b4032806b232e4a5c1f48393273631fc6448c7d1e9e36fc56d8d91088a2a0c47688a3082a106c9d488830ca20c6c460939f08e60d4426383b11779111652988bf2122) (ReplayFast.packedGroup 6 0x83262ac2410ee21c5c54987ed1d9e315411f915298ab090411f87710e2e2a4c83a87ec84170904008823f18aa082c5298a5d14ae3844767914322a710f424c851d0ee23f2c34586db25de0b342d183a30cea03cc01951438ee241d624c873f14193b3e34290749c231dc47e590b70c9a1e943d5868b02fe3844723475b898a322463e8b3b15b636441aa8357145e28c44d783f512a23b3c227821e841722fc4828c550efa1d6c00188bf098a041463f8c8918fa163c56d8d9102a20d541ab8a2f14620324063801b0032277c43d845107ea082c1738b690762314c44d892f101d3ea637291530e2931563ad8241117e041462a8fa922861b948a9c905191232042c78e37246605428a1c105117e09043ad8c551f52382c11f84c50fd61fb454d88e7120a322463e8c810b1e364471b81510192006c00c864d0b163a9c3ce86f11d51382e70587709f53294c52e8a571ecb1c5c7784c5584821c5462a8a5314ae3bc63b887ec98ab090438a875b047e22fc0828c550fe21fac54d8e0b8ede228406489031a033c0c0a84c558eb6090445f81050cbe03247b281508eb708fc0018001048222fc262810500be053c0338069002a004c21c87150392072c0bf875b18aa194c6808e0b0fda1d2c3b888a114ae3986481936b0be9382e3ce8a531536239c450890318fe31f45fd8cb11b2217c42fa941714621c843ac8ecc9a0301a40338d0114ba217a680c1050482000c11f805f00ce01a400a80130eb610e438a8ec90392053c0e5817f18aa1f849c9838d114a1b6c345871d0ca61e740c78001117e13144818c8918fa2cec56d8cb11b22087c1ab8f19282e28c40ed89df0d9246a262ac18f117e13148628a531536239c450890318fe322463e8bfb16762b6c6c885f10bea0d54390874b0eb21fac3be821f14622544227475b8e2a10e40e5817f0392063c45f84c518aa1d6c3b7865f14ae1fac3be86db0d161c743e5890520c23a9c4368c8918fa277c6298b3b1b222cc410f934503b51c1e3f58fc90d1a1c1c7058ea898b3512466a4a3390fa0b9c8a985bc8d971b2c0cc49df904e24144d1ca311b2231f240dc465016e07ba2cfc68b19da277a14ecc0d0c45082e25080bf0ef20a74105859f1f520cd22cfc779094239842cf8a0e90332064557420b84161de405f881b134607bc05c945693bf069c0e449a384161de405f874528ad25264a68a5090371de425087c7817e0822312c7ff23bd082e14e8779094202fc3e3881b0c0e18144a4820b1422283c443874313be2a0451986791a0218942e18ef10411252605f8779103618143e384a1066a02ec4ce820887c30174007420b87c220644a48aaf0d0e082c05c81ee933b1d140f7481b853a1de425080bf22f61de425080bf133a0cd440d86b3041926763bc84a1141e1f1c05f8209016e3e523e3c0bf0ef21284104829d0ef2128405f846908ca283c19a859f9032167a14ec779094202fc62c829d13461f1c4ce8a0ea263002c05c94528f8f02fc62c829d13462a4c3bc84a122624d944008887139222048a186030c0a1a1435986790f8e082c7ca800d016215d43245365817e3d141045131817e39863bc84a108d208224d1c779094239846b48a0d142224e48a189a32262330a8a1c8871112181440d8334a263119c234833528aa082a4d1c779142228347a289df04161d0c302803122850a76a2c8779094202fc9b28df914fa0ecc6b48a0d1422270c4e2893910061a2c898945b1ad623ac14e8a4f13461b6c206545b874e0cdc199827500163e5aa2cc0bf048200ca641ca2f1906335262cc0bf047e00cc54a8c58a8af180c2cc8604a8ab00bc13a522d8ab2155c9165453a2861812a28ca872655513e3ff880110c9512e45e944a82f305e44814aeb939a1a2a039cab115d601caa26c4a9095e398aa25c79d1ee50c9e193836f105a0c0a963d2c70b0d51266e688fca2b73c046638dcd22b547be3fd89b11b61448649191ef2241397e3cc85551cbd317662e868aa88f37f42c34eab91ce3aaaa22c35506ae0b9c5b48c5305162ae2a21c6b91e0151065b58e62a87f1e54341543d96a20a3aa1dca691c9150e64b58dad149e22046c7481784f20b3a019c76d1536125c40b8032a86f16fc2ff5435983250ce64f8964a8632d7c52682b7266e2622a17c53f01121692a16c5870b1214e63488538a8572d94619475b8e26197c473843d0fe62e3c3ad86fca84350846bd542786f60bac196454f979a3c1c5a394268a2b3bf44c440338a2a153c019542988be0cca95ec94f186545461bd843904c23e7c2894f899312248c37a4c41871a0cca43bc34f06ae21dc173454f8eda2a6c8a88a0d08ce0ee41f0894312820cdc1bd8f97001602ec30186050a9e197a40bd151141a00cc7cb800b0176180c302865f102e3e22019ca9b0eda28348a88333066a0e34153800b006618143038743110e4af228ac37b06662acc17683b31f3e0dec1db876d1536145419b915118822064153894900661a1c3028607257b1754326514d911e4af285dd14d21750d9e13182cf06ce0cc2a13c2b7056a0efc12f54259bc63532a11cc83178d50864408d4ca83f041c08288eea83b0b448a4541b9696398a735c829008a39aa2aecc1718322f4c6f58c9f0a7215744048cf8a83312fc1ab5417917a1e743115415883a1c5a468c89f11a1))) (q (q (ReplayFast.packedGroup 6 0xa7614e8b84a5bb1964831527d918a4b727c4c357118a16f25d2c523115617c2392c259079649f220fc20b004e213c0828241047e2a8c1cd8439214e407423684991c06032c45683e702a22c345878f4f1b7e29348c783211fda354c52a841f124a3a4c12c8eb713124bc46f8441f94aa2e446f78ba5083e4bcc9788f010ea230620e8c1d10e4a1cbc69285250bdd3186414858693471a6c3488986909f09041058d5713461e741058d0d098a041411f871515461fcc3f8875f0ed61f3486286b90dae37b402f8e6f0126377438a8aa31a1a1fcc3b88a55004e34cc427886d1f124cec5858151017e032c630901ca67729544678dd1196236447b7835506ae3a44311934504fe15945ec8b67000e284c17380c9083628827c4c8cf004e0e5448680cb1d7a05442d3927b161537b601381c30b4a05ec42785509347082c11f844e8eb715b42b49448889f2a8c85b420b889e268c120820b0eb6194c6f68afc8eb7082c120844f047e268c52e88bf098a04143ad89051bdb22fc2628105191231f456d8cb106ae0114a0b475b806e1c543ad87eb120a1eac644944915b637b46db475b8e2a4feca29876f0ed6228434589030ad2322456d835704fa36dc61785a510ae002c2a8420b8482113c38a823f1346297445f84c5020a082c4828c7f191231f45fd8adb19620d5405280992896194ca298ee50fd61df47e4868d0eb53b963a5876f114217ca620c1c9039605fc0bd868b034a003a617c439248207240e581a521c1082e4d18a5d117e13140829061041637ac6208ac5185e2f84227823f1346297412088bf098a04144828c7f191231f46408dcd1b7e2cec56d8cb11b2229341aa92330aca505ca298ee512a60fac7c48faa9dcb131445f89a314ba48cc1058ee523b148ce4a8879b14613b961058007164a2ae45988ac517c237ac6928241089e1c5411f89a314ba22fc262810503321594a0b865328a63b945179345043e26bc0ed4ee596da29743be87950fd6305c3a5876f124622844fb8d3d10f611443488d2f1c560b9a620c241089e1c5411f89a314ba082c45f84c504fe253c91989df051224146db84390ca6514c3be879b0f2a31fc64081c903964fec3f58c171b7e29340bf874b0ede248c34588a113124e9c99d444f847e268c52e820b048222fc262810520c2241463f8c8918fa32045fd8adb1b2238dc5268355089e31040a7806300da50fca2c8deb1dca47644ef879b0f2a305c6b286f10b053b964a983eb1f5628c497986f11dc9516621c805f04f2297416a80a505c612541c690a7059e2a6c13288a1060617c440e85230b021fec7d58ac7051d50fe52e88290afa15fc7d591d9051e02941718ac70be222743fd4fab92a60fac4c64c41889e131408288bf134629744828c8915b60d546408e3718fa3644658858f20c208fc10581510186032c6208d25158a2db45f08fab1052516469782e70a4611442c58a2f0de21af4a1f545994ba21f443d944b145625442b34fab958a29744828c811c6e31f46c885870b12148c29086eb0d061e5451789df2245310624a80bf117e29744828c8915b60d54168906104fa3102227c4c5020a22fc4d18a5d120a322456d835518fa3644658858f047e082c1208fab02a2113ca0b855928b1113e26288bf14ba24146448adb06aa02643b78c811c6e31f46c88b3b20c2193484d945b145e28c44ef895312a251744d78e6b0086162410f86f1089d517604c80d305a60b5c9b291d8a8b71df43cd87eb1cd6515e37285889f5709043b784c5020a22fc4d18a5d120a322456d835505a232045268c7d1b2232c4830823f0416018c036945728b2193484d8fab05aa0b4c16b8d251a5e253c4ef82890efa1e6c3ca8efd0fd61b944c354598f3a512c51780a510fa5162a2bc06d00c6131408288bf134629744828c8915b60d546408a4d18fa36446589061047e082c12087f728ae1e74a258a2f014a5166396914ea8af1fd4168864d213624847d582d523b2254c1f589889f570e347d54c738ede197c38a8c7328ab3f243f55453953642daa24d3fb288b4384983536b82fe072a9b2c27d04f63c1c6928deb1cc62db420d82e72512227c5af8c8111fd48ce3ce89dea3bf12541044dbd924a262262fc77d0f3a19343f74c559d2a162460a8bd90acd28ce1d981851b75268e1208c5523be268c3af868b047e239c5198c5f1c0528ce6de817d098a041445f824113461dbc62a8a571142240c6448adb06aa31f46c8858f18fe2fec8ef875f0d161d2c38b820b11ce10f462f93890a2e13c44a686e1088628c451581c90f2a1e7443d805f216e054406580c3146651148a9c5230bd936f612089a30ede315452b88bf1142240c644858f0e2e04146de8151047e017c21e81ca9b7b09044d191df0ebe1a2c05f8203047e239c21e8dbd0a2e118427849a384821c5c4d191531346090462a91df0e2e05f411f88e7087a1fb49c485170db246a62029396934709042628c5523be22fc8d4817d047e295c38b88e7087a12543f6938911461df44a689a3120546a638b823f087a12440e281cb11ce46a424a51df82fe1dac38b9153047e239c21e8495092207149b391a9a72645ee1d182cca2a7083410380ab1d6208fc21e4c5584821c5c3b88a930fda31543d287ab0d1605fc723823f09323844016820ca28702fc06590758942) (ReplayFast.packedGroup 6 0x212c061814f056e430413e827f000e349464c8b9112ca36f2734d141151e072c0be817f0b3e38247f1450b848208fc38a814322822a3c22784d90a16072c28b817f0b3e380a285c241047e3b7c0a18a8f202e143445280cb20da42dc08387152282113c2078e670a1610f42218a211096362c345817f20a64c1a425c6b90f5a1fb43a5877114d2241c63f8c8917f636fc2c78ee502a216b42d585a900c234945628cbb0d06270498f453d951e421c3f9450d847e09040a18a8f1cd1050e227823f0482082c76f853d028642dc80b8107117a212c2078e67087a110c52e8afd18fe322463e8f4f0b1e2d946588d912896505c2868e698cbe45a2286c79d020e082c0658c2f263616b42d492690a1a01846928cbb16da26fc1748a2927524b8a425c241047e082c76f844f0a7a050c85b88bd0f3a041c80b87150392072c0be817f02f63e7c86285170cbe126470188a114ae068c2058903001e4e2463f8c8918fa024c7a7858f1962364428694168a7b1c5421c81cb02f6215c63941438286090411f820b1dbe113c473884b117a1e740838a9b14a61c5457e8c7f191231f46408f4f0b1e2d946588d91149a512c98d94170b5a16a4286853d185e39a40308045056e103c0e593b90a8139a60038d2517b234bc2b2892112a21af44c34c2f8192019c0a8453d917a1e744a7855f1462129426184bd0a82103c28a450d819605447f5806700c2001c6928bd90bfa48cc518894f0ac9050e120823f089e082c473884b020e2a6c76f87150ede197c3f58c2f0d721b5c36d85a50392147c29e840f08721444733850d0a0e2bf485e897d10c631fc63e881d106632c41b78be71d16512ca0b900d05ea050c9858209006e02fc72b8565144216e47344c2f8482197c38a876f0fd608fc1058edf089e239c42588bd0f3a041c54d8a530f9a1c743a08c2f285e169428f853d18e62bf485e886318fe31f4640881d10663d3c6588d91149a512ca0b9193081e1444733850d0a0e0dbc5f384431d16082416882f50286228c98580bf063a00dc7505193848208fc227820b11ce212c0838edf0e2a197c617942f0b4a14f46398afd18fa32c4a0b944b190229346c88c890b1e31fc7a788631066207485e851f0ede1fac3e6873d0e3a22f43ce8a9b14a607240e5817d1f3e1504451930b0c0602fc7988fb702a200dc0d1837707720b44221831d055e3a8675089ad0b7228bc755c4c324ed3a8672b86bd233531ce1c084391d923e7c2a091a304ee464a617c241047e113c10588e71096041c76f8553282e32c463e8afc90971c54329884b0eb631ca425c71528be194c76f884b185e37fca24813d0ada42f44be8fa09bff194c3d58569217a25f467e484b8ca61c54005800d28921a142b485c38b4a204c2a8444f847e0904737844f0d0a170c3a5876f0ee2212c1058edf11423aac85b86531f9204dc7508dff017e032c05c837b276d3b7e5518ede9d57041c425820b0482170c3b8876f089e1ae47378db700be08fc4508a57117a3aac48185ab191231f42c78b6519620544a0b80bf0196177480b849506f60bb4473832d04920ad4753884f9052011472b484b8482113c38a823f151e1eb42d187f08b8f078c10145c38b46090438a844f0d0a14ec0838e6f00be08fc3f991571546239c1058afd191231f42c78cb102a2512c05f85a7222e109c26885410196180a2a0c49506f6144a29dc65328a9113e0448e6f04821c5411f8d8b0b8e05fc794846d092a12647018427038a100c203853b019622b42e190b7089e294c547850f0416212c48381370c1231fc1b685411e9e4a322e1c23f1cde09046c585c702fe3ca424a84990a7622b4065871500be041c0a88cc1190e170c2d191568b873b3ca2e87ec8a77362c29d85c28b8f09046c58e6f0d16213c32f80dd0b8e180a427c2410e2a1a2ca2f8107047e362c998820b1cde079402f9077109e3ca40be81bb1f3e145c0a88aa311ce33046438afc909f08fc1208d8b1cde1a2c0f290770e2a517c083933100be125424c88ad02a23304643945d109e516c8ef545f8ca64feaa2eca531546477e45e8902a0ef02fc06591de9b171d7c6c54eab820e08fc120820b28961e7445e8cb11d7a31f40658afd1d55170e38a865f01ba455c3f585ff20ee170a427c2410e2a08fc76f8d0d109e41a48a08d8aa8b71c5452b91410d161dac2d190b2a2831d7c9984ea180be08fc1208a5315462a6c4838c7f19122fec6df858f02a203dc08387150ca64fec2fa85f30a3e169c8a08e6f1d423f246ff868a9d431dac0bf8ea108da3ca28a0c7150ca616948a0856d28914e962f885f30d2e14da98dc79d118616ac7b951f58a46093c4558c1d0bea0c8448f874b13e647d2852c06d26353b7e6868edf21492ad61268525156949f634d8536a14b0e2469b441f8a4a14847a58c1924f9082e20f884f0416009c2628105048208fc55192dd0f3a429424a8395274a1474199832f086251660768f82a14b233c03680cb02a23af470d8b0d16162c3c2c785ad0b5216ac2ac85550aae3d3c5fd8dd11962359478c8e9124ee4294a2988ab20aa1c3460e874b123e27cc50854539e9636a43fd8ab502e236c2852c46d093222b4777441f8416107c02f8241047e2a8c1cd8439214e146c852901d1c0612441678403102b205413b943f805e070299dc6f118c9)) (q (ReplayFast.packedGroup 6 0x3e7c09e906d071229740a18e670886109c207847d00da090486d820d222e1fb40bf817b001e1df47e48037020e22f457e8c8918fa3204506858f16ca3644526815105724bc4060824f0db904f60a1823f087a399c2218427081e11f40368105041609045298aa3153614444518ccf191231f4640858f16ca364452682b705724bc413c824f0a320824106911708ca05ec00792a506da00dc45780f7027a05443ce80c10dbb3aac754451988fa08fc0a1824115462a6c4518ccf18fa3644644858f18fe2fec529806d020a1d2c3b780cb0a1b054410a821710e911f6082820b028608fc1209017092a0dec5518a9b08fa228428c87e50dba01b46678c8916ca268c7cf85130a1a103c73380bf05720924a1349a3847e04141058241202e14643f286dd1b161d7c24a8143076a10c40be81c5039606942bc8f8f03de080a36ec37b092a10e48a8851309a23e7c764939d1c1d146611f8241020a082c80b8a9b154611f4450837b092a050c22780bf01b63e3c28685071f3e05f428c8e0f052a3c246184519847e0414105844f01b609040a18495202e2a6c551847d114202fc28684cb1f3e05f4103899d0a0e3ac43f487df0dca01b46678c891902163c71b81510b1203dc08385530d3d143680b8aa306f6144c20784391cce01b41758ccf1912163c5b28151056e03dc13c836c889f0dec24a844e88fb0dec24a876f01e6113e1048c8d1f3e10be2898e6708ca0cca082c143047e0904547844f19da1d7c8348105085e11f4247867501e632341068e09037e145a23ec23f04822a3c217909f020a041c2278ced0ebe41a438e87170dca050c23e867501960e249d5806d02a22c345858b0f0b1e3d3c5fd8dd116be38dc8fa90c1262e396479385890a4215548ea86831aca231c6ac8db088fb10bc120823f151e113c676875f004e3c7c0a18241089e1c5c11f8a8f085e04140838ced0ebe1b944518a69120e3224640858f15b6293423e81510a1a02fc833851688fb29a4036806300d2428c21c88c10a2e1294704835706aa0eec16a82d7110634941f58289259510be0828107048208fc547844f19da1d7c834871d0e2e1b940a1846d092a126470183e7211210bc01388a314d2241c63f8c8918fa32047a78dbf0b1e32c471b8a4d08fa428c4608519029e018c034918f063e433c16a8557229e187a28cc105047e050c22786e504821c5c5478ced0ebe41a4083846d092a126470183e7211210bc013871d14d2228c4838c890b1e320471b8a4d08fa428c46081510b163b1c2c48e5f1f5203042ac855d000e248c64c8cf888fb01b472c8f2702a23b1c2c4801b01821554003855d193225944d1442f8cea032c4568389275601b40a88b0d161e3d3c71b8ec71ddd0416120823f151e113c676875f20d21c5c37281430cb242fc4f1847d2146146408280cb0dba31fc6448c811e9e163c526815100c601a451e846d0932380c18f8a6907ce220c749842e947b113c120823f151e33b43af90690cb211f48518105217e146406587170dba32242c7815100be10e428b8e0909aa05f46468f291f5a457a36ec9e30db911f611f8241151e113c676875f20d2196485f89e30e2e11f436ec90714d21b724f1c8a10dbb126478f447d848208fc547844f19da1d7c0a1806d217e1e9c3728c891902163c71b85890aa6143423e941f02a2032c83b849503ce278a23ec47d1d351436120844f19da1d7c11f84d91c12041464680bf02a111f63a3874320ee3d64324444f847e09040a191410a7a113c286843d08fa00342bc94450dba1f3c32c46dd847e0904547850d1cce121484f853d02861eb43f6876f0cea246223ec23f04822a3c2868e67090a427c2278143081e01b429e8c5d0e961dbc3b88d8b0d7211f408386750712123c06588ad02a22c345878bfb16be3a0413e82b688fb3174120876f047e14347338abd13a23d444d5853d0fb2362c3b8874b151e113c0a1843d099e110c207806d0cb22284534890718fe32246df858f16ca27f415b82b9078a28f452786dd0c9203dc0a88c2f0186032c9698bb508f928f6120823f0a7a196422781430a1a10f473384850ede1dc44508a69120e32242c78abd08d21f646c5806d283e28f431581510dc602fc0d88202957b090411f853d0fb2362c3b8876f151e14347338485213e113c0a1843d099e110c207806d1b5a193c4a688af283e244c33a8a691af23db47058c891902163c5b28a4d02a20adc15c90c11312030c13e83cb1579317611f8241151e14347338485089e050c21e806d22821fb43d887ad020e1a2c0bf8207041a11a405f81511982321c5068c5d001200849834c5d951e317480b943b091d317607a80271146212e53489068a1b113c120823f22822a3c0a18e690af21434425876b02fe3ac4828484b9c064504547868b0f5a1fb462e87708a1b145c2678e0903de05f4285ceb10405113e120823f151e422c21c82cd1cd1050e11f82410e2a113c0a18e69087208fc0a18241151e1c542278e691cce1214221843d081e14f4686850d216e041c8a0850b1182212c6c5868b0fda1a340bf877d03864c1c103818f006e07342348a0d14d222844838c8918fa32042c78b3b19622934617821f1ee6188c25f85ad0b5234945628b910d061af4635484b8d721eb43f6877114d222844838c891902163c5b28a4d185e) (q (ReplayFast.packedGroup 6 0x1c509852b1a5e22c44dd8a2e90eb03dc56146dd8ff619064a98db08bfb0ba45b787fa8a331c14936450b9fae1a2a23ece090a0224ec5044327859e015c120c8330549050e1c08439059e098413291511f3e0c9a09ecbdf1a4a14942c3858b0dd6159a083d375154504161d983db20e103fe47387170a3a146c02583db1f3d03e6120823f020a082c23e80f9214610e45298aa31536228c4838c7f1e9e04f407f805f0a163e7c76487e50fd2041c28c40ff81fe04f411f8241020a082c07c90a31546050c473847d14a62a6c451890718fa3644644858f18fe2fec7a783810872054451e80f7042a085c43a874b0bfa380c8d18f9f02fa32347948e0f1d621fa428c45fd8702134470a851306da11b469840ff827a08fc1208105041603e48518aa3028611f45298a9b1146241c6408e3718fe3d3c1c0876f020e193428c805f1c1e037488b8e1501fd14668518a9b1546228c21c850b099613442818f9f02fa3b242a58f29040e457c3ef8051133a3d52083c13d047e0904082820b01f2428c55188e708fa294c54d88a3120e322459d8c7f1e9e10e4083879d147a017c28584a50a063e7c0be854b040e063c286c1cd043d142e1c08513234611b470a832104920b3a09ec23f0482041410580f921462a8c0a188e708fa294c54d88a3120e320471b8c7d196231fc6df8381087202fc060814f0296032c063876f191a3e7c28991a308da0f9c70a80ff117a505ca258555159615643908ac5229e1a0c43c892313f103fe3b7864d01fe1b94676858b0b7e147c2ff40ff991a3e7c9fd87eb1f9205fc8288205016e04dc1b640f988fa050c11f8241027a380c285850d11ce146407c80bf01962af432693fb134637a42bc905081f308fc120850d1546050c23e8a53027a1264451890718fa3644644858f18fe3d3c28781050416380c26883e708da01b4190831f02a20b4407b821501f203fc10b837324ee22bc8da450d847e04f470183e7093211b423e814300da0414105906d0712295c451890718fe322463e8f4f0b1e364428688d106420c7c0a8824d042a03e407f82171a4a49dc4d882db145e22dc697450d847e0414105906d0712050c23e813d0932295c451890718fa36446588c8916ca380c1f3806d048203040a580cb018e1dbc85f8c5f117a505ca258559245a001c69282b7056a2d4492983bf10f217f4517450b847e04f470183e7093211b423e814300da041412086e50e2e33b452a871d0ebe142c06080cb018e009c451890718fa32046588d911c6e3c9c2c4850d217e317c45e8559289649345658deb0d2e305a286c6e50286090438b847d0a16032c013823f027a12640828a551146241c6408e371e4e147c05f8ced0ebe1fa455e94368a170904676871d047e04f424c81050e2e29540a186e50416380c268846d08fa01b42858aa30fd2143c4518a3d199e31fc6448c7d19023d3c2c78d911c6e0c7c0a88f270b120b4407b821501f203fc2a98373222222bc9198d648a170904676871d047e04f424c81050e2e29540a186e508fa01b4105906d0712228c51e8907217e31fc6448c7d19022fec2c78d911c6e29340a88f27042a03e407f82171aca21d44a88dd2827b11f40a1806d020a082c11f8241027a0ecc218817d0a161c5c676850d0ebe41b46468f29071202fc51e90bf01ea0024010915e8a1704f40be823f08620ecc1da81431b76072c344857903de142a09ec105041608fc1208f9f027a145c47385190a1a19044d18f290db9268e23e823f04822a8c54d88a3199e31f46c88c890b1e31fc5fd8c8111ce1464529816f02fe1a2c35c89a301962af47e4864d0fd52af623e80c7029603040a1823f0482239c551806d1536228c6678c8916ca4c5c63e8d911962294c082820b0f3a22f4a0b944b0ab2001c6928b510bfa494c43c8a2e934711f40a1806d020a09040a88107042a085c7e487eb0c9a2ad443a92d50eb21d4460b4641847e04141058f9f027a145c286847d028609045518a9b1146333c63e8d911912163c63f8bfb1902239c28c8a5300da1a1c38e86410412081c05f816f02f60544083821501f203fc10b8fc927f6193455a940510ea2b143a48759135648dc341464183ca19040bd86dd9d620832320c1e7077207943449361001e07247bb829b009248aa286c47d047e050c1208aa31536228c6678c811c6e32242c788e70a3201b43728ced0fbe1fa479385890a3e154c28687450c82054405f80cb0bfd190607b81070d3d14360a1823f04822a8c23e8a9b1146333c6408e3711ce01b437285890aa61fa43ef8ced1912163c28c8209040e02fc0bd815101ee041c32094050d3d04f611f82411cce04f467681e7203104f611f843d08fa050c0368241027a02fc2868aa31536228c36e8ccf042e3402286c0bf028601b4082820b047e41b41c4850d134628f608389e39a022bf24d1c2410fda11f485f8fc90f561e940bf8f2901ea002401094448dbb041411f843d14ba050c207847d00da228c4838c8918fa32042c78b651b2229340a882b925e2085407c80ff049e09347548d25116e22c4697450d820a29740a1847d00da09043a5876f0ee23c94286413d828608fc21e810504163e7c23e806d048204f4836838914ba1b743a5876f0ee23c94065850d920e31fc6448c7d17f6163c6c8850c8dbb041411f843d0416) (ReplayFast.packedGroup 6 0x12544838c7f190e3d3c6df8c4b237a45344fe87d71362468c37386ed07ce30645c98b6d04963fac18d809905d1277e3ab878f120e31fc6448c7d190e36fc5b28d91189627f44ff89df0fae22dc37386ed27a224bc5f54cdf8ca24202581c04b11ce1cbc21e82770a2611b44768a95020e294c26288bf120a31fc6448c7d190e3d3c6df8b651b22312c8d1849507ce2c0c84489df8f1e28c48de87570fae27fc9e886e70dda0f2c1e1912d13be0aca581c78f017e03a47f5875727a21f5a397c43d0e3202345814277809623b454a88e7020e294c21e84a51f3e140c13b8719011a07240c784030772110c22f885f102a1cbc581c65720de442240ac8a3114203ac199472f8f1e131e08b88bf1206322463e8b3b15b632c46c8821f06ae3dbca0b86211462028c397827f0d9246aa13bc04b11da041c7cf88bf0a061294473878f152a294c21e8277120a322463e8c8715b632c46c88c4b146228bc4d784c7022e3a4450286ed0eaa1f5a263c78f117e24146438c4b27aa31f46c88a2f135a26bc5188c8915b631fc5fd8f4f098e449434a900b012619443ab88a10fae1b9c3768683173e2c0c5f885bd0be617b400d85231aca033c088841e898f131c3c793d5224a402c0b28651017e1d5c3eb8feb1d861b9c3768b9312ba2faa263d3d501ce44940b2427780963e7c4d28503087a36940e481cb08060ee422f84c7059e2154017827701ce337a263c05710920a92025c43d085214742528f9f1c12115c27883e7080a131c45f804b0dca1c5c38c85190f1e298c38e8fc7092a228c4818c7d190e32c46c88c4b14621f5c3aa875701d2205450290898ca2352c0b44a05822e3b7c98990609297045c3104815887a147424a842908024e4c6d28815059d012e2148f9f087a147422b8e0909e2101402589a910221ad44a58fc6898f10f410e86710e2e1fcc2638a05135141de1d983b5087a423c8508a95271941c6190900f0be9419e0bf817d246a4e1a829c27b04fe45da7ebc9351832324a7d6c46d04060824357817b03620f540dd8eeb046e05941fc920b0772117c7d6838f1f060cd27d6c1bb02ce05948b9867312313dce18882b29edb2f2c6014f578e9a16a42f94f558b56231c3104f1f83ca03541044f17848609140f09370947f0d3430d4a0392d23c4c8824833979a0b6c6f7476194fa20cc3b0896914823d5a3b0c761138a14643b089c714fa062c4d44761906629f43b089a91b2a28223b0ca7d0ec21462419ca7d140620cc4d48a3f03153c26858836e9aef199c9954a3f94fa280c41989c71b5a271c7558a7d140e493c121876c906729f44b48e4510661d845088a07138e35da501c99914fa280c7848a3e940729f450191051e13271428c4eab89323aaa76fc8c10aaa1e143114edd9356281a501ce4514061b3c6d64eab94fa1de45084e93856a0d441268882947f282c6d686cf1c8920ce4e18a068e4b26a451f91048c531ed4566462790660b3a120c3bf0e4907b60f6805f0482099e1ef81e11a6109060f6806d0856479a0f6ce9304ce2aac036805f1dbe362c0f68ced04823b846ac842b1c424062120c19f033a06e40d983b9040e081462f84851c52003c1d2802b04820b3a0f6c05f1dbe362c74981ed155601b49f187ed0c9a3aac0cf83b90c5208ec22b82970362189a314c19d033e294c09a85c9045a18a4920817b081e10e421f8207040a35c4714845d005a2a9c67d8a510e9232044a6868b149a3b744c44edf95563b7a749caab00be3a4c76fc1a10dfe3aae11b8ea1a69e1722749c06d0cb22aac9f18e93037e189a749c65915564f8c6768d8b00be081c7498457243a0ee2749cfe7033e0ee422e87490b96236a745c4191105397e6018bff1796331c27f84131a39382e1cd851a8c4f2aac02f83df1b1634c46ac817b033e06740078c5f077107b6036805f03da189a6bcc64d0bfd20de41b857498bf04d42e68d790475189e1ef8aab1b1634c40f08d59033e06741dc8c5f052e06cc0f08aab1a5649043138ef71af3118c3a44d598382225c11b817b21c534c6676936b0d15317e22e84570e9218ec11d4631939a1d221efc1a10dfe07220f6caab00da017c21583b918be18c42e48d3102f6070c37f8ced03da0f7c7704d31955606840dc93e298bf2aac8f281b903622aac02f81c30342077c11d83df88ae0a5e6c5820684cf2aac09f826718b909a61b982bd06ed099e036805f086a152c555813f00be01b40d0819d052e0f7c385843504d2003c1338363270d09a602f806d155606840ce829707be06cc6768435027e07ac11d836307b209a430486450fc6081a1b1cd6306c619221efc435027e072c66783df030a358c345864903d60d8c11d4297834201b421a805f052e072c66781850b9a1a2a14bc5a7033a06840368435077604fc555805f0e2e33b40d985cd0b7e1d14007823b04ce129426b84e91ac629841b186470cb2317c1bc82cf052e0c0c408849b07c9317e09f806d00c601a402f8cfb114a032c63f8c891e9e2fec5e58ba518be11e427f831f0642104c12e8b4706d72ac416c8dee86c70dac1b182ce9a0320444a24ccf839607240c0920c98bf2aac3b88c3118ba3b2424f8f1698bb2afc11e823b033e479a618c17d02fe2afc565d20b270d2af6514894f12a2159251ecdeb0b7239da4d1c94f12a625442b38bd917be))))) (q (q (q (ReplayFast.packedGroup 6 0x131438287171c8a1e3c531890518fa12646c8903b26f10876025839f072603fc45188a5087a1d8449d8e09140503fe02580ff05f6087428c89c5087a11f4501c4990a2d087617d804b073e1b9410e80ff070e0e4c3c78a63098a22fc4818c7d1b22126498e896da19a28ba397c3af12be4b6a285c401053d0bee07f849900960e641cf843d0a160724046869502ae05740e2821d01fe0e1c1c98517094a25b43c78a63117e240c63f8c7d17f636449498a2f1356434ca278865103a1cbc1db83e705f62834531874b1e261de40fa931d0d7202f437689630b4e44b464e85ed1372148c73b472f917e1e3c28b84a514c6240c63e8d91145e322456d8c7f17f6024c88b938d0e963c4c3bc81f5263a117c35c86ed017a169c2f9872f0bd925b670488f1927626a45208a028a17063c10e80ff00960e1c1cf8399072610f424c93d50a2e1294201850b0e963c4c3bc86b9034a1b84788800f1352204449d83b91c12110c230845f0f1e298c45f8203263a240c0d78c8918fa2cec65888f1022e131c310821f0dda3fba478c8bf0f1e298c4818c7d1b2228bc6448adb18fe2fec0499125221e02f432b85a710ca1bb42f985ed103a1cbe06685231e960444891450b887a03fc24c85170806012c9d9817d191a05740e5421d80960e1c07f821d087a1c5c0b181c902c212643b88fbb0a2e0824506840308d213c210ec7170ee21fca07fc43d01fe142c38c821d232e10f42858719011a0724370840b01fe3f9442388f28a1703fc0258387073e10f43978a6f120e31f46c888f10a161464372804b073e1cbc5378907190e312c63e8d911962322456d8b3b18fe36fc07f843d174e1d2c3ab80e91fb21d5c28c871d0dca25b40de81b316052e9e3eb877d0f1e382428b8dad08da4132581c3e700960e7c5378387072610f43aa817b01d2277c3c6811711823b7c3108623182e155c5f9912d147a48c486d8352947b21f416a85ba93bf19449e4496d80960e7c537843d12da1d5c3a580e9076e0e1c1068d67040a140434a81cd26a607043c784c5031e068c10f80f7022e19449e9496d876e012c21e87d70f1e38249a993570a2e05743ee450b80960e7c3978a6f120e31f46c88c7f1b7e03fc1c3843d12da277c3438a3d1352375c48f86b50d62142c0e581c50806058c0ae85170c0e11b48dd4a3d887a23c24efc43d271223c6478878f1fc923c64a68a6f11e23f924b6ca6f0d0a4e244a689690f1e23c626288bf14611cbe07f804b087a1c5c397868527121b8436c81c902c61fc2397c717009610f46c587f302c605840e4936727124464229c40b035903fe21e80ff0853124428b421d887a1c6404681ca81ff0ecc1da804b070e0e7c1cc843d0a0213c407f816302ba023434a821d204e445c3ba876304ef14641da868b289e25a46c789dd135234841f186db0389087621e87170fe61fc43d6873514661a2a07fc04b070e0ecc1da84f1087a03fc38b8e6881ff012c1c383b3076a13c4280839f087a29bc0be854b22be072c0d2805900a21b9428c8fe1120e31fc6438bfb1896037c3eb878d01fe409c05f81610be6083e2d3869e81ff43649b640df8e961d5c0748c8c809710f4025821d01be012c21e817d134a072a06fc0ff009641dc1dd83b3076a10f402f8da5011a1a5406f827714a6239c476878f120e322463e8c8716ca364462591a31c0605f406a9117094a13c4101874b03ca1f5c10786e70dda373c66f88bd1c6628bc5c983f507da0ada13bc43d00960876248851c81ff012c1d983b5087a0874551867101fe10a4278845281bf037c013821d154622b4743851c81bf228c4508e870a26147406f84f111d9012e21e804b020e2a5413b85130e5e228c24a472f887a09dc289846d009623b454a88e7020e294c39788f112da277c581816c93bf012c529810711ce2a54476843d04ee144c236872f11e225b407b88bd0f1e28f442f86731206322463e8b3b15b632c46c886210b4e468c24a8c7b26ce277c09189a5248128f60258a53020e239c54a88ed087a09dc289846d0e5e23c44b680f7117a1f243c7890318fe322463e8c871b7e2cec56d8cb11b22312c8de94170c42169c8d1849526ce28f438c86630392072c3ab81a703e608044fe868b13561d2251ec5a70f1e03dc45e86730aae15542ac89df1ab600440bd92391bd2093c3728a3d0fae1d5460b49df8f921e3c2628ed3145e063c0d389ab043e43647e2868a92db03dc45e878f0102369404686951ab6024c262890520c231fc6448c7d04fe09ec6df8adb196236444ef91bd06aa188476f8e3310fa258c2dd8bf5193d23c602588ed020e1cbc45e88e7087a09dc289846d0f1e2a54529906f11fa31fc6448c7d1b7e2d9456d8cb11b2246f48d1849520160f9c844816500be023434a867321623b4c4788279056a0adc1258421174e46dc50948f1881a2f9c1b6896d110a23c2769c4c5022e38cc7698356a1b709e420650b187ce22f40d781a7080e43641028d67016e1a2c1b6868d098a281471950898a26057c581506f8a263694837472f887a09dc289804b11da239c3c78a95020e294c3978da5211222fc47e8c87189641bc09581251a964904328909f8dca4042844cda50a2604c4837c16516071f748d181a31e211cbe02588e70e5e10f413b851308da23b43c78a95020e294c5818cdf0eae) (ReplayFast.packedGroup 6 0x98c66180e31f9a4bbc4d289cf066222145244367887e36941c780e702ca0d9c6ad4ebb80963f0a736ca0d142227247974e23904a1b247514d8f913a3aea548ca91140d33a67118ce90eba1c22380ca951b1e39b4850870101fe4702380cd8f152a28246c787011cdb03fc26947019396338444389c9152a03fc400812f1b120e64a27865724c61c047734d8f927603fc7e04d7994c61e3c4efc8bf18b24a4a072cf1301c9194629185211b1d115624690b881cb35c4505403181d219444ef80310102390a018c0310486277c072803108aa337e3bc85c0993720ec2ba445581ca00c42df89df08aa1d2c2e0c00b02f6020407f820d20a2380c34486870e3637a22dfc6f301fd11562e08c87189631fc6df8031004e29bc4ef8011001616fc22a86510fae086410b878f0f121e0c8c2817b220a03fc1c38c6708da080c10693d50e7607bc86c85050a2211a43274c67914649d44ff8cdf1246363a2e0c031004e29bc7368651072617040b447a58a3e181a300c24d0313006c190403188aa194407480310f62444c3d2817b006219443b787b1222603a40c486012326180a300c6510ede00c43d887eb01d2115409793df0c8e1b44345418981d219443428687193500c63b780e90c0200c47e48aab18ce002c0c485471af1319e07489df88aa194463380e90d2a277a018c0e908aa194488980310f4b449400789df009e191a018c7a522263fcc3b780e90b7e19440138f7d02623ed40b683a10942181c018820c9f6b1dbc88580231af3464c6bc4f7da2261dbc07484550ca2059c322802323251e96328876f01d21154097917d21f518063b780e908aa19440138601025e2aac87d87a502d2444c32387ef0fd6013c384800f154e008c287820c8c031dbc07486510c0619443b78601224a04940749189232518063b780e908aa19440b38601222619143239193009e008c00746018ca203a40b384550ede3f243008fb51efa464e106820508b626727dac6431af2013c2a3800e8c031944074845518cd17060988125224a19441c9816d2216009430085c11f6945de3d8863c8b7f16fc32880e9221945a68a88f9aa2bf3ed48a8c7ff10020c0a2dfc5bf0486369487d513182620e0c0b55103997a42164909275195327e439189c08c7b2a043b687ee8b7f03a42df8651059a440a2dfc65108aa059c4ef85bf0c7a32a22dfc6510b7e18e43b78ced0fd532a69608ca90c7d18f632881670256039431e876f210a1faa3d2c5bf0f4a191276ecedd145d44663138302a227115432881252399444638f910f8e5227f2886c399220544161c9903c9fe71dbc0748651153612648828ff3041a1aa47e451058eda2a6c3f750e38b3a159c869c6c30d9228c22cec04500820d5a22ac4550b3a43ea837c43d25dd31a6379843d033a4bba2cec0e90b3924de13f82b28ec30d5c1aa827f18d1167686980e50ec21bcc013893720de167422a88af0ca205b44ef816707260e1c1cc801101ee18ec48286031912321c3a58adb18961f5c3c78219225e20147a550d381fe24de121876188aa1944074876f02ce18ec301459d804e24dc2ce8a650ec244ba2ceca530ca2009c8898a6914ba1db42ce4761804e29943b050cd852242c656387fa9d5703a4301445580ea115489b805f0ca2180c858876f01ca009c32891370c061d2c4578937219a1bcc755869f21a603fc92a920aa1a7090c3ba920a9d57009c49b88af120a320471b855323da161a49bc02714ea29bc5318a7b1d5624dc89750cd920a32046438e37189616243eb85530efa1a7a858c651226e44323b0c02714e229dc49b8760a0df03a48375077920a41dc2c150af9a0e241483bcad7190d41be2df86890ca243643014fef9832324c60b8b6b136226b417488ff18fe3d3c6df831b13fe0f2c4994fd990f62702743c3b707263a1c178832c9b4327f46d08a289f8b0a8c1bb4fbb84fa3c1c56289b30d0535064c78d4113ed3b4e07481669cd31e0ca07458d8b1a1802722d32d12c938fe127831a9b1f306489f4ca79832327a573cae716f12eae6d88cbc8c6b329c51840e581d2039432890ae81cb194489280e50a7e18d4a178bab18ed18d6892853f01ca194431a86008b8b34bc73b8c19193a171266fc8ff18fe32246df8adb24ea3d2a5d5c5bf0c012e9e0e0915f080e0b3a581c0d509424d7405b833294832284452837d01ce12847c28164940b0e0c479cda502c91c1621f93671d9207249c486e10816212447946cb84fe09ec4b14421848603fa17dc6e70d0503fe21e804b07260e641cf838701fe294c4738a950a1e23b43c788a3098a22fc9ea82fb120a31fc6448c7d1902321c7a78b3b16ca2b6c6588d911c6e312c9a28a31145e26bc23e8421098e19f4373895f0d9228143eb85890eae017c07489de898f47f434186ed0fad10865d584c702162b14126806b056a0ae413d833d084211ec18d44c7966e2cb42628e9106aa0b540ed86cb043d11f6088827d20c10bee02580ff0a1e10f49ea839f07262a5445188ed11ce294c1c383990e3202340e49367031e0bec32b912502ce4f4c074856d0b4a214c2a842fb917e13143c78117098e240c71f8e8e843b02fc07b816681ff012c1cf838701fe0e4c45188a5043a0bec21e84991e4a03a423e8517141a284410481c908c63e54898808c88fb03a49d042fb917e)) (q (ReplayFast.packedGroup 6 0x45c4828c8918fa2b6c65883550c420b449d851158d2a035c040809703ba4dec0e2823721ab05fc7fc47a58b8e068c34a80d70102435404b81dd0f4a4dec56881c5220f08dc0bf920a8f4b068c34a90d503ba020404b80d70f4a1df43c5823b20ce139c9a547a5834602346cf80e315fe1a5406b8d8d118224146438c4b190238dc63e8d9119122b6c5b28c7f17f643540ee8081012e171c02f87a50fae1b9437386ed220e444c101817d035e3bb477592351c663b544a691150ef2454c13d911aa2a70ad4a0e8350a23709fc365912d193216a44dc8c15113a454a88acaa91bad444e7148201033e0712883cc7d1b2232245e58c7f1b7e068c34a81dd0102025c06b8075011a038c8688e4b26ba11b471481af07ce3bb477584ff09ce105c9e847a58e961f549ae858b0eae1e9286ac2431b3d3d4e6b58372906f483c3e1823b01723d4c41b869e9f972a1c3da87f090ef09f443b4d9f8726012c8224aff94f61c5c57f4d8d86fa41f22e3c1a30d2a062c06b81bb0b8d2bfe5298a7b1f9636343f845c78912171a40ac0971dd511967b383728347068c0c58465072e205424480e703be05949aa8202902b068c21e824308ca039c81a4465902a119432d81a3134e418a232c1a3102a1c5c57f84650cce367a817c6670e2e367e4d387f288cb2bfc0d1843d08ca29c440a80e30316110c20780e70912083410490ab02fe077c0f384690d1635ec35c88bd096e1e747b58c8918fa2b6c5e58d91205e13fc518811708ee478c1ab8db119421b2a57fcd9f102a1dbc23288a11b161ae4073874b034610f4538871701c6062c221840f18fe322463e8bfb15b62f2c658902f118243540b3816d01ee441c8f184b315fe13fc7b7835708ee09fc6d88be10aca505c54387ad0fe143566c586b90ede12243a584430cda1f6486a8aff0342479257fc4b3022e13fc7b7835523c611dc7408e6301322dac57f80cf05ce149487dc5ab0bd9435607380f702b6435404b84b324b543568c58850a05f1224073837d205d3ba625a942309fd367e0d1843d08ca29c440a8e491aea367c3334d7586fa41f4774816a88cb205438b8a931de2039c0d1818b091620545498717087a10b43be8465001243540e186db1e8235f40d6865b1aea4df47fc87b5127229945058905135631f46c88ed4a1ab05ec2324d75917a23044e38d7488cb43540bf81a321aa06c4073818b09162054549843d1ff23f243b882091f9642ac0f181e708d21194007868b1af60ccc36b84b714ca22f41be815b00ba045c13c9060a1ab039c0d1818b0916205438b81c30db635f4106481581ce20527d6c6571c85366e4d5846908c6366c5174815834610f41218fad0346062c40a848b086e038c0ef8203041206c40bd8779012e059c775867308be214c9ad4fad8346062c40a848b087a090c0ef886b1e26082240ac1a3087a29ec40a81a303161224073843d19122f2c7d6824326f93eb6207824303be080c10481b102f61abc04b816723ca3bb439a84ff0ef63eb43314815834610f453d89070346062c244843d14f62284018890511820df41758814a17339dc65c4dc19b8227fa81ac3970ce205b27f9c81113513df628c868b1dc706140e54ed78f8648d486a8b03a46a0ee422d823a9093105c5c84233949208cc6904453953e40da191c1810381068e07384530726068c0bd81cb0382146438b8243033e07849a541a388a60df41c9839726ce039c42481671606128424d8e29064629c477182430e2e199c32d81c903963b9c45088c1022e102c0d18907232e003c63e8a87017a32c43ce8ed69dc7059c42e819f03924bbc77581c115a208dc37287170e32100410088c10e7a19cc48280bd0c0a3204007851f1c6e3b8c02e4b0381ce21240b38453072e3df45818ff321a208240ce81e125dd3fce9b38fb50a321c6458d873b0ec619cc6ac81b304053ed60e581c902fa07d40ce81a1033e003c34583b90e6e0bc405e4f7da6ce1c5c0e481cb02fa3b9c10487711b161f9c3708dd69dcf072c0be93611882167c88a4b0388a6090c1c9484988a60df41c9839701ce056c04b884904864494460809726ce1c5c0e481cb00a23d040be814714e202cc05882090ebe362c3b7859f0dfa22841dc8a8712061e742778c7d206a11aa424c453072e0df489288c10726025c259815b01ee038c23684a11c5229c41f388490e2e07240e580510402051c6ae9101012602d493588a11206322463e8adb179632c46c8835509fe3d549a282e7082e5102424c243012d114e07381651092025c07f845300a20724121871688a721240738165001e114c058817d0936080a424c0e702ca05ec0e581c10e2e2124714819f04861252424c17b27aa4fb2229c0e702ca038c00780b306cf3e0c19840e39aa6039c0718da5071e0d9c04b816486cf330c424911b01c60d9c21f8da5071e12cc0b280f7224a2304773906104f20b3c13082431b4a10fc9b3838f0e2e2a1c0e48051001e2c0c9c486e108a52c0e3b88b029dcf294c53d8a7113861dc42508a0c9093038c1b3843f1b4a0e3c0b280f7224a025c21080ff0e2e0724028800f016a2994259879d117e212466188f7120a49ec63e40e386ce10fc6d2838f0012038c1318627059e09e415284090802101c77388bf1f9a05944d2871701ee146c53184b520c13b9e6d2843f071e) (ReplayFast.packedGroup 6 0x46d41059037082e12d412286590212233c893836f08ee13fc5e08bc5178e37445af8b1106aa0ae46178151013246aa1b7c36f0ee2458a8dad1b518ae4dd481b51b580960eec8da823f0c5250444b48d8aa36b498402551ab84a63c1a8d2c17f2157362c7fc87ec9fdf233c7194a558912077c0bf81c3040621060ce8f8e84ef09dc6a944078fda08ec0f0870886df1dc456742778096361422688411566346c52a836f254a0a8c20383fb04ee003c7c78331004a50fa13bc44d1a363614855827694ab0eec07c8abe91ef295c7f748f594aa4932277c8f7100223d2276c4ed076e13ba20fc523083d15762bd855ca33729549475189980647d278ad0d91e2945f6534898c8a2b29a428a4dd394aa374a41bc135106d38465498e109a7b295469e5083a106126268eca551a3939760748e5c95ef29ac57b51798f2e4b9a218c431275d45de54191a4a00f401c55d42c385862a7a8b5ca55233531ee0248c7a84ef002c13b4ab580d62ad2857ca75215d3b967728770a24320248904633963618ca0d5c7c10355459653b8cfa94671a14519515381964f028a6ca57229944ee23c93cea2371e5c9c84b8d89822e3288ac765242d44263b692ea990b193464250db82124b12855c80125313ede084925e928f19344a34f9594b246f27b3c4b722f13d4e8b2906895ff29dc57f4453872a114a7a2c64d22ed35de5438d769d0f035c7434c31827e30c27a0ceaf1f6d3b4632b93389d77195c9ff4d8789ba361a74ec6672391386633690b29b8b00249a44b7783f62dda62bca8f18ad34261c4920299eb197c6e2499d8caa33d2446c38322d51bf632b9108810b198c04246d9870244ea2e3cd9521550526535814886cf02e44ce41a388d23d12071c4691f29012e0d1804b072e1a5406b808104ee038a179c1dd0db109de13b82f306cd09de13b82f385e61132205cabf04ef1bf4199404b83ca10840f181a3011a07942058673009609dc0b180e30b8e1a5406b809300be2234554931899d70bb41b9488d94de23b445e8905191231f46438cb11b22312c24a878b0a2612947e084d7145e0eec9a28d9f135e26b413d8b911b622fd426385bb19d5102e025827703ca068c0f1815902c6171c34a80d70816342424a81dd040606f44464d9f95b62d9415a835104920b441964d0995521f0c0ee8d9e881710840f2404b83ca068c0f181630096090c0d1808d03ca1a540f181630096102c17680b705e2056406b8d091b3e386433981a303c6058c025827702b2171c34a80d726f6080c98c8eeb037a05f48cb840509d53866905817f0405367e9bd82369acf241c48288a1118200c2684c1a30d2a078c0b1804b081602dc13b81590b8e035c24d8e2926f61e9411b8405252e14640de8b1b1acd012e02590368817068c2e381e303ca09dc205815902c61a5406b86fd1c52090c0cf81dd0f4a08dc05e84050e7a278628c92968f4b067c0ee8eea8dfb0f64198449d905e2192205c1630d2a035c19942778816068c0f1816301c61a5406b808104ed102e0f281a303c6058c2e38ebb02b21a5417682f1016e102c53e84210dfa13ac1d9849c8dfb1a5406b86d9a6f63baa24ec1a303c6058c07186950942035c0408f83066d102e0d18695016e0bc40f185c703ca056424e83b90db21bf44d484050816108477546fd83461a540f1816301ae020407182a709420cda36cc4a1034606f434a80b701ae080a24ec1a30d2a02dc0f181630b8e038c04680d7093a1b640de820283cb068c2e3871703ca445236cc49d127626a441791d110c909de1b3849d0665083e11e837306da067c7b341e583c6199c32d81a302b2058c04680e30b8e1a5406b808101fe1c5c0f281a702fa05fc107846d1c52080425083e714e222844838c8918fa2b6c5e58cb11b2209dc4f084b70db202f42d38a7109fe105c37e81170f4a186c2ab8555145e28c44d88e1893c32a1c4b591968dfb1b6405e85a70dfa18843d2c8af117a3d4a36cc77d0db11bf6460911b0c421b663f6879d150d09de16882ed118212cc08b8354841f082419987e71b161dc417889e10771079605b81e503e60cca0f2c0b703ca073438b81c5031e083c13b8f291c521284201840711420db474e811719122cec259821e84ef1f9c3b581fb27020a9c196420f8e2e1df43ce8a870fda362c3b587710dc209dc9c441e38346023407185c70d2a035c03a8d9f1b1a2bfc3d28717222a12cc10781cd03c6079405c80b10db207140c78f411a12362c3b786db0dfa1b7c4508a870d3e3a7408b879d19122cec10f4d098966017c6ae87eb1e5222fc3be86db08da38a448287cd0d160f9c6848c8918fa320434688a11796364471b89df09fe28bc20b8b930d7e1b242c446d989661c5c57f817d02fe07d40d783b90d1635743f587ab0db222fc276811721b64182107cd9f03461a5406b80e31b1a171c3d28717222a12cc57f808d0102069c0d7820f01ee055c89280b311820ccc48290611c5212241008c7d04f235748808d9109da3b4451841a7838a080c1028e29034e362a107c7170126017c0bf81af22361fc43f58a8715261d2c6c5876f117e1ae4450890508fa31fc63e8c8117f632c46c88e3720f2454c3ca8d650b0e17b42a9820ea2a7228435c88bf13be28bc4a689af0dc635949875079822e1e74a0b907913bd446e3be8fc91182))) (q (q (ReplayFast.packedGroup 6 0x16a437986ef1dfa3b344c44c69919e009c3ab8a53185e05440368c690fae4e0c6248c43188e13046058d91149a31ac7fa4c698dca295448a8dec92e732c45fc48438b5216b4691477b8eae31f46438cb1189618843eb940d06eb16a42d68842864b133424182f10f66294c289843d03be0c9455290ef0ff228d43e187bb08d61a2c175817f021239241018207191202fc58d858f02a2017c52a432583be13341db83251dd606840ce8f1327e6445c0074325899a120c178851303be1fe43be843d08721ecc5298375211e22fc4828c7d1b2232c46448adb0b1e110c1da80f7064a11ac168835304fa1dec101817b1f0644723bdc0f7017e3e3c0798151027630bc03686230c423d542d485ad1572001c65b8bd9137e2af2192c4cd09060bc42898439076a119c1999459065d0bc60ef84cd05e20c94770866103421dec7c78f1312e51dee0ef84cd064a198477082f109060dec7c7820312e605fc39c877a86f7068486c8cf4864b31a4005832505e21cfc3be84cd09060e546a1846713560dec1c681df076e0ed472b91cd1f1e080c88b817f24161a2c08488c11c921ae48778c7d190e32c46c88c4b0c46188451487d7104a1bbc8f38aa513ae145c3ff8eb50669479e3bc8ea5066a201413a51cd98d20c941db874b222f3e3c88b4e5798d2002c19282f10e7e13342418467071a0ed48a588ed152a275c3ff82751f1e3aca6a1ca5314ea452a634c3250906077c00785b79f1e40b2192c2f10e7e1df44d5837b071a0e5424181df099a00dc0ce8eeb01ee012409d906f118229d44828c8918fa163c6588d910c461884192873f0efa26ac4b98207017e03cc0bf8151185e16b4345806d158a43bc5f08abc864b0674775813b01ee1df4024906f14ea241463e8cb10c42188c6438c4b1b2231fc6df80370e962c6c3eb81c318d21ba4377817f0d1643bc514882512fe3b342d485b50ef2395c44d89f685e3120c0ef84cd08d60c9417885b70a220824101817b001e06743308eeb0e6a2c6c0248c40915b330445f8d428b6f077c266848308d60c9494a8395090613348a58a75071a145c20781df08d60bc419282d106f6110c3fc820904061df439a86af02f61a2c905800f0d7243bc57e88bd021200dc6448c7d190e2d9456d8cb118963a441a986210c461f5c13f86ef0de615945ec8be114262e742db85a90b6a2b143bc8c1500ce094480f8ea6914722b44518026a1a70244024823ca18b0e8c0c650bf9cde31dc0e54ef180920512019c033117e2a6c28b84a51de21b9467687170e2a3b2c38e8a5d120a322463e8c810b1e364471b81510b16162408480fb020242fc8698d649de32a6c77850558e161da43f6403395363fe47a187690fe600cc7338fe39422473428b4e899e861ebc7fc846d1b1605fc1fe820c9c1726c44d682e8836b3f8c02f80271546479c0cf81b5036e4314705851b0a2e3a24047838908da42843be87b50212233c45681511c363af45868b0b0b5a3d3c6e88fed1fd63a4482a8563277d479e7f18aa31dc23d0c7fd4fe3a3ce34347f18ee11dd63fe43ec91ed0872382a8f6c0491d5e02440c182049fc7479c5518fe2a3cf017c8f38a8f11ce1f8411d80f713c5479e7f18ee11dd61ed47a180f70092479c21c82cd0a35479e02f81511982321c57e843d1f9a02442d14fe3833e06d47f14e0b9546382a771c68b19da3b8a8efc3b903d2383c13351d18212230425284db1f82297457e83bb20c23224640858f15b629340a883551f5601a403188829ce7152c7e04cf5833e06747019256927f10e40e4819f19ea072c0ce90d51d92099c701893f21a133d621c83df1b1524fe7e08f41047500ce2438a9b1ff21da499a8aab090e2a6c26687b31ff21da434687b50efa474449f86b5141a272c401881d0066009c1c483951a1a450c08488cf00da054470d8ebd161a163c2aa8f4f23123a92019cff90ed22a6c2438aab099a1ecc73991d1141a26ac48f840f0d1a1ed43be818d117a297457e81090746322463e8c810b1e32c46c88a4d0c461884514898f0d92477c0198cf5017e01b40a851df8cea16a4614c6f51baa30a28e8cff90ed2121c54d8a10a3933fe43b48a9b093247240ef9273040d472624c8ff90ed22a6c50891c9239b250c7e051c99536399c50151c1840e3ca40714f2f8f6e3cba18bc5ef062e17b28dec307061217d28ddc2d3094e0d5249bcc191fae327c125893712c946de0d0819f033a3c4c6b88f1121a146ae9eb8205102a06747885163913216ac2f9504b872e19bc825427784ee0eec013804b1aa6458c1ca91ab236e4b748dd823f1ffe343448991bd0fda3fe40bf808f14aa37a41dc51bd80da11dc084841707761d2c6c58629096a233c27f8bc317822f1c6df8dd116220d541ab8f6f02a230bc04c92ad04fe3c1c56287110a4624bc129880e8c5325a431451bb809608fc1b751b7a2c60e54122804aa357012c1228716a2c7012c13b91ab22c6498438b51aba06e082c9ba8c56a2c7012c930804b0776458c11f836f246a50443da8d8b1af625a46e381a108d23b828b1cd53082e458c02582770776082c25a836f235611dc27f51b58cb24fe28d5cbc716222f046e8804b041622bc7ff92dd1a1a0424900806d06aa054416880bf06620ccc13a8e2902f600946f45163809609dc6a98027089a3774436806d1a6e) (ReplayFast.packedGroup 6 0x47348f342c38a26145c1d1891b05862a322bbc3b71c0610e4289851724820e6c351868b0e7211ac17e8885134a45442d0863286b7077c26682f71dc20684330823b076e380c178835b0872144c1c09219028a082410180b302fe11ac39c868a86b7077c26682f70cc23b8411d83b71c060bc41ad817b036206cc00785130a2e3d0409983a312362a34161820886b7077c26682f71dc20684330823b076e380c1018207260215dc0dc86a30a261a2c1ad873908d515de0ef83b71c06080c17884cd05ee08ec05480f5005a004433093011d5e081c770818f01ee0dd43ab88a301963d04207843d14d615dc1c4883121da1e2c33b8aeb02a22c345858b0f16222fec5af8c490bea17cca06901f1d4a210c142856315b12bae3c587571146032c030806d13ae1ba442189730aa624542d249d78f1629ac3ab88a30fae31146238bfb149a458c7ab916a8cef1e2c5358757019619fc37787d7188a311c5fd8a4d22c645aa2bbc0cb0cee241c3c28c7f191232045fd858f149a17d42f9815100c21f4c421869b131d0bde1ba83b71c060bc40ef84cd08861df467a8aeb2062081c7f08b1b0d161a3435582f713ae40cc90c8eeb033a395c21c85770879395e28b8eb1146a395a2bbca6b02121d5c45180cb18d2017c030806700da072c33b840f151a43ac6f185530aee20744b985ab0b5a210c69286e915ee34ba4b9c5f312e618726f1c9190b4931a608487571146032c0a88b0d161e2c447a78bfb16be31247f58f57281a1a0c6d8841520063efa4ebc2f105ee13340ef83b71c060dd45758cf520623f84345868d040e1df43ab84430f8629646348d091bc6103c4eb90ed154a47dc03686f323da1f5c87c90c0a3ef43b43e191f58caa0b0a8f6c8a30196479c5ae8b5b16c647347a78bfb1b2233041268c2f0bea0c741a283410a623aa28f3c0cb23cd275e26682f1076e380c1ba877d03be33d45759031040e2c6c17b87c31fc231a46848de3081e1a2c355868d0196110c1d189d701ea004401081c3031e445c2b891cd23cf0adc98b933d057203ec127815120b22c342d990caa39b032c5ae8b631e9e33047f5815122f74c54731457184f6254c2608570a22f004452c87571146032c030806d0caa1694699855310da2bd416a80fb1cf2447488b8c2384f6308a88ec8a308f63fac9a389fea22f29643ab88a31cc6350457b93a90dd2351c5c98cc713ed35065e990591a8139e6492892120b2308c7318bd31a8339dc29b894f119617d4600882a984713045c68b81069d2bd64518deb158a2c745eb817515ea24944908e630a6e2e345fe85f495eb2bd413d89530982262457c8ca295eb398c93b8af493af29643ab88a30196110c1da800b012602a40568eeb08d626ac4eb886d1cf235040308067158a34945eb90f7194a334488b898913ee254c6658c232649445e4928921264a130496f50f797f636fc2fa89f7124214da6a0ca59114635048618b5d16b62d8c6df8d91198227dc0a8897f145a0d345144d418fae2bdc6a08c4f124a2d947e2d059056d39e6065806d0de61f5c8468c4f0a4a2d949444de38a26145c1d189169a1310e42898517154a0e6a634c3b71c061a2c266843d26ce452c289917b153d0bde1db8e0303be1334178837519ea2bac818820716363f8473c813f0f863bac0ce82f7087a144c7588381015a11ac4eb880111023f1217bc2f10efa39e41ba87c314b20bdc26681df027e3bac0ce83b71c062bac67a90311fc21a2c34682070eae228c065844318d2241c98e8c7f18fa1ba43798f4f17f636447f585f50be6342415190f705a211ac1bb8de313ad43de18e93a9049a14dc5e78def1baa254c2d7872d145222dc5e64d099146207440089d708d60b4418e93a9049a14dc5e78dd50b5e2f3217bc4cd06ea1d5c1db8e03071234243fc851304f20bdc2078439087a34cc03686f3056e43e43eb4e79876e380c0ef84cd05e20dd467a8aeb2062081c7f0868b0d562c6c3be90331cf203d47588009004210f4535867710630e2454690ec8cef19dc98e86f30b4a20c47a34e79899a077c17883b71c060dd45758cf52062081c819800d015202b42358a3514861f1473c8f68a06305fc0bd868b01ea1cfc72bc0ad08d52bae67a81a10d9e1efc6e78eeb040e48641388f4086eb0edc70182f10196077c26683f31f061df41ba93f123ee2a641c485171cae40c40bf817b036206fc0dd920b15d608243a58f1321de1b5c52f9117162231243eb86f321ed445e0a8806d21ef24646f65031a0623e0a1bac4cd03be0bc41db8e031f060fcc6a1818d06ea40c610182071e2606843df92191dd50dd672b88a51f061df4065817f02f6482c460890318fe322463e8c8717f6163c6588c4b02a2188c310803d15d608243a58f130bea1f5c35c801506e92bae90c80f51dd602b40d08aeb08d53e0e11d8ee103423c4c103820902f602a407a4e5781ee042411d920f24163c4c58a4c69887213341c090150a262a9422c8a3b21ed1fe609f88e121ed0c9693b82b285e3077c2418325004e133417887b31532144c3fc8c6919eb082410187351b9e4382634c4cd09060bc428981df0ff21df43d983251532009c3ab848f14a610f421c840f088602fc7c78037033a40c477580f71d5e015409d88cf18d22c2c5878b111ba232c45268c491d22188c31087d7281a)) (q (ReplayFast.packedGroup 6 0x89c1a2810102a22c2c5878b111ba238dc6248f270fae1e0420f434581961d2c330858f16f62d942498151118a232c1a5834501f60ad49d4824d1581198652f8bed189e32bc79385891bbe1f5c290878b0f02305c7eb8bdd130e253c2b3449381961d2c2c78b6515b60544860810901f6175c48986490b4e3d4443683e50a4a148c4418f0706a10f969cf8e510bdd0f8e01080f486c300cc26d851914be00a47338f210a0206147e081eb00be05f405e8fe3041a3c8c3458eaf0042383c3688361004e03d41ca4361817e135c26d88bf120a431464480f30b1e19ec2eb8323821205420f5c17d0a96072c0d082230a3231dc60f8206830b1b3c58d8fe30d1502f60148e67017a280a06ecb190fad02f61c983990052399c26d8fc10a0202f40c289431fc60f9435181cb010209cc3ff8b8a817b00a4733928b073e136c0198fc1094a02f406e8f1282b708b4191809681bb1d2c45f8a630d1206840ad808d0d2a055c4828c7d190e364462580dd03d61efc44b41eb8f1638cc3eb894d0dca1bcc4d440dd83420f8c0e28b1b15c102f60148e670a023f0405e81a114220f8c0e281c10d9e055c57040bd8052399c945839f09b622fc0198a630a023f0425283930d1603741b0869502ae057448281eb18fa364405e82310e7e27440e240bd917e298c05e878b12d90d860e583e31421037634580291cce4a2c26d80330a023f0406e808d092646dc0e083610302025a249c2310e7e274a0adc68b0342152a06ec39f117e298c28084a5120a1c6c63e893b0e023644505878b207500ce0198a9b1e4100ce54d80291cce00cc06e8ff90926056c0b081630cc20f7c7e08d7d19190d860e0823707c60d8206ec033153600a4733870b0ed21fcc7f190a109a6067c8568163039100ce8e48a9b092603740148e670932145c7e080330e7233b43f18831127e088c3a389d3838227461f18a0a927f1bfc33b8236817b173405e8fb90e9120c670781b703d608da39cc033153600a47338e850fda35f416683de81bb00cc06e87151b6e24fa06ec03315363a0c7428381073600a473384990a2e3f04113883101ba04d424986750eda1fb437291d10e2d124e2fc8d7d0fdd03761168fc10052399c7078ccf03821b9438b8715030247442e44033953600a4733803309b6280a019c49909262a6c0148e670a2e3f0426b8739044e20c401980dd07c6060478e83df0bf201240488d0c81bb084c0e281c119de037438a491b82fa14d2418c0bf2485124e54d80291cce19847e084930e7208dc82a8831107705f410948319afa1a2c3a38a0c8e732a6c7e084930342088c6be87ed0cef06cc14b46618052399c5d44639a72e465a117cb8f0cce1faa0c1cff9045e048404b86950306070a317c6bd0f2e188a06ec5791de100a606e84cd076e380c0ef857119b608ec0d08d8b052e00a410445719ff21ebc2b84577887a025c40a823b03423fe42b8c17f052d037626683b701ba380c0ef843d012e205411d819d236e3c4467a837a887b038481641e9812e003c0f4823a87ef0b5c4e04375863e0c6c05f907a85ef157c31142f191da452a06ec57107ee0bdc01382f103be13341db8e0306f6350c7708eeb01ba0dd42bb8aa5087a468c29a83a30b7305ec597457786f63bac013851721d60e8c09c82711e62080a1bad0ef0f76436458a868a81bb13341bd8eeb01ee3b843be83b71c06009c221818d218a1de443483751182468c84782070412103c57e80dd1e62288463f8c8918fa00dc7a7858f15b632c46c881511d22188c310806d0aee11ac4d58a29157a253c5ec8a13000e092c16a85b9063a227c60a457788ce15da2b8c2f705e2077c26683b70872380c1bd91a31dc23bac1c0853502fe15c43bc8375041203747a086cf0d162734235857785fa1ffc8ee457183be10e41db8e0305ee0dec2668eeb0a6a05fc01383f723460e0477085171a860bc42b881c90d9e1a2c9828d09134915c63be88c101ee228c4818c7d1962188c6c88c890b1e10e428b805f1c1e36dc0a8809301663b7c2ac8557018e11ac6f589ab146a32745148a2f1a120fc44b1453584063abc0e04375899a0dd21fbc2f703be13341ad43f38dca072a1bac48707e50d6e1bd8ee11dd61efc90586390c5e04ec2e490d90a8e3cc42ff42f785e2077c2668443076e380c1ba875705ee08ec7708661031e06841ad813f1dee1724008817b040e15dc161840f087a29ac1fb90ed0cee2a342b8806d0caa14d233bc0f71146032c221890718fe32247a78dbf0b1e2b6c7f5815100c201b44be82fd08d626ac4fb8923124243dc5e78bd51bde2ac489f827b25350fde1ba84cd05e20edc70181df05ee08ec1ad813f0b9205ec10386611dc2068477b82031d5e15dc161843d0372103c01685110746246409f83a30b9206840c783f71b962c8c52789d313a2343c41d8cfc87ef0e8c00880f7088615c433b868d07ee1a2a33bc3a314d6004407b87571146032c030806d222e378c3c087871b7234cc2a98c1715ea21b416a8e79223a35045c8824f197d0fde53580110eae228c06584430e3a1ce439b846b05a20bf443687ff1002234c31f88670aa615c403086770f0e0fdc73c8683223a308c6d843f794d61d5c45189230dde34f488e8d4727520fda33bc06114d600443ab88a30196445c49186ef223a2bdc1fb45718ae2) (q (ReplayFast.packedGroup 6 0x43540e2450f953e00a473384288a134944499411ba35226a2019c0291cce00cc7e0817d0922046c2a5869501aa3cea08dc19d04463c441014033806600a4733850f023606840cf819d07723c440be820303c2077434a8f7c823700cc0148e67097607042ad906e8067046c01980810d2a025c25d80d503ba1e940d79406806700cc2848021023600a4733851d0a2e2a942bb81a1033e06741dc8f1102fa32340e58203183e078463b457783824c140bf817b0d16025c3e093868a3b046c287c0291cce19ec701450982361ce4284811b0052399c28e850f04ce15da28ec0291cce14241ef811b0a2e099c6c5860f1c05142603a8509034206dc28e897702ba3fec28789a39b1643424bbcf370a3b046c0b187388a13046c25dc08109761a520adc26322bd046e08d850902c214040b1815b1f8200a4733817d191a07ac39d820282b7046c284816102c63f040148e6707be362c646411b8052399c7e0815b02364ed40b2411b8a123f041dd84d70066136c45f84a5004229a402f808d1b4a24146448c7d190e2d946c88c4b2182046c01886670f1638cc517934512a226bc6d884c6823714240af8fc1023643b43f38c8c8237135c26d8021006629a4552811b206d142628e85090052399c7e0815b0776135c01984db117e12940108a690726457463e8c871b22312c4bb80310f1638cc517934512a2254c6d88b9323fa1bbc3eb497794d2046c9da81668a13147428487478bf2362c296cffd0fe514760148e671f82402c0adc1210d2a056a019c0291cce0e7c29684db1f82135c019867115761474757815a8a3b3f040148e6715460e7c28e83db0ce22aec9f2907f01561d1c6b781c48e8f08c40db87f08a5b0e7c39c4033804200a4733839f0066228c82289151bc100ce0148e6722560e7c013802100661ce42528fc1077602f4097865d201502f63ab8a590f16233c3eb8c45189e31246218bfb1b7e2b6c6058d91268a38cc51780bd12a2253c4a989ad0bea398c5c9852d1ced1ce60148e670a26468c33dcb7710ba183e0cf93d7102902f606688cf0f161d5c52c8e3312a2254c780847b06163fd41aa803f06a100ce01080270eae00a4733912b073e296482590910f16233c3eb8c451892310c6238dbf15a6364452680331c6628bc4a88953135e26b4780846d0a263f041dd85eb22d500ce25293ac804300a47338033017a294c54c8a951506063401087390e8e046c33d8e730c1d25b643c85bc927f027c74648698f021cb4517482f90f226fa307c033017a294c54c8a951506063401087390e8e046c0148e6703820724354855b0d161b3c9aa823c8ab705ec0f088148977077440a411b917e22944818c871896320471b8c8915b62d9463e805f011a1a546d2931721821bcc049858b0b12377c2928521023612ec5c88db11a4a36e42ad90650fad046e2ce8f4b1572220c583835102363a5478385550c1e448c61a47478e72008405e8a99031a2a0c54a8a53006600a47338393208a125c28984a51f8246dc073817d0a964f6c45f805f011a1a546d2815f0de619cc0498905191232046438d9f1c6e312c2c585890fae14943c38e6a8e73008401880bd150600cc0148e67093246dc07487791e66082486881e103ba049c03a92c918810086010867b833e428401483b9033a06840be83451e261a2c79190d11286003c330c02b254500860108fc1077602f428184a51532063454188bf152a294c01980291cce05f41a2854b038a017c3728c77120a322463e8c810b1e2d9456d8cb11b2238dc52685890b16167411382c30456077470784930ef23ccc05f80f302a2474407d8661134628c2330c59d0f021e1c8ed824d0a520ad45ce827f17b2438a249c553117e19ec29285210bae1e2c0848c050c410b0e11b8b1b040d089e113891a804302f454c818d006600a47338021047a3b8405884991fce04ec2e4817b1f9a070485f8eaf1c1e009410682c31e261de467f8eb30da219ec44588850c7d04ee0a28ef10a9607040e483b902fe31d48a340ef8b9204ec07790d08043124c3a082290052399c24c81dd0a2614d458d86cf00421a2c05f8ef88a6b07140e48fcd02fe05f4007868b077243947bb402189321df405e8a99031a2a0c45f8a9514a600cc0148e670dca2c6c3678c770d161aa43538905038208346448c7d1902321c02f8e0f0042163c6c88e371896162c862809102a21f5c079803701f61d345078d65135625445144493817a2a640c68a83152a00a47338eeb0932246c29a83b902fe482c249866116361b3c10493010e03451c41789768cc300a47338eeb01ee02f454c8a83152a072402f89e2892700a473380bd15322a540c68a831dd6126429a817f2416246c1dc8513017e21a40a78209071a3c4c58d8afd1bb6072464490dd1de22d9413c80b3056a092475940bd8052399c05e8a0286c31d1c39f8ee0817b3c847e08501017a0d160f0817d0eca081a05ecf210a023f040148e6702fa06140e280bd18ed06160d0940a817b00a473380331f823c8428081eb00be05f426b84db094a02f43728519030a297c1b0874b1e261de435c86d1068a22fc4828c891902321c2c78adb1c6e312c2c585890fae1494290859d0f02305c6b29315018605421a2cf130d721de43a584db14be017c7e083bb0a02135c25283950736032c2bc83e30406) (ReplayFast.packedGroup 6 0x383c05e8395092a009c0148e670a263f040be8227036a37840e282c303ba0784115854b1546008408d8c771b323ccc7c7804f0066052426b805f091e1d5c37280bf1bb2175c48786490ba6222c197824910da169c1dd84a507ca148c2928521045a2fb46278caf19b21f5c3c087871b7237c48b58d2f082a17ac4658a2a845b163c5b28151056a03ec7834227833a088c90441b5845a089a05ec0291cce02f426b83890a260bdc02f8e03036a067c099813924410bde01380210052399c05e8389202a2a8c3ab8a8d09ae144c01980cb02360524701819f036a03dc09f8133027205443c5800f16223f3462486e50fad06d605e83890052399c26b85131c06067c0138021202a2a8c3ab8a8d08da00cc06588a302360524775823d0f4a07840f9877d217e14d437992c90fae1fe462282d1256d02f601380330042046c0a480291cce02f426d8a8d0a2e146c1cd82f70eae06d4248846d0196228c1dc83e70a0605445868f4f17f636fc7f68feb231e17cc4fe8db10e5a143e65e89c08a0703dc0848ed688531aa40f990ef0e3506d60148e67017a136c546851b073600cc02f806d036a0ee40cf860f07b34c1463b42f7817a2a340da87b50052399c26d85170772067c5bb930519da1fb20dac0bd151a00a473384db085102f60da839b017a2a8c87642af87b60f64782862724ca07020f5c10100c6054205ec02700421d5c0da839b114600cc08d81490a1e1b942ad87d7188a31246df8c0b017a06f47078db703ba0abc6cc8491040d02f601980270042046c0a487570a1e1b940da855b0fae31246058c451b7e0e6c87688a30052399c0f582af07660eec77d91a30462129405e8502855f002c01380210eae00cc08d81490052399c7e083b90a260abc1f3846d210603dc2e48f0111960bda0f5c39b0052399c0f5854b03823f040bd8513001e07cc63d8eea8ab70e6c0148e670efa1e2c2ad81eb0a9607046ac8fc103e6144a0f5c39b023600a4733819f0772380c8d181eb08a6355a281c11b006600a473381dd1dee225c7e0850303d606cc103845323e9156e0db88971c1d143e0da839b0066009c010811b0292032c4518757269a00a4733860f00be383c0438db71e56024c6ec85c9055e12947e083bb0a1e156c290908c8ab71e1c3c08db9173e2e445f8855b02020a1c0a88b0d16162fec6e88f890be5156e6b2908c8a1f1d5c06588a30fae31146278c4317f6163c6c885f51d860544292852102023494269d1d325bd0abe0148e670f4a468a0dac033004e032c01088a3023605240148e67055e143c9a681b509a619ac307805f011239bc2cb878b0ab5165e32a85c91a6624242cb466b8cd61df40108033004e046c0a4850f036a134c06588a3269a0abc0148e6721da183c02f80891cde1ce42adc55b0dde31a239cc6550b9234cc48685978b2e19ee2e786428cd7008401980270236052428781b509a6032c451934d055e00a4733867b0dde1f4c335860f00be31a233dc0210066009c08d81490a1e06d426982af0ab619ae32a80291cce43b4699890d0c1e02242e488388c1f072c0e4817d0b67067c1dc455b81960424467878b0fae31146278c4918863d3c2c78adb181636447f58151185e3a440308ff489a71bcc26941b58066009c010811b0292032c451850f269a0abc55191b50212233c0da87f11a1a01b40a88b0d16163d3c5fd8dd119623fac2fa85f31d863a4429085a91caa2e443cb8c18836b2a8c8da80270066032c010811b029200a4733877d1ff23a24346855b1a1a1fcc35781c5039608c411281b48ab701b485290931d7a2df470d450f855e00cc01380cb00421d2c3ab87510eb22a8c7fd91b50fda343408488cf0efa01b40a88ebd1c362c342c785ab1e9e46248ea42af804e0084157874b0eae3d0c6768aa303c24fac8768fc10a024bda157c033004e032c01088a3023605249a682af1546143c492911c8a1f1c5401386e50196228c765908d0a421494676871d1e86156c5f68c030b1217cc2a985a70a1e054407b81090cb21a7a287cb0f16be43045c88c190aaa4b72157c0270292032c451934d0dca134c63b870f0a1e2dec56d8feb0b660184033802701963fac372814d0c1e233c4eb8e91055e2ef2307d1a71a66482c32a85cb0b2a18fa2d9c58f02a203dc08486552416156c699801111a620e2287c0270dca134c06588a31806313c2f987d70b4e1df43c586551a661654469863e89a7032c451934d00da423429284d3161a2d740a890c1262e45ea269c0cb114601b484685250a464d347a78bfb1fd617cc269855b189e1f5c3c0850e8ab7163c5b28151218245ea287c52100da1e1c6dc8d6517220404860922902a1134e06580fb05aa16cc0a8905916162c446e88c49069e0d4c51387d688a71a2482f411b88a6143c7e084d3023614646a98e0302fa0784101855b13424a8a2adc02b1e99046e2878fc102fa2a7c0148e670a1e136c7e0811b1b120e6c01981c50396088c1018eb10af2377208dc3db07ba1a7408d450f953e00a473385170922143c0148e67153e146c1c4839b0a2e009c019845301960ee40cf8b771ee2156c8c3860f0dca14649f5877d0f721f5c084866b189d183e0e281c91f9a07cc775804901223772287ca9f0052399c28b80210a1e0ee40cf8b770ab629649828fe513c1156e38b851d8fda))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc1d18e0f03810afe1c688a314ae4a7c4818c7d196203dc150878b0c42169c15f81e103ba07cc63b81c10cf2467a15fc8a314ae4a7c4818c7d196203dc150878b0c42169c1c68ee1040a1b3c35482be871b3abc3ee42bf94ae228c94f8903190e312c37287d70eaa31f465880f70c42188c2368c7f1b7e3e546c88c8915b63d3c102817b071a0afc38c438d87ce1c6c1c68701001d0e3694f80f7012604cc1d18e8f071a2fc42dd886d0f950e3645183b1173e23d412b835f818e0c82150cf431fce33b2116c05316ee00a408d83b906f606d408080bd006600847338aa50e3214644ca81e11fce451c1ad873d1e6219e4935820480a700a408d83b906f606d408080bd0066008473385130a2e0bdc5528519132a07843b190dd1dd60d6c104805326020d7a08dc37b036a040405e80210052399c248817d0a96145c17b8aa502363abc92541b5845602f401980291cce136c7e084d7092205f40da82a1045a0dec2a5811b1c1e0e8c876422d82023f04248817d058a008411588a3017a136c52b84d7117e240c6438c4b0dca1d5c3eb878b04590b1667686ff03c20a5a116c22b0066032c0808021114602f426d8a5709ae22fc4818c871896322456d8c7f1b7e2fec7a78dcd1f82129437287570fae17cc2fa87810f0e24fc11642a18202008411588a3017a136c52b84d7117e240c6438c4b18fa364463f8dbf17f63d3c6e680291cce3f0424881b502fa1294372800d0126077479482030e962c6c05f8f310be608dc2fa81a1052e1f5c434878b0f0e08b6116891f0d364a8c5cf824917e23f3c18e422d94ae1b944fb89ad0b7a2fc45cf85211a7a1c62080c033017a08ac01088a30052399c307805f045a129426d8fc109ae295c45f849102fa07140d0837b0446032c1038203052e240c3a583e318fe322463e80931e9e2fec6df858f16ca36442fa85f302a221a408481010542092400e92a3158a247c5fb901a8543017c18e82d7067a16f45f88ab90a4a0ad46db422d8052399c307822b006608b40d0819f033a0dec0d783b91c06468c150838d00163ca435692a31e9a0b121c6c22b00660f8c00790d1004a0f92054c1dd040602a411d42a18d1607847f08203270e02a41f1422d8052399c307805f006602f41158021114607147e6817d02fe0ee40248ff9241629bc11c800f0f4a02a407b8133016a08b446089031912163c0a880cb054236dc15fc67924d50a861158033017a00a473381c502fa0ee47e68239001e1e9407b817f0c1e01247fc805f0042228c537920b026623044818c890b1e054406380cb0efa31f465886230c4236445b280a9045a024c1d1857921da0afc345871d0f762a94150894d145226b48a790bb058709f492842a1845600cc05e83a3054243b215fc22b006602f40148e671f9a08e400781c502fa0ee43d28133074643b43078579009202a411681dd02fe3fe401090ef1bb62a94150c2a121cd08e6307800d0a0508b60148e670a2605f41dc817f045602f401990d1001e07d439a87a50d1604cc6ed83a3057e4372024c1c5047a3b847a0804903e607d4868422b806600a473384950456144c1c6822d05ee183c1618535038a3f340bf8ff921a608e229ac1a1033a268a17bcf4319da1bfc7f381e10ced08b624a80291cce08ac28b8a530a260e342a08033017a08b417888bf05ee1c6428c806d120a0784644858f0a6a067490a453583c23bac7f380f716361f1c0a842f7845600a4733860f05ee00340ce85038092124e29a81e11dd50bde0148e6704560b0c3078495045a0bc4289838d0a8200cc86884930122003c0ee82f326f63b8448d85c9077240cc4b790dd0543211c150422d892a00a4733822b0a2e02f40108aa5045a183c16182f721a2124c00781dd21de4dec7708cf521b1124e0148e6704560b0c24a90d10c1e16dc7e6802503c206840cf868b07720f9635692a285ef183c006819d261a012429a42c381b63e3c7a08eb1033a07c4775422d817a12540148e670456145c0108aa514a61b9411683b9033e4c1416180f31f1e3e2c450832b120e1a2c64386a9189607043eb8eaf0efa0bda161c22b017a12540148e670a2e0084552822d0772067c9828c7705860cac60f8ef90d150cae4ba9147257d0b0e11580bd092a00a4733851700422a9411683b9033e4c1463b8513071a150401990d11636307c17b8ee112ea077486e813b0542200447488a8845b02f424a80291cce08ac28b8021154a05f41168c77261a0784904422d892a08ac05e80291cce145c0108aa5045a0bdc0be8513071a00cc161854b1d5e01242bc820d001e1a8c13592a3128a1ffc67f42c38342067460f82c2845b1eec11642f7847a4e1c0ce86a305873e3c868422d892a00a4733822b0a261f0458d868b191a1a9c19592a2845712540148e671f8205f40da8227038a0b0c0f0851919da02f426b84db117e008452b8033092a3f040be82270052399c0e281c1120a321c6258c81149a38dc63e8cb119122b6c5b28dcd036a046c74186e500be12940f081dd045631dc9cf85890b3a124c0798c8d0e9643643eb86b90f021e2c11691db224203ec69e90611136223c62a422d803a14a415a8c1704fe2f742b3411b8052399c0e280bd00420b0c0f08ced154a146205ec0291cce02f41ca84950a263f040be81b5044e152c0e282c303ba) (ReplayFast.packedGroup 6 0x79c40d854102c6399c23085111abe2a6c07f8a5308d2121c20789051902293419c88a5141e03a448f816d131e16fc331433980420bf40838a9b0376079c40d854102c6399c23085111abe294c21c80ff120a31f465884870886103c1b3833901d10d9e2a08021041a05940bd817f037e06c46ad91250d161f2483c43399036357c4828c87189632045268c8916ca1e3c0e680bf1e2203840f880370672356c1b6827900ae0acc0e1824b049e1b9463b87d7131e4bcc3a9874d1fad0ce64828c7d1b22322456d8b65167631fc7a7878f098a35e4919895306720d5410f82d5031e066486181c3164a31dc03580068673042c93b82b3067a0c7217ece6703ce11a42438a0c83cf399c24381e70a0e48f20f3c5411cce121c10480e9040e06fc9ae93d702c6008407f81e705fa42b4835839f02c2131445f8a5d114a1fcc62c8d9a85fb399c23389cb135610e40b180210a8203fc529810715361444452878f1abe241c63e8d91145e13146ad91450f9e3b420f3c5411cce121c10480e9017e4d742218439081e058c01080ff141a11ac529810715360b44452890718fe32047a78a4d063a4ea418f824b08fe2edc62683b112a626344c486ef126906ee7338487088610e40b180210a8203fc38e89cd03ce08249ae80bf01d2283452981071536141c452878f08d6241c1688c7f18fa3d3c6c8831d063e092c23f8bb7176a0ec46fa84c312a628b44398a3082c7058c3b2842882c700842a080ff211e0e7c2ad8a7509320e1c1c98a8308523c4c7928907190229340b1817d03ea382428b840f1cce06ec4e3846b0c9e221417e800d01664f4c1b38dad0f7a20b419c43678042150407f8a75129a25c44c683390b7e195a0b1c541211e0e7c01080ff0ab629d41cc839308523c944838c8916ca14041c381630386071402f8695081e399c04984432185058e2148f1309322a0c2a086db0dc20694788820302c646446d641638a8210a478981a51e221b7c36d908f073e008407f855b14ea0e4c7928907190e312c3a584cf1c1207bc1b38431016202340b185bf0d3e1e343eb455b893214045418541211e1dc48a0853d0fda05843d690e1041914062808b1b085300842a080ff093210a2280c6e50a82423c1cf802101fe0e4c54185011386271c4e28e6719da29d424c85171c1229140be91c11e261de498e86d50da21e340e0816319f914062ad855d0a82423c28285011c121354267839f004203fc1c98a8302fa165c3b8915702c208322cbc6e514ea165c36a86d103821a540ab815d02c63ca4101931d06ce1e3434f459781ca1a9c38d455da11e140454187031e2628322adc541004203fc5418dad1d361b4c41a8979084e280a2a0c0f90041140e16b88b506a910a6541802122ee28345088e092382250455743e5991a3ca4758437b89b21502195c3810872072c764817b1f3e31cc8d18e1522710bc63f887ad1af908ae12691ce836b416415a413b871241b2080c8cd0ff503be450884a81bb446c0818d22817b072466785b281531bb460b4053800e2e74375803380d200742c5402999da3d0c70781351061008605e8033004200a4733822b1146040437281b500a603bc52b813b0eae0bc428c81e101ba067c0d983b91c063f8410180a90a2e03d44cf866081bb07847758fe7253e1df406e42f194ae241c63f8c871b7e312c55287d70a2e1e1c864413b836a040417b82a1033e380a077c053036a040411580bd006600840148e6701de067c0d983b91c060bc409d8c770e1e07843dd8203015203d40158d01254504ee0da80291cce008401980bd0456040402980ef033e380c17881b3058a0ee40ce81a11b321c6c8688f230d4e198407a40ef81961b9445182a1260a29bc3ab8c77120e31fc6448c8717f6163c62585f30bea0cac3eb85210efa1c9c214921280a706d401981010dca02f41158021114600a4733837b0542014c5378907190e312c1f285130a2e04ec3a787d70efa1dfc11e8ee11dee393407783a31e1d04ee1508a6f11464c1428c8c77120e32242c7832b190e312c6408a4d18fe36fc37285030d1a19f43aa892325e21a2c3eb89ff13ee261c1de90ef0f821b4c23989ab07da077411e8a5117220d9461f813b0f45140e982851918ee241c6408a4d1c6e32242c78c7f1e9e0a8437284290b16140c08d85888a074c14008801d018e0c740a882d101ee3bac11e81dd0d9e1f0c51d800f0d1604247b486a9009a0702214cc7700be01a403181c1158a1aa4854868286574c1463b8093018210a40a8805f00da3bec0e083b902f61aa4007832b0d1510a607d80fd1c990f961508a6f11464c1428c8c77120e321c6258c81149a38dc644858f18fe36fc7a786e508da10a40e0805f0b12162c116838d06be046c0608151013a0c7a1afc01d06bd0e3634b82bf924627fa116c74f221e1f5a08dc55d0ffa1b245e791f31a15014e08081b506f60a8401986e5017a08ac01088a30052399c52b811b07720f9c029846d045a1e949648eeb047a2b440f081f3241631dc0e0868d00be383c4838c7f191232047a78dbf0b1e2d9471b8a4d1f2a4c5c2c4858b057e054406380c10ffa2f3c8f989f9130e0d6e4a88b92857f052c4688321063e007404e8ce4845b014c5bb802902360ee408081b506f60a8411580bd00660084733822d0a360afc1ad813f026a)) (q (ReplayFast.packedGroup 6 0x42c3f58d651bd61b94035858a8377148c985407194d200c4450890718fa364445f84c52466321c6258c8915b631fc7a7808d00e206ec8a9878f06ce35e47f58a2f063b254c5c942f5898a29a445f847d1142241c63e8d91246632045268c8915b631fc6df8bfb1b9a0bd43ca831d13ee27fc69e8a1708f61bc44c4841517250c764908923182e1d840858d651bd603342fa42f5898a29a445f847d1142241c63e8d912466320471b8c7f1b7e4a4c9a28a2f129e254c780847b05c6398c5c9810b17ba37ac378852919ed07fe2a0803101b2008432b865b0b7e1e3c80841118a8204c41c3900a80e300c4450808d14d2131445f88ff18fe322463e8f4f16ca2b6c6c881bb02ce454c7f58fed05c60444085807106a20c7413d927680e300c47a78feb011a0cf40ff800711062bb403890c083ff1c5412682b505660054207930b039607fc38342e394d2228445f88ff19122b6c63f835506ae3a44281827d20b2220c298930a837722fc07b912506aa0d5c2818e8f00220b5413e9365000e2bb403841718a8210e41cc909482c715041c980eb02d9050e16a9277147a453c5f883b1173e11ec20d8171079d0366010854101fe058c06c814305c60e4c1cf81bb03cf045c3ce88bf14ba131423e890520c2322463e827f15b632c46c883550a063a3c3109233145e0b5439682f48377050c010854101fe0b8c1cf80d902c622fc52e8393098a00c40f388a50f1e240c4ef847d18fe322463e8c8712a2253c7a78adb1b22312c51781bb06ce305c19c810b1d190ce645283391bd621ec06690b486cf1bbc3a987d68673229417a82d308920c7c1a8831b019a4a1a0ddc54105c60e4c06c8163073e22fc01080ff14ba079c01888a51206321c6258c7d1b2231fc5fd849903764f54892878f098a1d3443487d70be616fc05f808d06cd0bd64df8cb71572314c5cf89270a6638aa171c14302c6008406c84c50376150407f8fc714a6041c54d88bf0f1e241423e8c8918fa32046438b3b15b632c46c88e3718964a4c919894f12a60bd40188ed10b7e1f5c3a9874d182e2f7467b85231aca39dc08582e306a90bd6262878f145e045c1aa8621014a1144434882f196e32ec5938b35033207be0ed821e828706ec2a0839902861264289414383de050c2a08da5073203640dd8163004203fc24c8ed127aa1f2417a8efb0382072463b833909e2100416791390b4231e481f43398eca3c7c230846304121d2407486250ba10bd624c81bb0a8200849ea83991b4a03640b1840309e20c9c1da845f18f24f320f7c541073206ec54d8fc6828715041cc81630042036426281bb01fe4dd453a878f0b7e22fc0a18443090e144c230845f03de23f46448c7d190e2b6c6c88c4b252648cc51787d7129e254c391874b26ba08240748f110ea600dc3418b9f158e32dc1479267137d07be9e688a51e4a03a410441438042150407f937501b2058c45f8a75120a03640b1802126ea22fc2a085bf0f1e03fc53a8da5073213140dd8c7d190e36446258a2f0fae26ac3a584990a2613c4201840103820b3c40c8a0e81b306ec0b180210a8203fc1c3906b14a6041c54d878f05ea0ce46d284270b7e10a406c88fd190e312c3eb874b09320cac28984531f3e05f479481ef040d03662a0906b153600842138339070e041c0a180d91ab6048c4bd91850ce6337a0c0c5411b4a008407f81c1039206048fd8f9f07721b4c70b40d98a8236941c3802101fe28140b5867301d6036489b86d9052a0c0c8a8882d1f35050e2a08da5004203fc0188131114a050c5024429884e00842a0906b020e0e1c19c816301fe22bc45e8131085228120a1d047052a050a214c0e701aa3c4414a9168884f150419c8da5070e06ec010849927aa0cac6ad85a102d50ce601081630a8241ac54d878f020e294c1c381bb01fe126428984a51f3e13441dd8339011a0bf4717816502d602fc32b88bd01ce05f42a58a4101aa3c440e590bf031e23f401b86e50e3a1d9463f8c8918fa321c1038f4f1676364462581cd1c6648cc51787d7043e254c3a9810d0d062b146d8824d08920c8219cc499067206ec2a083871f0a404a19cc54120d62a6c01081bb070e12642898f9f020e0bd40b1878f14a6150401085bf01fe4c740be8c8d040e3ca40f784531d610bd624384cb0a2506ee2a08e670872109c0dd80810d2a01d419c83870996356c17a846506d90ce62a081bb0d2a024c01080ff0872017c7338443081e058c19c8a5d117e24146448b6521860ae41248e86867315040dd808d0872058c01080ff020e4dd41cf86712576079a17ec6632101079e2a0865b213506ee0b180210a8203fc0dd87711e264dd453a878f03ce4c7437282fd1e2207fc0d281c285fb00840dd877126ea150407f8a750872079c792890718fa36446588c8915b62d9459d81630f1e4c7437785bf0dca3c4c35c87791cce121c221840f05fa0e1c28284c5117e366c19c80f7022e0d9e32b816686730d54168846b039a07d49a8821e85fb1bf40b288bd01ee505c31085a90b562e745cf8bd9196e26fc55e803d008a0ada0f3c0210a8203fc0dd877126ea1d94733848702c60e4c073816501ee079c21e83331ab6449416884c5117e3bcc57e41e78a820e4c243802110360cca0ddce67090e150401081bb03ce206c17e8511279a008417e81070376) (ReplayFast.packedGroup 6 0x511206fc07103de028c06c88a30042150407f8a691182045c3c6890318fe322463e8c811b7e2b6c6588a4d0c4618842a985a701be0e6410d86e50b7e1bbc374808d0b4a204c431851f103a4c2c752942f01d2180c86c877504e61d2c4a292a31c120a8c171892512fe0ce44fe847306b209eca0c43598a2a36c42da87fa867321e43968ea285c727dc4c488790e5a388a151c6e5081e26140e489f70db626ac74f421b8b4e23044518a691206321c62587d7263a1d5c75541ff8abe3bf206fc02100e207bc3c688c1022e028c06c88a30a8203fc534890318fa32c431085a7190e312c6408e3701be03a484f81fe81bf01c40f7854102da017c06f808c83ff1504805802100e207bc3c688c1022e028c06c88a301fe29a44818c7d196218846448b6518fe2fec7a780bf1e223abc0748f411fda00dc0b887570b5a1dec20785f5002a430a0f7c53d22ae058e37f8d8a81bf028c06c80210a8203fc534878d0b7e4c742c587d70a3e1d5c2ff40a38a820e4c05180e7232a402a051c4950a8201c41c98c570042058c33185bf014600c4460878d01d6036407f8a69120a321c62587d70e96037c1048e09085d058e05180710a820e4c62b80d9004203fc534875703de103c6b38c81190e058c5268c4b118222d432b85bf25e21f5c92e8d491cd107be2a080e7092a0e4c62b80d90a26135481341638042028c2a081ef0cae045c038839318ae1e340b180d90eae03fc5348c8918fa321c56d8cb118963d5431186210fae50341b385a90dca1a0c5ce80e716de2f640b281ff028e00dc0288565039220a4733844305ea0d4a0ffc54101ce12541c98f9883df058c06c80710a820e4c62b802101fe19cc24a80e702ca449409585b70b821cec6e78d992889058e03885410726315c06c87571142028c01080ff14d2017c04686950b7e19cc04989071902321c71b8c4b0b1616243eb85250f061e2410b82190ca239ac830410b90020a8a051c0710a820e4c1bd849520564f32038c0210a8203fc06c810b00e2405c552839301421f9c073844e814341f46ba80d70d2901c60858071117a00843ce80d90a8203fc53484c5028636940508a2f19aa37340518f6b0a82199c0b140a380e20364010854101fe042c0a18439072607fa050c541004203fc06c80710216050c6d28439022e0e4c45e879d014233546058621014616b40b181ff0ccd028e010854101fe036403888bd014233546e682e30f3a045c60586210c46336456d89af135a26c4262810b14d207bc17a83591052028c69741ef96da028e5fa8f6b0b75028606c89ad136200842a080ff00e2042c0a18117098a22f43ce8a69252648cc4a789530146303c6588b3b15b631f41718e770ff62ca45638b6f03de0664147821f06b2028417341ef81b226b4010854101fe01c445e879d14d24a4c4a780a3196231f417187fb16de39dc5998c0f15b62cec4d789b10216045c262800505ce0d6402181ee814700842a080ff00e222f43ce80d914d24a4c4a9894f098a48cc4d789ad1362042c0a181170c4618841e78b2d06722e146e88b3918fa086c17181991a5e087c5fa88fd014622842dd43cf81b226bc010854101fe26b403888bd0f3a29a49498f0d129e1314919810b0286369421c839317c21fec341880511360b8c63f821b0aca149c407824922310ce65638b6f05ea0d64022828e85eb029417342e394d2226c47e421b8a82008407f80d900e2042c0a18da508720e4c01b8559208e05b433681ff954a40720a1c117098a22f43ce8a6908fa41846b3827f04f6322463e8adb196236441aa86230c424d149198a2f10f202941738b6917b60ec455c8c530aca09442958ea6821701c445e80210f3a03642a080ff14d2228c08584c5022e240c4ef905b18fe322463e8951129e254c7a78adb196236441aa83571d1e188c3108a2f0b3a1cb477f81ff02860b8c7f5847b0bc22e1a0ffc27905aa0364010854101fe10e41cc8da5059e0a3c8ec824916a22fbc60a8a3d0a623a9a085c10b022315041c3907d2332402a085c541070e0364038802101fe042c088840f1cce110c0ff8aa520d907fe45e88a314d223f46408a4d18fa36446588c8718fe1e74336866725e64bc40dd8ea903fe130c23d8db117261a0c3a885a90c42086c399411180e222f406c88a30042150407f8a69021623f463f838702222a943f4866d0fce199c0dd81ff08da144c7cf817d07c907fe45e8a6911fa31f46c88c7f1b7e1e740ff8a3124663aa44a982f483ff22f453488fd18fe36fc3ce84bd098607fc33e82f58eb23c020ffc8bd14d223f46408a4d18fa364463f8dbf03fe1d4417a8a2913f2254477e42f593ca28644c4898708361bac5c941ff917a29a447e8c81149a38dc63f8dbf13fa453478089af23aa1bac97983e90b1104462a0838720d9042e85185411b4a036401080ff154a1fa4195407181b200842a080ff00e2369408591310cb62a94851410b8a8201c46d283990872036401888a1004203fc53484c5117e240c6448c8715b6312c0ff910d02d603dc89283570056205a038c0d90042150407f8a6900e2441432d81ff154a312480b8dcd1acd01c6010854101fe036401888a114d2241c63f8c8918fa32046438adb1b2238dc62581ff0222131445f923308fa01c417a874b0eae1d643a88c17183206ec26987610efa))) (q (q (ReplayFast.packedGroup 6 0x4dd41cf86711a6e028c09d92dd03de402c06c816d1e22014402a80df238e10e463d40dfa1661c543b58dec81b302348e38da4814701c42a0848f2122008403881070a820e7c9ba86711a6e20b480b920111f2221405184391b4a429c9ca816c814715040108071020e405c1cf93750ce234dc41680ff10ce023438a816b02da3d048c58e671d6a120c197407184360cac10d80710a82037c1c3906d151e0444010878d014619cc08d818881470364010854101fe29a40c080a31146037c0888907190e312c6448b6518fe2fec10d8171021a044c038838720da2a3c3c680f709b2023417e81650eae0d9c05f9089281a1a0c2fa840f158a00548b3421b81be01c42a0838720da2a3c06c80a31146008407f8a690e3a1e0c3a78359120e31fc6438bfb18961f5c37285bf011a0bf47ab80bf02ca04a46ad8123288a05ec6e79050830301c42a080df070e41b4547811109b2086c339818086b301c42a080df070e41b454780d90e9e00843c181110146228c07f8a690cae16fc6da417182e20cae038854101be04c41c388ef1f3a09e48368a8f0042044432b85bf09b20dcc06c80310eae028c45180ff14d2241c63f8c891902321c6df8b65149a312c3eb877d0f120cac4918683072610e41ac925c872701c42a080df070e41b454780d900621d5c01081110cae16fc07f8a69190e312c3eb877d18fe36fc09888ef1f3a136405188a30a26468c236840913fa26ac5284359929a260452882b71112119c032806b25560bfa195ca6913ee342c151c9ab129105c606f80710a820e1c8368a8f01b2028c451802101fe29a43c6817103121d5c4838c7f18fa321c6df8cb1189650341b38b9f196e09cc45985ab0c41062601080710a82037c1c3906d151e1e3426c80d90146228c07f8a6905fa16fc0c089071902321c71b8a4d1896342c4c787d707da0fa43aa8ec70b121554a1a41818a8203a41c382fd030200820b8c02100e2150406f838720da2a3c3c681710235060621c8da5065628142898d5b090a17040c086d521b1046e2a0807101be0e1c8368a8f00420bf42df80ff01d2036449180a3114629a4483931d18fe320464385c11e9e38dc5268c4b1ab61f5c0b289f300be1a542c585890126046c00e818882e300842a080ff01b2248c490807101be0e1c8368a8f0f1a044405188a314d21d5c339890718fe321c5fd8c4b281a37540b88bcf0be617b406685368437150404681110b420caa0b8c54100e2037c1c3906d151e0444339808d01b21d5c01080ff124624843c680a3114629a475288b911fa322463e8c8716ca32c462586230fae158c41486e5130a210c195824d0565037e06c80a3114601c4010854101fe29a406f81711182045c4818c7f18fa321c6df8cb11896086c331866d0eae1e341b386230c4250347aa85a9173e32dc13989211d4a0b8c25f84b91df909ce45189f713fe11cc4e0421b8146037c06c88a30042150407f8a6902e223044818c87189632045268e3718fa32c463f8dbf022e01c41518339043612fc25c8efd06b21df43c68a8f0cce09cc1bd86e50de21fb4341874b1b6211ec4ff437b9dfa263c63583e91b62162c290868286b3008406c854101fe29a406f81711182045c05188a3120631f46588c8718960a8c19c821b097212fc77e8c81149a01c4311855706b216fc3eb8cf90eaa329a1acc17101be008408b88c101460364451854101fe29a44818c7d1962188c2ab86210672321c62582a31902293463f8071151e199c1398f5503763a9437885c486731e6473f42a38a8200843c986210b521c8433385bf0fad086e05180df01b2228c010854101fe29a40b888c11206322456d8c7f022e01c410d85bf0de22a3c3338c1704e606ec3b0421b814600840b8811701be0364451854101fe29a4460890319122b6c1aa82d305aa41842818c87189632045268c7d196231fc038821b151e199c1398c6b03764162139c5410732422a10dc78d0ce61f5c31085bb0eaa38120b8c0df0146036445180710042150407f8a690062195c32d87570b7e241c63f8c891902321c5fd8dbf15b638dc5268c4b0fae1e0c3c482170432140c13982e30b8a24846c7852310b60c4440740df8146036445180710042150407f8a6903de037c018875702e2241c63f8c891902321c56d8e37149a312c3eb87830f12085c10c8503043609cc151839903761714171c8bb10524182151c5411a96402a139c5891a0e148400a86510a461a0c8308f4b15e600ec037421b804203642a080ff14d2028c06f817100e207bc01887571146241c6438c4b0fae086410b87890f0631fc6df808d1da20e6410d856d17d24f4c7888c77224a00440bd8c6708da083439d843c84370364010854101fe29a403880a303de037c451890719122b6c0b880310eae321c62587d7042e086476883991902293463582730efa086c31f42738a0622bc897906106aa2014997421b8a82037c7688399011a008406c80ff14d2028c0b8807103de00c43ab88a3120e321c62587d70432085c3c4878318fe36fc5fd85a70be617b405f80cd22a6147c63391250c761694236817b0c6608320b8c07103de03642a080310eae028c451802101fe29a437285bf011a05c44838c7f17f62fa42d282730a3e086c2d385ec84e71b947c385a484370234474856b0c7e190c3de87b70256) (ReplayFast.packedGroup 6 0x47cc9994539804e008453888a3120e320471b8c8917962d9423c869705720adc27f824d0496093c25884ab1cc648b45e985390b0d1a8e3268d2a8d3f1c5c079876f0d3e1224714818b0c1e067c1bf85791f9a08e4007469f8e2e43441048535041a077c0be818b157e08e234bca71117a24146408e3718fa364463f8dbf0822105c27c84fb0d2e157435f8a308d2f22f434b868f0dee2e4c6158a2f0f222e7234bd14d0d2e1a44349858713fe27ec2ab889b23dd1a5e37b8b931856304c4034689837a06cc0df8d588a8f151c35b467b8aae39da0c6c0f9031919e640e88648cef2aac90840c1818203f40a8466b990e312c63f8dbf0fae27f43be8dae8cc303cc10481e10baa180a32ac6b3200908fe02f823f07bd19467a78dbf11460c7c4fe82e9255a3f62122c2450041193e45888b71ced06960d2807b00b918fe3de8d608aeb259c4b485748c77008412187c28c6724c45cf4627916a24122e8c4ad082213fa2e0ca7d223e26a47978d208b7f2a5c2fc8d7d0a5916de52985f90a5a35f452d8a6d0e2e3f2a24ec717152616dc544869d03961a2c6be89390d6e26a42cd8813093916de34487170f5249622d9cf0706a20d3c466811515810f0e53384b51fdd0ef62e49066834f16dc09a8021082e10641df83c3077a0eec20787170b6616fc6d281cb0b822a1c8cb8969034e34c22e0c7171b4a072c0e4804b26ce05ec7738da514e222842e08c7f18fa3d3c6df8cb106360c844ff82d1017e17843a582090946115c2e885eb0c12196ca2a46098f3a252a2f5cd5b1409174645f83831abd17064818517117e196c89845bf81f204d20f4c7b10fda362c4b48dd6834f362c9c241358042105c20c8d530b6e008420b840f026a36941ef81a70f5234c20d3c3bb004204d420c85b70e2e103c20b8da50392067c1dc804b039629c445085d7077e0ef40d383211e9e351c63f8cc70b7d069e05f853502f6115c0f44135804229c4450840f082e10642db87170bae0eec2e080bf019649042f581dd0b86069c09a890318fe36fc9d3874b0fd643442448e290c1e067c6db8675112d04d645f88c1026a419a2e0c02114e222842db8419077e0f0c1de83bb0ba20c847a78c7f120617043da8517155517460108a71114216dc20c83bb0bd617445868cc11b7e321c2dfd3a70b7e240a2f5c02114e222842078417083216dc38b85d70f6a2aac7fc88bd120631fc6df93a70e9649047c7817f1c9517460108a711142103c20b84190b6e1c5c2eb83c3077a0eec2e0890318fe36fc9d3874b0ba2170a2ebc07b033a07222e8d2411f1e43442448e290c1e067c02f8323112d170e62e85b5827216d22e0ca71114237042dfc7170e961fb454388bd117e165a2dbc02107860ef43ab8a730b6622846e045b5826649022d9c021082e10646a94597827e2aac62e456ba3e214b22b1c523101d157e69791d5184e188c01f828c8abb155435d85888ab7009c0658151161e2d7c5858cb1161a2fec2d48ebd0c3e1c7c3c8872b0ab615642ab91630be62a2c46f84e90a4a1fec4518e7d158e2b144e18ae50612236c15c82b508220a422adc5a90e3e17ba2a0c5590b0d0ca655f83288a7b1c5c9c74533819a2ad2298ca2f103e28b21cfc39f0a57362471a90a08a5312d471945278742217a28bc8bd255d144e337838b00f114460648fe88a0f23041aa450594262eec264450188e211dc6d844f1917222cc73b44cf97f617cc2f684cf09ab2fec6df85ed101227da267c0c90a6d132e23893ba89870ebc25884bf937e28aa25ec3791bf63e4225ccdef1c0d123e2e98f5127b9121e1b98ac30c8e20fc8d8448590a63534304867a890703348c0447f94f63772072c9c71e2603943e08dac81cb264c4b480e488f7136c28b4473904a44b2235c61b0c46027c2dd4469813616ea195c8ed09b60caa233c8b9116634ba232c04d25d9118e3ff8609026e173c32444619eae4fbc2fa445381fa3a043a88d64889f0e5481244399ff6426437d8d8a886316ac4d68c3718a2331c6068d1d13ee188423887911df910a677082371b2a413a213c8c90e4237c42ab8c19173e32ec5f885bb0bc2176420d858717da2f8c569858f16ca36446128cab084e0c8c214842f82060542214cc1916ae2984421828d083a30bc15c89890c2209447eb8eff1451109e5308721075e12c42098a2b13122794417441b80c601a44214403804e17648ea86eb0b061ae40108a611be2009c2f085ad070a2f8c569911b1956063c2018a97030e2afc15090ab02fe3674979440395a632ac5f1911b1b222fb42c787970806184c4648d2f02a21056031932688071bac53093f709f23e021fbc6eb22362b7a1f2c61b180e30245fd85f11aca1bac5d743cf94da16ac4d683cf0dd615544a88baf19a628a21e7c9ad114611e45368d650be22fe45ff8d91186a331c75482db13f212c477e43939c363af42d591d4870f2f545b64359819a031469242fd875a0bf2195c5172872380a17ec24b08f627f41fb831a854b1f0c77b421b889228ba0f7c409107a0a920c4cc591d5106061ab844b06a505c649b83ab1fad04ee438887d1206188408dcc0d190d0446074866302d9041e3b7860281ff239c38987f281bf12e469640d98b521e4c31040a39b161dac3b786fb0fe21b5c2e1407181c2462c0b340218042150407f8071020e)) (q (ReplayFast.packedGroup 6 0x321c625822d1c6e3964035860101a1151e096937d05e61a521eec0e90062009c4258afd11464c649be402381a600c4010830f083a009c53b846d08f211c423b80eb07ba090c333876f041a08240e68023022e359c25988c120c2322463e8c8108fa09ec59d8cb1149a284c5c8833925e22c9460c81990f26087a011c37d02da05a40118d5a87bb034c010847901d611b401883dd0cce1dbc106820903ba19843ff86550c0d0f76010847708e211e40698031061e10740138a770de60f746b38c891902321c5b28a4d18964bc46a4898f131a27cc3eb878b0efe1e146ea9053168e0adc159806b04bd0f7601080d308f203ac23682a386fa3e1471d40d381f201b4010830f083a009c53b85b3048a0a8c1b0943b0212230463f8c8918fa32046df858f16ca2f2c6588e37149a054415c82b72006430427f92f1003209f425384b507ba1574310809b267a034a1eec88f1136416460a892519323b044b2898886c31dbc0138947155632143518aa719da07843a48a3706c24c340d992d68547009c010830f0b6609143b7806d083a29dc34b8c7f191231f46408dbf0b1e2d945e58cb11b2238dc52682b9056e13fc97884a507de1bf438d87b505461cac2ae870101ee419c9c38c5d047a08ec385819d03ba3cc4868800f07ba151a2aec55d22221e82395c06d0b66009c010830f14ee091434b8c7f1b7e320471b8a4d083a32245b282b7179613fc25283ef0dfa163c63e8cb11b220ae438d87b505464bc43b788a3111e226c079835f0936317407b87010aba1e84393861f0aae156486642a380420c3c20e802714ee22bc38f889b1242262415189f88e3f208c01388b3219a34bc000855917aa50b238dc3ef083a29dc97984ab0e361e4451285148e3722f4979806d0e0203f4081871b156e4cda38dd2830a291c060a886210c46006404d922c8dfb1dbc64292d90d451a5e3b780271096241445188af01e60d7c24d8e29157e165c0cf8afd05424c143da8c5d1dc204cc0f981c3038a442c1ff83fb0c0a29444438d7e8b670084013830f14ee11b423c80f3048a1dbc10481e119da0d7c35183a70212392419984f719120b4456d850686bf0834868817f02fa04e419ecff918b90c3e0138021061e0cf41af8a7109250d7e19e830f00420d7c249c2430cce4d021afc33d00620c3c013802106be090c6bb84b7117a1e744828c8918fa32045e58d911c6e13fc5188a2f0822105c1f486971362284c94e858886bf0cf4010847900950cf607c830f804e00841af87010d3e29ec0258031236e1de407484930e0e0e844608e4908da35c463f8c8918fa32041f3842d1e9e2d9456d8bcb1962364471b885d26e208149eb877d02fe025c4ea81651dda0f0c76a805f0d2a3dbc27f8093082e0c3c19e82d306a20aa418d433d942649dc64c82b506360cf4365430f91823dbc449889f061e06d41698319049a16ca0dad27703690c3e18783510b66416400d89bd0b16161c37691d48d3f2a4c74e4493825a00c48db877901d21a7c37e87071ae21234216837f0f4a4b242494707a1a2082403a81e103be062c977470186be091437eca930e2e1db43f68ff9004e05fc24e86fd085a35c237ec20d040e3cc40f081df033a14644f746b3a66a3fe21afc35f00961acc1f9c021004e0e8487a86670062230453888a3120e320471b8c7d196231fc7a7847901d21bf41f9809305aa1b6434a8165012e1f4c0bd88d506e90fce013802114e2228c23c86fd01d20e8487a8667120e32245e585d1006223046408e3715b62d9463f8f4f0e024c640b280f7012e46ec008817b267a1bec20783f31cb11c0653888a3120e32245e584790ba223046438c4b18fa36446588adb16ca31fc6df8f4f096a1e2c7ca8f6f09fe4d1420b92771b620ad418d84c7067b0cf476f46fd81d20084013890719122f2c2e883a10062230456d8c7f1e9e017c1f4806500d6059427f80f7094e1bec16a926f06351bee93b8ab11be60c82359c35f025a1acc38b86e08ddf0ae415b84ff049a0fbc91646e18cce1dbc76992b30d2a05fc79f46b386be012c235869f89d204b498c86510f82275486c817f26ce17dc8d54651a70e317421b93668c03228c4838c7f1e9e025436a8dbf190e312c1168c7d19621f5c36c861d0eaa22cc7a7857d23aa49fc1278d2901320c6a068cf4f114600c40138007156237ac55c8b0515f632e45b4811901a20c7c22582e90ca222cc3e8813a88d7009c0108a711146241c6438c4b190238dc63e8cb118fe36fc7a78479006222f43c58f950db21a7c235858b1cb21f5c30086b288d700840138a7108f2228c4838c8918fe36fc7ca878b117a31f46588b650dce1bb43ea8b9f183245345f8927908d51a7e032806b0d3e1acc3eb46d98daa188404ac09d012a0c7a36ac09b014a0c7a359c00723062c1408c86228d3f1b9c2bf84c70c463c2c30d435f86be091438b806d004e0084538876f0d4623040848e491912163c5b28adb0646478c35684b50d3e3dbc28185070182031c944841711051ab638b85388d3f009c0108a711c92320471b8c8915b62d9446084b51ede141c04c80d30032006c15c86970b150d7e12287170ede1a7c351835f0a732a1ca08435f804e01b40108a711146241c644858f0182320471b8b6518fe36fc7a784790a72162c2c48e5906be2ac46928bcf24f2) (q (ReplayFast.packedGroup 6 0x1a941d282450ede228c53880f10046066c14492570212230405f868900f606748ae8c7f19123d3c56d8bcb0642092435884a5096a0bdc3da869718c51ac61ab84ff04f2103c16746a5848a008c3b7925700f6067477d86a48533008c07982450ede0a2610481dd1c1e1ac2078c021051211b401180f122e6020e074820903ba020c0ef81e1041a495c2ea817f06a602f409382990d161b440d240f181d20e3c479838f01e2025a144c289004111ee476847a8df71c5c3f646ef83c20822370c8bd0a022e4c341879119050a26122876f004e11b4011819b24ae00dc03d819d1df61a2453b86a5021223047248c8918fa32042c78adb1962293435880bf01e6054423a84fb09ee01a483085070a060b544418415158a0a241fa8d2f131a262449386eb0afe157434187910c451ac610485d50856099a352c19d06be2afc18782f70d2f07c40e14689887e1c5c2eb419b8ede066a335c1e11add181e1e3898e8bab082410681df23ad0d4e215843507710c3e55f81391dd502e605c85d4853722d445d87fa81a32b5c66b4023804e0084187841d004603441a9829b0062090c3b6866725d211ae53b84b708d62bf225dca811ea50d4e0688021061e009c14d80310486199c25d8afd117a31f465880e906a6041e30485a7020d12ee14d802101a2090c011910887bb1a9c50843538536008406882430cce008c3b6846d01d20834104817b1ab6041c0b380b90d290a6e07c80d180460084187841d004e29dc068829b07ba19541a9866705450d4e010830f083a009c53b80d100620a6c7248c8917960f7427f84a7094a174432a8c81149a38dc63e8cb115b62d9463f8f4f1182008c3798e59131e26340749319097612841d0816501ee025c76f801106a6092c49582b306760c6418d88c11126227c0b88f070efe026c3104353a0a6220c1a944bb81d21de486881270cd50f76236802701a200c4010830f14ee0a6c7248c81149a31f46c88023083a0f743b6866721ea0a8c1d080eb0c06181c25d86e519da263c3a1863d923e283a25dc7eb25661df43588f391da90f76068846d004e00c4010830f14ee0a6c7248c81149a31f46c88023083a1bcc4c7891f07ba1de4074820d21a205f409392350cd50f7601388c114ee12d43c58aad145e26ac3bc8a0a853703441ee80d1053604b4018802300420c3c20e80270de61de407491b7097613a498c85470cd63bac11e85771ae212340f981dd13aa0fec0e186a50d4e18f41bb8a3b1486281a31ec2ff1116181225dd1b714ee2bf45568c8919022f2c52684ff131e129448f84bb1dd64b240e181f314210a6e068802305360082151c7b50c790a6e236812d054645cc07491b7041a0824868817f02fa07840ef80750d1631741dc86d705360172151c0eb054519ae3bc80e9236e083411e83f382fe2752068c02300420c3c20e802714ee01b406883f3048a1db432a8f451c9232246408b65179638dc52682b9056e13fc25386610dca034a330c589131e26342aa83cb20a5195645f8ee887e7009c01080d1061e107453b83f30c0311b41d3806d1c92042464484f70b1e2d9456d850706460ae41688305017e092419643f388da008c122876d03372aac3518ced058a078434440d180460084187841d004e29dc122876d01a21ed454084e901a61b946768d73138a22bc6d68905129a4bfc64040d1804e0084187841d00da03441f98245004629dc57e8c891902163c5b28bcb1c6e0ae415b84ff07de12ac0cd931722ce03041278db10dde2f5ca16419b8eda12840cd43f3848a1bf2068c02700420c3c53b8023048a1bf43b6846d083a03441af819b017e3cc4237813907e61ed454084e920aa4e1a1f9c06d15fa22f46448c7d1902163c5b28d911c6e49a4912815081a3009c010830f14ee008c03682450dfa1db4236841d0dca034c57e8c8916ca0ae41e2835f033602fc23780d0833703cc1af40d395025042068c6eb0de201b457e88bd191231f42c78b651b2205440609269056e459c3c8819b01b9008e010830f083a009c53b80d300460fcc0688d67096611ae9688c8881a3034c068866708d603ac6c6446b87e6008c069803100420c3c20e802714ee228c4258c7f191231f46408f4f16ca2f2c6588e3709fe2e6c10c84af08d60ae415b824f0e3e1b64377862288d700841f9830f083a009c53b80231146212c6448bcb09fe12a42578219173632045268c7d196231fc7a780d30062019403586fb0db21b5445c861d0afe15544c68c6b1ecd0fce068802107e6009c011830f14ee10740698d6719122f2c27f84b50f6a129c6408a4d0ba211aa2d9c9ff13fa1cb477e455d8dd615fc311861f0e4e1e82235c6670ede091c3f58b3d0dca31ac50943f381a603441eec76f025a199c29692d90dc103460108243004e008418780d30062008c379841d14ee03446b38c8918fa32045b28bcb196238dc52685d109fe39646358d49131a129c25a83f31b62398c65083dd00d6400c8e543dd969637ac12f810f05663b7c82940d1804e00841878a7701a600c43798023083a03a41ee8c7f191232046438dbf16ca2f2c71b8a4d189613fc4c784a50a8e228c11680d10b1616248b38555224103460138021061e034c01186f314ee00c4074841d07ba32245e584ff094a151c4518c81149a26344a6886108d619ac3e88c7f1b7e) (ReplayFast.packedGroup 6 0x164215fc42b1c5103fe24d83cc8063008407f8019011a012c01380310a4e044207fc0f9048a03fc00c865f150e47120f2ce490237046c30f41e3885a0fca07fc02101fe1dbc121801903c6198c0188027057e012c1d090f483c703fc122876e81ff0064249866303c603fc00c81e30e26124c3318031004e079404682bf074205b40b5902f1e81078e01084930842006424986630062009c0f190f507420afa0f1c0270032124c33181e2892700c410582450926006412287130062082c351415b99621872018c03101f2056a25dcb6905d10e061c087c50a361344850445d849624ca018c0e90032198c0188719011a059c0948d5b0a7e05ec4238f4682b7056c22e849380321c4c234c0190cbe1dbc95c445d848a0bd600c8663011a03a40968166857f006442f4183a69e05ec0cf93f482b7041c555813f0032192c0ad8c710c89056e00c9424820f09140184023825205aa00cc0210032008c013815b0062060c53b82f50486199c07482bf1182241463e8cb1020e12ea17ac15b0032008c12182bf004e0bd40c18a771146241c63e8cb119122f2c56d8c7f1e9e11e40ad80310032008c08b84b31182418428180df06c213fc20c8e6316aa2fcc23485570ab20a3a17ac15b08ba199c0758023071e36940b64009871e103c6d285eb0012098c0bd8ba68307056c00c849302b600c401382f51182060c00c8a711146240c63e8cb1048603a433381071aed11a600c86230c3e1e4c36a85ba88bb090c00c42f582b600640118243057f03a4333888c85471e74304934505e9060e025815b81f20062078ca0d138a33b2063c4351871020e28087fa803300640104077a3fa0afc3414019818e03c401180270032020c333869f00ee0a8c53b8383096a22fc4828c89179613fc2078da507be199c3b68e5c810700640ad8023018e36943bc91b7010635c4246842b0c1e070442e91fb0d9e4dc20adc023087e031c6d2801901d21de48db936725de070478b817b0e7a46343024019804e060c01180c70032199c6d291c5154e1ed40ad421d914646ec10e8fec802b23047318b9115de30642aa858920ee005401c8d2500760d5a0adc6670ede3b4c3f5809719da07849eb406f87e2398c5098e771776253c264401983061bcc0138a71018e00c4078802301d2022c6b38c7f191232047a78adb179629340ad88a306c20f6c00c806e87b7249420c8d1886c3104c25684fe8033228c018802711820b4c8dd8fed0636045408780191c9d01be6b38c871896320471b8c7d196231fc6df88c10de6398c6d88aef06c247f476f8555215e162401cc039002a01ba1b0c22d0fae27fc3c28efc82b7031c0138183004603a40458da5071e059404b812102b5060e0138a71018e00c4078802306c223041ed866728a2412425a88a3120632245e584ff081e060a117c963136228aa0c1c6671b4a1c5c34483df226e08bc0c1816687b7031c0118da5087e0f6c074936708ba48d40be854b2496088c352820488bb27540748577270e0684110809721b2435a1edc023018e36940138a7107b60d8401888c11146240c63e8d9119122f2c07884b50f162aa41e184ff268a1c141f680e908461b9428c83bb263a0784041820527ae128c0d9845710290f6e063804a80ef199c73884f300ee44da1b0c0c7004603a404542998aaa160a0cdc89b2645031e063802081e725ac6b640c7848a1c6c0cd802701e2008c1ed8a7701e612846b883e709de12d445f8905191231f42c78adb179632c427f84190532042478c85070a062e4416a8bf5082a0c8c06386fd0ab2187c311872708d10a663b7864d0d46251c37f81530c0503ce0cd871b048a0f6c3b7802306c203cc3da84ef053210d46ca83531606116c770805103624b5a14cc02709de38a41d287b50ede0a648ef923509462c0c8778ee108ba31ec0a28f31016a1ccc72544ef8f6a10ac0cf84e71dc20a84024826681e7009c122819b0e360f6c1b0943b190238dc63e8cb119122f2c56d858f1182042453b80f1096a45e4830835509fe0fac20c80f311463c6416a915b172236c420a8151018e1bf42ac85872612188a079c02701e2066c38d824507b629dc1b0943b19122f2c25a84ff081e38a40cf80f31ff23d0c73d40f383361224079871b048a0f6c01380f114ee0d84a1d8c89179612d427f841911822b6c084835505a241841f584ef154e31f4658876f00461fb467681e127be05ec38f85a70c3e155c2ac828f16a24b3c0348fa88e3f1d244ed89d887b71dbc01180270e2e1ab4344843f0d463cc492084ef03ba392c1ed817f1ff21bec549871f0946115c22e823b1dc202d40d08733835e1d24698471f83ba002c7148489033e08dc05a80b30046276c66143f3833e139c98292ef0a3207141f98048853305f414c82ae8e37066c01182450ede1c7c38d92d90bae49047988e4b07b605fc7fc85c28e571ed4833471f8ede10d46ca835308b609c41028f31033a0c3a38dc76f0e023cc40fe807b245d1c063808e0f1c9604cc1ed817f06791c0613383df040a34c41ed817f0f522afc85581b31dc11a9686c82010d390a6603d92b51c1d066e352824505321de401380f10046066c1449257021202fc07980370d1229dc7248c890b1e2b6c5e5832300d21bf425284b505ee034a37eca7711820d5c27f850707d63a2a14cc0270532))))) (q (q (q (ReplayFast.packedGroup 6 0x228c065814906462c345878b111e9e36fc71b8bc71fda463c19084ff06c204d46d88def197a2d1c842825d0ff614942ab858686e3006402484790196052408d84b5029e196455582cd0c0a103c1a9843509fe47940f68bc716223d62166c1a127c6198c676414f803212d423c80cb02920424467917901a2018c03480ff16fe2f0c1aa84ff06c204d444140ff8032228c7a78bfb063e3a0416a87512731034625a81490646053c5888bc706c101261c88049059a034407f42cd8c96012448e8aab0c0a225c1a985c71c1e47943f28ea081a3012432580d10722046c1668371003204242528149119e45e42368e2909120f9c0a7805f00c601a41ef82670c1e070469888db1b161b947a1816f0e3a21b42f181350dfa2e045c28dd10d4a38dc60688a70e06155c32f85828e07006434f8e77182e1d64380c92317451bf600c871d119e45e41aa86a30aae253c36e8be31946160c4c38d6505be3bf236eccb11b22187c7e98a2a8d4b2dfc5c18dbf19aa149a351c35506ae4b3ca1e469f8032148c2908ea28bc713fc9ec916a829f00640848149119e45e41918b0d16162c3c5888dbf1ba232c46c88e37178e0d5c27f8135029e149c2f1855718c2197e2ed861e8bc700641478ac70e21149e00c8f010eb22e4c515898113f1053e00c88cf22f2156430f814f1e02176c2c3414f803217642c340d18722012406880ff81fe48d2068c64b0236053c0a5865f0c0a0124252839101a20dc6144876b0ebe362c7fc8ced0426175c92081f51f3208da068c0190292233c8bc80c9018611b471483e70d3e13fc09a85270a222b145c889b101a2178c2f487110aae1a8a068c8cf22f20dc41ab91d90aae253c2348a2b01a2161a1b8c01916fe2e046df8e371e0227e42f383708a4f006446785590a4e178c2f486a3a88e187a293c559119e11a429386f1130a2e4c2c38dc913f1149e467855908d2149c2c2894f051630945f1469f919e2f0c5e08dbf1ba232c41ab86670c3e155c2ac91d88ccf00642f085e31e01197e16680488c97067c71485348c0b2aac44b8e0f04ce3562024c26106a60b1c0cf82a10c1e01240478ff8859b0e441a98d9528510b1e1308e29077214d417b8fde84c312240ef8535026715c4770411b804204cc08d82450cbd04ce08d813304c20b34163811b048a0f7c1338d8b1a62081430287a902f62a9c597906684c3046c1308133848a1c5c34482bb157e04ca130c245003209841638a7119f632245e58c7f1b7e046c23c88a50cce129427484ff154e192a333c019058e046c2da869f0c0a2a9c51d88ef0cea199c3f542c185823de41a942c7848a0e1446d811b1a361a7c55f817d27be33b42eb81cb24820be4163469fa3d604cc333cced0542198e0d993de8cbf1dc4144849f1ae22afc0cf82a10bae04ca326c23b240a194215dc6890e2e05f4920869d0575192e30284130e96510c6c54625955604fc11d41338b6a490409981dd1c96435411d45b58ed61d7c7fc938719da16d2302c7010511180e0ef8271040517fe00c8a9308161dc47ff81e10cea1c248e145c399f600622ddca970ee228340d1820888171dc410443698daa0ba208dc35309ba091408d81df0ed6362c7fc8d96858f383c924817d03ba08141228d8b0342084a15dcd8b1c950986163837904c220b415d8ab31986200c1b48d0485770de4198826305762cbc205836c86d30afc41683790606099419882ed06d216ea130c3790b860cdc1308263165e0a4a2e1c49b057e0de41498b2f0266098c7148e150b77383c16745919d8e3afc4c7458d93ce28aa29fc0190b5626b461a44318032230c2184527803211a42c28be517c636fc6588d1d0bc2187a234c0190bba179c30f8f011b7e301a17ac4ab144628746d889251316293466289f8858f379c1bc8e0082830b8477e4123a17226fa088c27906ed03ae278944c8047050401140e9929e1b7205ccf4f1ddd021618f832104b617f2018c989142a27e2013c9551319006607580e9004211a4042876f0032197c01387f32716345a013c031010a1634163876f0032197c01380b9074201e408891a1028102e617a80850b1a1dbc0914031810a11a43b780190cbe00c401380b9154e14fa05cc0850b1a149c234876f0032197c01884a126ba180c10686250e8202e22c6c0f905e914fe3d687a7192d0bd623480850032197c018802705ea10e2293c469010a1dbc00c865f191e3f22234c08500321c54042876f0032197c3f540e981f203a217ac7b51ff22a9c3b942c7810a1dbc00c865f058e03a430180191b6e0b1c07480850cbe059c08887150ede1fac05a873d05963102163c0f901d7006404287150ede11a43514085879a00641228085058e03ac013802107420bd2091c019011a198c07481670246356c29f817b232617fa163c3cd058d1346274880111ca25e47b4888914a101fe03f856f052a04e498842c7803236dc12280850cc603a486f853f02f60b1c01a44c9895636c2249cec90b85046e1a981df04e20812083c225038503ae083824501d5041e010824300320914331811b020e009c018808d21be50bc82481670e0625f478a4421878e12e208dc11b079b090c010411b848a0f342d385530032198c0188027020e29d4046937d02ce230407b811b12090796460810903c90fce46081090c450f3600c858d0032) (ReplayFast.packedGroup 6 0x2b1c59b8ac503b203f41e784ff09620a3477e8db10726148c5d28259180230821c9c0190eb21d44451842713f2332c66380a718160e4a213c0190eb21d444d68a19143e2fac8ea8621181a20aa1e7c01917862f045fd8ae519622e941c9c2dd05eb475430f42ef803208fc21a8597081e018c451847903d202fc46482ef2042300c5ff8bcb198e13fc2588d1c85df006411f84350b2e230c464840f00d2018c451847903d202fc01886eb0aaa0bbc25882f50ff6148c6a48ebf0b050bbe00c86eb0ea208fc20784790bc500c600c87590ea2230c46488430d3e30642f88d2f17fa2ffc4908a4d198e00c215dc23f070a07a415d8393027e23841774393870a08fc15d83cf114611e40f480bf0ab62c345858b111e9e36fc6c88bc70642109c45184790bf212c42ff83931e0117fe2aa87971c3517e600c84ff026a104c363439380321d643a88479095612c41c9455b870a0aec11f81e9017e0544213c0f7237e0bba1f2c0191d020e6c5ff84130962254c5ca43cf83d202fc45782ef01ee3d040a886e519da0a845858b0f0e3a063c71b858b027e0d0646488c322361a7a177c01923d60dcc05683e32482099c7a1823a8577006411f88a308f20e140f480bf081e0d4c21a844303be165c13882ef21260ca415d83cf02a2156c5868b1117f636fc5e385f513fa13fc2908340879f00642cb80f702063174775877d1ff2063c3468e1d09620e6c375911b17c62fe47639020873700647808ed91d010ca600c81df015a11641f180f505ee214414b42ef803208fc21a859706a6110c20788a308f20e140f480bf0e961d443ac832908b20aec1778b0d16162c3c5888f4f1b7e36445268bc7064213fc258839b0d060e4c6d8810301fa095c562439b8dd625443cb8f808727006445186831dfa36c44fc82590683287c1c942ef80320d4c21a874b065211643ac87510b2e077c451838503d202fc0a880c101ee040c7db8c5d1dd637943be818f100a0f3c6f891d507ca100c166c4271d490aee45788c911863edc0a88b0d162236fc5e384ff096228744fc8921250108fe0f480ed1f1e2cbc17741e9809200820a2c39b154639d2024c2450091046e084850681e70f2c1904049828a012408d823f094a12d40f48a871ffe1dc42ff853901e635c20f4c0190092051408d823f096a2a1c7ff8675087e1c5c15d81e8847f01240a28341059a11b411f843f0a6a181211fc019009205141a082cd08da17fc2388479023619d446081091ffe3dac5438c7f191231f45fd858f15b636442838357087e1c5c344828924821d2c6c580930d7208fc19185f9050e0fd42888a2b16da26b417345f9803211c423b84791142398c3708b6b0a4243ec173434194a629c45328fff0ee217fc29c849f1ae248d407942cd8032051402482cd0ee22a4c544867515561bea166c1450092046c11c8aab087e1c5c3448605057649040cf85351c423bda11cc019114219d446081091ffe3dac38b8a8718fe322463e8dbf15b62f2c6c8835709fe04d41f5842313624d144fe874b2201051608d8239096a150400c82390092228427b8019009229dc08d89071912163c63f8f4f047212b425a84a5028a0b1c065831f03d60d040a8806903da0eec44142c784c20d4c1634239828a012408d82390ee20a246b8842b033e181211cc019155629dc450890718fe32247a78bcb047211b423c82890a6a17e430288970fc60d4c7078ea123c908e600c84ff081e18140d0819f0c96362c06583a5064209241938e0f035e392a0a2c0190092046c33a871b094a12d43da82cd047a3b8415080b103be05141a982388e37006438d811b009229dc7248c891796042456d85070b1e23043b8828908da128427f8361019646ec16a841917221054191471b8032012433a871b08da11e42fcc2891b1617e455382c703561c7e0ef83528e37006402488a10236042453b8e4919122b6c2838c7d1b222f2c63f8dbf118213fc1b0840f026a1b1c163865f23760b5420a8b90858f13bc3258e29058e0a2491a883b1b151b1e8bc8526809301246a943919b62398c73b8bf70b7a2e92024c049152e0e4455586590cc71dc43f7439180920e442a0c771051213bc6b84391803201243b883910196046c0848a97096a29844679179051216fc2368d7107ce10ac0cf851d0dca33b4150871d27be06f42a0840100c601a433184ff0832220c1aa8b7f1e9e0c641248919059d198e00c8bc1178a374471b835506ae0b548ec8d65243d150600c8109096a2984467917901960c8c5858b0f1622374471b8bc71e320d541ab84ff05ae10645098b511d8e0a3c34f85408723012454b839109421dc46829155041901260248d5286e32a7438b91b4809301241b88a8b25ba1ed408d8663094a1c0c07f805f07be099c6c58ee1040a06cca0840ff8032129c256810908f2228c065814906462c345858b0f1e9e36fc6588e37063e0d0c19d86c701fe1a0437585551d8e161429290ce81ff006445180cb1e9e0c845fd81091d0203fc3a8875904b61e841c946c7803205242ac8add1c36187c36387270b661d643d047038f6a0d4c0ef90ef1dc2362c0dc94108cc7006406581490236197c02f806300d2009c20783df04ce362c102941102fa06cc91a82a0804f11e445184ff17862f147a78dbf01fe293434086eb004e433a32fc01908f2)) (q (ReplayFast.packedGroup 6 0x99c11d40278e5613bc5458027081e0f7c1338d8b1a62081c834937f12320aba16dc2db033a4a1211fc1e9047e129407f8f8f05b74c343818ced0bad08fe0f4865f1f1e01ec0ce814f9df648d409940dd803e037402f814f03da4b741d9843502fa3b241628917055d053e00c80dd003e12d40f480bf119e08fc0a7847108ee05bc453889513e227ac0748a2b19a6293427d898882df006423b8471096a233c084917900c63a046018bf917fa2ffc56d8cb1149a331c1ab84fb05b6106c0b787910c410b6e37889231a9227dc4c589ad01d105be00c841b1832187c5c8857f1f55053e00c81e9017e08fc0a780db119e017c25a909302de1c7433f879119da31042078e1c82df00640f480bf00c612d4467810922f208fc14688952126053c7c7819d00d2017c16f840f026a104c2eb83df04ce07043728f4319da362c0b786fd170a374460682db0a421c0216fc019112a12d4467810922f213fc5e08bc51962293497882db8032106c17a428d8736104c213423f803212d4467810922f201a403187510eb21a0c20d8ac505b60a3423884770056334466a8bfb181608fa16dc0190eb21d44453889513d237c48ea8a2b25ca187a146c019096a233c8bc828d09fe0d8409a86a51b620b7c1aa428d80322f0c5e08bfb196208fe2f8857d0c3d04ce15081c303fa07c409940dd83d202fc00f803108f2228c0a78aab0cb20a3406e823f01ee0aec676870b03c24e1c16d823685772aac69593e303f2425a11fc019096a05445868b0b161e2c446df8dd11c6e2f1c4ff835709fe0d844c28e951a39037600c8aab017e12d43a587510eb234ac3728ced0e16078415d80dd047e03dc6b782db833e06cc2758457058908fe23c8151161a2c2c5878f4f1ba238dc8c783571d2a08fa15dcced15562e7460b8c3b0f3e0aec07b9315047635bc008819d033e003c62f84ea857712d482d8151161608fc6c88cf2851b0064018814f114611e425a81e9017e22bc46288cb051a0aec2f985a721b60544586823f1b7e3d6a146c01903d202fc3a587511a561bfc676870b03c208fc0a880f7235e35bc0ce8d62847f00644518479161a2c447a78bfb178e3fb418f84ff06c20b5409a839081bb00644518479017e3bdc9c380f501ee00440a88b0d161e2c447a78e37178e0c7c27f8361026a38f4441403183d203b47c78037033a00c455586050b9203468f283528063006425a81e9017e0424467832301a217fc5868b0b08e211dc5fd8d9100563b0c740889513d603a4515402b80321d443ac89ed0d061904515401f803e237c2748a8b0f6a293c27787030b6a1fb437f884512f1007e1c281e9017e08fc23c88a30056129455f843502fa037400f805f00c6152c76483df1a62063c37282c50e3a3c1413c88db10da00c42f18413051a0ca41cd428d829a45e206ecabf086a04fc4708aab0cb21814323819d0342358a00fc01900562afc1dd84a5047e228c23c81e9017e037400f9093051a19f44a887970bfe368470e810301fa26c4209819317210a36146841307360bbc217428d89fe109c5e381031622054200fc019003e1bac4a885550f2e28c46698cd51c6e302c7d3401f80321d643a888a308f207a405f868318322b1c5908b3702ee0b3427f8413172636c417781510182040c0eb8ac51aca0a3400f839305b630dc5cc401f9146248412d801f18390e4e6978df123aa28ac6368cd485df2c345858dbf1b22149a166c0190ea21d6434188a308f22f0c5e38f4f17f62c4419081510182040c2298ac50be2096c2d582cc81bb00640158abf0776129411f88a308f207a405f88c91186037484987fb169e0aec81080010206097458981508577397c00c40dd9186232411f802b157e05f421a83bb094a07a405f82bb0dd625442aa879701ba104c177810301fa064c6978b91124226c46aa4193803215545958d25032614941fb42ef803205445858b0f196238dc7d2861c81bb00640f4823f0056129455f83bb086a05f415d87590ea2230c46488a308f202fc27f80dd17861fec2018f4f17f62d3c19085f10a4a097215dc0190eb21d4446188c9114611e405f869f183234bc49080dd08262e4c4fc8ccb198e163c5ff81510c2617c206ec01912421d643a888a308f202fc2f184ff0dca2f0c5e08bc71d6207142b18b110126063c12d80dd02a100ae11f88a308f20e140f480bf0576017c03182ef07be099c69886250e3a1ea47f3823b0926063c07b8b2f0dca00ac16788db04f221b4018839306520f921c9c9510aaa1e5c874432980321d640348063114611e40f480bf0d062b141948135082636c425582d9063e2dc46a38d91198e149a194c4790bc612ac1c940318032018c4518479119200c41f2902112a215543cb8bff0d9900c60348063114611e401889510aaa1e5c88d8baf1946334c4c684f91ba500c600c8759119200c460c869f108604d42098d2f0be22e4c4908bff218d0bbe00c82bb00d2018c11f88a308f207a405f840f06a610d422181df0b2e09c419482ef079e053421386eb12a215543cb91790c4625cc2588c090b5a2ebc0038b250325109e00c8e810736300c25892d0879f006411f8597070a1d443ac83930dd625442aa8797079e188c30d8fb70b56491420143cf9812302c5268cd51f010e4e00c87590ea201a403188a308f207a405f88430d06) (ReplayFast.packedGroup 6 0x37ac93b8b511cc60acc99b8dbc901b228c6df84bb071a15164518f4f09760c843a18483101a15120bac0cb08f2107445184ab096212ec5868c0710f20534033806102ea16b443ec61d144e187a0bac8a3156237ac93b8b171cc61de419089250bea2dd40ba8ae890f3032c0a880c1020649dc7ea48718b560f9225dc8a31e9e2fec3a1831f07ca0ec436a85ab097520fe06584b5119e042427f8bc317822f1c7a78dd116220c841ab82ab06451f6e07c8d57048a1f6c68684391a6624245558715106221e49f181fb0402444c71481a1085237a23edc0f91aae09144388d0d0e2a1f6c24d8e2909122afc41f808f01123fe459793868fb71c5421c8869011201f45978f8f0fb521c620e8871048a219401d84b5119e042427f8bc317822f1c6df8dd116223a447b783570f7209fc686871510fa21a47148de902fe0804959487d8e2a34340478e6f2566024c3a58ac50e221d5a43ccaab0e2a21a49f080890b925022438c0f910e121ce1fb89f507c921c61228d570e2a343421c846d10d2023c03e8e6f1ff23e3c0ee8535046e02cc48b833290d3041c9f187eb03420f7c0e1817d03ea11041fc8ee08fb71c54433835f0a6a2afc3ed823702fa3dea433c71506be14d442d87db09ab08f49a78b2e870b0e1426a4865848a2a2c68680f90871200e38a9087216509be714819f1f620f62136c3371f26200c136826f165e3172431c4e91f1e04e403e819d2605216e0448e6f165e0bca1ecc19f07b237a2429c5c9047a3bdc906485186a6183a423c305056521162f785a9062d00ee122803a8f8310742379320807700ec68687710c632a5c859403b848a00ea303c1a103850ef63e1817b0779120630384808b433c8c103820d1cde07847c78c7724e115be9238a1085932f1c144cdcd0b8506164ea9386815f0d9c2f78c18807716843b8818501f21c5441880d30212211401d8151017e032c3b1864b094205fc2ea90d108163fe403e81e104ce1a2c1ff856f0dc500ee2d0818501f21dc438a80d3096a20c453b805f007611b4250848d0a2e183c644840f25a100ee02f85a1030a03e43b888310e2a034c42284b51182042453b803b083a0e9c57e87b900c24184644827b15b62f2c1aa84ff05a2111c03984b907760ccc3e08f8f033a45fc0e4407388ea220a01dc71500be041c3b880d310620a243e0803b1f1e175c1a9845f05920b2c197403b896a230408485170e9e322456d835706aa00ec16a8073002203d40ee8f29015e08dc0bf81a1033e1a2c31884ea908b29dc45641858ee203e40c280891cde2cbc421849f1ae22afc3d2484383ba3ca42b8817d18b9061638a8185093e35c42468abf107f37a430781f304e1061638a877106be1f0455f817d030a070a3e0c715020e04cc0ce81a1033e3e3c3e081df03c20ee4673868a820f3fe42b8817f020d20f63f6883b82fe45622d0c24501f21dc454d84392392168241cd1590fd920d61c484d7215920c632988308b4316843f648318e2a34aa415c6530e2a4fe2414c905120e156c14d48238ad21b8a00cce610031069e0d38018826b04d400c44d589aa0062288c51100310d661ac8018903f500400c448f891e0062299c5330031158e2b18018899f133c00c437b86f600621b3c367003106ee0dd80188ad715ac00c45178a2e006220dc41b00311186230801881b3036400c44838906006240bd1bd0031204e6ef8018900f363c00c43e387c6006218bc31700311ff687b80188fab210c00c47c9a2c60062077c0ef00311f1e7b580188f833e0c00c47bda75200620e8c1d100311eee52080188f7330bc00c47b79eae00623c7d45300311e265d28018883f107c00c47839eaa00623bdd3a500311de68388018827b04f400c47759bfe00623b9cfa100311dbe9e180188edb4efc00c4765a2a600623b1d14300311d6676180188eaf347400c47559fea0062388c71100311d4e5de80188ea34e8c00c474fa43200623a6d16500311d0e7f580188e7b3a0400c47399caa006239ad02100311cce84980188ba7174c00c473199ba006238dcf61003115362a680188ceb19d400c46738ce60062386cdcf00311c06386801881eb03d400c46fd9d8a0062366cea500311b1e6d480188d4b3adc00c465f9d320062320ce97003117e642d80188bbb177400c45e98bd20062065c0cb003117962f280188bb3176400c45e18bc200622f3c5e7003117d63ac80188a43148400c45f38ea600622efc5df0031176e2ed80188b5316a400c45f18ea200622f7c74d0031031606280188b6316c400c45ad8b5a0062061c0c30031148e29180188b5f16bc00c45ab8b560062066c0cd0031032606480188a4b149400c452f8a5e00622f6c7570031178e45580188ab7227400c4551912a00622a5c8990031114e4488018884f229400c44038bda00621fbc5ef00310f962f88018879f17d400c439b8be600621c9cd6500310e462a88018870b229c00c43299142006217ac7910e6228ba177cd9127ee446a16fc8c90aae4af211fc7710f6a1fb4277823f19da35c41a29234803f007c3b88a9703d203743f686ff19da054c50689c911b508fe3b880dd0fda1bfc0a982f681bb1dc43d78ff91e86054c0bf85710e3e0ff2013c0190b521e4475e401f83d202fc00f80dd15161ed496e823f00be018c03482db1f1e4c0401384a50e06))) (q (q (ReplayFast.packedGroup 6 0x36446588dcd09ee10bc15582f5104106c66db871510a2077c1db802106521ed427082c121de318c163823b1b16032c23c874f074a0c84102824903620c9a249c021131e27fc20784790bae0724243cf8f0c9510be27b858c87e7230445e82c0858f21440ef84e1058e210463142f580ce01bc4a886c50d920fcc160c7150581046e07c811a83ff22cc2d5861e82371b940338db703fe02fc0658851076e077c2448a550baa080c0bd811b241617248f281b11f69046e0ff80bf00ce36dc3728851019612241db85d50e96110c76480c300de008401d8329048a09843258d8b094a2afc91a81c90d720424460840f0f8e31fc6448c7d190237345fd8adb179632c46c88a4d02360d5c27f8477055630a42ca8923080626242d583f51d710aae2d48791135e0bd45d841ff8dca01bc0338db700760ca412281ff0ca620c4555874b120e31fc5fd83cf0a3e16942b493e283ff0914372806f00ce00ec194890718fe31f45fd8cb103fe0e6c1f285f10bea165461486bd0d760b0445e861a83ff01bc010803b0652241c6408a4d18fa364465882450dca019c6db85a903fe1d2c2fa8c2905561ae435d86bf05822a9c45e87ed14521ea44f28d31081e26220ffc5a900de00ec19489071902293463e8cb118fe36fc5fd82450dca019c1e7851f0d22165461486b90d7e36dc01083291b1607fc48f82c1154e2d6485542c19b6e214426e87b509261f2c16588e5058107fe4c489ff081e11b408384928303249412f4067830201bc01d8329120e32045268021083a019c05f80cb01f207fc4c6894d048a0fbe32987151556192c41193e283ff019c03780f9019602fc0c086e5048a194c9fd8aab0c964f8c44b8e6f0ee9019e010841d030201bc01d8329120e32045268c8916ca31fc6df8bfb048a03e4418874b079e0e6c03381ff21fe35244c689230a6e2f3c5eb8bd3085e0fbc60b442f8e5a16bc4fe8bcd12ae14020ffc06f00760ca44838c7f17f6060412280f910621d2c1cd83cf0d22060401d806f048a008420e8329120e32245b28c7f17f620c43a583cf00ce07fc1f7c6b91b1507fe61486f50e5a30ac5e887fc8303060401041e58faa0a143664181807601bc1228329120e32045268c7d196232245e58b6518fe3d3c20e80f90302032c23c848703ca234418f84ff0be217d4225880d07e20fbc4c682b71852053435d86bd0c3a188c2d585ad117217f20c0c41d007601bc1228329120e32245e5871503022a9c0ff874b0fda3fe40bf85a108da38a427f8de9094a12d403e8f8f10b507fe01d806f048a060445e8aa7083a0ca44838c81149a32245e58adb18fe36fc0f2826f03fe10bc87f8d49131a25444a789531dfe1d5c366850117ae133a217c1e500de22f401d82450652241c63e8cb118fe10bc61486f5135e16a43ad8c2a83ff02fc32584390e2a01bc01d8329120e3204526868d12463fe4855898903fe253455f86e302fa164c0e1442f829618ba137c0c9018612d408484ff1ede478c23893428303091438a87b5030213a40ff81e50e965044431886710b609ba0ffc715017e216c32584d483cb1074037803b0652241c6408a4d19122d942c78c7f17f60f3c1cd85ad00ce01840f28ac521fe35245eb902880c30184217406780ce007415c41e58d2216b456287d517ae1afc29b89211311060620e803b00de091419489071902293463e8cb10212230424381810be217d42f082ab03ca18844c686c90f41060624380c300de00ec19489071912163c08487b915b623048f1841d048a32045268c7d196231fc5fd81ff21fe35244c6892303021a042d481e50806209463785368303248c08481810f061b143d04181924623040848f071c4606041f986c51df907fe03788c1021231f46588c7f00760ca40ff86c10cfe16a437a862118561ca43adcbd1099d1b0663e8cb118fe36fc5fd803b00de0ca42ca82ab0806248c2d589ff13ee11c4280850e890f01bc01d8329120e32242c781090f72230420e82451902293463e8cb118fe2fec1918061090e00641cd85a90b5a2b145eb859521fe352481445958d220aaa243c06f00760ca44838c890b1e0c8c03081090f722b6c46091e3083a09146408a4d18fa32c45e58c7f17f617c42fa82ab21fe31ac6a489f309fe129c7318bd31bd60e362d6877a855730a40ffc6bb0d7a0fca0bac9ad135e16f2037c0211aae01bc122817501f207fa100c7150eb507fe69988e11a1a2aac09f86450c8e222c2b68595090e245c9fc4175883a01bc01d87db114611e406582451a1a219410584b5155613fc5e18bc51e9e2d7c8c78483063e0b54944805f1d9621a441893e30402181a037cd5700761f6c4518479019609146868865083a03e438a8439107e34cc48b890910da01bc5e18bc1178a2f1c5e58f4f17f636fc6c88b5f149a2c44190874309060c7c12782d102ea07fc03082ab10ea2b142d682d90ef60f941cd880d01d22f3c1c685f115f226343608dd490eb2f5c3fd877b1192253c679860b186507fe15b815104f221d20bac479095612c4406406f807611e4451841d107e032c27f84ab096220345868b5d180e329443c814d00ce018444785ad10fa154c037805f0a3e1692037c4790196417425884ab08f2228c20e883f01f2032c0ba83e518062dec3a1831f1b624d7c03787fb0dfa07fc4c4488f800e) (ReplayFast.packedGroup 6 0x3e401d81e9005213a4010824514d20ca44838c81149a38dc6448bcb18fe36fc5fd8f4f0f6a017c0318069026606740d08f8f1b1611e4195831f05a2019c33a87eb0dca0f6c04f841306d62d1c12e85230bf21e242fa82990835027e6a4898d09fe097422583f12835019e27488ef0b2e04fc312826903c23b8a014c067005100ce4928e62806317c4015c5bd07c900a61948a69007600844838245191232042c78b651c6e03e43a38675005201b420e82b70056195480190c104fa11c423b809e80570084014841d0076091407c87470cea00c40dc8c31027e00ac2b581c50342362a015cced036e19aa014c03b0042091407c8a690e8e19d4194890718fe3d3c01881e9017e1814015819d0342067c7c78d8b06560e942b5824900520c9a015c0210056104c07c8135007607a405f8a69048a0ca44838c811c6e31f46c88c7f17f63d3c0188aab027e18140ce81a11f1e362c23c832b0ad60c7c12486e5005233b438584f900661c749c383630b4e0e6c3c485f504ba2d1c6ea8def106625444d888b7145500ae01080f9007607a405f8a690652241c6408a4d18fa36446448bcb0b1e31fc5fd824500624bcc05588bf096a07ac27f847108f211dc0158f8f0e7a067430240ab804203e401d81e914d20914194890719122f2c01881b900f6383c7c780ab08f213fc25285b50c4a19d429641b980760ca453489071902293497892f301f2091463e8d9100620f7c1338d8b1a6215ac296871d0dca19d48b58b9f0c4a22c44d68c3d094a1e7c51740318062019e5538020806303e4207832914d200ec0108907191232042c78b651c6e29349798245006201b415b80670caa400c860827d08e211dc300809f972204f428880fb02a1019e01083290076241c6448b6500da103c15c82b7190238dc5e5858f18fe2fec03383bb02fa0f441628ffb0ad619d46c5813f241e129427f847108f2027c06180c91cd64b4c2c38b4702df148c12f409f8e9600ec0a88ee5079e00fc04f8525023d00c607c803b03d202fc1a98443086a103c53483290042241c6408a4d25e631f46c88c891796019c25a84ff08f211dc01888bf005605bc0f640678076165c55f86751ff606e4150403b8076019c6ee422f93aa2b3203ece9b1a4236544c98a0880cf08bc1188499007601f40338a7b05e908c601d807d045e091411842ab8ee22832118cf630ee23bd2117c07d00ce294c01d8a7114de1c4c1178ff110be0e8c24a80f909b614e423d8d8b08665084314422f8076019c537871314e201f452984d9055643f2105c3870a6d063618f92e1073501f60338a530076295c5318a650e2601f4105885f0a56431424b838c80fb019c5328a570319019e01d8ddd048a00ec38c806700fa032c11784a1017e2a4c3b882311ad21fb43b1820902f605f43a0881b26b50e363b88a9304161acc3f6422f848a08bc03e80cb017e00ec3898a8701f210e429c8d8b0c9606ac6c081df0b26062c307422f807608bc6ee40ad953a02b2137c42d086e062c7148abf0c0508be03e80cb019202fc01d832900420e3410588bf096a240c6448c7d15b62f2c6588d9100ce09140a583ef23c60d5c7b7826f04fe144409a8c9f172208bc3aa43ef8e3242dc55586530c960fbc9f18897132e39bc1ef438d848a01f406580bf00761c4c07c864b071a137455f818b1fbd0e36389885b04c2062c1b2422f8f2e08ba17ac71314fa1dc440187ed22b205fc2cc8e4680fb00ec6ee824500f90a5e5158729146101f607c807d0076019c118ca930e261dc43f68ff91ffe05fc24e8e47085a166c6b8810680fb00ec03e8ddc815b34347ff4089953a3ffa03ec24500761c4c07c807d0f6a14e47e58d8b12d20684371859307be070c21b81f5246a43ba03ec06705ea008419488bd1206322463e858f15b62f2c6588d9100c201f408484b50646478c1ab87b9055a09fc27f847108ee14045c8875517c234943cb85650b5a187a03ec06700420bd419488bd120632242c7806100761c4c07c829706ca022403e8e6f165e07741c687af1ff2362c0bf8205038a3e3c056819f04620ea48a2810b06d90e3638983651cde07740448b2f046e06842d193e286cb183c9b381cb09ba3fe42dc9386852f103c21b818b157e077c13883650ae2365c14b436588860ca445e890319122f2c63f8bfb1e9e11b4244848309fe23443a1832109622e4493b8bd507190cae23c832085eb091401d87130ca6418c9fd80f915564f8c2b481a1112e1b8c737899718810b062cb8c31086e1a72155c0f90f6a14e41958d8b0866338431481df06ca08ea033c85f007700ec03380f9029106c65628bd717ee06c42de4137826e33aa0d8c67f0be226bc3fe411b8e76345a033c0f900cd01be2d4840280cf046c037802100ce36dc01d832905561d2c2f885ed0e2a20c41f988510f8e110c63f8c8918fa32047a78dbf179632c46c88a4d03622a9c3f6877d0f5e1ea40838d3108da103c27f8f8109620bd450c9072855701bc01080671b6e00ec15582450e2a194c4158aa715560ef430393e2855701bc010803b0652241c6408a4d18fe36fc7a782450e2a046c0338db710a2110c2498921124a06c455382ab229a03a44c6840f03960f7c8d242ab807601bc033824500420ca44838c7f1e9e06c46db811b0e2a36fc6408a4d0926214422183f318fa)) (q (ReplayFast.packedGroup 6 0x254c141898913e227cc4f3870118062fe42c78d9102a210bc30c8a2c828b238409f8aab1862196432282c510d20aec2bc8145091d06de3da88df09d2293c17b814d2822362c8778c5b03f209b20a7c5dd0b0d05363b88acf102218da0a2cd851f2501166c2804480cf007c07c802900762a8c1ca8de100ce12548128fc1099a0f4c19b832f01b6486c1804067805203e455184d7089d007e07c8029007607a40a2801f14da2984033414581f200a40a2413d95164b7209ac52504bd047e51689e7131503d62be83e481bb0e2426c88df0a361ecc7018491092a0ffc1fd8df71492222482b404591c2196469b402d9cc636c473b87110b560e6a014c029005a02fc06584a10042011407c82450ee2102c106835f03ba077c0bd817d074e0ccc18087ff04ea0cda031c77106bd011601680bf007603e40f4402d805200ec12280f90ee200b454080d30e8e1bfc676867503c227141de9373040900b60228021005a0e9c01482450ee203e420e803b00da29dc32a8f5f08da18046448c810b1e2d9471b815103d60ae480190c101ee03ec12483c5027a34445c88443066e2aac7c780ed033a214c11b84eb03c207c41fc8ced07f900b601482450ee203e401684e901a60bdc91d82a0805b03e401d804500da008453b802d02a2330464385c3120a4a7c06e402d80520084122877101f2011420e803b00da29dc031874d191231f46408b651796364452682b70572459c01f802d0cea03f406388bd0269031e20e87c124ee12ac27f402d81ee1dc45558c310b2e047c1da83b3093e024c2ea82c5040e0f8c07a934f017a088c01683d70d6e4e1a031c0f7005209143b880f909420d7c4218f8f033a031c45788bd00c5031e0108045083a00ec03680f701ba32245b282b9056e32045268e3718fa36445e580f9048a00a43b884a106be3e3c01b8a77018e19d407e8135029a053c27f84a509560bdc959868d0303060412883cb1a4a2d5ca1841819cc636c45aa8deb192a50c412a8934829f13dc1e2821b0971053601d91010c2e515a09ac4b112a63eac7e88a30818f0084022841d007629dc97980f9048a00a43b884a106be3e3c0ce803700da19dc5558c310b2e129416283bb068a13fc06381c3038a12e402783d7089228ac4a6894f266e1b8c5ab868b17be1adc2b3851f0b0d037601080f9048a00a43b884a106be3e3c0ce884314ee241457e88af00c72aac6188597058a0d140e181c5009e0f5c3248a0f110e174a022c02114ee00a401d804501f207a412280dd0ee2019c45f84b500c6241463f8c891e9e163c5e58151064603dc034819d0342067c7c78153084e0e9409a832109fe092420783271c1e06bc79141358076008453b80f9048a01140f4802900ce22fc25a890518fa36446408a4d00c632242c78323018e03740a880f700d206747c7842701f607ac71b8c7f17f613ec688847508de04f46928db10fea253c2928c95131234541e740c78826254c4c492f3131a28c451586930e522e7c61e879e80d303443024067950208fa031c03b005229dc0f4824500be019c63e8d9119122f2c56d814d00d2018c45f84b506aa031c28182d51a4a32ec09a88831a22106427f413592a60a5c26140c7896a00ec0148a7703d2091402f806719122b6c0a688bf06aa41846408a4d179631f403480630ee203747c7819d1df607b433a87eb0dca33b47d581e1018e13fc20c86a30aae253c36e40c789f6111c2108d1880cf170c4828f8f117e2a0416d4045804229dc014803b01f207a40338245006203dc75781511e060112018c0dd0ee200c462e8e0f093e3cd2033c03b01f207a4014805f048a1dc406e8031027e2cbc33a817b0fd61bfc0a982c4808b170c48283791f1e22bc14a8139018e0a4a018c0dd18ba127c0be82c51d9100a601d8a69065200a407c8021120e32246408b651c6e293401880bf0192032c024806d083a0adc15c80452006430413e8511169a327c8e586eb12ca26244908180808b00841228031017e032c07c864b00760ca4534890719022934024841d25e232245b2806d05720adc06480c31c6e31f46588c7f1b7e2fec01487b509d23934150823d0cea03dc3f593e30e961ae4022852300ce097c23b904280cf00ec5a38b4f1562156414281ff0ff5011601d8587080601143ea403180760ca45348021120e320471b8c8917962d942c7806703d600c4036841d056e400c860815106460d1c07d84ff013f04f4265403180760ca45348021120e32242c7806703d603e45e58c7f17f63d3c122802903d2027c0a8832301ee03ec09a9235077610d4302819d1f1e11e47f6831f06c2463c5c8888317ea149401883ce826b1ed415293870476383c38580ab83be214204fc0f9007607a4122802900be053c0a6803b00d2017c07c81e9005200841228a690652241c2778c890b1e019c0f58c81149a31f46588bcb18fe3d3c0ce8f8f08f20cac1d2831f06c2092419382d51106103c21a841507b6096497881ed08ce1572033c0f900420914534803b0652241c6448b650b1e00a43da84e900ce01b420e82b702a209e407b8c5d270e08ec11e83b507661a14343870b03ba067426893e10ba6277433a88ef0c92326c528406781f200a4274824514d200ec19489071912163c3da81e900ce054407b872b18ba4e1c11d84350e161dac0fb83fc80cf) (q (ReplayFast.packedGroup 6 0x362c36986d111ba3f72022c029004a2a2c07c8053008a1dc425080f101a5014e031800100ce00ec00f806d00a60c8c5888bc70052009454580f90f6a107453684ff028a06e4252816f05423b84a0881dd03ea3bc40e1406380ce13f403140f18fc603c209ac03b00da1bac732406380c60004033803b003e01b40298323161e293401480251516107407c8771159e034c48f86e5131d018e00f800100ce00ec036841d00a60c8c5878b5f056e09f480190c10572293471b8b0d17f600a40128a8b01f229b428084710e22198439a86e50e965042029c029004a04f2022c029004a2a2c07c87b50cc50096000801f00ce107401d806d14c212d40128109119e45e4893827f04f609f402280bf018603245628deb00a613fc5e18bc1178a36fc6e88b5f149a0d5415c82d10492018c250833480c71c4497887570be2305a029c01f000200ec0338025021201b425a841d119e449c13e80450a2202fc13d802908da132c54b87710b761d8c56787ff155d011601d810900da12d420e88cf224e09ec53091790646009c5858b0f162237445af8a4d178e0d5415c84ff088e0f145c884b925e23062012c0f90076007c0368067083a298400084b500522aac32c8053017e030c06481450b7e225c0a6806301ee17240bd93df19da34ac0c18fcd0e96009421481df03f633fc19a886d05a2011427f8bc3178a36fc5af85f92006153a022c4b508ee11c40228b811c260d3c288827b1721014e014865901f200ec00f806d00ce10745308001096a05142df814d00c603dc0a88b0f162201140294063955608f48f2823709d607841fc8ced0d16084c0fa8d2a808b11c423b8a61083a00ec0368b5f1c6e293415c82b72182400c979827d0a02398c5f08b4b0ace161c29181348003007c033841d01f200a401d8193008a294c54b8a8b00c605140a68ff9000202fc0a5813918122f1466284ff094a12c4255816f05423f9c1308b2f1f9a1a2c35c866710fa154c2ac86e30a220ffc4268b90800300a407c8145029a018c0228a8b152e294c0c9801f0002019a0a6c70b02fe023c0e14145833a121a031c0f90b2e126c0a240458052361400f80f9007606e47fc804511be13a45278e7d02de0534597817b01da4f7c325826119da1a2c9a789dd18b611947c6404581f200a40dc8ff9008a064c6c2801f00ce1074530806303d202fc0a5864b02722f1427f84a502de3b841508b2f0fda4d3c0fd8d1e82730324061803b00da2d7c71b8a4d056e4bcc09c922d0b0e17a42f385dd08d23c0446188c9198e1a7c60587910c3904e61d583af027107a601480f9003e018c0338a61037201140c98001883a00ec036800103a9018e250806283ab2f1458784ff02a2129407b816e83731c2c3b5817f011e1fb46f48e29020d05be7fc93868003298420e803b00da2d7c52682b9056e4bcc97881a3000205bc492825303ca06e42ac810300c22c2c5888cb1178e21f427f41b994c210745268989129e4bc49798b5f056e50c48668b510aa22e742f8828c82df00040d1803b14c2107452692f125e601b45af82b7057238dc0b7800500c204e458884ab00a72f1c27f4001834600ec530841d149a4bc4979806d16be0adc15c8e370002000c292825518c24334148855116a20a342f8805282df00ec3ea81b701fa48b46928587169a05ba0dbc03b02a22c2c5888cb1178e13fc255887d1cc6155c97e41a38076298420e8a4d25e24bcc0368b5f056e254c2588283131213fc4908bc1178e2fac6c88b11145a28ac30c8150832700a46c2801f00ce107401d80f908da13f40db8a97151611dc2388145032602fc06180c906be04e43a58d8b0fca1f9c6048cd317fa1ae443481a31722144401b8091004a197a0a2c0f900ce007c0148145007506de23680f90052361400f803b036e00a407c804500ce13f4236801f083a00ec036806308ee11c40c980bf018603240a5835f0e96362c35c81391812334c5fe8cc5034614045c88e6316562c7c2888b6b1696065c0b9855905ca06e415c8b5b16c648fc56b82850b0e1c4429184310ff506e601d806d0c82097c29189210b0e27dc5f28b930de21a820d1c14b08e211dc27e841d007601b44a981a30ab20a0415b8b6316c22d9456b8cab05be161c4c485dd085e187446187910d3d068e06480c3007601b407c85111bd62d3458e8b3302e607540d182b916ba2d8465592f113121f540f68c16834700ec320825f0a46248420189890faa4cec6524139807601b45af8e37149a0ae415b92d3168e097c29189210b0e26244a9922c80c736143b88063159e28347c780ed054e04e40ce832f15660bac0d188fb046d064e27b84fd083a00ec03680f908ee11c40dc8cd317fa2c3c030815101fa07a42808b91166a064c69281d50a4a1bf44398c191dfa16ac37885f50b221d643fd41e981fa00ec4a981e90a4a21cc3098611146107a64a9803b01f234946f58b4d166607540f48b5d16c232ac97992f113121f5460b89f303db279c3c88bb283d300ec03682b9056e190412f82830e6a148c2fa85f109c6305a0dcc47108ee13dc27e841d007601b45af8e37149a0adc97992f1037214045c88e6317261a0c5aa81e9020603f41488d250a4a31820f4c5f10b521e440a88027161a2c2c46188c9070a36448cd41b989fa00ec20e8a4d25e601b45af82b709ee) (ReplayFast.packedGroup 6 0x1bec3a58055096a296c01682770122037406184ff081e07240e2857903ea3bc411b40c38192030c467802114b612d40848bc3178236fc6e88f6f06ae03fc562827f13621c444fe40dd812202fc02a83e71c52052a048c02900022a7438b80f906de008402a8a5b04ee00b40768371119e12d40dc8ff90df61d2c855814502b6042409f8091161a2c2c5888bfb1b7e37445e391e306aa13fc956840f01ba370c6d3405581f2000438b8029153a06e4855814502b60dc401d92350c5236040b788d700aa15ca016c0010e2e00a454e80f906de0084238847708da06e485586b901da0dc4084803b027e01b425a802d017e052c07f84cb170a2cac288819704fa1564571414b81da03e4014800106e2233c38b814502b60424010813f007601b41f3841104f63a441dc8b8104c22d7c22f9149056100b607680f9005200041b888cf004212d438b8a9d06de11c423b81b91ff21bec3a58145021204fc01d8091161a2c2c5fd8dd10eb2478c1ab827f005903ee55f8c5d1dc22cbc0ef9358817b17d42f88682805304fc07c80010e2e03b407d81450302056c0148c890b1e024405f81a301920084538802919122f2c2e88c7d1b222b6c1948001096a22fc32a814b034e390407f835504fe09f44d89345259e28ac64c86c512c5024600080f90e2e056c010803b00da0c8c0a88aab112e03dc0a6823723ca48d40f0818b09d602f47e681c5080a02440bf804f1efd03ee07680010e2e03e409f802108da05140ad818108ee11c407d80bf0326068e0f1923504c20ee20c9c02919122b6c05f8021074e00ec03684b5117e367c0a5827b01fd0606000871701f200ec54987710ad503ee00080f90e2e056c01d802100da29c40148c8918fa320427d84f70b1e2d9456d8d911c6e0adc801860103d6054413d834b01ee03ec28084cb029a2f84692923521c60112076c0010e2e03e40a2815b157e05345978fcd01da09ba0adc4371fbd0536000871701f205bc775817f03be27ba0a4c0010e2e03e46188597086e071209fc021007603e402480010d123e3a09cc3bf05a6108a09acdf922b224e44d484550315009654987710e2e1fb421f8024820f0c7c1cd87c906d103fe06183b117222da443b851081bb00ec3ac802d20b245c2063c4371ad5021e38b8a871ad610dc478402980420ca45388906804b3f24708808726cd007e0ce85d7038207c435485fa8003091407c80290076007c0368001019600943da8a8b018e008420e80dd0ee2198c06986590dca04241918b0b161e32c45af8e371f7a04d479385890a4233b438e87a10f06475206ec01f0042107406380250002032c01d806d01f200a40a4805301fe04f2063c029004a03e446f84e9018e35cc3b88ced01a5031e00f802901f2000401280c7083a2a2c065803b00da052423c80dd03aa1c2c3b5941081bb007c000803b00da00a407c8025018e1074065847911463f541268149027a402446f8a8b09d239f44d587b5149e25345af8e37149a0adc09a92f1131a079437294110e963b6c1cd40c795160372012c01f0002032c01d806d00520094010841d14c212d40298a9725ba0424467832314422c2c5878dd116be3ef47a54053914611e47ea900909fe092c5e18bc51e9e2d7c8c78fed1f89009600f8001019600ec0368139083a298409f814d004a2dd45e28b0f09fe018406084b1095621e493b854b0bc60ae418c82e90bfa2d8c5b4855715ae2ae4022c5250b0d00960a680250002007c09c841d007601b4530877101f204fc0148a9701962d7c71b82b91f7a4c5c15b8135049a056c02287ed0efa3fe434681e5020e040c07e80c7030234945e084ab16ae36448dc8290808b00ec036804500a616b4916415b803e000401d806d027210745af82b7149a2984012877100522a5c07c83e71f5635c43728066829b0094000877101f200a454b846d00ce33b417b8345157d019e03387ec827f00a401280f90cb216fa09cc029004a2a5c07c8834804b007c00080cb007601b407c88a302920094010841d08f23f5409c8bc5161e13fc03080c1096212ac93b4139803e000401d806d0042107406588a308f23f54125824d2012009407c814916be38dc52681a3056e04d497881e5027205440db81071616156402187911962161c1a0861e8273007c0128e37026a008400084790196068c5af803b00da10744518fd501f2052408180fd051a0b340634107807605440db8b0b0ab2056a033cff902fe041c1af8f2907c5014e01d806d0dca011472c922d01fa06da012c0f902920004451801f019600ec036802911c204fc55586590c8e19142a985a7004a107423c80451a564f843a5816f073612949688c02808b00ec372870b0b1238dc0ea402591c21964555813f0c8a0e2426b87f923fe222c806400181f200a400080251516011405f80530ee212843b18acf0412283440c81dd0cd1014e07c8045019202fc01480251516000400f8067083a00ec0368a6d00a604e40a287470372018ca0890ab0e9606ac0ee81f503863bc40c284a5246a13fc1dd8bc3178a36fc5af85f905720adc12f827d0a222d32031c14505423ebc0314139800200a407c8025008a014c05f8a8b08da05143a381b900c6504485581ab03ba07d40e281c31de2061491a83d312320cda031c7e30dde33b2029ca8b0f6a19646e58ffb0fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbc52683c300ce3b549a28953002e17e475480e908324bc200bc78b237226bc34f8bfb0de62a842f6847713d601b45c98701002e319206bc0010012039c03885ed00420ca406588bf120631fc6448c7d190e37346df8bcb1b22312c01d80dd0de61f5c69e87870f02248c34180d706c23c0206bc42f12a6140201dc4b50bda1e2c1e180d72372254c01d40dd800202347d640d78bda1e2c1e18ed506ce503418e40cb80020024073837d025a05942a38695157e0bb424d806080e3000400480710ce20e5c82240c18002408a038c02100e212d40048329154e22fc05188ff18fe322463e8dbf1796364406084ff06c2106429382ef00150306010800900e22a9c05184b50182002a051c0010cda10e2038c00101ce0024010837d025a00a40188a4b117a0ca447e8c7f18fa36fc6c880a305de030404888bd065201c2060c8bd065223f463e82ef190229346c8847709f64bc43708953085e2622051c00101ce002425285468123104c20c852680e305e427f4009879a0022036cd4901d2047a033c8c5256100ee23b87568013000401084b7001219c41cb80e7149640d407b805f00764614050903d1b4a024c059879d119e10748bc912704fe09f4030846d09fe2f045e28cb116be29343c180d905724bc4659406180024f32024c00101ce0cb4101820d0ebe206a01dc0010012039c04690348013000401084b706522a9c00488bf11fa322463e8adb19623644005879d022e050c4ef91b90f06505c720850712a61674151828f16a62da2005c0010cb6418a004c00100422a9c01d80e7065212dc018879d117a23f463f8c7d190236fc6c882ef1c6e29345178a31135a26bc4d889531e1a00247548c191726158c26583db04a617e437285eb0e961fb4005817b27ae1d0495440098002039c37892f106f6002201dc0010cda42dc011808d1c3201c405140318002039c1be802c804700041be80010cda00a406b8023208d00b600081310cb605a2014c0010cda46ca013cdbf2099000612280f900021c5c01386ad03c6362c0d0815b246a43c41dc402781f200040248371153a00ec018806d004200a4065802d096a0c8c08488cf161a2c2c58785ff004e3d3c6e88cb11c6e107c78c91e31ede0d541ab8c6105ae0b5493b80550ee21bec3be8ff91d7a1e3c346817f1c8e1f5440280110a990156451832a805b000402480f901122a7438b802900c21bec03380551ff235c449c837f00590186000804901f2022438b87d91b1606840ad80fa80ab00040248a9d00621c5c07c802900761bec7fc817f00aa0d9428e8579044a024202ac0f90002012454e86fb1ff21a343be80290e2e019c451805501120dc401d803100da032c207818b1b2a4024221845901ba03b45ba8b7916be33040a880c100c203dc93b82b104f20db4489837681db00a445180f9000201241b880310042032c19587431b6203b446188c90ff503b607c800100920dc401d803100da00a406580ed24ee040c2ac8e1a81db03e4000804906e200ec018806d0052032c36a80fd1d790376000818b088600c402a803b0052228c065802100da103c8048a5b01f201241b883ab096213fc5e18bc71e9e36fc588831f090603040308deb1a4a32445b6893326660ba202ac00100922a7438b802901f2008423684790ee2019a024c0010e2e03e401d8049150e1ab47e586750ed6362c0d0863f12d2056c315822e809300ec0188029084e01b401080cb14ca241c63f8c8903023d3c2c78b65179611e43a1815111a202540248fed231e07ac2e881b480930084014803b006229940c08479084e241c63f8f4f019601b4644858f02a20254468831f065636fc5fd80f9000201243a58d8b1dca205c4fe86b9058216a4309852111ed0126010803b006200a45328055030211e4213890718fe3d3c065806d1912163c0a8809501ee0c7c168848311a21d0c6df83a900021c5c07c80490fc219d462e8c3102920ed421b819d0c1e083c2bc822301230f8c1024049804200a423c803100021c5c06580f91a564acc030868d1bd634946488b6d1266382c4fc403180021c5c07c80210076012421f8f4100621ed435690670d3a362a018c0011aa6008401884b501f2000421f8717005200ec02486892482032c21383a514ca060445f8479120608e463f8aab0c0a3bdc7a781a1033e0cac6c584eb0492115ca018326806300ec07c8001087e1c5c34492411aa6015401887e10cea0b040488463198502466b1803a80630244010802901f2000438b803b009210fc7a080311aa629941b2805f01960aec28b88bd09f231fc6448c7d17f6163c6c881510192184477291008193069c5178a3113620fb421140918052008401d80f9009200046a980550e2e10fc7a0803108f2299404887e10c9a1294061c2c909fd0246010802901f2000438b803b009210fc7a0803108f2354c532842706ca017c34492410126032c15d8517117a31fc6448c7d19023d3c5fd8dbf0b1e2f2c658832b063e054427f844b0206129425885b502de440434680911cc609641e582570d4a27e469289ad14322d5c2af409180762dac6f582e90a4a21c202ac0010e2e03e401d87470ad619d41608d8a805b01544d4844d12321024016405587f6113448c802d9f1a2a42014c0f90042000401d813f00522a74076871706e205140dc836f1ff2) (ReplayFast.packedGroup 6 0x13fc5e18f4f09062f145af8053018a4a22153c05f00ca1d9418f83cf05aa0e4a0d8c4b5001211e42f688a30de6107427f8d4517862f144908dbf072d06360bc814904360a9c06a81ec809f01b46ee800902a204942f6806d004211e41e680dd025e0da425a841d009e364a036c1250bda054400488a30362008423c82bb120e31fc6448bfb1b7e2d9456d8bcb1f2a27f48a689b100da22fc32a85d1096a105c1f48db117220e245fb800504fa16f415a8351060e0e6a036c151024a008400481b10576228c4838c81149a11e463f8dbf1f2a17b48a6835d13fa26c44ff8f4f0906321c6258c8917962fec0c680c5072a13fc1bb84b1143e019403687d7158a24c417d439582a20494010800903620aec45189071902293423c8c7f1b7e3e542f6914d06ba2fec7a78417082201b21bbc151024a008400481b10576228c4838c81149a11e463f8dbf1f2a17b48a6835d19122f2c5b28bfb1e9e0ae427f824b096201b21aec6f3083a45aa15dc12f03460b7c1d08c31011a0b342b6819d03860174387835d159506c61e6812582a2002409282bb009a0ddc0108479096a107427f8bc317822f146df8d91149a06c497892f303760e5c2f88b9d183230ec3cf84d2836306e40d8843885770494555812f037200843a38aa70e2e4f8c15d8274824b06e40a88009004211e425b8125009a0ddc20e84ff17862f045e28f4f1b7e3644526839503764bc497983970e9617c460c84d30efa1fac372898d22d6254c8c7866721950e5e52692f325e22d7c00488a313fa27fc78089ad135e2fac786827b21824274465857f184d0e560d892dc86ef06e454e8ff68363245c16f404f8012228c6df89fd135a05447a7848317f602fc0e9831f073600dc16a81b0809b06e40a4812d11c20e2c01680d503a601340278ac31f36222c32141258042054400481b906ee0e841c581ed01aa04921bbc021096e002423c81510372002c55387170b8631fc6448f4f17f636fc5e584ff081e105c208837700da1d2c3f58fc90f5605fc9b38a331b7607b41db84a31e5101b60048479114627f44ff914d135e26c45c88def17ea322c0c680c500d90dde0dc871727f604b40468377090a31021c7c31f073602942fe438986b20e6c00c893f0a4a34921c3c25d16922da20a8c38f02a206260bc8161071105460048021072a12d41c7812f02a217b41c388a31c5a2aa463f8c891b7e2f2c4fe84ff02ce26c420781a7003e06249b387050846482c9c3851915a20f9c0f081b309d6115c1014189896a00244518e2d19122f2c27f81a70bda31fc6df89fd136227fc45f836124ea248c8f48188872b0e3c097808b02ce074c00f819d06a610d40ef830e871f0f340a8438d852a074a0a8c021070e002445181b902a20d9425a838902ce05847168c89179613fc207812f02aa007e00f81d2871304bc1c5807b05c905460dc838902c20e2c03d8e0f03a604960928150871701c4065812b03a50e26004802106ca12dc0dc8387114638b445f8c7f191231f47a78adb1796364427f800b02ce069c553821d084603241f582171c810d960dc8165005a0d9403d81d2831300244518188870f00241c2c47900410026004804a8707039c0a8437d83d6035c07b80970a0e098c16886b108da0cb2041c1b71b6e01c201cc82707ea020a000c00100710876000821c86f700044794015800200521bcc001073d028600080a086ef00045f4437180021c1a1b7c0010bd50dae000853c86d300042894365800244c2025c00100950d8e000904a86bf00046b3434b800210f21a0c00110290cbe0008576865700048db4323800240d218ec00114090bde00087ba85eb00049f442eb80024f5a172c00127f901e6000807885bf000476842cd80024f4a164c00127a90b060008eba854f000422242a380024ef2150c0011a750a66000913a852f00049ae42938002437a148c00122290a360008e18850b0004435428180024dc213bc00115c109d6000916e84df0004803426d80024dda134c001271d09860008dc484b300049be42578002340a12ac00126d1094e000936284a300049b7424780024242122c001224908fe000888c847300048ba423180024672117c0012079086e000907c84270004822420f800240e2103c001209104ae000812a8253000409441fb8002390a097c001025d049e0008126812f000404b4075800201d2070c00101c107b6000869481cf000407341eb80020e3a0f4c00106f907560008398811b000404641578002055a0aec00102b9074e0008f108373000432d41b7800219b20d1c0010cad064e0008670830300043374179800219720acc00102b1057e000815e82db00046c1416b800213ca045c001011505a60008aba82cf00046d2416580020e0a0b0c00107390556000816682a300040b4414d8002356a092c0010249052e0008d12829300041c541438002292a09fc001072d04c60008d50825b00040984121800204b208fc0011c750476000885c8233000479f41098002074a067c001019d040e000812081ff000412340fd8002055207dc00102c1035600080d481f3000408e40ed80020462040c0010101035e0008164819700040b54071800205b2036c5bd0806148c00bc521126500260008021001201c42f680d720961bcc06584b521221e2c46787d7188a310c6238dbf1b22)) (q (ReplayFast.packedGroup 6 0x36fc4fe8387020e005c10583cd02421e2c5e38bc91b9a312c28b87d702921b9c3768731172606bc1dd8abe84230e1c1cc8191004200241ae801701221e2c2f6820b08f2228c5e18c4519a213fc3eb92fb082e1b9c3768b9313fa08442988a2d198e327473b912d17fe148c03743878012041c0628399032200841ae801701221e2c2f6820b08f2228c1d583af082213fc5e18bc117923d3c6df8d9118963e544ff92fb0fae1b9c3768dd5098e322c5b7893305d238fa083c39903220084004835d012217b400b820b08f2228c08383871b7e34e41cb43878012005c010820b01220d741cc8191020e1e2c2f688a3188a33441ca87d7082e1b9c3768387172614c438041078bda11e445183af082213fc5e18f4f17f636fc083881f13fe2da42908c4d0edd0e660488017041600241e68121094a0e6405f81af023e1d943398148835f07b404081dd068208ec0d081af206604621ccc021095612c4004835d012217b400b8479072e13e41ca439791463d3c5fd87432882041a1cac00911460d74010820b002e11e404885ed05861e2c5ae8c450fae1b9c3768387103e0e6c29281e58b02079415b43878122082c37686e7004200241ae85ed08f2228c6018bff16f6331c3a18b9313f90d7604885ed070e06441ae8d528323005c048878b0bda082c004802108f2228c37987d7188a310c5fd8dbf1b2227f44ff927525f646e449187571a5e2fac88d819106b21cd21c3c0910bda00842528255096e12c41ae8d53002e02443c585ed04160024010847911461bcc3eb8c45188636fc78086b92236063c11a40918122064c0a4821b06ef074c094823086b712c42644091804200241ad8017041611e445188bd120e31fc6448c7d179636440488369070e1d2c2fa85f106ee13fc07f841708222cf45098b9d13621e5c517437782421c5c25284ab06ee05bc35a893d023231740f681c3033a0894175800e870f0d6c105809106d200244518021120e32245e58c7f1b7e005c23c89fd13fe26c448f837709fe03fc20b841116862e421bbc1210e2e11e425284b102de1dac0bf86b70232147c0f684bb0ca2070c05f8fb286d300244518021120e31f46c88cb119122f2c63f8f4f002e22f423c84b70f3a13fc51786d9082e10444d8876d0ab2044c31140918012228c0108907190229346448bcb18fe36fc23c841d01224bcc27f84b11e0202f45a280fe86b70d6c0c9823e86b700240108479002e22f43e38c8918fa2f2c6c8835d0bea04cc25b879d09fe28bc51881a70192104c1ad413382ce022c0e9819d1df62afc0994091802e22f400480210f8e31f46c88c7f1b7e11e445184b724660244235435d802e22f400480210f8e31f46c88c89179631fc6df820b08f2228c4fe89ff136209c405f831d011609543ce84ff146226040644271914611e43e38c7f1b7e27fc5fd8f4f100e006402a81070a4a0f2c1c3423f82ca08fc06a81d31c1e04a4065420b86ba0f340468121041605240c080ca84170d742f68009004211e41b48017079a0484046878b11462aa445e87c7041631fc63e8c87017e36fc6c88c4b13fe3e543eb86e50d260ddc37c86b90d7e4bd4719819f094a19448198225040a05f4138863886ef0024451802108f217b463f8dbf13fe27f46438c4b19122f2c00b878b083a503427f84b11dfd0da66ab8db702ca005c1ae878b0bda00240108479114622f43e3824318fe321c09087311e9e2fec6df8c4b103e217c02a940d06ce1c6c00e846086bb0d740a4802886bb0084004835d036e11e400b88bd0f8e31fc6448c7d179636441b48713011a0ddc105874b0bea44041ca84ff145e10444d88544872b11e425884ab0a89082e00b88bd004200243e38c7f1b7e2fec7a78479114627f44ff89b104150dde004802108f21d9412a814d09fe05ec70f420b8906234400c81070d36082a076cc1101d90da600b802100120d740db8479083a2a9c235843886bb0594036835d1aad01b62078165036e1c5410d8f4100d90d7600b88bd001200843e38c89179611e427f825500d90bee0c081748587148c12787788363031416a831e82eb01e408180971cde038403841518012228c2f689fd135a27fc7ca8017119e1e2c93a892502ea248c06691d51d5205443114175802e233c3c585ed0012228c40f87590a4a1484754873902a3130408a8754824b038404b409584ba489c29b406d836e36dc065404f821a1882014c1b7005201e4070814c802f054400488a3024a17b4036802108f2013c1e6818d05f6105c20883e9008236fc4fe80170dce1bb45c940178042054417d84170822002445181250bda11e4027806d079a06341f480411b7e27f44d88db1192a2fdc5c889ff1e9e120c5fd81b1096a005c5f68e3715b6311c3eb8db9143614844968f4b080602540ba40179026005c2c54041836212d4004847911462d745bf8be5188a33441ae8ccb16f6010437386ed0fa62e4c033853104223bbc64c8c9f06b20b0c60a40418012228c24185ed0fae162c2c487870f02148420f8683012a0104562435d988a17b400488a31f2a27f44d88db117220d7437387d3098d0d766228be50fae162c2908db885f700840368151024a17b40048479079a063425a812f009e05e445184ff17862f247a78bfb1b7e312c7ca89fd135a014c15387870dce1f5a029c4791146) (ReplayFast.packedGroup 6 0x31146248c4317f636fc6058d9102a100ee0048021012212d423c8c8900764b42033c18102c23c6a01dc0070042005c04884b500121e2c46788a318fe31f46438dbf1b22312c01d80c8800f020c03385f10bea00240108091096a005c4678479114602540038bc317822f1c7a78dd11962373424181b11ede38b46f58193182e1e5c2aa82ef0c46045c04440078106019c3a580090042024425a8017119e11e445184ff083a0dac724836918fe322407f8f4f15b62cf424181b11ede001a04ac08300ce17c42fa874b0012008404884b5002e233c23c88a304163d3c24181b1012a2f045e38dd11b2237347b78e2d1bd6305c3cb8a3112a21c4c1344095836e020c0048021012212d423c84ff03b6103ca0a83a1011a01e47a080708107019c2f885f50012008404884b5002e233c23c88a3010602545e18bc1178a2f1c7a78dbf196236445268dcd1c5a064c6a982ef015a041c49289f9135a090402a80bf0bc2182417a4107817a36442f885f50042024425a8017119e002423c88a3172636c44fc8a2b05a614fc78640ad8e96008404884b5002e233c2098953145628c44f291010dca262a04ac01700ce00240108091096a233c23c88a309fe069c04a80ad1aa6240c63f8c7d1962041c2f0860902ce108c38b844310a1041e7a781a711463fb421140ad812a00840048479012212d427f840f0106228c0b380ad1c5a064c0b08071019631ec0e940ad834e008404884b5002e233c0048479114631fc63e8dbf1b220bbc29340958042002423c8091096a13fc00b88cf1146104c14983eb1aa6074c72081170d11020e0db80670be217d40048021012212d400b88cf08f2228c1058f4f012a2f045e38cb11b22373471681611aa6020c0ba80bf03a61e743049233064200dc437825b0fa9025604a820b1e9e36dc0db80670012008404884b5002e233c23c88a309fe355c0d38903191231f456d8d91043a36c405e87971462254442f4095836e005c04888cf0012228c04a8bc1178e36446e68e2d02c2354c0ba89530f3a4a4a04ac0090042024423c836110bd019e0048021012212d400b88cf08f2228c056810700ce3d3c6df8483036227f44ff89ad136202545e08bc51ba22d7c7b7876d24ee069c4978f070565025600488a3004211e40338dbf13fa26c40488f4f0362041c0568017012a12d446784ff083a505420b876d04fa156408a8f6f1c822e140c98a9d181a1fc43be862280cf041c0568017012a00240108091096a233c23c88a316ba2dfc5e18c0718fe33447b784ff1c5a1074a0a841707d2064c54e87f10efa019c9a287550006033416181b4820f02b400b80950012008404884b5119e11e445183ab0822174413d865517862f045e281931e9e2fec6df8dd116be120c0d889fd13fe3dbc74889ad135e37ac69280f71922481c15982a7049e19f41778932815b005c0108091096a002423c88a3032236fc183821117822f1c6c88dcd015a041a108c009012a06447a78bfb1146008423c8dbf13fe27f44d78211019a0c1c4d880910362005c25a84ff034e398c6f581150846005c0108091096a233c0048479114645e478042118012008423c88a306420f2c10843078012228c0108479032236fc4fe89af13fe2fec7a78017012a024425a88cf0756084405f829317822f1c6c88dcd1c5a064c6a982f524ea248c3ce8ea885270f9c0048021012212d400b88cf08f2228c27f8361081e0fac6a981670e2e39049b38ec9039203dc08b816f0772115c29a42118012228c0108479012206c400b84b5119e0c843ac83cf0a4a148412e8b47169637545588c91022a45e44994191802e02540048021012212d423c88a3178631fc668819109fe38b40d3819302c2354c0568ccb198e059c5bd8bff00e202fc0048021012211e4451934d1bde2d1c3998321079e149412e41db8012008404884b508f2216427f40ad9e021d5c3cb91b8812b06dc0048021012212d400b88cf08f2228c04a820b1e9e2fec6df81b113fa27fc4d789b1042203cc05f80ad09fe103ca0a8417011a07240e5876d0762063c0bd81151ede2cc41498b8503b61e7459c821e815b0024451802108f202441058f4f0362120c25a8017119e2f045e38dd11b9a3dbc716876d124a24bc89480ac81e7228c241874322c203ca108c0091146008423c8095041636fc4ff80911e9e06c42418bfb036e12d400b88cf0822174413d8bc1178a37445af8f6f1d220d4455880f7179e03cc05f830702aa017c15840f3879e34a493e4095836e00240108091096a005c4678479114636dc04a820b1e9e2fec6df89fd13fe26b44d8801d017e03340aa808301ee05847208903191231f456d8bcb1962141c27f8307034e1d4c6d8859d05161fec311892d0f2e2e4a00ec0f30039082e0048021012212d423c88a3178631fc27f8e2d10b102566db81b70012008404884b5002e233c23c88a3075606447a78bfb1b7e27fc00e80bf010605540b080f71206390464483eb25a1007619083cf10161a6c00e809483230024010809108f2228c5e18c7f06c2041e7168d52812300240108479002e228c10580910bda1e2c1ae83990322041c062838704223d3c6df8f9513fa27fc4d689b1072a13fc20b8db11cc61db464a8b6b05d20c6c12789330cfa1bb42638e391cb10e5600488a3004211e404885ed0422))) (q (q (ReplayFast.packedGroup 6 0xc7c19083ed0271005600480d1000e00940378107045e059c025843f0656072438c8517190e312c3c586e50fae17cc63e8d911daa22fc2948c811c6e322456d92ef0e3a12d423a846f04820b5c2818351021e0fd400a4241937e1cbc5d5422f80de00940038167087e0a9a037c0d1001222fc1178427120631fc6448c7d1902321c7a78bfb15b62f2c6588d911c6e312c01084b505561e2c2948cf306ce254c4a882bd0de605443eb81b109fe17bc20c8015173a01bc7478b5104810af6294895112a61e2c1b384b519e60a7427f841913061f5c2f78b9d0d062f646d893cb05a6178418f42ab804a001c3b88167054e10ac1a98d710baa077c2b88250854f0cac3b8826703923d0c140429d88de11d425a800719e63b54518895312a20a4e6888db117be32f400b93ca82eb06dc0ba426985a63a3c120c351022a0a3a117c025000e07ac0d2c0e7094206941bd41d581ae06966fd809681a30094003812f01a2059c21f832b15a20722083c1d508763f0a068c025025e0024003802102ce03441958211020e07240e0817f02f647ec90593870da2479444b84eb001e10040d2410781a200940108009096a22fc0838427120632245e58007065608443798c81149a103c1a984ff25e626342218475129e0902108c167025e0b0406e801f03a60af42b6805c81a300940978007155606e40688d7d1a56083e67681e1050103460b381a101a20f7a083c12f03d6039c1bd4025820e009400383cd02ce05840c98a970ee201c406587f30fde074c37f8ced0e8231ec0a99018820f009400383cd0096059c0b08193152e34dc107832311b63e3c442888100a24e6c24583530fb900ee0738070804b008400484c5000e22fc1088427079a1dc41178903191231f46408adb1796364471b8a4d00761df43ce879b0f2a085c01281b91c8246ec28187eb0dca3eac02084190762041c65b84be808313fc4c68475020d00ee00488bf0422109c1e6822f120631f46c88cb119122b6c63f84c5000e277c517894d00821c5c21f8a93004a26a408b804f282e247c72082e30ab20fd401d91d904b6158a020c009004208441e6822f084e277c45f890318fa36446448adb18fe2fec7a78167098a48cc6798953008213ec20c898304d2045c037850684d3002445f84271206322456d8c7f1e9e059c0dc824105a63a3c18f80f70ec909064a98009117e109c4818c811c6e31f46c88c8915b62e440838af117be140c8718cf7000300042c44041884e277c4a988bf120631f46c884c519e648cc5178cb119122f2c56d8c7f17f6320400383cd0ee213fc23a846f02a234440dc8bdf21c6010437286f10fd64fec60c87ab0e46511401b83888083254c6d88e37020e26e4020422f8422109c00488bf098a001c3b88715036e052c3f5877d045e045c28b89df1c8231fc6448c7d129e254c4a88adb1962140c027941701b216744278ecd23b2096c493852f101d08be0db871502ce0b7c9fd87ab059634c2108c167001222fc262800703d6039c25080d701ee24146448adb06aa076e1688060815b06e4117407f8ada3e3a01dc35706aa0a3c43d90b08013001c0b2800900fe02b40ed81870076048455f8167023e0cac77592c90d2d06460b3816506de31e40c8420b935618f20edd37523f101fe0048165000e00ec090823f015a19cc6db811f0656074c77d830f00fe07dc0fc92f8815b001c01d812102ca059c08f832b03a6007c77d871f061d01b66d88cb480770f3400440178b5220ba004c007007602b4003801706ca22f428b8c7d1b2201b4549800902421dc40ed820b0efa101c26e837f1cb5082e003877115263b720edc77102422a4c49d8939157e3fe42034009800e01b454980ad00120d9428b8c891796005c0ed84ff081e1dc40b387170fda072c0e48cc30db603240a98e6c83b70d9445e8017015a001c28b8c7d1b221e7451789ab00da2a4c23682aa83230e34167406d80da04ca037c007146228bc228806e80db001c00480ad06ca145c6448bcb002e064427f8167082601b420c840f18fa364463f8bfb1e9e22f421381650f3a28c4517806f08a20c7c18d80bf04920b3c0648295174d01be731806f16961fdc43d831f036b0c6c066825c832302b4003800906ca145c63e8d91196231fc5fd88bd084e005c0b2802905de05443ce813282a311bc23a8007146228bc4a98d1100de16ac4dc861b18321564290835907c901be4a98db1197a03a44df85230e4601ba027c5ad009d02b600384a10159041e4a78b9101d22f7c2918cf6819305ec1b740ad82ca039c6fd84bd029a01ec06b40918c6a2632041c5231a29010671b8a4d0b06148465a400982ca2a6c00483811b2a1f1201dc193152e353a00bc00702ca129400484b70265002654d851b1e5a109485040078012228c00b802108f2024446784b5000e17b43c583cd1b5626c401d80830ba213fc20b80671cc60fa40208f4f090606c46f580958ab2045414e8f6e810700ec004802108f2228c04884b5000e17b400b88cf0f1636ac4d78bc317822f247a78dbf1ba236446258483036227fc7b785290fae37ac35f8693182d019e046840f083a1c640e581c902f6067404b81d302aa035c1d081808077001c01080910012228c01d8e2d00ce020c6a9408981ee1cc2041c017000e1e2c2f680910012008423c86f30fae) (ReplayFast.packedGroup 6 0xeec0be8229045e09044c7898d129e09a46228c4f18922fec5e58ad309fe39642378d11034a0d6438087b70be603a2134c3670fae02bc3a585ef1a2208347eb84ff017e2f0c7a78d28848332bc6568bcb189613fc0578d10845f00840f381490046002420e816f0de6050c0c6878b000e0cac10d84a506fe35c455f83450d722544789868b002a250c79c42298046050c0f38149000e0cac0c6821b094a1e2c004816f0de6008420e83af12a626340488015195632b446188c915a6312c1b387d70bde26fc65b8b9f18a6155410fc5230b05086e0908eeb259206bc34b811e841f2efc0fec1ed02a5079e004816f00461bcc0a181210042107400382f7120e32246408c87179638dc5268c4b131a4bcc4a9894f0366079c27f8d1117be02bc6dc85210f1633da0f3c0070046050c0b781b30012008420e86f302420bdc4838c81149a26344a992f3190e312c6448b65095628940578b571722092c98b82b300ca4cda0d9c12103d2039c250838302a619cc0f68c311e7506561278fd682df008c010816f0292060478d416f8286048401180210012001c195808d05ee241c6448c7d1902321c5e58cb1149a312c0a982bb00861b949a792f5038607240be8abf18ba110436b87a507f60f82021c0230f160d9c45e80090042107487f898d0fae254c4a789510bde2e740748bd909fe4f2c02189290d99054e073825882870f3401140e98012008420e847508de01b2011c007004603a40c985be81d3008c00387710012008420e80e902a612d445f8655120a11b46448c8115b6293497981431ede03fc59f8b43164e06545c68d1101ce0a5c10690d10baa07840bf8075024e167c2e3816e82a7008c003877102420cac0a9819902fe05f419e4199838604640f641538cd633b20a1c771155606e410787ea81d3008c0038771004200240db817501d20e84073829703c2077468b8e6f0fd608a40aa40e9836e008c0108009000e04841958715011a21a40e181fd02a9010e010835b17c2010a026cd170fbe078411d40438d0616a402187f52795010e64a8009004210740038683126a16a44c4894f2795008e00387710012008420e84b7004613b4021804d03262a5c3f987ef1e7a1df436780e9119e045c3e680910e821cfc4a68a0d08da35c40a984ff040a2f040df81b31ba20f0420640e9800e013454b800a8167039c250813f159e083440c8336809b00240108023096e107400388bf0caa241423e8c8918fa2cec5b28adb19623644919804d0742079c23781b90716017c0f680932185013623684b7000e1dc400480e7052e08340e6817f02f601343ce81170f063b5410f91e301b211248d6404d83723f2412287eb037a0552021c0070ee206dc31880430042002401180070742079c16f40438046001c07384a100862a5c09f814305420c8c03080b32001010e0038771052e07340108009004612dc20e88bf00861e7408b8afd20c2322463e847d08d609ec59d8adb1962364410f8355009e1e0c9198199088e0b9c5b38b248087001c250877101ce083438a817f0a75008e00387710272008c0c98a97009a05243f987ef0d9e3b3c345873f26e6086a011c009004204e401184b7083a170c2138c7f191231f46408bfb179632c46c88a4d09fe4bcc021879d117a0542021c0210272002420e84b70046170c6448bcb09fe11bc23a8427190229345b28c7f17f63d3c00381b9025a03e40e8822f008622c432780e91922488a117c7890f7a201c39092e081f30c443b2805f0571010e01081390012107425b80230b8632245e584ff08ea11b46408a4d25e631f46c88b65167631fc5fd8427000e1dc40e8822f01f2254c01b80651a22074c15b8c190412010c01f87950a190746378852121fe1a641e740f98042002420e84b70b8632245e584ff08de11d46408a4d25e6109c63e8d91167631fc5fd822f12a603a46888b2b161230640cc87951372090407c81d1043d090616e85b110fd08be01084b7001210740038a3113121e547eb402d83720ddc0164139800e1dc40f480e7094208340bd814d0666035c17681ec8047008425b8009083a001c0148023029204e445e879d15fa11ac63e847508de32c46c89233237228c45178953052504e60148149036e00240968715011a080485e807b836e055403d81d28113178c1278d290a46307203dc97d0ee50056693898c801300540048d52804b064c54440098012001c00a8161004a47e425a82ab00f60624467878b02ce0cac17d86f3024a04e427f8bc317822f247a78dd1196236441778c4b078646e476a87d706ce02bc4a985ef16ae32ec11789bf0fee1e0c044886e845f233c13441398556009400a816105f61bcc0c4878b000e01ec8fc847508de04e44a98951172202bc6218d91045d02be05787d6845f001c012801500f605848fc847508de04e40d2895105f60aac0c4878b0012233c25a8c4518922fec6058150834b152c2f180e88273009400a8161000e47e4155800903120cac17d81250de61e2c46784b5012104960b3840f021207240bd91fb012e1b3c1bd81f104a1041e0b082f501a30494065407b82c20692037c19302d6074c03d8127019500560128009000e22fc068806f020e12d41178167009610fc19584270a2e07240e08c7f191231f438c817b1e9e2f2c6c88673012e14a43b2801509fe)) (q (ReplayFast.packedGroup 6 0xcac38c808d269e025c0e4818b03be3bac26e8c891796103c27f8c7d1b2238cc56d8b6507ea01164238350807f010c0108255094a00940118015000e0cac0d78eeb259217dc0e44025802a001c54980250efa3d92012c0090042001c0218015004a008c45e8a89036e24146408e3718fa36446588c8917962d9463f8bfb152600fc5188a2f129a0244213871701d2011465d8c9f01da005c22183af0316050a076c61b0aae258c20883f509fe0acc15b831101e903a601180070086005401288bd00122a240db890518fa364401f8a31190238dc65885550d7e256c30d8e5920ee16b42d585250a462b02048c015009500fe0048021000e010c00a8025004622f454481b7120a320471b8c7d196232245b28c7f17f63d3c25a84b109560244213803f008a34445c884f90db2120c12582b3245a0ae4311806501d9011654481b7185a011403285591cb2161c29086f6808b1c5c0128427151206dc54983590e7a1d2c37d8ff9065605fc0cc403f9c6e1554311861b0b5a00fc076806b008900fe2d585551c6e019472c803f0b0e1afc15b85230bb2177461384f5071d024601084b50271010e1e68015000e010c02ec77106d5010e0048021002a012c38b80071526008c3ce84b7117a109c28b8c7f191231f46408bfb16ca2f2c6588d911c6e013c5188a2f129a052c021809101d2048c02e873d08860ebc1ac818b193e050e7f9867912c5048e391868f282503a62ac8113282d0246011879d009e002401084b71cb2024423789bd09fe0e4c1f4858a8123008c0048e590f3a013c01084b7000e017439183930b1601ac1f48ab91a4a13fc65b8d11002e0fd47b983e480bb008c003873d019a0d6465d80170c36100c2ab85210a46448a021c023117a1e742aa83390d7e256c30d9077022617642ee8734804700540038023079a04bc1958ad100ba3c4c021819903e6441a036c46d06560174789804280bb04bc56882850f7e09dc0e44043825e2b441b8819903a607c40bf920b04c1008e00a80070045010616b854b063d008e0dc8a9319d100560048021083a008c0b784b5002a1e2c46780410de602444a9894f12a2010c120898f00ba13fc5e18bc1178a2f247a78dd119622d7c6258f6f06ce1f5c2f7806d182e4c5c494806b0d8e043c6f5405d8086008c02086f3004205bc25a80150f16233c004841d012225444a9847508de34440d280af188a31246218bfb181636440a840438012010401186f302de0054467878b0086008425a841d000e039c250813f06660cdc168824900ba313c6578cd90fae263c76a874b041501765b28adb05720d5402f80f701ad0106003814300420024195804305f6060404680410dca095c0e481c302aa0f5422081f107f23baa020c14300860d8c0b78015119e008c3c58021096a002420e800700820174120898f012203a427f8bc317822f247a78dd1196236446258f6f1daa0d9c3eb80af0bde32ec0368ecd075a005c30d40e9804205bc25a8023002a1e2c4678009083a02444a7814300860d8c020805d0482263c23a846f1a2203a46d880af124e202465a8c4517f62112074c47508de34446d88bdf015e1fec62485ab18164f2a02ec041002a00840b784b50012008c20e867d0d0225441e18cd919a62f2c52680e909fd01060b78015119e008c3c58021096a002420e8953012100560a1804302de0084003812f02f20cac00a877d112e08f48f2823703da13ac0fd83f925210056021814300ba091c00480230de605e4097802102de12d420e8123002a09044c7804109fe2f0c5e28bc91e9e2d7c62583670fae17bc036824b262e24a402f909d0eca152c1904041804601743798009004210740b78043048e12d40918015048226344a7898f000e11d42378d111b622f7c0578c95189e31245e58ad3008233dc3fb852112690056091804300ba091c00480230de600840b784b5083a001c340895125e6024400a8caf118a2f2c27f847508de3dd2091c04300ba091c00480230de600840b784b5083a001c1d7827b12a626340488015195e32b446288cb16ca312c15987d7049e17bc091405d808605e40a1812f02de0024003808d01ba0cac166856d00ba079c285829f1dd60fec94841e782f2200446c877280db0084004816f083a001c0368fd705a6178c71f4043804205bc25a80090046107445f8905191231f46408c87179636445268c4b09fe010c37990ff131a0f1c4a981e70f163b541b387d7089217bc03641e78012008420e802302de22fc4828c81149a010c379898d129e254c25a8c89179613fc87f83c725e6321c6258e3703ce2e445ef80af1b72148467b41e7828604bc0108023001205bc45f89051902293402186f321fe247c20e84b519122f2c27f846d18fa3644003832b155a110c2248a2f0efa08f411b889709d607b41fc91e11421010e0108009083a05bc25a8023117e24146448bcb09fe31f46c88cb1000e050c195808d03ce1e2c76a844900860f0c14e86e512a612e49a781c90776025c22083fb07f208f411a87a50dae0f82021c021001210740b784b5004622fc4828c89179613fc0a181e70f1631f46c88ed50892321c6258c81149a32c400390ff131a0f1c4a980430971079e06e82bb01cd05be0a180230012008420e800702de1bcc0f38149065606343c5820f043612941bf8abf1ae2) (q (ReplayFast.packedGroup 6 0x149400b86eb03c9005e72c8016809f1e4c2d4804f0806149406740e993e602f437590fe80bb001c02e80b9832641a46c5875f0f5a1d9a04ac9ff13fa248c9e3409193fe1cf41438efc80bb008402e84b3002a29b4194890318fe322463e8f4f1b7e2b6c5e58cb102ce002c08b833901b2024406f847900ab00fc358824900a902460038021065229b44818c8915b60d541688167190229345e58c7f1b7e039c042836109fe1ac4207826506062074416833318b638a46c58d310f4e1fb452386e51356066c4fc81410b890216168829880bb01740c98d4e802f005c4c6405d802a0084536832911fa31fc6448c7d1b7e2f2c658802308f20d940b38025017e0c741b780f7067200fc22183530592010e08284a2807f001c06c8a6d007e13fc0d384131b623bf465e80bd1c1900fe5368219095e18842f085b2804b059c536832911fa31fc23c8f4f06420924012844306a60b3c70a8295077205f45d3402588f20ca453688fd190238dc63e8cb119122f2c63f8f4f04e217d401284ff034e104c6d88e63017a2bbc0004025863e086410a804f0c4604ec19c86210aae156404287d480031bac2aa8339000241da011c0e702ce0c74064836f0252098c02482bf174d005e39a89550e79005600381b7100500262d589c0800f00240038a5314ce297c52c8a6326ea0de2004c007001200845328a5b00b900260038a610041001e00380150046010c0128009119e22f40a4832b01ea052a004c03f004600943c58043002a002400380e901ea024404a8009002a008c01080250f1600fc00380e9008603d404880170096048c71983e90822105c05c88270aae256c09c8b81170a2d7c71b8c0d056a161c30d824d0a421f5205cc00900460094074801707d2050c05c8e3901f104e6413855706a23a4c4418b630a4a2b5c2c340b98272002400a8023004200943c5800701d2010c07a8091002e012c1f48411028603e46fe80b8828704e401f8023004a1e2c0048021002a012c0748007008603d40488017024628bc7198411082e258c64c8c9f14260d644dd89bd182a30642f185f3058502e62aa86e701f2186c3eb8be50bc2177c05c4139804213ec00b412387d2104420b8cd119b23d3c5b28adb1ede13ec74982a9024609fc04e412385a60b5c16a90590bc61db204ec31b0632152c044c5e306b234ba00bc007002a010c004802500461e2c01f80f5012203a4025801717862f045e28bc917963d3c6e88cb11b222d7c71b8c4b1c663dbc091813901da0224413835106ae0acc169809d24ed02264b18c99193e0d640208089182903b62aa86e701d904e6011803f0012005c5e08dd1000e00540218021004a03d40488f6f1b2238cc5e28b5f0096478c1fa895d021e0d4416b822b0565048e011803f0012005c5e08dd1000e00540218021004a03d40488f6f1b2238cc5e28b5f009611b423a846f024634446d8816f02a2328412686cb0565048e01f8023004a1e2c00b8bc11b2228bc7198bc918962f145af8cb11ba22f0c5fd8007002a010c00480f50122012c1fa895f028604e207ac49f0245005e07480150012008401280230f1600fc0258043000e13fc236847508de048c07a8d111b6232f4650809102a2000c66c8e33145e258c00b8557181e186a001c46f16ca2b6c7b7816f0006073a0b7cd1100e63494087835482a3001c00a804300120094011878b007e048c0488db1197a2c7c731832b01d2012c35c867d0aaa3c4c0bb8371017e074c01b81510c36301c6078c0917f62b6c29987890ec2056e0878d2482a303a400a800900420094011878b0096001c2d680171a4a49dc76a806b0a4a2b22048c0250046001c021832b012205240a5cabf043503d6003801500860024010802500461e2c01f84ff08da048c19580e900960f9c07a83b903be0d2c1a084dd04f601146018c4f19b238cc517895d181e050c15b912716b604546e8835105ae0c2c18687b70e6a17cc397414381d20054004802500461e2c025806500d6050c3eb86ed0b021f5418b4143804600943c580070be617bc60b872f1bd6043c3c1404596ca2b6c022413985620c141a8412386560d1428c815a81eb03a401280230f1600fc2aa86e712be38cc6698cd519ae38dc6058c4b01db186c3eb85d90b0503a600a8ddd012300540048021004a008c02580910ce603a41d08f1a81d300240488023004a19cc01f878b002a0084025851718fa36445178e33190238dc6588c8917962d9463f8bfb1e9e109c0218007024203a4207841708220fa407a80f901da114418d831f04921d940d7837f157e35c449d92a081db36c465e8ca1002e03b207cc555226903d627d802081d300240488023004a19cc01f878b002a0084025851718fa36445178e33196232245e58b6518fe2fec213800709fe03e423a846f01d236c465e8ca1002e186c2aa80ec81d3009400a80090042008c3c5803f0096109c28b8c7f17f61edc0488c7d1b2238cc6588c8917962d941fa895d12be0adc380806500d617cc5ce87d5193203b2048c03f004600943c5801500120084025851718fa36445178e33196232245e58c7f17f6001c021832b084e023438c934f0392025c207818b09fe110c0ef84751dd613741d087310f6e02446d88cbd002e186c1cd86c90be611ca048c025002a00240108023007e012c28b8043000e) (ReplayFast.packedGroup 6 0x13a40908025047607747374031802a00b616580070e2a36dc0db81c9039605fc0bd91590fd6362c36f8030804b001c0db84390f6a055411e804d03a606a49f14015800e008400a8a5315022a2c1948025005a23f463f8c891e9e2d945e58071083a01e40318085028a084c3f387e903310216003872b02f6025a03cc007004a1ed42748121047a08ec0ee819d03da074c08f4071804a00540b38071024e025c0e9817b02d61f9c3f4820d05d6116c4284071800e059c3da837b019609443f480aa8077036c136402d82ea0096003801515022a2c1948a5300420094259802d11fa322463e8c8115b62f2c6588a4d0076107427f847908e211dc05681170672390406c91e300ab414c28a403b800e008400a8a5315160094259802d15020ca447e8c89179631f46588adb18fe36fc7a78167007611e40288117067246ec02a405183720e2a01dc007004200545298a8b004a12cc0168a81065223f46448bcb02ce32045268c7d19622b6c63f8dbf01ce00ec05680d70fce1fa43f081170a0e462c19c80d9010a13fc1b086b1081e09940e581c9060605fc028881d1dce051c10480b51c52167c3a489ab13f2066c77e898505c21712016c007002a2a2c010802509662a0452981b700f21f1c6448bcb0e2a023401d807108f23d0420784fe804b001c00a8a8115160ca45298021005223f463f8c8918fa3d3c5b28bcb1962009420e80d308f213fc07e802c81a7001c00a8a8b0042009420e8a5315020ca447e8c8916ca039c05087e70fd203240a6815902f637a4714820c8193001c07380d700be07b415c82b705da092413c832d06da126c6b54025800e00a400a8a8b150200841b2823f0fce1fa40118025017e059c06481cb041a081422d8352805f064c3314015800e00bc00a877101a60a446764105800e1ed42748121047a415459181a122650056017801501f3064c051c00720d21d743b491590ecd00560108015083a00bc53b80a309661dc4146890519122b6c5e5800b09fe045c23691e306aa000c0ed40a3802a008453b841d005e1dc4014890519122f2c00580e3021a13fc23680a3041a041407c40a388ea11b405181231a2103e600380f8824729dc4828c81149a32245b28c7f17f6107405f81d3014600dc649811b07ea15ba08dc42703a2107415982b7049e093449a90ff0dd616043ea83e4821b00bc00a802901c6109c005802114ee241463e8cb119122d9463f8f4f083a03f625784a9043213dc10a86d90c46120c2ac922d064903e606b820d037a20f2051cb1f084e29dc4828c81149a31f46588c7f17f602fc0e981d1006e05dc2998d25021a028a071c0070ee21284073820d02fe05ec8ac814d0fda06f406b40a7800e06dc38a82f10519013e2d680a6802b001c0178015032604c200ac02f004229dc00a80e30966241463f8c8918fa32047a78adb179632c452681670ee2002c08b906106aa036419c82d1009e109c06f80f909fe0d8435884191b622e44124868306421bc429083590ab241da07cc00702ce1dc4168804f05aa09e4005846d060a0c2c07e80d7041a462c0bf80f922b206fc3f640fd800e109c13c816717f603840e9803707260f9407c840f06a6115448f898f1312158c37888270d9903e61678fa31421013e25080e7052e199402740e3800e00540178771047e059c01180b11ad6127c0788ec88163001c0b380b11ae2123470a842b227245444758f08816308fc058814d01fa05ec10640b1800e0c7406a81d3052a0db45f388e5227a0bfa051c0d906723062027c0d7041a02c455780e3141500c642b83910b4900be018802f009e023e0c9874680df001c3da8ee103be371a02ec00716463b82027c021083a29b419487c718fe32247a78b651796013c051805d00c711e424181b109fe0d84253933d00ca03fc6f58b4080bb001c0738747028a018ca088d8b035607740fa81ed0385013e00387b509d2048411d87cf000e1ed40db87f102361fba017c03100de001c018802114da013c23c81330e9a32245e5802f09fe103c0b382db04ce0f7c0e98d8b06f60bac04b402f800e1294277816705b61c0c0e98267065e0f7c1bd83271b16025c0178204809f00c400380e7040e1ed40b38063058d00c6003802114da005402e841d0062013c259808f114611e4067c4ff17862f047a781bb1ba2120c7a581170279023e00380310326039c191808f22b241a40b187f0809f001c0c98d348063008402e841d002a29b419488fd191231f46408adb179632c452692f1009e00c425984ff0016045c19c80d923c61404341404f80420ca453688fd19122f2c20e8c81149a4bc463e8cb118fe11e40dd84ff1736086400586230aae1b1a018c007004201741948a6d002a23f46448bcb083a320452692f118fa32c4018804f09fe2e6c10c84a9095e0ce406c8623183214542ab9432809f008400a805d065229b447e8c890062039c20e8c81149a4bc463e8cb116ca31fc5fd846d019e006407c81230252140426586831602013a094c32911fa320452692f118fa32c463f8bfb07ea0a0c4c6898912421b34201857b0c3e085c30d412381ce0acc15b824900be012406b810582f6053207cc6eb0aaa1e6483b85dd0c35033e003846d0e9627cc10690ff02fe1b9441c4019865223f46408a4d25e238dc6448b6518fe2fec00c87590736))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc27886eb24ea42142f893e6805f001c010874d18fe36fc459847914ee109c457840f0832104c01c802f0886398c6d8910309e100e60b38165059245441b7814d032203540e98efb00ae3e6a017c16702ca010c0104015800e2a1c38b80150ee200e43f6818b22b224e422a4015802a00bc0db8001011e22e445980210046109c53884790b8631fc6448c811e9e2f2c02484ff09520244468824f0a46031418d8c1b05d224bc5b5944c812312a423c8e77289a092c3a1831b010f03142fe40498046109c0108479002a00bc0db8a710b8631fc7a78483190238dc63e8cb119122d946df808f000222e4459841107d20124468824f0a46031415a922d0b0d01261f480210822105c23c84831a5e2f3473b8c2d1916398c02481130ab239642c386910dee24cc3cc89ff00b7176430e404986b2349416c831e8073001c38b8a87010e016c3f6915912720242011c00703d2008c54080e28047012c01081e90046107405680a114ee00040778c8919022d9452680c9029a056400880490dca352401c404982f6012c01081cb1bd21104714826b009100e645988b9179a2d1c0778c81149a32245e58b65083a29dc4c68c6b00de097c27f8039056502160038001115e06e411c8fcb1aba1cdc3844071800e12a465c944d124a32a44ff406f94ee35241ed80ea804b001c6618999139e3482000c007004a000454386ad010a1dc46c5869d034225a421b923500dd00960008025032600be0038a87005d00960038001150e1c5c01287b103721fc2012c00700021c5c54380250ee204d43f640258002012c2138025004229c423c890318fe32247a78adb1796120c03884b3022e3dbc0d885d109fe037c692884880e3001c000804b084e0084538890318fe36fc23c8717150e01c43a58d8b13fe27f44b4891f135626a40638d7a80e3001c000804b084e00940108a71120631f46588c8917962d9463f8f4f08f22a1c1468099081e01c204cc00700021c5c0258a87004241a43f687ad0f4e4564698817f1466057c9664091800e1c92047c00703722a1c7fb405b800e2a1c6be89691af628044d4402f9aba1dac6c59159265100960008015800e2a1c21f871702ce4d9c76491590fda1dc46c5875f12d20f22000c00700022a0401287b5005e016c0108001002a023c003802500022a040824025800e000454080f900b6000400a8021004a023e1d084a101ce00fa012c007002a009402d802114ee241463e8cb119122f2c5b28c7f1e9e10740008a8103d2109c051800b01f600fc236807181fa13fa02dc00700022a0400a805b0f6a198c07d854080b7001c00a816103d6109c012890118fa32c46448bcb15b6008453b816500022a0425980a3001603ec08b833901be0d5c06c803f08da13fc1b0841914262e445a88c190de2148483b85570b3a0a3a01fc0071502028c3b8820d02fe456407887ec8003001c000803f1516023a01fc007007e00043da8021002a016c1d0808501ce05149ef8ced0386095c0cc82771b15016e003800100ab1ed42748121047a08ec0ee81e1030a31740d0819f033a07b43b58ee303a60f442ea403f800200845368025002a05840b281eb065211e447f8c7f191232046df8bcb149a0d840b3805506a6110c01f80fe80ab001c04287b507be099c6c58251040900fe1948a6d167a2d14509892507b627fc37580bc8063001c3da81b9015607b403a88368003001c0108a6d004a0054000841d006204fc0a488a308f212cc0674031804a0004010801514da00c41d084b301ce11f402a81b9007d01560038a6d0f8e32245e5841d096613fc23b84711902293463e8cb115b6045c19c91e306ae036402a403f94da1f1c6448bcb083a13fc6408e3716ca00fc0aa805f03da400c8608093013d00fe53687c719122f2c20e84ff1902293456d8c7f17f60ca407b824523c60d5400884cb0a02349407480a501320e6a018c007004200540008a6d0f8e32245e58c7d19622d9463f8f4f004a0ca420e81e908f213fc25280fd0f6206e4096816d11de00ae322802b00be07b415b80bb022100ae166876500b64b0a000c021002a29b4012816102ca07ac19484b308f2240463f8c8918fa2fec6df8adb179632c427f8361034e00040dc81170672037c1ab80d9007e36c405e8090800312cc23c8a6d065224046448bcb09fe069c1b08167190238dc63e8cb115b631fc6df8bfb1e9e08746d88e6317222bbc015811700020d5c06c80bd007e0242015c00717ee32f4194890118fe3d3c0d88c8915b636fc5fd802b01ee0914281835700224214692828b0ff500ae19481b1059a1d9401b918f071237ac2f885250055009600380251502029a012c007036e005401080310e2a023403887b50fe22a2c042802510d237a41d08e28815704bc0fd8841047901c6003808d0e2a0084018841d14da06dc00a880315160ca43e38c7f191231f46df8adb179632c403883a10966039c27f815508da11c407b91e306aa140465e807901b23f6405587eb10760832055c74b1b1627dc35c8efc80f3001c0db88031516023438a93fb02561dd4a224071800e008400a803114da06dc4018a8b0f8e32245e58c81149a31f46588c7f1b7e0ca420e81e908f213fc5cd84a9095e0864031880d0c4600fc36486bd22f9018e003808d036e08040b6404d8a6e100a012c0070f6a) (ReplayFast.packedGroup 6 0x2fec5e58e37149a312c87f898d00ae1d2c2f68119036607b43b28085117222cc04c846f08ea01fc2aa89591a0e398c29184f080ff001c0008021001629ec339823f0046048417b8907190e312c37984e918fe2fec6408e3700ae17b4195823d0efa10747a78c891796293487f898d036606140bf874b023207b43b28085117222cc04c84f708ea055477581f71cb22d940578269192601fa04cc02109fe0c8418f8d2907e2092c2258e52810b001c0008021004613a40908a7b00161bcc339823f05ee241c63f8bfb190238dc6438c4b00ae17b4195823d0efa06140bf874b023207b40d987650bde1074526898d1cb231f46588c8916ca3d3c34680ed015e1a0c649806f08ea344403fc3f5023501be24186d91589015e010800100d207a478d400b800201fc010800100de1c6404680570096109c53d80850046024423c809911820e84033890318fe322463e8f4f17f636fc5e58cb113fe174427f84a701e61cc407b809b0efe1e14005409b80021f5c31086230d2616a435e86f88133001c38c808d09d20484043818502fe4d9c0e1818b033a08940e98203134e266c6a688e51c4d0246195807700c6070a005c021000e019c046847913fa27fc2e884ff094e03cc398809702f6002c047c5ab05ae100c28f8374810f001c27481210ca102160008021009629ec1448c4880df0004037807f879a01ee00080070bda1d2c148832b0a32066403b806280df00040108a7b0096015c2e18c871896320471b8c7f17f619cc21380690dce008c03783a102d201e605f81d3006e1cf2037c0010042001c53d804b00ae170c6438c4b0046109c63f8bfb190238dc03486e509d204840c2807700de1df411d865103ba07b203bc17f0d0a0cac789819880df00040108a7b0096015c2e18c871896008c090842718fe2fec6408e3700d21bb43738c7d196236fc7a7867308f227f44ff848300de22e44598701018a1d9402f80770b5226dc201852309e217f4648845d063501de00086ed0dce305c34f92c680df0004010804b08f2120c37686e70db201c42d487d500ca01ba038cccd080501be0008021009611e437686e7182e30646f58c930ab21dbc0a7861a80d3000472c87d70efe1e1402a873d018a0e4a02bc85f000e00040b3843f26ce01a4372851900ae17b41e6829080d300040e583cd00c7001c0bd89d5012e419a02bc0210002001c025842714f619cc11f88c11206321c6258c811c6e31fc5fd843f02ce1f5c1e6877f0f0a015402b829106564bba02bc0010042001c2908c191976012c2138a7b1182240c63e8cb119122b6c63f8dbf1e9e19cc23c821d13fa06c41c98559022a07fc4e040558b06182c20140138d0630645a78c9f22da004a028c00114de36cc3e340498c320c141a740438676027201fc00714fe02ca006c0071d36293c67889c50aea00342e9403d8002001c53585ed13fe17e44fe822d124a248c60c8cbb169a097418d82d31fb100e6073816103a900c631187830cf500be2ed8582805b00044518077090606c4562402b88fe0002014c0010bda160c20185550aae1f544968d2e80470f340004015800229d44c6898f104a3f5c2908d068017270465b8633076100060038001151602e2000c0010042002c00a88c1037204bc0118029074208c41724029800e002c0008015118204bc0dc87b502ce01a40ce82cc8047001c0008015118206e4457800b025e41043da80290062008c91a846d02fa0b14073826f27c500a603f80dc8047002c00080151182021401081b9040e107401183290b6e241c0188c89094a4b4200ac00700aa002e01080010016230425981b915fe008c00a8479011e00a420e80c28053000400588c102ce014401680070002002c460808f0372008c010801508f20ca457f87b109661d3463f8c8919023d3c6df8bcb1c6e29340d884ff06c21064014852324ea24843a585f10bea158c3f5825b0dca261c2c58583007a1b24691402986520a6c5a78db105a606d47f64023800e2a0405140158002002c46080ad03d6012c4578015011a01e403d4015800e0ca402580010016230405681eb004210740dc8aff0f6212cc45a88bb120e31fc6448c8117f636fc5b28bcb149a13fc978847108ee00542918d4912421b9437589890ac61fac829874b056e1d6420189f700ca1cb404d8cb2802b22d414d9059169e004e15b82b30026097a005c007004200044578023084e005453b80291502029c3b8874d18fe32246408f4f16ca2f2c015841d0016093c2918fbd1836019448f8929142211b46b884ff11a20f9c25480c50ed9002e003801500420004457802300522a040538771005610743a68c81149a32245e58b6518fe2fec7a7800b117222cc53b842709e21fec648802f08da11bc23a803f1b6202fc0e981d1006e24d408d83f5131100be27f84a9289a092c18d8087064100ae00381650162139426f8d7106a600e2014c021002a29dc0118427000211e4014841d0056018c4258c7f191236fc5e584ff095212bc017880d24ea179c985402b800e00540148021083a008c23c8a77084e0004457874d18fe32247a78dbf03762d945e584ff094a00bc3d881b9025a00ac0b6402f94ee22cc27880708053001c011802108f2005453b842700020d940b288b300521d3463f8c89190236fc5e58a4d005e4bc427f84a900e2)) (q (ReplayFast.packedGroup 6 0x1c00080210026002c54283cd008e228c23c8a73003a01ec01884170496013437385550fae31146278c491e9e2f2c605831b09fe0d0c311404d800e008400083cd003a004c125841700162a1402388a308f229cc03d8031009a19fc2d480531e9e2fec6df848303620c6c20189fd05ae1c6c7dd82b316b62d8c6588c4b00721f5a029c00700420004009800b150a0f34023847914e6007403d803116ba2f0c6038c4509fe187431087d70afe0d22026c0210002001c009800b150a0f3402388a308f229cc00e807b006201347a78dbf007e27fa026c0210002001c1e6801d0026092c0058a85008e228c539807b0062301c62287830fae1bb460b8b9f001e32dc291892f04e6306c662403d80020084003801300162a141e68047114611e4539801d00f600c40268f4f17f636fc24181b113fa014401e86e70fae313c6248bcb181617443c18db10a1d014600080070042004c0058a85079a011c23c88a300f629cc4fe89ff003a00c433f85a91366100c38d893319162ac46f78065082212b4029403d8042001c000801300162a141e6804708f2228c03d8a73009a36fc4fe801d006200f4256827b0ba22f045e48dd118960d3c3eb8fd90dda4f9a01ec00700420004009800b150a0f3402384790062228c0268f4f036229cc00e8b911b621db459584c70ab2019413e803c809b001c01080010026002c54283cd008e228c23c8a73003a01ec0188bc3180e31142e887d7172236c473186e7001e131c16185a91b460d62023c0070032078c07a8291065648d41dc8519033203940e2403f8002008400388a314e60bf449893e6807b065c0238c4e8073004c30e857b0ab2155c1fb8089080500c600080070016052446f801d079a13a409083730062062c0ef8d8708b20d2c9068eea8063000400383cd09d204840c2800b11be05241b9936703da0be4226401d8016354a00ac33b0565004e000800b0096004c3a585ed007d004e003800b027e012c011801501ce00640098a7f0942018419b862d040602dc7cb40138002008c00c80e700160d8c09f804b002611b4101820d03ba1c340f6826d183e070a009c0210002001c0058023002a00740258363083a1bcc53c803117862f145e48dbf16be293462585f918d6263497880130fad00c601080010016008c00a801d00960d8c20e801901ce1bcc09f821314f213fc2e884a5094e00c406b80f7012e060c01e80390da6307c10682051c520ffc08e403d8042000420e86f314f21f5c57b8c49188e302c526800f18d6398a01cc0210002001c53c800b0efa1dfc3c28efd131e32946df89fb135636b44878a508063039c0f6815905e500760738167003a0afc01c401d800e059c00a813f04260dec0818127012e242c48a826306620b3c7cb81ef04650056003813f11be13a4090837305da07f2007c78321e600c2005c00700020054046800b0bda015a005c007002a0234011803b0002008453d807f1182003c213890319122f2c56d8b6518fe36fc5fd8f4f002a002c23c89ff03620d84492801d083a13fc253876d01e609f408a933f0565007601080010016003c23c8a7b00fe2304213890318fe36fc4ff8923124a32245e583610bf22fec7a78023002a023400e80cd007a1b9437488510886398c2d98bd3009900f60108001001e109c23c8a7b00fe23044818c7f1b7e27fc00a8f4f17f600740668c871896002c0288785007901fe003802100460054046800b09d2048400c818507b21c3c0e581c3033a074c18e844107a20f4c10682030d56077469f400f800e0054046800f00af008c01dc29118ee0242007c0010042001c00a808d001629ec07380230032054c46087c719122b6c5e5803b00ae1b946f481cb038638a4220819d044e080c1e9822103ba061400785430069015e0108001000e002c0118a7b002a02340a988c10f8e322456d8bcb007610746408a4d16ca35244c7805118d6263449180138efe1e14009403b800200840038015011a054c460801901ce29ec0f5837d06f6129404b83d904c638a4060401b800e13a4090825903d2094c01d823c802b008400086730046015c00c801500361d2c2f6811903da01541d080d102d1015600c811903da0cac0e0842b06a635c4671401b804200040038015084e008c00c800b00ae29ec4608905190e312c6408e3718fe36fc5fd8f4f0de61f5c034877d0f0a01540b3852500360cac77d81c1246a018e1a981df1dc1006e01084790079005600080230032039c00a874b0bda41d200cc17f00c50056000802100161bcc53d8057118224146408a4d004619cc103841d131a43fc0738c87189638dc6448adb16ca1f5c3be877f0f0a0064250801b0ab6114c03f80f723c6021413f801507960aca042c0071c8901fe003827520ce3c4c106401b80420004003800b0de629ec02b88c1120a321c62587d70f0a1dfc6408a4d083a263487f8e371cb231f46588c7f17f6005c02a85210a460e4c2ee8c191fae043c30f8c9f0756155c4b240198042000400586f314f6015c4608905190e312c3eb87850efe320471b80230ce6081c72c841d149a31f46588c8916ca31fc5fd832918d64bc46a4801900aa305c00d83930bba2d2c087861f04be15f415c4057800e00840008023001619cc3798a7b047e13a4090841d030a0bdc0bf890718fe32246408c871e9e) (ReplayFast.packedGroup 6 0x293415984ff131a092c1f885048067001c090800b11be05242748be706e6004c62e823b047a0ecc806819d021500a66228c4f1e9e2d9418f82b700be1cc200ec001079a0004014844306a60074005816102ce002400c8851038206840ce819f183e074c1dc82af0ba900a600080210026002c0b0802908f200ca014c00100521d2c2f683cd00a900a60008021003a00f4009800b02c200a44518033830e0f34018c00702ce00c2014c00100661e14014403d800e002c0b0816701ee045c1bd801903a603840ce8efb038248d41a981df068100ce0008021000e002c0b0816700521df43c68033030e0cac91a8063065d00ce000802100521dfc3c6801d001605840b380090de629e401980391996331c6628bcb17fe29341b080791dfa263c0108001001605841bd8103003200240928ead0342088460f820480730084000800714f20252019c00100420064009800914f2231c16b80331dfa27fc6658cc716f62ffc020808f012e1cc2019c001004229e42568b8906c100a60008021000e0074005816102ce090c01481870063015419592351e260cbc38f90ee80530084000800914f2004c37987d7189e2f2c1b08c49181631146df927513fe003c019401d800e0004005816111be0f3400384e9011647ac0e940098016377400380010042004c0058a85079a011c451847914e6007403d803100521f4c3bf87850012129c1698039021e045430886190c2e0e4c2018c0317fa2b6c5e58e3706a213fc15685848073001c00080210062004c00482d3094e00a43e9800b150a0f3402388a308f229cc00e807b00723d3c5fd8dbf090606c418d89fd049e26d4783834f17022e0c71b8c4900d100e60038001004200c4009800905a6129c01487d300162a141e6804708f229cc00e8b7f17862f941a7835509fe0ab430a85888013001c000802100521e143bf87d30026002c54283cd008e11e4539801d006200e42ac8065001217445e08bc51ba238dc2c28011022a478a008c8c7119a1a7a004c0210002001c0098031079a01ec00e800b150a011c014877f0f0a00447a78dbf08f229cc45189ff007e27f45fd8b911b62306465e8521001100e60008021000e004c0058a85079a011c23c88a300f629cc0088dbf13fa00c47a781b1003a120c5fd80290f0a1dfc692839319760026004840280230004010800700521e143bf801300162a141e68047114611e4539801d00f600c45e185d10022043c08a86110726100c0268c0317fe34945bd8cc719760bf45c840118002001c0108bc316ba00a43c2877d0026002c54283cd008e228c23c8a73003a01ec0f18031007a0eec20b9235077213fc0ef8ee1031e00e400880c50362403c39e401180420004003800b150a0f341dd923500521df40f183b903be08ec04b8011003a004c12584170f0a1dfc02388a308f229cc03d80311a4a37ac65d8c17126238346658b7b002b005418d403d800e0004010800b150a0f340238a730062004c00e84791786174401487850efe228c5c88b35165630640ec81970a42013401c8d2506b2220c2d68ae7036100e600e80310ab2019413e8ad48053000401080070026002c54283cd008e228c23c8a73003a01ec0188039021e0454014867d0d021b9c3eb8c45189e3d3c6df8bcb090627fc2e88d251976324c17e8e310ea500a60108007000200c401c8115021e004c0058a85079a011c451847914e6007403d803d075e0eb401485a9136e27f42268ccb198e33244368b7b17fe302c62584830ea61f5c562824f020201c2014c007000200840188013007a0b4c25383ad00720454087800b150a0f3402388a308f229cc03d8393009a349455c8ab1158a2cc458b84c70d06075c0b98c451892310c62386ed17422e5c5fd8ad3136a00a2026c0210002001c009800b150a0f3402388a308f2007403d80cd049a1de201ec0010042001c0188039022a043c009800b150a0f3402388a308f229cc00e807b007a19fc2d4804d1e9e2fec6df8483080627f40288d250e3626cc1d584170496327c6978f07056625844668557285501360038001004200c401c8115021e004c0058a85079a011c23c8a73003a2d745e185d124ee013420b84ff068e0aca026c0210002001c0188115021e004c0058a85079a011c4518479003a1db45c88b75163e34940bb8532807b00840008007006200e408a810f0026002c54283cd008e228c23c8a73003a01ec1c9803d1e9e2fec6df8483080627f469285ab278900f60038021000200c401c8115021e0e4c009800b150a0f3402388a308f229cc00e807b178631142e884c724ee2b1406687788073001c00080210026002c54283cd008e228c23c8a73003a01ec018804d007a129c169803900a61b9c3eb8c45189e3d3c56d8bcb06360d3c15484fe807300840008007009a00f4009800b150a0f3402388a308f229cc00e807b0b5226dc4fe844d198e33244368bff18162b4c625803900d1014e0038021000200c4009804d007a0b4c253800b150a0f3402388a308f229cc00e807b00a63d3c6df848303620c6c4fe824f136a3c1c1a78b85181a312c00780a90fad014e0038021000200c4009804d007a0b4c253800b150a0f34023847914e6007403d8b7f17862f946038c4523760d3c70984ff0f061f5c46682ad0552027434f8b790b0e30043068038809b))) (q (q (ReplayFast.packedGroup 6 0x6c4241822d13fe002433e86c30b12017c03287311a4a324c3b74011800e29f4023400f8046002e0038003087e059c3e180190396146442a89a5225e0092004c0070006109c95387a30a4230ec5f785c318fe3d3c5fd8dbf0362100c4b689fc800b008c00380030f8613a415281ed010d000e00080030bda0f34002400380420004009800308f2090c002400380420004003800f189e2f2c6228dbf1e9e310c0058003030202340048a7900260054121836105f6041c002801100ce228c4ff89fd0e1e31dc27f81b1124a26ac4ea871d03c21294253876d1dc2017477e8561031e24443c28a51129a1b945d640158016000c0a4802305f5003e01080130046001400884790dca003a008c0210016000c0c0808d020e006400481cb038637a4220819d07a2074c9f682cc801f00040108013001229e401180051146002c0018181011a041c20e82fb02921f5c6a2877f0f0a248c490800f094e13fc5e18bc1178a3d3c6e88a4d043a2634463940e801f00040108013000a228c005800305f605240c0808d020e002453c8efd095a0d845e18bc11e9e36fc6e88039005a0b5c08a8e12800b001c001808d0075000e0108001001229e400986f3003a1074014800508de11d4001800f0a96178c189830d20b20acc5ad8b631ba2312c3eb8011069e18641a84003802a311c0014015804200042f785f30026001423a84790052002400e841d0de629e45af8a4d131a263c00a827b12b20654159401580020084004801d083a1bcc53c8a4d131e38dc2f785f30026001423a846f08f234446d880151831000e0108001002217bc2f9874b0026001423a847908da002400e841d0de629e41218019041a02fc0e9803700062fb46018caf131a263c00b89591fae204c3c4806b0fa9005e01080010012007420e86f314f21d2c002846d048600641068011000632bc4c78bed00261f4423a846f08f236c41348015992a155410f8d148023008427b80048007008456d8b6503a600dc00280290012007420e8013000609ec8608045056601ac46388cd049e0c14697815b069d000e0108b6516f6074c01b80bf0026001423a846f0052002400e841d0006398c46388cd1cee3ef43de806b00e5003e0008021000a00a4004801d083a004c3798a79001e31146278c49188e2fec5b28ad3149a396400b831106b20acc13d8d10801f000401080050052002400e841d00261bcc53c87d7009a13dc3bf8785001e09ec13e8d1100060d6430a80110ea1003e0108adb16ca00140148009003a1074009804500920aca002c001004200a4004801d083a004c3798a79000a17b400a800f075a129c16984ff17862f147a78e37149a120c0d8831b1cb2263c692824f19263452007c00f00a2313a00ac021000200142f785f30052002400e841d00261bcc53c854b0bc617942ef91d50b062fb45f18bcb196213fc3e88a3f0c39003e0108001000a17bc2f980290012007420e80130de629e40078bc3178a3d3c71b8a4d090606c472c898d1bd6305c2aa895512b2160c2f38eee801f008400080050052002400e841d0de629e427f80150fa22fb4607800f0aaa03b42c1834d00b5003e0008021000e002400e841d0de629e400a8caf131e26345f68e59181e001400987d100520d842f785f30bda30643418c9f1722259449488cd02e22dcc03740058042000400380290012007420e80130de629e400283af094e13fc5e28bc917962d7c71b8a4d189601344c6898f0fae228c2a585e30efe1e140b880850a42487a002c0010046003c3be8785005e313c0198bcb0656001400a402f8002001c010800f0f0a1dfc3be80230052002400e841d00261bcc53c80410656014c2a585e3000a2f045e28dd116be38dc526898d131e05c429085830aae185430b91e30109001600080210026178c2a580230052002400e841d0de629e41b084ff094a08f477080f7039a00145f68c0f195e263404288cd0aae00bc30f4005804200a4004801d083a004c5b2803d000a010a01ec02116ca2dec0148009003a1074009803d062a0c24027927680a70134028cbcb002901360108001001200743798a7900262fb46018068802b00040108013003a002453c841d09fe00a41b08b7b16ca06c400a804380ca430a020c0010042003c3c2877f0052002400e841d00261bcc53c88a31a8a3bf41b08bc3178a2fec71b8068801f000401080290012007420e80130de629e43eb8c45189e31247a78b651796302c569836109fe396400a85e3007a092c93b8e63021e003a01ec2b304fe010a00ac1b124ee0052019c02100020024379801d18922b4c72c8a79002600a46278bcb06c2311c5268c451e9e228c63581b10ed900a60108001000e007400486f314f2002c0a4802309d2048400c8033030a1df401487d70e9617b408c8a7f065601dc0f68eeb0d4e047c0fb8a10805300040108007002600f4237802309d2002c46f814902422f9c13c837305a2002400e841d0de629e46238029149a228c4c6832b129a3bac19f900c807b000401e83cd0042001c005801308f229fc23684e90242061403b877707b900f600080070016237c0a4801d0012004c01e85ed004613a4090832b06e63bac90d900c807b000401080070016237c0a48009003a107400986f314f2008c274812117ce09e4019877d0fae313c6238b651796) (ReplayFast.packedGroup 5 0x3e034808d01b20b340ce80dc801b31246e68627188e29346278bcb0032027404380e700fa016c1af8907120a20a419584a10ab622ec5dc805d047a083473b898d094a3c4c64e803b0d7212041d780388017008c04e8087000a019c03985530032037c020800b00b60284006805f010207b40ae858901a607745f684a504062f2c236803a801b008c00280df0082006404e8087014a019c00a85a7016a02243b282cd01aa0384128819d01a61d140fc81f70382129405885d307ae221c50788a3017e0e6c7b6803a8017019c043808d015a0b32002c00518923734011804b0016003406c8ddc801b012c2e1800c800b008c008800f00090046025838500d9003e007804b0022030403c8ddc80230044025800d0b8632245e580cd084e31fc7a781b109062d946df8bfb0026014c02489fd13fe005c01580c91baa00fc5628c8b04fa0194284402b80a6012c4d9872d136e100c2c085232512011c71240178e520312006c087013a0032009c09d010e004c006c067014a029c008801500e600340f68075002e007406880a8801b021c04e80c3059a016405781c28007000c006402180560082036c00300d9038e0e8802081bf000c0c440dd8006084206dc0030319036601080030575007e001801e80fb000c06e4007800e01f206bc003026d034e001885281a3001c2ba40018006001c31d8000819f000c00385c0819b174401040cb845a0002064c4c70001031e0039052818b000c00392a68187001c83340c180060b0205fc0030546008205ec0031cd502ee60f80008173001c14840b78006225a05ac003048d02ce3a680208163001c91a40af80062b42056c003000e2672055c0070006447a054c0071fb5029e0038a84814b000c0038dca8147001c00188ee8143000478d8020813f001c591409d800e000c3e1409b8006001c7264099800e13a204bc00709c1025600384e6811f001c74d408b800604aa044c00303f5021e001812e810b001c51c407f800e29fa03cc3a1004101de0038d2080e7000c0038f5c80e3001c523406f80061922035c007138901a600181a280cf000c0bc4063804221840004061800e000c471405d8212008202dc6f30001015e00389c280a71bb400040518be60002027c5ef00010136237802080931b9c0004047882e0082022c007138d010e00185ca80831074010403d8bda000201dc4ff004100e60038964806f341c0004033804229e4000402f800229cc010402d800229ec0104029a1fe0082012c7d70001007600185ce802f000c2e6401580061912009c0030042000401180110fae003c097804b000a109c1d085c318fe32047a78dbf1c6e)) (q (ReplayFast.packedGroup 4 0xcc52980ab00e206b2003c033005a029401780070002294c97781c900d6266403b4003800e00b4052806700660084017800100e6005422680030086221c02c851901a2033a003c02d014a00bc000803314a6062c0228006800700cc01680a500ce00bc00080730042294c00a8003089a010c44385190156033c0e3868b13221abc0424005800a008c043809d0012028c04c809b0016036c17b832b120e0e140318c7f004e023a005c099014602740f4801b01ae07b2004c023010e00140058011001e001401180110016003402d80b3004a32246408b651c6e002402f816703da162c2c480410126149436180bd056d00260058005004600440598c81149a31fc5fd800d00b6009421380870012010403c898d0e621b14071839b0e4e0312004c0050046004404e808700260e1400482510e3e007a009c32b1df600c2004c00b000a008c00880b31902293463f8dbf001a016c01284270032027403189fd019626ac00486b90d8a2634207805d0396027c05d82230409004600c80e700fa00440098095012e02c471485d50406089c0ee81c103860f4c05d86d1066a0274043830100c2222c03740138022039c00c809d010e08ec9c380d3047a077c0cf8e290772175413586ab00690046073809d03da07749bd80b6801b31246e680b30019) (q (ReplayFast.packedGroup 3 0x15404881dd00ba08f404d81c10dca129405880111b2a0f5c1dd800d016632246408b651796293401d8029131a01340078fd7018e1522007c0050002001c00180230656026c008809d010e08f4252801900ba015405c809118ee0a040ee81c11b2a02c41eb800d016632245e5803b009a1b946408a4d131a00a471b83bb12b21b246d88037192a020a006c005000e019c052807f002a282c02b85d2801701440014009809e000a003c03d000500163a58003800a00060008003000e021a000c033005a0294033802f1e9200040f68157002a00742264007806600b4017800700ae1132003c0070006022c01680a50002) (ReplayFast.packedGroup 1 0x23000201ec0014001800a001c00081ed004602740ee82808003001c004800b000200140118087013a0a0400c832b0172))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  intro h12 h14 h16 h24 h40 h116 h118
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u25 := Z1254
  have u89 := Z1255
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u76 := (R Z3896 u12 12)
  have u78 := (R Z3897 u14 14)
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700469 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2511 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z716 78),Z3190,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u89 Z1378 89),Z3677,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R Z1973 u118 118)⟩,⟨⟨(R u76 Z178 76),(R u113 Z2718 113),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z944,Z3293,Z944,Z944⟩,⟨(R Z1525 u14 14),Z3828,(R Z1525 u14 14),(R Z1525 u14 14)⟩,(R u41 Z2090 41)⟩,⟨⟨Z306,(R (R (R Z2863 u24 24) u40 40) u52 52),Z306,Z306⟩,⟨(R Z1094 u81 81),Z3378,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1634,Z2257⟩,⟨⟨(R u76 Z499 76),Z3056,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1232,Z3539,Z1232,Z1232⟩,Z1833,Z2385⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u49 Z2587 49),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z761,Z3228,Z761,Z761⟩,⟨(R Z1417 u12 12),Z3710,(R Z1417 u12 12),(R Z1417 u12 12)⟩,(R Z2001 u40 40)⟩,⟨⟨(R u1 Z211 1),Z2748,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z985 u81 81),Z3309,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u78 Z1546 78),Z3857,(R u78 Z1546 78),(R u78 Z1546 78)⟩,Z2143⟩,⟨⟨Z328,Z2957,Z328,Z328⟩,⟨(R Z1121 u24 24),Z3420,(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z1723,(R u41 Z2281 41)⟩,⟨⟨(R u76 Z545 76),(R u116 Z3092 116),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1249,Z3577,Z1249,Z1249⟩,(R u116 Z1861 116),Z2405⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u116 Z2659 116),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u16 Z786 16),Z3250,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1442,Z3756,Z1442,Z1442⟩,Z2025⟩,⟨⟨Z250,Z2797,Z250,Z250⟩,⟨(R u116 Z1024 116),Z3325,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1571,Z3874,Z1571,Z1571⟩,(R u41 Z2174 41)⟩,⟨⟨Z347,Z2990,Z347,Z347⟩,⟨Z1162,Z3472,Z1162,Z1162⟩,Z1752,(R u105 Z2315 105)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z3131 u57 57),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u25 Z1291 25),Z3614,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1900,Z2427⟩⟩,⟨⟨⟨Z147,(R u116 Z2675 116),Z147,Z147⟩,⟨Z920,Z3271,Z920,Z920⟩,⟨(R u89 Z1485 89),Z3778,(R u89 Z1485 89),(R u89 Z1485 89)⟩,Z2068⟩,⟨⟨(R u78 Z284 78),Z2823,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1057,Z3342,Z1057,Z1057⟩,⟨Z1595,Z3902,Z1595,Z1595⟩,(R u105 Z2212 105)⟩,⟨⟨Z395,(R Z3022 u57 57),Z395,Z395⟩,⟨Z1182,Z3512,Z1182,Z1182⟩,Z1783,Z2363⟩,⟨⟨(R u78 Z648 78),Z3158,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u89 Z1323 89),Z3651,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1933,Z2469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u49 Z2530 49),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u78 Z721 78) u80 80),(R Z3206 u118 118),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u89 Z1382 89),Z3683,(R u89 Z1382 89),(R u89 Z1382 89)⟩,Z1977⟩,⟨⟨(R u76 Z182 76),(R u113 Z2725 113),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z954,Z3297,Z954,Z954⟩,⟨(R u78 Z1534 78),Z3832,(R u78 Z1534 78),(R u78 Z1534 78)⟩,(R u105 Z2106 105)⟩,⟨⟨Z310,(R u116 Z2871 116),Z310,Z310⟩,⟨Z1102,Z3388,Z1102,Z1102⟩,Z1641,Z2261⟩,⟨⟨(R u78 Z503 78),(R Z3074 u52 52),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1236,Z3553,Z1236,Z1236⟩,(R (R Z1843 u40 40) u52 52),Z2389⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2591 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z765,Z3232,Z765,Z765⟩,⟨Z1427,Z3725,Z1427,Z1427⟩,Z2007⟩,⟨⟨(R u65 Z221 65),Z2752,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z991,Z3313,Z991,Z991⟩,⟨Z1556,Z3861,Z1556,Z1556⟩,(R u105 Z2147 105)⟩,⟨⟨Z332,Z2961,Z332,Z332⟩,⟨Z1127,Z3427,Z1127,Z1127⟩,Z1727,(R u41 Z2288 41)⟩,⟨⟨Z556,Z3101,Z556,Z556⟩,⟨Z1253,Z3586,Z1253,Z1253⟩,Z1873,Z2412⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u116 Z2663 116),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,Z3259,Z883,Z883⟩,⟨(R u25 Z1454 25),Z3761,(R u25 Z1454 25),(R u25 Z1454 25)⟩,Z2029⟩,⟨⟨Z260,Z2804,Z260,Z260⟩,⟨(R u116 Z1030 116),Z3329,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1579,Z3878,Z1579,Z1579⟩,(R u41 Z2184 41)⟩,⟨⟨Z353,(R Z2996 u121 121),Z353,Z353⟩,⟨Z1166,Z3491,Z1166,Z1166⟩,Z1757,Z2326⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z3139,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u25 Z1296 25),Z3618,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1907,Z2432⟩⟩,⟨⟨⟨Z154,(R u116 Z2679 116),Z154,Z154⟩,⟨Z924,Z3275,Z924,Z924⟩,⟨(R u89 Z1492 89),Z3786,(R u89 Z1492 89),(R u89 Z1492 89)⟩,Z2072⟩,⟨⟨(R u78 Z288 78),Z2830,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1068 u17 17),Z3349,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1599,Z3908,Z1599,Z1599⟩,Z2229⟩,⟨⟨(R Z403 u80 80),Z3031,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1187,Z3521,Z1187,Z1187⟩,Z1796,Z2367⟩,⟨⟨Z658,Z3166,Z658,Z658⟩,⟨(R u25 Z1342 25),Z3656,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1943,Z2478⟩⟩⟩,⟨⟨⟨⟨Z35,(R u116 (R u113 Z2550 113) 116),Z35,Z35⟩,⟨(R u16 Z727 16),(R Z3210 u118 118),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1399,Z3697,Z1399,Z1399⟩,Z1992⟩,⟨⟨Z190,Z2737,Z190,Z190⟩,⟨(R Z962 u17 17),Z3301,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u78 Z1538 78),Z3847,(R u78 Z1538 78),(R u78 Z1538 78)⟩,(R u41 Z2119 41)⟩,⟨⟨Z317,Z2875,Z317,Z317⟩,⟨Z1112,Z3395,Z1112,Z1112⟩,Z1650,(R u76 Z2265 76)⟩,⟨⟨Z532,(R u116 Z3080 116),Z532,Z532⟩,⟨Z1240,Z3560,Z1240,Z1240⟩,(R u116 Z1850 116),Z2396⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u116 (R u113 Z2604 113) 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z769,Z3236,Z769,Z769⟩,⟨(R u76 Z1432 76),Z3733,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2013⟩,⟨⟨(R u65 Z231 65),Z2789,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1010 u24 24),Z3317,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1560,Z3865,Z1560,Z1560⟩,(R u105 Z2151 105)⟩,⟨⟨Z336,Z2965,Z336,Z336⟩,⟨(R Z1144 u118 118),Z3445,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1731,(R u41 Z2295 41)⟩,⟨⟨(R u76 Z594 76),Z3109,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3594,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1880,Z2416⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u116 Z2667 116),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z897,Z3263,Z897,Z897⟩,⟨(R u25 Z1465 25),Z3765,(R u25 Z1465 25),(R u25 Z1465 25)⟩,Z2060⟩,⟨⟨(R Z269 u14 14),Z2815,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1042,Z3334,Z1042,Z1042⟩,⟨Z1584,Z3882,Z1584,Z1584⟩,(R u105 Z2198 105)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3005,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1170 u24 24),Z3500,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1763 u97 97),Z2337⟩,⟨⟨Z633,Z3146,Z633,Z633⟩,⟨(R u89 Z1315 89),Z3633,(R u89 Z1315 89),(R u89 Z1315 89)⟩,(R Z1920 u97 97),(R u16 Z2439 16)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R u49 Z2688 49),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z930 u81 81),Z3279,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1504,Z3792,Z1504,Z1504⟩,Z2076⟩,⟨⟨Z292,Z2834,Z292,Z292⟩,⟨Z1076,Z3357,Z1076,Z1076⟩,⟨Z1605,Z3914,Z1605,Z1605⟩,Z2237⟩,⟨⟨Z479,Z3042,Z479,Z479⟩,⟨Z1197,Z3527,Z1197,Z1197⟩,Z1809,(R u78 Z2371 78)⟩,⟨⟨(R u78 Z702 78),Z3176,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u25 Z1354 25),Z3665,(R u25 Z1354 25),(R u25 Z1354 25)⟩,(R Z1947 u40 40),(R Z2486 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R u113 Z2557 113),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u16 Z734 16),Z3224,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1407,Z3704,Z1407,Z1407⟩,Z1997⟩,⟨⟨(R u1 Z200 1),Z2744,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z970,Z3305,Z970,Z970⟩,⟨(R u78 Z1542 78),Z3852,(R u78 Z1542 78),(R u78 Z1542 78)⟩,(R u41 Z2123 41)⟩,⟨⟨Z321,(R u116 Z2885 116),Z321,Z321⟩,⟨(R Z1116 u24 24),Z3413,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R Z1656 u80 80),(R u76 Z2269 76)⟩,⟨⟨(R (R Z536 u9 9) u12 12),(R u116 Z3086 116),(R (R Z536 u9 9) u12 12),(R (R Z536 u9 9) u12 12)⟩,⟨Z1244,Z3568,Z1244,Z1244⟩,(R u116 Z1856 116),Z2400⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u113 Z2614 113),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z3244,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u76 Z1437 76),Z3750,(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2018⟩,⟨⟨(R u65 Z238 65),Z2793,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3321,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1567,Z3870,Z1567,Z1567⟩,Z2170⟩,⟨⟨Z343,Z2984,Z343,Z343⟩,⟨Z1148,Z3465,Z1148,Z1148⟩,(R Z1737 u33 33),(R u105 Z2308 105)⟩,⟨⟨(R u76 Z601 76),Z3119,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3604,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z1887,Z2423⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u116 Z2671 116),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z901,Z3267,Z901,Z901⟩,⟨(R u89 Z1478 89),Z3773,(R u89 Z1478 89),(R u89 Z1478 89)⟩,Z2064⟩,⟨⟨Z277,Z2819,Z277,Z277⟩,⟨Z1050,Z3338,Z1050,Z1050⟩,⟨Z1588,Z3886,Z1588,Z1588⟩,(R u105 Z2208 105)⟩,⟨⟨Z386,Z3009,Z386,Z386⟩,⟨Z1174,Z3506,Z1174,Z1174⟩,Z1772,Z2346⟩,⟨⟨(R (R Z641 u9 9) u14 14),(R Z3153 u121 121),(R (R Z641 u9 9) u14 14),(R (R Z641 u9 9) u14 14)⟩,⟨(R u89 Z1319 89),Z3644,(R u89 Z1319 89),(R u89 Z1319 89)⟩,Z1929,Z2463⟩⟩,⟨⟨⟨Z174,(R u49 Z2698 49),Z174,Z174⟩,⟨Z936,Z3283,Z936,Z936⟩,⟨Z1515,Z3808,Z1515,Z1515⟩,Z2081⟩,⟨⟨Z302,Z2839,Z302,Z302⟩,⟨Z1084,Z3370,Z1084,Z1084⟩,(R u16 Z1612 16),(R Z2247 u12 12)⟩,⟨⟨(R (R Z484 u9 9) u14 14),(R Z3049 u121 121),(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,⟨Z1228,Z3533,Z1228,Z1228⟩,Z1818,(R u78 Z2375 78)⟩,⟨⟨(R u78 Z706 78),Z3180,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u89 Z1368 89),Z3671,(R u89 Z1368 89),(R u89 Z1368 89)⟩,Z1957,(R u49 Z2495 49)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u78 Z718 78) u80 80),Z3194,(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u89 Z1379 89),Z3679,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R Z1974 u118 118)⟩,⟨⟨Z179,(R u113 Z2719 113),Z179,Z179⟩,⟨Z945,Z3294,Z945,Z945⟩,⟨Z1528,Z3829,Z1528,Z1528⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z307,(R (R Z2864 u24 24) u40 40),Z307,Z307⟩,⟨Z1095,Z3380,Z1095,Z1095⟩,Z1636,(R u76 Z2258 76)⟩,⟨⟨(R u76 Z500 76),Z3062,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1233,Z3540,Z1233,Z1233⟩,(R (R Z1839 u40 40) u52 52),Z2386⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u49 Z2588 49),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z762,Z3229,Z762,Z762⟩,⟨(R Z1418 u12 12),Z3716,(R Z1418 u12 12),(R Z1418 u12 12)⟩,(R Z2002 u40 40)⟩,⟨⟨(R u1 Z212 1),Z2749,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z986 u81 81),Z3310,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1548,Z3858,Z1548,Z1548⟩,(R u105 Z2144 105)⟩,⟨⟨Z329,Z2958,Z329,Z329⟩,⟨Z1123,Z3422,Z1123,Z1123⟩,Z1724,(R u41 Z2282 41)⟩,⟨⟨(R u76 Z546 76),(R u116 Z3093 116),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1250,Z3579,Z1250,Z1250⟩,(R u116 Z1863 116),Z2408⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u116 Z2660 116),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u16 Z787 16),Z3251,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1447,Z3758,Z1447,Z1447⟩,Z2026⟩,⟨⟨Z251,Z2801,Z251,Z251⟩,⟨(R u116 Z1025 116),Z3326,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1572,Z3875,Z1572,Z1572⟩,(R u41 Z2181 41)⟩,⟨⟨Z348,Z2991,Z348,Z348⟩,⟨Z1163,Z3473,Z1163,Z1163⟩,Z1753,(R u105 Z2319 105)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z3133,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u25 Z1292 25),Z3615,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1901,Z2428⟩⟩,⟨⟨⟨Z148,(R u116 Z2676 116),Z148,Z148⟩,⟨Z921,Z3272,Z921,Z921⟩,⟨(R u89 Z1486 89),Z3782,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2069⟩,⟨⟨Z285,Z2827,Z285,Z285⟩,⟨Z1058,Z3343,Z1058,Z1058⟩,⟨Z1596,Z3903,Z1596,Z1596⟩,Z2221⟩,⟨⟨Z398,(R Z3023 u57 57),Z398,Z398⟩,⟨Z1183,Z3514,Z1183,Z1183⟩,Z1784,(R u78 Z2364 78)⟩,⟨⟨(R u78 Z652 78),Z3163,(R u78 Z652 78),(R u78 Z652 78)⟩,⟨(R u89 Z1324 89),Z3652,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1934,Z2472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u49 Z2531 49),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z722 78),Z3207,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u89 Z1383 89),Z3684,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1988⟩,⟨⟨(R u76 Z184 76),(R u113 Z2726 113),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z955,Z3298,Z955,Z955⟩,⟨Z1535,Z3842,Z1535,Z1535⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z314,(R u116 Z2872 116),Z314,Z314⟩,⟨Z1103,Z3392,Z1103,Z1103⟩,Z1643,(R u76 Z2262 76)⟩,⟨⟨(R u78 Z504 78),Z3075,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1237,Z3555,Z1237,Z1237⟩,(R (R Z1844 u40 40) u52 52),Z2390⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2600 u52 52),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z766,Z3233,Z766,Z766⟩,⟨(R u76 Z1428 76),Z3726,(R u76 Z1428 76),(R u76 Z1428 76)⟩,Z2009⟩,⟨⟨(R u65 Z225 65),Z2753,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z992,Z3314,Z992,Z992⟩,⟨Z1557,Z3862,Z1557,Z1557⟩,(R u105 Z2148 105)⟩,⟨⟨Z333,Z2962,Z333,Z333⟩,⟨Z1133,Z3428,Z1133,Z1133⟩,Z1728,(R u41 Z2289 41)⟩,⟨⟨Z557,Z3105,Z557,Z557⟩,⟨(R u25 Z1256 25),Z3587,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1874,Z2413⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u116 Z2664 116),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,Z3260,Z894,Z894⟩,⟨(R u25 Z1458 25),Z3762,(R u25 Z1458 25),(R u25 Z1458 25)⟩,Z2057⟩,⟨⟨Z263,Z2805,Z263,Z263⟩,⟨(R u116 Z1033 116),Z3331,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1581,Z3879,Z1581,Z1581⟩,(R u41 Z2186 41)⟩,⟨⟨(R u16 Z355 16),(R Z2997 u121 121),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1167,Z3493,Z1167,Z1167⟩,(R Z1759 u97 97),Z2329⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z3140,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u25 Z1297 25),Z3619,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1911,Z2433⟩⟩,⟨⟨⟨Z157,(R u116 Z2680 116),Z157,Z157⟩,⟨Z926,Z3276,Z926,Z926⟩,⟨Z1497,Z3787,Z1497,Z1497⟩,Z2073⟩,⟨⟨Z289,Z2831,Z289,Z289⟩,⟨Z1070,Z3351,Z1070,Z1070⟩,⟨Z1601,Z3909,Z1601,Z1601⟩,Z2231⟩,⟨⟨(R Z404 u80 80),Z3032,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1192,Z3522,Z1192,Z1192⟩,Z1797,(R u78 Z2368 78)⟩,⟨⟨Z659,Z3167,Z659,Z659⟩,⟨(R u25 Z1343 25),Z3658,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1944,(R Z2483 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u116 (R u113 Z2551 113) 116),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u16 Z728 16),Z3211,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1401,Z3699,Z1401,Z1401⟩,Z1993⟩,⟨⟨Z194,Z2738,Z194,Z194⟩,⟨Z967,Z3302,Z967,Z967⟩,⟨Z1539,Z3848,Z1539,Z1539⟩,(R u41 Z2120 41)⟩,⟨⟨Z318,Z2876,Z318,Z318⟩,⟨Z1113,Z3397,Z1113,Z1113⟩,(R Z1653 u80 80),Z2266⟩,⟨⟨(R (R Z533 u9 9) u12 12),Z3082,(R (R Z533 u9 9) u12 12),(R (R Z533 u9 9) u12 12)⟩,⟨Z1241,Z3561,Z1241,Z1241⟩,Z1851,Z2397⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u116 (R u113 Z2605 113) 116),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z770,Z3239,Z770,Z770⟩,⟨Z1433,Z3735,Z1433,Z1433⟩,Z2014⟩,⟨⟨(R u65 Z232 65),Z2790,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3318,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1561,Z3866,Z1561,Z1561⟩,(R u105 Z2152 105)⟩,⟨⟨Z340,(R Z2970 u57 57),Z340,Z340⟩,⟨(R Z1145 u118 118),Z3446,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1732,Z2300⟩,⟨⟨(R u76 Z595 76),Z3113,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u89 Z1272 89),Z3596,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1881,Z2417⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u116 Z2668 116),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z898,Z3264,Z898,Z898⟩,⟨(R u25 Z1466 25),Z3767,(R u25 Z1466 25),(R u25 Z1466 25)⟩,Z2061⟩,⟨⟨(R Z272 u14 14),Z2816,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1044,Z3335,Z1044,Z1044⟩,⟨Z1585,Z3883,Z1585,Z1585⟩,(R u105 Z2199 105)⟩,⟨⟨Z382,Z3006,Z382,Z382⟩,⟨(R Z1171 u24 24),Z3501,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1765,Z2340⟩,⟨⟨Z634,Z3147,Z634,Z634⟩,⟨(R u89 Z1316 89),Z3637,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z1922 u97 97),(R u16 Z2442 16)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R u49 Z2692 49),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z932 u81 81),Z3280,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1509,Z3801,Z1509,Z1509⟩,Z2077⟩,⟨⟨(R u78 Z293 78),Z2836,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1078,Z3359,Z1078,Z1078⟩,⟨Z1606,Z3915,Z1606,Z1606⟩,Z2240⟩,⟨⟨(R (R (R Z480 u9 9) u12 12) u14 14),Z3043,(R (R (R Z480 u9 9) u12 12) u14 14),(R (R (R Z480 u9 9) u12 12) u14 14)⟩,⟨Z1198,Z3528,Z1198,Z1198⟩,(R Z1814 u97 97),Z2372⟩,⟨⟨(R u78 Z703 78),Z3177,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u25 Z1355 25),Z3666,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R Z1948 u40 40),(R Z2487 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u113 Z2558 113),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z738,Z3225,Z738,Z738⟩,⟨Z1409,Z3706,Z1409,Z1409⟩,(R Z1998 u40 40)⟩,⟨⟨(R u1 Z201 1),Z2745,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z979,Z3306,Z979,Z979⟩,⟨(R u78 Z1543 78),Z3854,(R u78 Z1543 78),(R u78 Z1543 78)⟩,(R u41 Z2125 41)⟩,⟨⟨Z322,Z2886,Z322,Z322⟩,⟨(R Z1117 u24 24),Z3415,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R Z1657 u80 80),Z2270⟩,⟨⟨(R Z538 u9 9),(R u116 Z3087 116),(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1245,Z3570,Z1245,Z1245⟩,Z1857,Z2401⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2615 113),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z774 u80 80),Z3245,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1438,Z3752,Z1438,Z1438⟩,Z2019⟩,⟨⟨(R u65 Z239 65),Z2794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u116 Z1019 116),Z3322,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1568,Z3871,Z1568,Z1568⟩,(R u41 Z2171 41)⟩,⟨⟨Z344,Z2985,Z344,Z344⟩,⟨Z1159,Z3467,Z1159,Z1159⟩,Z1749,(R u105 Z2309 105)⟩,⟨⟨(R u76 Z605 76),Z3120,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1288,Z3608,Z1288,Z1288⟩,(R Z1896 u33 33),Z2424⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u116 Z2672 116),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z902,Z3268,Z902,Z902⟩,⟨(R u89 Z1479 89),Z3774,(R u89 Z1479 89),(R u89 Z1479 89)⟩,Z2065⟩,⟨⟨(R u78 Z281 78),Z2820,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1051,Z3339,Z1051,Z1051⟩,⟨Z1589,Z3893,Z1589,Z1589⟩,(R u105 Z2209 105)⟩,⟨⟨Z389,Z3016,Z389,Z389⟩,⟨Z1177,Z3508,Z1177,Z1177⟩,Z1774,Z2357⟩,⟨⟨(R (R Z643 u9 9) u14 14),(R Z3154 u121 121),(R (R Z643 u9 9) u14 14),(R (R Z643 u9 9) u14 14)⟩,⟨(R u89 Z1320 89),Z3645,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1930,Z2464⟩⟩,⟨⟨⟨(R u76 Z175 76),(R u49 Z2699 49),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z941,Z3284,Z941,Z941⟩,⟨Z1518,Z3823,Z1518,Z1518⟩,Z2082⟩,⟨⟨Z303,Z2840,Z303,Z303⟩,⟨(R Z1090 u81 81),Z3372,(R Z1090 u81 81),(R Z1090 u81 81)⟩,(R u16 Z1618 16),Z2254⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z3051 u121 121),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1229,Z3534,Z1229,Z1229⟩,Z1820,Z2376⟩,⟨⟨(R u78 Z707 78),Z3181,(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u89 Z1369 89),Z3672,(R u89 Z1369 89),(R u89 Z1369 89)⟩,Z1959,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2522,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u78 Z719 78) u80 80),Z3203,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u89 Z1380 89),Z3680,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R Z1975 u118 118)⟩,⟨⟨Z180,(R u113 Z2720 113),Z180,Z180⟩,⟨Z946,Z3295,Z946,Z946⟩,⟨(R u78 Z1529 78),Z3830,(R u78 Z1529 78),(R u78 Z1529 78)⟩,(R u105 Z2101 105)⟩,⟨⟨Z308,(R (R (R Z2865 u24 24) u40 40) u52 52),Z308,Z308⟩,⟨Z1100,Z3384,Z1100,Z1100⟩,Z1637,(R u76 Z2259 76)⟩,⟨⟨(R u76 Z501 76),Z3068,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1234,Z3542,Z1234,Z1234⟩,(R Z1840 u40 40),Z2387⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u49 Z2589 49),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z763,Z3230,Z763,Z763⟩,⟨Z1425,Z3719,Z1425,Z1425⟩,Z2004⟩,⟨⟨(R u1 Z213 1),Z2750,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z988 u81 81),Z3311,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1553,Z3859,Z1553,Z1553⟩,(R u105 Z2145 105)⟩,⟨⟨Z330,Z2959,Z330,Z330⟩,⟨Z1124,Z3424,Z1124,Z1124⟩,Z1725,(R u41 Z2283 41)⟩,⟨⟨(R u76 Z547 76),(R u116 Z3095 116),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1251,Z3581,Z1251,Z1251⟩,Z1866,Z2410⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u116 Z2661 116),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u16 Z797 16),Z3252,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u25 Z1448 25),Z3759,(R u25 Z1448 25),(R u25 Z1448 25)⟩,Z2027⟩,⟨⟨Z257,Z2802,Z257,Z257⟩,⟨Z1027,Z3327,Z1027,Z1027⟩,⟨Z1573,Z3876,Z1573,Z1573⟩,(R u41 Z2182 41)⟩,⟨⟨Z349,(R Z2993 u121 121),Z349,Z349⟩,⟨Z1164,Z3475,Z1164,Z1164⟩,Z1755,(R u105 Z2320 105)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z3134,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u25 Z1293 25),Z3616,(R u25 Z1293 25),(R u25 Z1293 25)⟩,Z1905,Z2429⟩⟩,⟨⟨⟨Z151,(R u116 Z2677 116),Z151,Z151⟩,⟨Z922,Z3273,Z922,Z922⟩,⟨(R u89 Z1490 89),Z3783,(R u89 Z1490 89),(R u89 Z1490 89)⟩,Z2070⟩,⟨⟨Z286,Z2828,Z286,Z286⟩,⟨(R Z1063 u17 17),Z3345,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1597,Z3904,Z1597,Z1597⟩,Z2223⟩,⟨⟨(R Z400 u80 80),(R Z3025 u57 57),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1184,Z3515,Z1184,Z1184⟩,(R Z1789 u33 33),(R u78 Z2365 78)⟩,⟨⟨(R u78 Z653 78),Z3164,(R u78 Z653 78),(R u78 Z653 78)⟩,⟨Z1340,Z3653,Z1340,Z1340⟩,Z1941,Z2473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2532 49),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u78 Z723 78) u80 80),(R Z3208 u118 118),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨Z1392,Z3686,Z1392,Z1392⟩,Z1989⟩,⟨⟨(R u76 Z185 76),(R Z2731 u118 118),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z957 u17 17),Z3299,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u78 Z1536 78),Z3843,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2117⟩,⟨⟨Z315,(R u116 Z2873 116),Z315,Z315⟩,⟨Z1104,Z3393,Z1104,Z1104⟩,Z1645,Z2263⟩,⟨⟨Z505,(R Z3077 u52 52),Z505,Z505⟩,⟨Z1238,Z3557,Z1238,Z1238⟩,(R u116 Z1847 116),Z2391⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u116 (R u113 Z2602 113) 116),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z767,Z3234,Z767,Z767⟩,⟨(R u76 Z1430 76),Z3730,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2011⟩,⟨⟨(R u65 Z226 65),Z2754,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z997,Z3315,Z997,Z997⟩,⟨Z1558,Z3863,Z1558,Z1558⟩,(R u105 Z2149 105)⟩,⟨⟨Z334,Z2963,Z334,Z334⟩,⟨Z1142,Z3430,Z1142,Z1142⟩,Z1729,(R u41 Z2293 41)⟩,⟨⟨(R Z564 u73 73),Z3107,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u25 Z1257 25),Z3589,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1875,Z2414⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u116 Z2665 116),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z895,Z3261,Z895,Z895⟩,⟨(R u25 Z1459 25),Z3763,(R u25 Z1459 25),(R u25 Z1459 25)⟩,Z2058⟩,⟨⟨Z266,Z2806,Z266,Z266⟩,⟨(R u116 Z1034 116),Z3332,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1582,Z3880,Z1582,Z1582⟩,Z2195⟩,⟨⟨(R u16 Z358 16),Z2999,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1168,Z3495,Z1168,Z1168⟩,(R Z1761 u97 97),Z2331⟩,⟨⟨Z618,Z3141,Z618,Z618⟩,⟨(R u25 Z1298 25),Z3620,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1912,Z2434⟩⟩,⟨⟨⟨Z160,Z2681,Z160,Z160⟩,⟨Z927,Z3277,Z927,Z927⟩,⟨Z1500,Z3789,Z1500,Z1500⟩,Z2074⟩,⟨⟨(R u78 Z290 78),Z2832,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1071,Z3352,Z1071,Z1071⟩,⟨Z1603,Z3910,Z1603,Z1603⟩,Z2234⟩,⟨⟨(R Z405 u80 80),Z3034,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1195,Z3524,Z1195,Z1195⟩,Z1798,Z2369⟩,⟨⟨Z660,Z3168,Z660,Z660⟩,⟨(R u25 Z1345 25),Z3660,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R Z1945 u40 40),(R Z2484 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u116 (R u113 Z2552 113) 116),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u16 Z732 16),Z3222,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1403,Z3701,Z1403,Z1403⟩,Z1994⟩,⟨⟨(R u1 Z195 1),Z2742,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z968,Z3303,Z968,Z968⟩,⟨(R u78 Z1540 78),Z3849,(R u78 Z1540 78),(R u78 Z1540 78)⟩,(R u41 Z2121 41)⟩,⟨⟨Z319,(R u116 Z2883 116),Z319,Z319⟩,⟨Z1114,Z3399,Z1114,Z1114⟩,Z1654,(R u76 Z2267 76)⟩,⟨⟨(R (R Z534 u9 9) u12 12),Z3084,(R (R Z534 u9 9) u12 12),(R (R Z534 u9 9) u12 12)⟩,⟨Z1242,Z3564,Z1242,Z1242⟩,(R u116 Z1852 116),Z2398⟩⟩,⟨⟨⟨Z87,(R u113 Z2612 113),Z87,Z87⟩,⟨(R Z771 u80 80),Z3240,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u76 Z1434 76),Z3738,(R u76 Z1434 76),(R u76 Z1434 76)⟩,Z2016⟩,⟨⟨(R u65 Z233 65),Z2791,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3319,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,⟨Z1562,Z3868,Z1562,Z1562⟩,(R u105 Z2153 105)⟩,⟨⟨Z341,(R Z2971 u57 57),Z341,Z341⟩,⟨(R Z1146 u118 118),Z3447,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z1734 u33 33),(R u105 Z2303 105)⟩,⟨⟨(R u76 Z599 76),Z3114,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u89 Z1273 89),Z3598,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1885,Z2418⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u116 Z2669 116),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z899,Z3265,Z899,Z899⟩,⟨Z1471,Z3769,Z1471,Z1471⟩,Z2062⟩,⟨⟨(R u78 Z275 78),Z2817,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1045,Z3336,Z1045,Z1045⟩,⟨Z1586,Z3884,Z1586,Z1586⟩,(R u105 Z2200 105)⟩,⟨⟨Z383,Z3007,Z383,Z383⟩,⟨(R Z1172 u24 24),Z3503,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1770,Z2341⟩,⟨⟨(R (R Z639 u9 9) u14 14),Z3151,(R (R Z639 u9 9) u14 14),(R (R Z639 u9 9) u14 14)⟩,⟨(R u89 Z1317 89),Z3639,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z1923 u97 97),(R u16 Z2448 16)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R u49 Z2693 49),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z933 u81 81),Z3281,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1511,Z3803,Z1511,Z1511⟩,Z2079⟩,⟨⟨Z296,Z2837,Z296,Z296⟩,⟨Z1082,Z3363,Z1082,Z1082⟩,⟨Z1607,Z3916,Z1607,Z1607⟩,(R Z2245 u12 12)⟩,⟨⟨(R (R (R Z481 u9 9) u12 12) u14 14),Z3044,(R (R (R Z481 u9 9) u12 12) u14 14),(R (R (R Z481 u9 9) u12 12) u14 14)⟩,⟨Z1199,Z3530,Z1199,Z1199⟩,(R Z1815 u97 97),(R u78 Z2373 78)⟩,⟨⟨(R u78 Z704 78),Z3178,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u25 Z1356 25),Z3668,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R Z1950 u40 40),(R u49 Z2490 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2575,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z741,Z3226,Z741,Z741⟩,⟨Z1412,Z3707,Z1412,Z1412⟩,(R Z1999 u40 40)⟩,⟨⟨(R u1 Z206 1),Z2746,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z980,Z3307,Z980,Z980⟩,⟨Z1544,Z3855,Z1544,Z1544⟩,(R u41 Z2126 41)⟩,⟨⟨Z323,(R Z2890 u118 118),Z323,Z323⟩,⟨(R Z1118 u24 24),Z3417,(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z1658 u80 80),Z2276⟩,⟨⟨(R u76 Z543 76),(R u116 Z3089 116),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1246,Z3572,Z1246,Z1246⟩,(R u116 Z1858 116),Z2402⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2616 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z775 u80 80),Z3248,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u76 Z1439 76),Z3753,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2021⟩,⟨⟨Z244,Z2795,Z244,Z244⟩,⟨Z1020,Z3323,Z1020,Z1020⟩,⟨Z1569,Z3872,Z1569,Z1569⟩,(R u41 Z2172 41)⟩,⟨⟨Z345,Z2988,Z345,Z345⟩,⟨Z1160,Z3470,Z1160,Z1160⟩,Z1750,(R u105 Z2313 105)⟩,⟨⟨(R u76 Z606 76),Z3121,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u25 Z1289 25),Z3609,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R Z1897 u33 33),Z2425⟩⟩,⟨⟨⟨Z139,(R u116 Z2673 116),Z139,Z139⟩,⟨(R Z907 u17 17),Z3269,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u89 Z1480 89),Z3775,(R u89 Z1480 89),(R u89 Z1480 89)⟩,Z2066⟩,⟨⟨(R u78 Z282 78),Z2821,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1052,Z3340,Z1052,Z1052⟩,⟨Z1593,Z3898,Z1593,Z1593⟩,(R u105 Z2210 105)⟩,⟨⟨Z391,Z3017,Z391,Z391⟩,⟨Z1179,Z3509,Z1179,Z1179⟩,Z1775,Z2358⟩,⟨⟨(R u78 Z646 78),(R Z3156 u121 121),(R u78 Z646 78),(R u78 Z646 78)⟩,⟨(R u89 Z1321 89),Z3647,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1931,Z2466⟩⟩,⟨⟨⟨(R u76 Z176 76),(R u49 Z2700 49),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z942,Z3291,Z942,Z942⟩,⟨(R Z1521 u14 14),Z3826,(R Z1521 u14 14),(R Z1521 u14 14)⟩,(R u41 Z2085 41)⟩,⟨⟨Z304,(R (R Z2861 u40 40) u52 52),Z304,Z304⟩,⟨(R Z1091 u81 81),Z3375,(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R u16 Z1622 16),Z2255⟩,⟨⟨(R u78 (R u76 Z497 76) 78),Z3052,(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨Z1230,Z3536,Z1230,Z1230⟩,Z1822,Z2382⟩,⟨⟨(R u78 Z714 78),Z3182,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u89 Z1370 89),Z3674,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R Z1971 u118 118),(R u113 Z2506 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R u49 Z2527 49),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R u78 Z720 78) u80 80),(R Z3205 u118 118),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u89 Z1381 89),Z3682,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R Z1976 u118 118)⟩,⟨⟨(R u76 Z181 76),(R u113 Z2724 113),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z953,Z3296,Z953,Z953⟩,⟨Z1530,Z3831,Z1530,Z1530⟩,(R u105 Z2102 105)⟩,⟨⟨Z309,(R (R (R Z2866 u24 24) u40 40) u52 52),Z309,Z309⟩,⟨Z1101,Z3385,Z1101,Z1101⟩,Z1639,Z2260⟩,⟨⟨(R u78 Z502 78),(R Z3073 u52 52),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1235,Z3543,Z1235,Z1235⟩,(R (R Z1841 u40 40) u52 52),Z2388⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2590 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z764,Z3231,Z764,Z764⟩,⟨(R u76 Z1426 76),Z3721,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2006⟩,⟨⟨Z218,Z2751,Z218,Z218⟩,⟨Z989,Z3312,Z989,Z989⟩,⟨Z1555,Z3860,Z1555,Z1555⟩,(R u105 Z2146 105)⟩,⟨⟨Z331,Z2960,Z331,Z331⟩,⟨Z1126,Z3425,Z1126,Z1126⟩,Z1726,(R u41 Z2287 41)⟩,⟨⟨(R u76 Z548 76),(R u116 Z3096 116),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1252,Z3582,Z1252,Z1252⟩,Z1871,Z2411⟩⟩,⟨⟨⟨Z113,(R u116 Z2662 116),Z113,Z113⟩,⟨(R u16 (R (R Z799 u12 12) u14 14) 16),Z3258,(R u16 (R (R Z799 u12 12) u14 14) 16),(R u16 (R (R Z799 u12 12) u14 14) 16)⟩,⟨(R u25 Z1452 25),Z3760,(R u25 Z1452 25),(R u25 Z1452 25)⟩,Z2028⟩,⟨⟨Z259,Z2803,Z259,Z259⟩,⟨(R u116 Z1028 116),Z3328,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1576,Z3877,Z1576,Z1576⟩,(R u41 Z2183 41)⟩,⟨⟨Z352,(R Z2994 u121 121),Z352,Z352⟩,⟨Z1165,Z3488,Z1165,Z1165⟩,Z1756,(R u105 Z2321 105)⟩,⟨⟨(R u76 Z615 76),Z3135,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u25 Z1295 25),Z3617,(R u25 Z1295 25),(R u25 Z1295 25)⟩,Z1906,Z2431⟩⟩,⟨⟨⟨Z153,(R u116 Z2678 116),Z153,Z153⟩,⟨Z923,Z3274,Z923,Z923⟩,⟨(R u89 Z1491 89),Z3784,(R u89 Z1491 89),(R u89 Z1491 89)⟩,Z2071⟩,⟨⟨(R u78 Z287 78),Z2829,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1067 u17 17),Z3347,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1598,Z3907,Z1598,Z1598⟩,Z2228⟩,⟨⟨(R Z401 u80 80),Z3030,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1186,Z3519,Z1186,Z1186⟩,(R Z1791 u33 33),Z2366⟩,⟨⟨(R u78 Z654 78),Z3165,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨Z1341,Z3654,Z1341,Z1341⟩,Z1942,Z2475⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R Z2548 u52 52),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z724,(R Z3209 u118 118),Z724,Z724⟩,⟨Z1394,Z3688,Z1394,Z1394⟩,Z1990⟩,⟨⟨(R u76 Z187 76),Z2736,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z960 u17 17),Z3300,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1537,Z3845,Z1537,Z1537⟩,(R u41 Z2118 41)⟩,⟨⟨Z316,Z2874,Z316,Z316⟩,⟨Z1105,Z3394,Z1105,Z1105⟩,Z1647,(R u76 Z2264 76)⟩,⟨⟨Z512,(R Z3078 u52 52),Z512,Z512⟩,⟨Z1239,Z3559,Z1239,Z1239⟩,Z1848,Z2392⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u116 (R u113 Z2603 113) 116),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z768,Z3235,Z768,Z768⟩,⟨Z1431,Z3732,Z1431,Z1431⟩,Z2012⟩,⟨⟨(R u65 Z227 65),Z2787,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1003,Z3316,Z1003,Z1003⟩,⟨Z1559,Z3864,Z1559,Z1559⟩,(R u105 Z2150 105)⟩,⟨⟨Z335,Z2964,Z335,Z335⟩,⟨(R Z1143 u118 118),Z3441,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1730,(R u41 Z2294 41)⟩,⟨⟨(R u76 Z593 76),Z3108,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u25 Z1261 25),Z3591,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1879,Z2415⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u116 Z2666 116),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z896,Z3262,Z896,Z896⟩,⟨(R u25 Z1464 25),Z3764,(R u25 Z1464 25),(R u25 Z1464 25)⟩,Z2059⟩,⟨⟨(R Z268 u14 14),Z2807,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1036,Z3333,Z1036,Z1036⟩,⟨Z1583,Z3881,Z1583,Z1583⟩,(R u105 Z2197 105)⟩,⟨⟨(R u16 Z364 16),Z3004,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1169 u24 24),Z3496,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1762 u97 97),Z2332⟩,⟨⟨Z632,Z3145,Z632,Z632⟩,⟨Z1314,Z3632,Z1314,Z1314⟩,Z1913,Z2435⟩⟩,⟨⟨⟨(R Z162 u12 12),(R u49 Z2686 49),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z928,Z3278,Z928,Z928⟩,⟨Z1502,Z3791,Z1502,Z1502⟩,Z2075⟩,⟨⟨(R u78 Z291 78),Z2833,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1072,Z3355,Z1072,Z1072⟩,⟨Z1604,Z3911,Z1604,Z1604⟩,Z2235⟩,⟨⟨Z459,Z3035,Z459,Z459⟩,⟨Z1196,Z3525,Z1196,Z1196⟩,Z1800,(R u78 Z2370 78)⟩,⟨⟨(R Z670 u73 73),Z3175,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u25 Z1352 25),Z3663,(R u25 Z1352 25),(R u25 Z1352 25)⟩,(R Z1946 u40 40),(R Z2485 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R u113 Z2556 113),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u16 Z733 16),Z3223,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1405,Z3703,Z1405,Z1405⟩,Z1995⟩,⟨⟨(R u1 Z199 1),Z2743,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z969,Z3304,Z969,Z969⟩,⟨Z1541,Z3850,Z1541,Z1541⟩,(R u41 Z2122 41)⟩,⟨⟨Z320,(R u116 Z2884 116),Z320,Z320⟩,⟨Z1115,Z3412,Z1115,Z1115⟩,(R Z1655 u80 80),(R u76 Z2268 76)⟩,⟨⟨(R (R Z535 u9 9) u12 12),Z3085,(R (R Z535 u9 9) u12 12),(R (R Z535 u9 9) u12 12)⟩,⟨Z1243,Z3566,Z1243,Z1243⟩,(R u116 Z1854 116),Z2399⟩⟩,⟨⟨⟨Z88,(R u113 Z2613 113),Z88,Z88⟩,⟨(R Z772 u80 80),Z3241,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u76 Z1436 76),Z3739,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2017⟩,⟨⟨(R u65 Z237 65),Z2792,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3320,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,⟨Z1563,Z3869,Z1563,Z1563⟩,Z2169⟩,⟨⟨Z342,Z2983,Z342,Z342⟩,⟨(R Z1147 u118 118),Z3449,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z1736 u33 33),(R u105 Z2307 105)⟩,⟨⟨(R u76 Z600 76),Z3115,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u89 Z1277 89),Z3601,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1886,Z2422⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u116 Z2670 116),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z900,Z3266,Z900,Z900⟩,⟨(R u89 Z1474 89),Z3771,(R u89 Z1474 89),(R u89 Z1474 89)⟩,Z2063⟩,⟨⟨Z276,Z2818,Z276,Z276⟩,⟨Z1046,Z3337,Z1046,Z1046⟩,⟨Z1587,Z3885,Z1587,Z1587⟩,(R u105 Z2207 105)⟩,⟨⟨Z385,Z3008,Z385,Z385⟩,⟨(R Z1173 u24 24),Z3505,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1771,Z2343⟩,⟨⟨(R (R Z640 u9 9) u14 14),(R Z3152 u121 121),(R (R Z640 u9 9) u14 14),(R (R Z640 u9 9) u14 14)⟩,⟨(R u89 Z1318 89),Z3641,(R u89 Z1318 89),(R u89 Z1318 89)⟩,Z1924,(R Z2456 u40 40)⟩⟩,⟨⟨⟨Z173,(R u49 Z2694 49),Z173,Z173⟩,⟨(R Z934 u81 81),Z3282,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1513,Z3806,Z1513,Z1513⟩,Z2080⟩,⟨⟨Z300,Z2838,Z300,Z300⟩,⟨Z1083,Z3368,Z1083,Z1083⟩,(R u16 Z1609 16),(R Z2246 u12 12)⟩,⟨⟨(R (R (R Z482 u9 9) u12 12) u14 14),(R Z3046 u121 121),(R (R (R Z482 u9 9) u12 12) u14 14),(R (R (R Z482 u9 9) u12 12) u14 14)⟩,⟨Z1200,Z3531,Z1200,Z1200⟩,(R Z1817 u97 97),(R u78 Z2374 78)⟩,⟨⟨(R u78 Z705 78),Z3179,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1366,Z3670,Z1366,Z1366⟩,Z1955,(R u49 Z2491 49)⟩⟩⟩,⟨⟨⟨⟨Z61,(R u49 Z2586 49),Z61,Z61⟩,⟨Z750,Z3227,Z750,Z750⟩,⟨(R Z1415 u12 12),Z3708,(R Z1415 u12 12),(R Z1415 u12 12)⟩,(R Z2000 u40 40)⟩,⟨⟨(R u1 Z207 1),Z2747,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z984 u81 81),Z3308,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u78 Z1545 78),Z3856,(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u41 Z2127 41)⟩,⟨⟨Z326,Z2946,Z326,Z326⟩,⟨(R Z1119 u24 24),Z3418,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1712,(R u41 Z2277 41)⟩,⟨⟨(R u76 Z544 76),Z3090,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1247,Z3575,Z1247,Z1247⟩,(R u116 Z1860 116),Z2404⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2617 113),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u16 Z785 16),Z3249,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u76 Z1440 76),Z3755,(R u76 Z1440 76),(R u76 Z1440 76)⟩,Z2024⟩,⟨⟨Z247,Z2796,Z247,Z247⟩,⟨Z1021,Z3324,Z1021,Z1021⟩,⟨Z1570,Z3873,Z1570,Z1570⟩,(R u41 Z2173 41)⟩,⟨⟨Z346,Z2989,Z346,Z346⟩,⟨Z1161,Z3471,Z1161,Z1161⟩,Z1751,(R u105 Z2314 105)⟩,⟨⟨(R u76 Z607 76),(R Z3130 u57 57),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u25 Z1290 25),Z3613,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1899,Z2426⟩⟩,⟨⟨⟨Z141,(R u116 Z2674 116),Z141,Z141⟩,⟨(R Z908 u17 17),Z3270,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u89 Z1484 89),Z3776,(R u89 Z1484 89),(R u89 Z1484 89)⟩,Z2067⟩,⟨⟨Z283,Z2822,Z283,Z283⟩,⟨Z1056,Z3341,Z1056,Z1056⟩,⟨Z1594,Z3901,Z1594,Z1594⟩,(R u105 Z2211 105)⟩,⟨⟨Z392,Z3018,Z392,Z392⟩,⟨Z1180,Z3510,Z1180,Z1180⟩,Z1782,(R u78 Z2359 78)⟩,⟨⟨(R u78 Z647 78),(R Z3157 u121 121),(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u89 Z1322 89),Z3649,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1932,Z2467⟩⟩,⟨⟨⟨Z177,Z2705,Z177,Z177⟩,⟨Z943,Z3292,Z943,Z943⟩,⟨(R Z1523 u14 14),Z3827,(R Z1523 u14 14),(R Z1523 u14 14)⟩,(R u41 Z2086 41)⟩,⟨⟨Z305,(R (R Z2862 u24 24) u52 52),Z305,Z305⟩,⟨(R Z1093 u81 81),Z3376,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R Z1628 u24 24),(R u76 Z2256 76)⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z3055,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1231,Z3538,Z1231,Z1231⟩,Z1827,Z2384⟩,⟨⟨(R u78 Z715 78),Z3184,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u89 Z1371 89),Z3675,(R u89 Z1371 89),(R u89 Z1371 89)⟩,Z1972,(R u113 Z2507 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700469 ok700469)

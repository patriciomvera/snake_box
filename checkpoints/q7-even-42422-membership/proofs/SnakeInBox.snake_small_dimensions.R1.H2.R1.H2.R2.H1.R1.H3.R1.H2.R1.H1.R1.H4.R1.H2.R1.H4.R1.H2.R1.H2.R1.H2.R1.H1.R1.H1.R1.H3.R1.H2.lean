import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s680450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099733975230) (lf 57349) (lf 57349)) (lf 10478164980977407000588) (lf 7084382990303170461848) (lf 51133398229021)) (node (node (lf 110512261111943) (lf 3408145) (lf 110512261111943) (lf 110512261111943)) (lf 1026919682362613892) (lf 12953526449) (lf 876647)) (node (node (lf 112710479093893) (lf 3473717) (lf 112710479093893) (lf 112710479093893)) (lf 90671650296583557193433100) (lf 121509793849541) (lf 68726792429645)) (node (node (lf 46731190509573) (lf 3359079) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607913) (lf 102762974726248130400518164) (lf 69826975162423))) (node (node (node (lf 4630814725) (lf 141304359002337) (lf 4630814725) (lf 4630814725)) (lf 12819095703) (lf 68723839311931) (lf 123709890863261)) (node (node (lf 1812045835) (lf 3473689) (lf 1812045835) (lf 1812045835)) (lf 127005875364007) (lf 1026937276696404100) (lf 16443547813)) (node (node (lf 43433863536651) (lf 3547567) (lf 43433863536651) (lf 43433863536651)) (lf 91276186993368266130636814) (lf 131406606491851) (lf 61029808201775)) (node (node (lf 30238247673863) (lf 3309941) (lf 30238247673863) (lf 30238247673863)) (lf 4094107701) (lf 7986733143) (lf 140753999134904))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 15100780689) (lf 35738356211759) (lf 69825364451407)) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 92919941079177) (lf 1646665) (lf 62129454243913)) (node (node (lf 113810124955787) (lf 3162451) (lf 113810124955787) (lf 113810124955787)) (lf 26941189365777) (lf 6510207049) (lf 131407143362735)) (node (node (lf 48929945329673) (lf 3391869) (lf 48929945329673) (lf 48929945329673)) (lf 3825655847) (lf 48934106505241) (lf 139654890217706))) (node (node (node (lf 40134925950983) (lf 3490053) (lf 40134925950983) (lf 40134925950983)) (lf 55528894308389) (lf 140200551866543) (lf 122609976598687)) (node (node (lf 81000833945388945089052676) (lf 3260715) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 10994736881380184383498) (lf 1663051) (lf 16846282987)) (node (node (lf 10035244958226898321416) (lf 3293535) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 97318524526761) (lf 12396716463577138528272) (lf 17181843632)) (node (node (lf 50031738724379) (lf 1409068) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 14564368537) (lf 1153060609606975708)))) (node (node (node (node (lf 1106053) (lf 70927023841393) (lf 1106053) (lf 1106053)) (lf 990878240020267148) (lf 8254890043) (lf 68725987057741)) (node (node (lf 110511187370117) (lf 3522833) (lf 110511187370117) (lf 110511187370117)) (lf 25841275035655) (lf 55530236715013) (lf 1925351)) (node (node (lf 7527046286980775231620) (lf 3506487) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 97318390292645) (lf 120960038027460) (lf 1957999)) (node (node (lf 10182981059645284720644) (lf 3457387) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 8855301943827497320616) (lf 14564368533) (lf 1684411688424226870))) (node (node (node (lf 11074084997) (lf 141304358904033) (lf 11074084997) (lf 11074084997)) (lf 10671595673) (lf 35738221977629) (lf 139103053717661)) (node (node (lf 5033287691) (lf 3244315) (lf 5033287691) (lf 5033287691)) (lf 1035927981531652230) (lf 12027736550504854511622) (lf 7986815079)) (node (node (lf 43433863667727) (lf 3342663) (lf 43433863667727) (lf 43433863667727)) (lf 105015240155307) (lf 122609439662223) (lf 132507192090799)) (node (node (lf 10256777044238889312262) (lf 3277175) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 3557072917) (lf 103367511432038939215052822) (lf 140753864687800))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 15101075609) (lf 69823350956079) (lf 69825364418591)) (node (node (lf 24740957888523) (lf 3260709) (lf 24740957888523) (lf 24740957888523)) (lf 101716705222793) (lf 5973286921) (lf 62129454227497)) (node (node (lf 113811198828687) (lf 3293523) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 6510206993) (lf 1974385)) (node (node (lf 10330573028832560988180) (lf 3539325) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 7986405399) (lf 53332287234073) (lf 2072701))) (node (node (node (lf 40133852209157) (lf 3358983) (lf 40133852209157) (lf 40133852209157)) (lf 10773348927599370608644) (lf 7084410014100092207262) (lf 1843297)) (node (node (lf 95117487743115) (lf 3457325) (lf 95117487743115) (lf 95117487743115)) (lf 129204361732267) (lf 129206509478091) (lf 16846250155)) (node (node (lf 11879456911) (lf 3440993) (lf 11879456911) (lf 11879456911)) (lf 106114751783081) (lf 745557) (lf 68727329169461)) (node (node (lf 10404368998033204142090) (lf 1671244) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 35737953542185) (lf 14564270233) (lf 70927023726687)))) (node (node (node (node (lf 1089541) (lf 70927023743041) (lf 1089541) (lf 1089541)) (lf 52228882915343) (lf 8254873627) (lf 68725718556701)) (node (node (lf 110512261177481) (lf 3277077) (lf 110512261177481) (lf 110512261177481)) (lf 30239724199943) (lf 125907840344261) (lf 7047258181)) (node (node (lf 17043571204103) (lf 3178813) (lf 17043571204103) (lf 17043571204103)) (lf 96768634470564) (lf 120960037978252) (lf 62129856897071)) (node (node (lf 810733705035423876) (lf 3441009) (lf 810733705035423876) (lf 810733705035423876)) (lf 483381) (lf 14295802005) (lf 16577781975))) (node (node (node (lf 13221798021) (lf 141304224686305) (lf 13221798021) (lf 13221798021)) (lf 12953313433) (lf 68723839311901) (lf 1826911)) (node (node (lf 9597722763) (lf 3375389) (lf 9597722763) (lf 9597722763)) (lf 57728185999399) (lf 127008023060679) (lf 108203214782563847118569510)) (node (node (lf 113809185431691) (lf 3244363) (lf 113809185431691) (lf 113809185431691)) (lf 8781505959783715651750) (lf 999912930287337614) (lf 140203907735759)) (node (node (lf 963870386419851398) (lf 3162491) (lf 963870386419851398) (lf 963870386419851398)) (lf 12416622757) (lf 14967038151) (lf 69827377979451))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (lf 1008911880251736208) (lf 34638307647519) (lf 105785658223678075989245982)) (node (node (lf 24740957921293) (lf 3260711) (lf 24740957921293) (lf 24740957921293)) (lf 828759099802173576) (lf 110514274869385) (lf 13282128667113555558440)) (node (node (lf 7600842271574581174406) (lf 3490135) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416605737) (lf 5167980561) (lf 7584194665)) (node (node (lf 12416393353) (lf 3473791) (lf 12416393353) (lf 12416393353)) (lf 12416639127) (lf 15101272279) (lf 68727329366109))) (node (node (node (lf 40134926016521) (lf 3178761) (lf 40134926016521) (lf 40134926016521)) (lf 99517145063557) (lf 35738356228145) (lf 15101321437)) (node (node (lf 112711552835723) (lf 3162419) (lf 112711552835723) (lf 112711552835723)) (lf 1053937981860438154) (lf 128656686547147) (lf 68726792478797)) (node (node (lf 11879456905) (lf 3539297) (lf 11879456905) (lf 11879456905)) (lf 132503030849681) (lf 1753300) (lf 16980549845)) (node (node (lf 86871888846986) (lf 2064508) (lf 86871888846986) (lf 86871888846986)) (lf 12953526455) (lf 8255168603) (lf 115457138711704186634616894)))) (node (node (node (node (lf 1409392645) (lf 70926889394241) (lf 1409392645) (lf 1409392645)) (lf 10551960982613777399830) (lf 16845889723) (lf 123709890928845)) (node (node (lf 7379454317793767399558) (lf 3293463) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 96218610196615) (lf 125907571875973) (lf 7852564517)) (node (node (lf 43432789811215) (lf 3440961) (lf 43432789811215) (lf 43432789811215)) (lf 96768634421388) (lf 100949364644899552838074382) (lf 69826438324271)) (node (node (lf 1237015) (lf 3539313) (lf 1237015) (lf 1237015)) (lf 1532085) (lf 6376071255) (lf 17248985305))) (node (node (node (lf 2617319431) (lf 17248821441) (lf 2617319431) (lf 2617319431)) (lf 15101075615) (lf 95509714816837451367415836) (lf 53332690001951)) (node (node (lf 13624270987) (lf 3359007) (lf 13624270987) (lf 13624270987)) (lf 89464347826477860678582308) (lf 118211393151111) (lf 16577781959)) (node (node (lf 96217938927759) (lf 3359055) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959233624260750) (lf 5302231113) (lf 140203773485231)) (node (node (lf 48929945346069) (lf 3244411) (lf 48929945346069) (lf 48929945346069)) (lf 16443154581) (lf 9076798002144061472918) (lf 13946297033705294348346))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 29140078370853) (lf 140200686117051) (lf 140202833862863)) (node (node (lf 42333143932933) (lf 3457321) (lf 42333143932933) (lf 42333143932933)) (lf 25841543503883) (lf 110514207752328) (lf 7449960491)) (node (node (lf 26939175854093) (lf 3178845) (lf 26939175854093) (lf 26939175854093)) (lf 62125695672337) (lf 7584096329) (lf 17181843694)) (node (node (lf 32437673631771) (lf 1245208) (lf 32437673631771) (lf 32437673631771)) (lf 16577454263) (lf 123709622493385) (lf 114852565098911132447113276))) (node (node (node (lf 84122371432583) (lf 3326221) (lf 84122371432583) (lf 84122371432583)) (lf 125906229502117) (lf 11806492703664705601584) (lf 17248821469)) (node (node (lf 95118293082253) (lf 3309875) (lf 95118293082253) (lf 95118293082253)) (lf 59926403964965) (lf 7315497029) (lf 62129722662957)) (node (node (lf 29139004497941) (lf 3260771) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766673) (lf 7852499029) (lf 16443416757)) (node (lf 33537051025429) (lf 12416622761) (lf 104576584825608357357895706) (lf 140204578889951))))) (node (node (node (node (node (lf 90117) (lf 9445881521099197104318) (lf 90117) (lf 90117)) (lf 10478164998020038606868) (lf 1531963) (lf 68725718605853)) (node (node (lf 84122371432581) (lf 3440913) (lf 84122371432581) (lf 84122371432581)) (lf 1026919682631049348) (lf 1153027620231119024) (lf 194620672491620)) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (lf 90673421238059478307651620) (lf 112713566560397) (lf 68726792429613)) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (lf 132503030800529) (lf 14832836821) (lf 69826975031351))) (node (node (node (lf 78582687194285503361908741) (lf 17249067249) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 14966579351) (lf 33539064438813) (lf 139103322218653)) (node (node (lf 2885787659) (lf 3522841) (lf 2885787659) (lf 2885787659)) (lf 819750800968704134) (lf 1026937276964839556) (lf 15369543845)) (node (node (lf 25840603750407) (lf 3178821) (lf 25840603750407) (lf 25840603750407)) (lf 91277957943850287122169894) (lf 122609439694991) (lf 69826438094895)) (node (node (lf 30238650327047) (lf 3211639) (lf 30238650327047) (lf 30238650327047)) (lf 3825639461) (lf 6376054807) (lf 1153056760913395896))) (node (node (node (lf 4765048839) (lf 3195139) (lf 4765048839) (lf 4765048839)) (lf 15101075613) (lf 35738356211743) (lf 52232909873183)) (node (node (lf 1155085) (lf 3522847) (lf 1155085) (lf 1155085)) (lf 101716705222823) (lf 5973286983) (lf 62129454243881)) (node (node (lf 113811198697611) (lf 3195219) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688749) (lf 7583948873) (lf 140203773255855)) (node (node (lf 48932092846101) (lf 3416479) (lf 48932092846101) (lf 48932092846101)) (lf 7986421815) (lf 53332287332425) (lf 139654890217658))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 13745036271621) (lf 13745036271621)) (lf 55528088969221) (lf 105015642808479) (lf 140202699514015)) (node (node (lf 81000834017446539126980612) (lf 3309867) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 10994736881380318601226) (lf 12175328513094859710474) (lf 16040943819)) (node (node (lf 9731956877) (lf 3318163) (lf 9731956877) (lf 9731956877)) (lf 106114751783085) (lf 12396716473472877395984) (lf 2007157)) (node (node (lf 50029859659787) (lf 1425454) (lf 50029859659787) (lf 50029859659787)) (lf 35737953558569) (lf 15101272265) (lf 140754468946140)))) (node (node (node (node (lf 1138821) (lf 70927023841377) (lf 1138821) (lf 1138821)) (lf 1302559) (lf 4228341787) (lf 53332555702301)) (node (node (lf 110512261111941) (lf 3178773) (lf 110512261111941) (lf 110512261111941)) (lf 56628003282983) (lf 11953940565910847266820) (lf 15705358564)) (node (node (lf 1171471) (lf 3359035) (lf 1171471) (lf 1171471)) (lf 95119232770189) (lf 990904631520952460) (lf 69826572574827)) (node (node (lf 10182981059645553156100) (lf 3285391) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 8855301943827497320592) (lf 14832804037) (lf 17114783975))) (node (node (node (lf 13221568645) (lf 17249050865) (lf 13221568645) (lf 13221568645)) (lf 10671595665) (lf 68723839311925) (lf 139103053652125)) (node (node (lf 2885902347) (lf 3277083) (lf 2885902347) (lf 2885902347)) (lf 1384489) (lf 118211393167559) (lf 7047274535)) (node (node (lf 81605370723237347941498886) (lf 3424585) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 105015105872015) (lf 131405532684431) (lf 140203907735783)) (node (node (lf 10256777044239291965446) (lf 3309943) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 7852171301) (lf 14967054551) (lf 2056315))) (node (node (node (lf 11208302727) (lf 3260675) (lf 11208302727) (lf 11208302727)) (lf 15101075601) (lf 69823350956063) (lf 69825364353055)) (node (node (lf 42334217674763) (lf 3309861) (lf 42334217674763) (lf 42334217674763)) (lf 828759099802173604) (lf 7047028745) (lf 57731139051561)) (node (node (lf 6420178585566483398790) (lf 3342675) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 35737416622097) (lf 7583948817) (lf 7584211053)) (node (node (lf 10330573028832560988168) (lf 3359103) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 93696104730989123407757334) (lf 12691792317210438565960) (lf 68727732084829))) (node (node (node (lf 40134925950981) (lf 3383707) (lf 40134925950981) (lf 40134925950981)) (lf 99517413531813) (lf 9371810785588751548574) (lf 6510338137)) (node (node (lf 112709673787531) (lf 3359023) (lf 112709673787531) (lf 112709673787531)) (lf 102815948431499) (lf 113813212455051) (lf 1126030764498567338)) (node (node (lf 9731940489) (lf 3473761) (lf 9731940489) (lf 9731940489)) (lf 97318524493969) (lf 745559) (lf 64328208916533)) (node (node (lf 10404369013426366930954) (lf 1687630) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 35737953542169) (lf 6376104027) (lf 70927023726655)))) (node (node (node (node (lf 872488965) (lf 70927023611969) (lf 872488965) (lf 872488965)) (lf 52231030431771) (lf 94905178124558541550600218) (lf 68725718491165)) (node (node (lf 110512261243017) (lf 3293461) (lf 110512261243017) (lf 110512261243017)) (lf 56628003266567) (lf 112713432342661) (lf 7047258149)) (node (node (lf 25839664226311) (lf 3350935) (lf 25839664226311) (lf 25839664226311)) (lf 792728653582860428) (lf 1695823) (lf 69826572574799)) (node (node (lf 954848893111279748) (lf 3457393) (lf 954848893111279748) (lf 954848893111279748)) (lf 483383) (lf 16443416725) (lf 16577650871))) (node (node (node (lf 7231862348606289805445) (lf 141304224555201) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15100797081) (lf 33538661785629) (lf 69825498701915)) (node (node (lf 11476770955) (lf 3391773) (lf 11476770955) (lf 11476770955)) (lf 57727112241161) (lf 118210990497927) (lf 16577847527)) (node (node (lf 87420906365063) (lf 3293515) (lf 87420906365063) (lf 87420906365063)) (lf 8781442908838841073806) (lf 1071970524325265550) (lf 140203907735727)) (node (node (lf 1253401) (lf 3187075) (lf 1253401) (lf 1253401)) (lf 12416622741) (lf 16577716439) (lf 68727732002875))) (node (node (node (lf 13355901063) (lf 3326211) (lf 13355901063) (lf 13355901063)) (lf 1008911880251703440) (lf 69823216672815) (lf 123710025162959)) (node (node (lf 42333143965709) (lf 3326247) (lf 42333143965709) (lf 42333143965709)) (lf 828759099802157192) (lf 119310502109321) (lf 1925227)) (node (node (lf 7600842271574514024582) (lf 3211609) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 26941055115281) (lf 7584096333) (lf 7584194609)) (node (node (lf 7969822186296669536392) (lf 3506559) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16577405111) (lf 14564384969) (lf 114852675792889672658419772))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 40134926082057) (lf 40134926082057)) (lf 125906229469349) (lf 11806208975238779568176) (lf 15101321433)) (node (node (lf 86321394720901) (lf 3195187) (lf 86321394720901) (lf 86321394720901)) (lf 1053944578930204810) (lf 128656552321162) (lf 68726792478765)) (node (node (lf 792713258540826760) (lf 3162467) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751766697) (lf 1744981) (lf 16980549813)) (node (node (lf 102265185861787) (lf 2080894) (lf 102265185861787) (lf 102265185861787)) (lf 12416639145) (lf 6376087579) (lf 115457138711704186097745982)))) (node (node (node (node (lf 2483134469) (lf 70926084087873) (lf 2483134469) (lf 2483134469)) (lf 10551960982613777399822) (lf 16845856939) (lf 139103322218709)) (node (node (lf 7379454317793767399556) (lf 3326231) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 127005338443943) (lf 125908377247941) (lf 6778560549)) (node (node (lf 43433863553039) (lf 3473729) (lf 43433863553039) (lf 43433863553039)) (lf 1433647) (lf 122609439695047) (lf 61030076637231)) (node (node (lf 17044108140551) (lf 3178869) (lf 17044108140551) (lf 17044108140551)) (lf 1532087) (lf 7986683991) (lf 17248985273))) (node (node (node (lf 1543626759) (lf 141303419248833) (lf 1543626759) (lf 1543626759)) (lf 10537345169) (lf 1564735) (lf 69825498701903)) (node (node (lf 11476885643) (lf 3408159) (lf 11476885643) (lf 11476885643)) (lf 89464347790445215167578120) (lf 127007486173319) (lf 16577781927)) (node (node (lf 113810124972175) (lf 3178833) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 6510207053) (lf 131407411798191)) (node (node (lf 31337759301641) (lf 3277179) (lf 31337759301641) (lf 31337759301641)) (lf 1098979476296204436) (lf 1777753) (lf 13946306040904549089338))) (node (node (node (lf 13745036271623) (lf 3424517) (lf 13745036271623) (lf 13745036271623)) (lf 24741763391493) (lf 106115691372719) (lf 123710025097375)) (node (node (lf 42334217674757) (lf 3522857) (lf 42334217674757) (lf 42334217674757)) (lf 58827026571307) (lf 972888033719779464) (lf 8255266859)) (node (node (lf 1140973581) (lf 3342685) (lf 1140973581) (lf 1140973581)) (lf 35737416572945) (lf 6510157841) (lf 16175186096)) (node (node (lf 50029859676187) (lf 1277980) (lf 50029859676187) (lf 50029859676187)) (lf 12282290327) (lf 15101272277) (lf 114852675792886373586534460))) (node (node (node (lf 92918464454791) (lf 3293455) (lf 92918464454791) (lf 92918464454791)) (lf 125905692565637) (lf 11806492703664705568816) (lf 1153045214564942040)) (node (node (lf 112710479126669) (lf 3326259) (lf 112710479126669) (lf 112710479126669)) (lf 33538124898317) (lf 7315628109) (lf 68727060930637)) (node (node (lf 46731190542357) (lf 3309923) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 6241820693) (lf 139104664461493)) (node (lf 51129237069837) (lf 12953526441) (lf 1810525) (lf 140204310388959))))) (node (node (node (node (node (lf 90119) (lf 9445881518900173848766) (lf 90119) (lf 90119)) (lf 10478164998020038606860) (lf 4094124075) (lf 68725987057749)) (node (node (lf 92918464454789) (lf 3457297) (lf 92918464454789) (lf 92918464454789)) (lf 1368103) (lf 1613893) (lf 1892581)) (node (node (lf 112711552966797) (lf 3424567) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307651596) (lf 121509793849485) (lf 59930162339885)) (node (node (lf 10182836931263069331460) (lf 3309929) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 132504104607889) (lf 14564368581) (lf 65427854778423))) (node (node (node (lf 9463472261) (lf 17249067233) (lf 9463472261) (lf 9463472261)) (lf 14966841503) (lf 68723570860077) (lf 139103053717709)) (node (node (lf 1812062219) (lf 3162395) (lf 1812062219) (lf 1812062219)) (lf 1035927981531660455) (lf 1630279) (lf 134155788124324)) (node (node (lf 43432789794823) (lf 3227973) (lf 43432789794823) (lf 43432789794823)) (lf 91277957943850287122169870) (lf 131405532717199) (lf 140203907735787)) (node (node (lf 47830836371463) (lf 3228023) (lf 47830836371463) (lf 47830836371463)) (lf 3825639445) (lf 7986667591) (lf 135256306548920))) (node (node (node (lf 79187223900077411688054791) (lf 3219847) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 12953264273) (lf 69823350956087) (lf 69825364451359)) (node (node (lf 15944059559947) (lf 3178789) (lf 15944059559947) (lf 15944059559947)) (lf 97318121824393) (lf 7047028807) (lf 57731273269289)) (node (node (lf 113810124955783) (lf 3227987) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622121) (lf 5302198289) (lf 9372026984762366017710)) (node (node (lf 10330428896601853558792) (lf 3473789) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3691307031) (lf 53332287332377) (lf 138555311341754))) (node (node (node (lf 22541129293829) (lf 3522821) (lf 22541129293829) (lf 22541129293829)) (lf 29140078338053) (lf 140200551833775) (lf 1144037465621446814)) (node (node (lf 81000834017453136196747268) (lf 3326251) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 102816082665643) (lf 12175328519691929477130) (lf 16040943787)) (node (node (lf 97316511015053) (lf 3375457) (lf 97316511015053) (lf 97316511015053)) (lf 97318524526737) (lf 12396716473472743178256) (lf 68727329300565)) (node (node (lf 50031738740763) (lf 1572928) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 123709622395033) (lf 140754468896988)))) (node (node (node (node (lf 1138823) (lf 70927023841345) (lf 1138823) (lf 1138823)) (lf 17044242358287) (lf 3959775259) (lf 68725987057693)) (node (node (lf 92919001391241) (lf 3195157) (lf 92919001391241) (lf 92919001391241)) (lf 56628540153895) (lf 11953940565911115702276) (lf 1876069)) (node (node (lf 17043571204107) (lf 3391803) (lf 17043571204107) (lf 17043571204107)) (lf 97318390243469) (lf 112713499443340) (lf 62129856929839)) (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497287824) (lf 16443482325) (lf 17114783959))) (node (node (node (lf 11074117765) (lf 17249050849) (lf 11074117765) (lf 11074117765)) (lf 15100797085) (lf 35738221912093) (lf 1135030266232471708)) (node (node (lf 5033385995) (lf 3293467) (lf 5033385995) (lf 5033385995)) (lf 22542605918217) (lf 127007486189767) (lf 7986864231)) (node (node (lf 87420906365067) (lf 3162443) (lf 87420906365067) (lf 87420906365067)) (lf 131403384938639) (lf 131406606491791) (lf 132507192058063)) (node (node (lf 819742003801809030) (lf 3342711) (lf 819742003801809030) (lf 819742003801809030)) (lf 7852171285) (lf 14564384967) (lf 69827377979499))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (lf 864778000343957648) (lf 34638576082975) (lf 105785658228184424664186958)) (node (node (lf 15944059559941) (lf 3326245) (lf 15944059559941) (lf 15944059559941)) (lf 792726454291169416) (lf 99135754527523827993837576) (lf 62129453998121)) (node (node (lf 7600770206283894702214) (lf 3391829) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 62126769446959) (lf 6510190665) (lf 7584211049)) (node (node (lf 10330573028832560971784) (lf 3383707) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12819308727) (lf 12691760790363645214744) (lf 68727732019293))) (node (node (node (lf 22541666230281) (lf 3457287) (lf 22541666230281) (lf 22541666230281)) (lf 95119098552453) (lf 9371810785588483047582) (lf 6510321753)) (node (node (lf 95118293049483) (lf 3457327) (lf 95118293049483) (lf 95118293049483)) (lf 129204227498123) (lf 129206375243915) (lf 68727060930667)) (node (node (lf 97316510998665) (lf 3490145) (lf 97316510998665) (lf 97316510998665)) (lf 132503030849705) (lf 185823505596500) (lf 1675403389523623988)) (node (node (lf 10404369013426501148682) (lf 1835104) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 31339638497305) (lf 8255152219) (lf 69827243663455)))) (node (node (node (node (lf 1409359877) (lf 70926889525345) (lf 1409359877) (lf 1409359877)) (lf 52228882882575) (lf 12819325099) (lf 105181121531399715726983244)) (node (node (lf 6198790635083801870468) (lf 3211543) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10847144912192706764806) (lf 125908377215173) (lf 7852630117)) (node (node (lf 43431850270727) (lf 3375425) (lf 43431850270727) (lf 43431850270727)) (lf 96768634470540) (lf 5302181903) (lf 69826572574767)) (node (node (lf 954862087519273109) (lf 3482023) (lf 954862087519273109) (lf 954862087519273109)) (lf 168229171806260) (lf 9003002018649834291348) (lf 140204310323415))) (node (node (node (lf 1105927) (lf 17248952545) (lf 1105927) (lf 1105927)) (lf 12953313425) (lf 68723570810925) (lf 53332690034719)) (node (node (lf 13624254603) (lf 3473693) (lf 13624254603) (lf 13624254603)) (lf 57727112224777) (lf 127007083520135) (lf 16040911047)) (node (node (lf 96216999387271) (lf 3342667) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715651726) (lf 1071978770998050958) (lf 132507191861423)) (node (node (lf 13745439023113) (lf 3195259) (lf 13745439023113) (lf 13745439023113)) (lf 16443187381) (lf 16577650887) (lf 69827243630683))) (node (node (node (lf 13356032135) (lf 3350935) (lf 13356032135) (lf 13356032135)) (lf 1008911880117485712) (lf 69823216607263) (lf 140202833862871)) (node (node (lf 42334217707533) (lf 3408169) (lf 42334217707533) (lf 42334217707533)) (lf 1400875) (lf 118760746303684) (lf 8255283307)) (node (node (lf 1187857) (lf 3342681) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 6510190609) (lf 111225898279995991999184944)) (node (node (lf 1269787) (lf 3539327) (lf 1269787) (lf 1269787)) (lf 12819292327) (lf 119311441666201) (lf 114852675792889672658288700))) (node (node (node (lf 79791760605864921497911300) (lf 3244301) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 125905424130181) (lf 96718788228421268288241712) (lf 17248821471)) (node (node (lf 95117487743109) (lf 3227955) (lf 95117487743109) (lf 95117487743109)) (lf 1053944579064422538) (lf 128656686538890) (lf 59930564993069)) (node (node (lf 1220629) (lf 3195235) (lf 1220629) (lf 1220629)) (lf 97318390276241) (lf 7852466261) (lf 16443547861)) (node (lf 1286173) (lf 12416639129) (lf 6107521051) (lf 115457138711701987074490430)))) (node (node (node (node (lf 4630618117) (lf 17249067261) (lf 4630618117) (lf 4630618117)) (lf 10551960982613777367054) (lf 1126004372998013082) (lf 123709890928797)) (node (node (lf 1138699) (lf 3375385) (lf 1138699) (lf 1138699)) (lf 100616656707719) (lf 117111747289221) (lf 107598678076773038304034852)) (node (node (lf 25840603750411) (lf 3506497) (lf 25840603750411) (lf 25840603750411)) (lf 61026049810471) (lf 131405532717255) (lf 69826438291535)) (node (node (lf 30238650343447) (lf 3228021) (lf 30238650343447) (lf 30238650343447)) (lf 12483739828) (lf 5973401623) (lf 17248755897))) (node (node (node (lf 2617368583) (lf 9482770506746634698944) (lf 2617368583) (lf 2617368583)) (lf 15100780697) (lf 35738356244511) (lf 53332689936415)) (node (node (lf 13624369291) (lf 3440927) (lf 13624369291) (lf 13624369291)) (lf 89464347826477860678582280) (lf 1035945575462789254) (lf 15503777959)) (node (node (lf 113811198713999) (lf 3211601) (lf 113811198713999) (lf 113811198713999)) (lf 26941189365801) (lf 7583948877) (lf 140203773452495)) (node (node (lf 48929945346057) (lf 3309947) (lf 48929945346057) (lf 48929945346057)) (lf 1499191) (lf 53332287348809) (lf 140204713140459))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 22541129293831) (lf 22541129293831)) (lf 55528357437477) (lf 140200686117039) (lf 140202833862815)) (node (node (lf 42334217805837) (lf 3195179) (lf 42334217805837) (lf 42334217805837)) (lf 58827831877675) (lf 118760746303624) (lf 7181262891)) (node (node (lf 1140957193) (lf 3211615) (lf 1140957193) (lf 1140957193)) (lf 62126769446953) (lf 7583899665) (lf 140753663541424)) (node (node (lf 32437539397643) (lf 1294366) (lf 32437539397643) (lf 32437539397643)) (lf 16577388711) (lf 123709622493337) (lf 139105067245789))) (node (node (node (lf 110510650499207) (lf 3326223) (lf 110510650499207) (lf 110510650499207)) (lf 810742502202318980) (lf 11806492703664571351088) (lf 843877)) (node (node (lf 112711552868493) (lf 3391797) (lf 112711552868493) (lf 112711552868493)) (lf 59927477723179) (lf 7315496973) (lf 68727060930605)) (node (node (lf 46732801155093) (lf 3342691) (lf 46732801155093) (lf 46732801155093)) (lf 132503030833297) (lf 7852433477) (lf 1135041811574325428)) (node (lf 51131384569883) (lf 12953526425) (lf 68725987057755) (lf 9445881521099734106334))))) (node (node (node (node (node (lf 141837671120900) (lf 2105473) (lf 141837671120900) (lf 141837671120900)) (lf 10478164998020038557708) (lf 4094124059) (lf 53332555767837)) (node (node (lf 110510650499205) (lf 3490065) (lf 110510650499205) (lf 110510650499205)) (lf 30239724216359) (lf 42336097181701) (lf 1925349)) (node (node (lf 6346382602072256233604) (lf 3473719) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 90673421238059478307602444) (lf 121509793800333) (lf 68726792233005)) (node (node (lf 10182981046451145187332) (lf 3391851) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 7084346957107568115856) (lf 16443449557) (lf 1684415537855905878))) (node (node (node (lf 10000343173) (lf 17249067201) (lf 10000343173) (lf 10000343173)) (lf 8191210140077751713934) (lf 68723570860061) (lf 121510330736797)) (node (node (lf 2885804043) (lf 3195163) (lf 2885804043) (lf 2885804043)) (lf 1035927981128999046) (lf 47833655336967) (lf 1892455)) (node (node (lf 43433863536647) (lf 3293511) (lf 43433863536647) (lf 43433863536647)) (lf 91277957943850287122137102) (lf 131406606491847) (lf 132507192090831)) (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (lf 4094074901) (lf 7986667543) (lf 140753998905528))) (node (node (node (lf 9597689991) (lf 3227907) (lf 9597689991) (lf 9597689991)) (lf 15100747921) (lf 35738356146207) (lf 52232641437727)) (node (node (lf 42332338626571) (lf 3227941) (lf 42332338626571) (lf 42332338626571)) (lf 101716705222821) (lf 7047159881) (lf 62129454227529)) (node (node (lf 113811198697607) (lf 3277139) (lf 113811198697607) (lf 113811198697607)) (lf 26941189333009) (lf 7584096335) (lf 9372022478413690945710)) (node (node (lf 10330573011789929414664) (lf 3506557) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 7986405415) (lf 48933972287513) (lf 139654822969530))) (node (node (node (lf 22541666164741) (lf 3547567) (lf 22541666164741) (lf 22541666164741)) (lf 10773348927599102173188) (lf 140200551768223) (lf 1144036915261587614)) (node (node (lf 86321394720907) (lf 3391789) (lf 86321394720907) (lf 86321394720907)) (lf 96218878664843) (lf 12175328519692063694858) (lf 16846250187)) (node (node (lf 9731956873) (lf 3408225) (lf 9731956873) (lf 9731956873)) (lf 132503030849709) (lf 712789) (lf 68727329300533)) (node (node (lf 10404224882845128286218) (lf 1638472) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 31339772715033) (lf 15101272217) (lf 2089087)))) (node (node (node (node (lf 9262121092) (lf 70927023743073) (lf 9262121092) (lf 9262121092)) (lf 52228882915351) (lf 8254873643) (lf 51132995575837)) (node (node (lf 110511187435657) (lf 3227925) (lf 110511187435657) (lf 110511187435657)) (lf 56627600613383) (lf 117111747322053) (lf 7852597349)) (node (node (lf 25839664226315) (lf 3506491) (lf 25839664226315) (lf 25839664226315)) (lf 792728653582860428) (lf 120960038027404) (lf 69826572574823)) (node (node (lf 117108525670533) (lf 3408241) (lf 117108525670533) (lf 117108525670533)) (lf 450613) (lf 16443416773) (lf 17114783927))) (node (node (node (lf 13221601413) (lf 17249050817) (lf 13221601413) (lf 13221601413)) (lf 10671562897) (lf 68723839311917) (lf 1135028616360984732)) (node (node (lf 5033517067) (lf 3326235) (lf 5033517067) (lf 5033517067)) (lf 57727112241189) (lf 113812943986823) (lf 7986798631)) (node (node (lf 96216999387275) (lf 3195211) (lf 96216999387275) (lf 96216999387275)) (lf 7010555477762724118670) (lf 1071978770998051014) (lf 132507192058031)) (node (node (lf 963870386419859607) (lf 3449251) (lf 963870386419859607) (lf 963870386419859607)) (lf 93091568025198314593222676) (lf 16577667287) (lf 69827377979483))) (node (node (node (lf 13355835527) (lf 3293443) (lf 13355835527) (lf 13355835527)) (lf 1008911880251736216) (lf 69823216705583) (lf 105784551419033653416149022)) (node (node (lf 42332338626565) (lf 3211559) (lf 42332338626565) (lf 42332338626565)) (lf 828755251310133384) (lf 119310502125765) (lf 13282160193960349040712)) (node (node (lf 7600842271574581174410) (lf 3424597) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62125695688721) (lf 7583932489) (lf 7584210993)) (node (node (lf 12416393367) (lf 3408255) (lf 12416393367) (lf 12416393367)) (lf 12416639143) (lf 123709622509769) (lf 68727731888189))) (node (node (node (lf 40133852274697) (lf 3490055) (lf 40133852274697) (lf 40133852274697)) (lf 125905692598437) (lf 1581121) (lf 12987084341976450695256)) (node (node (lf 112710479093899) (lf 3522863) (lf 112710479093899) (lf 112710479093899)) (lf 129204361715851) (lf 129206509461643) (lf 62129722712109)) (node (node (lf 11879456909) (lf 3514795) (lf 11879456909) (lf 11879456909)) (lf 132504104607919) (lf 1761493) (lf 16980549861)) (node (node (lf 87421711769739) (lf 1966192) (lf 87421711769739) (lf 87421711769739)) (lf 35737953443865) (lf 6241869851) (lf 115457138711704186634747966)))) (node (node (node (node (lf 2483101701) (lf 70926889525313) (lf 2483101701) (lf 2483101701)) (lf 10551816850382935736334) (lf 12819325083) (lf 105181121517887267174711324)) (node (node (lf 7379382255801213173892) (lf 3277079) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10847144912193109417990) (lf 117111478853765) (lf 7852564549)) (node (node (lf 25840603766799) (lf 3408193) (lf 25840603766799) (lf 25840603766799)) (lf 95119165653132) (lf 6375989263) (lf 62129856700463)) (node (node (lf 954862087519248516) (lf 3506545) (lf 954862087519248516) (lf 954862087519248516)) (lf 1499317) (lf 1761367) (lf 1144050110474928310))) (node (node (node (lf 1543577607) (lf 17248952513) (lf 1543577607) (lf 1543577607)) (lf 15100797073) (lf 68723570745373) (lf 69825498701911)) (node (node (lf 11476787339) (lf 3490077) (lf 11476787339) (lf 11476787339)) (lf 89462576903014139050622984) (lf 127008023109831) (lf 16040911015)) (node (node (lf 113809185431687) (lf 3391821) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 1071978770998018190) (lf 140203773485263)) (node (node (lf 31337759301653) (lf 3219847) (lf 31337759301653) (lf 31337759301653)) (lf 16443154597) (lf 16577650839) (lf 69827243499579))) (node (node (node (lf 7305658333200028598407) (lf 3391749) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1351717) (lf 106115691405487) (lf 123710025162911)) (node (node (lf 24740957888517) (lf 3424553) (lf 24740957888517) (lf 24740957888517)) (lf 32438747504683) (lf 972888033719779464) (lf 7315742763)) (node (node (lf 9346855575561) (lf 3391835) (lf 9346855575561) (lf 9346855575561)) (lf 62126769446957) (lf 7583932433) (lf 141303419363505)) (node (node (lf 17044376608779) (lf 1179664) (lf 17044376608779) (lf 17044376608779)) (lf 12819292311) (lf 14564384921) (lf 114852675792889672121417788))) (node (node (node (lf 79791760605869319544422404) (lf 3293453) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 99517413499013) (lf 11806492703664705601592) (lf 15101305049)) (node (node (lf 112709673787525) (lf 3277107) (lf 112709673787525) (lf 112709673787525)) (lf 1417261) (lf 1679437) (lf 68727060930661)) (node (node (lf 15944596496389) (lf 3228003) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833321) (lf 5973385237) (lf 16443547829)) (node (lf 15944730714125) (lf 12953526453) (lf 8255135771) (lf 140204578889967)))) (node (node (node (node (lf 2483200005) (lf 141304359002353) (lf 2483200005) (lf 2483200005)) (lf 10671546511) (lf 35738222026781) (lf 139103322218701)) (node (node (lf 1006739467) (lf 3424537) (lf 1006739467) (lf 1006739467)) (lf 127004935774343) (lf 125907840311429) (lf 16443547845)) (node (node (lf 43432789794827) (lf 3522881) (lf 43432789794827) (lf 43432789794827)) (lf 61026049810447) (lf 113813078204559) (lf 69826438291503)) (node (node (lf 47830836387863) (lf 3277173) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 6376054855) (lf 140753999134936))) (node (node (node (lf 4764852231) (lf 3162371) (lf 4764852231) (lf 4764852231)) (lf 12953297041) (lf 69823350956091) (lf 69825498701855)) (node (node (lf 13624500363) (lf 3473695) (lf 13624500363) (lf 13624500363)) (lf 89464347826477860678565896) (lf 1035945575865442438) (lf 1108016365720617126)) (node (node (lf 96217938911371) (lf 3244369) (lf 96217938911371) (lf 96217938911371)) (lf 35737416622125) (lf 5302231057) (lf 140203773452463)) (node (node (lf 48932092846103) (lf 3342715) (lf 48932092846103) (lf 48932092846103)) (lf 4228325431) (lf 53332287348761) (lf 140204713140411))) (node (node (node (lf 22541666164743) (lf 3482023) (lf 22541666164743) (lf 22541666164743)) (lf 29139809902597) (lf 105015911243935) (lf 140202699579599)) (node (node (lf 80999653353768227677749252) (lf 3244331) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 32438747488267) (lf 118760746287240) (lf 109412288176133265261412394)) (node (node (lf 3288473613) (lf 3244383) (lf 3288473613) (lf 3288473613)) (lf 62126769446929) (lf 7584096273) (lf 140753663541424)) (node (node (lf 50029725442059) (lf 1376296) (lf 50029725442059) (lf 50029725442059)) (lf 16577388695) (lf 14564368585) (lf 140754468946164))) (node (node (node (lf 110511187370119) (lf 3375377) (lf 110511187370119) (lf 110511187370119)) (lf 1026915284316102788) (lf 12953575609) (lf 876645)) (node (node (lf 95118293049477) (lf 3424565) (lf 95118293049477) (lf 95118293049477)) (lf 59927477723149) (lf 100344827939107644646129676) (lf 62129722466349)) (node (node (lf 29139004465157) (lf 3391845) (lf 29139004465157) (lf 29139004465157)) (lf 106114751733905) (lf 7852433429) (lf 2023543)) (node (lf 10478020865789331144716) (lf 12416524441) (lf 53332555816989) (lf 9445881521099734106302))))))
set_option maxRecDepth 524288 in
private def p680450 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x247423b844b088e27cc4f1865f0e6228fa070c5fb13ae07dc0508019144e0384238463d8676275c061863c8ea727844ef826d063111c619d89d703ee006406188f10cde11c44b3896d075a216443189c1123a1f6c23b87530896111c4f789f3144a278a478c33b0c7b18f41078213159e27ac23b89df12320d1442e89e3113e04f40e5805902e511c6050866f12da218c48e84770816112c221839513e623c456d8ad081c3006405081f713ae289c19d85fb13b6030c1f283eb036e0fbc23889df159e19bc4b2896710d6216445c89c1043a042c0b9809113ce15344f480e10c4e21cc2b888410b2e23c40f28ac507292b3e19d863f0c7a27cc4f58acf15b227ba567c33b069a15644f189e7027a02440b94a278bf6276c2dd85c90386279c5678391075a289c570cabb03d62b7e4a28add934e22a2513c33b0bf617dc3ea89c110b2245c23b843b0896111c4f989e315b627a431385710f1a289c41189ef06ba151c4ef89eb012228ae25584dc944f289c4f5865f14552b6e2a9853b13de27ac56cc82315af1cc43af4acf83861714567818b1382222c42c8841122e23c423b840b08860e524d8c9ed03ee276c4eb823b13b208fc4f2822b13ba17ec4d889f10c5218ac4f485710aa614ec2a689ef13d6279c2558ad315aa11f448e886312da19bc40fc6310c7e27cc40f87310a6e05a43ae4ad587de277c4158a4095a727a42a689e70a7627ac255855313de16ec41584dd159705c43b049b183ee028400c8acb08fa245c42c89c115a616fc567838f07220eb43ed87d509fa1b542fb8a8701c21eec43989b313612b4e23e891d10c625b40fb80a1003219bc31a8213159207ac53a88a509fa2b46420887301c12b261c98ac8959f17140c5888b11262104428894113422aec566c5f714ed2b2e1f283eb038629fc564c411081611e448b891d10b2218c4e0896d0faa19bc31c81e4911f0e9c203888e958f23c41ca4a7f872a223e47888f51082212444588a914fd21d60fb80a1003210ac217842101be21cc43a8841109222944478a7f94fe062a0f2c3ad0afe062c445884111e225041ca81e50ad92b1620887d491232244561ca19000d2b062e984d49183218c46041a38886068c10e4ab18ada222c4d98940877f2ac423e84790ad207941d283bf030e0e5444589b311e12afe2bb8187111a21144a9855b0b991ca639787290d152ac623e8479074a102c5584aa993662292049c09313bd079e23e847907ca0fac2058aa903cd2af640c85c5038611f448b885913822af41c883ad03ce1f5445485f71092251455d4abd8316222c449884110a222944d081e7082229da55dc5bf0b8a15b2549ca9308f12ae62b6818b0bee0eb43ea45af8f4216bc3d44ab7932a2212549ca9311092ad6433891e9567228446cc99511b12ac60f58a7303092abe42089410ad92ab6392868a955727344754085810a003a554c395154f22a44d388f4944b208c5124a7588ee2a7448b885913821f5c53a87da954b21d4424888f10e6210445281e703d20e442b4818a954726544c94aa193d61cc44f74a9f875a1f6a54ec3a5075a11dc53c87da94eb17dc53a4a9b8cde247454cc96f12d92a5e23c8a9593262a4e4ca891a9523072c547c919151b26bc44f48018caa200440286e10f89236e43388da9517219c4e447938f261e9a544c9cd13952a1e3d885f703d622a442488f5128a0e540be856c950b023c4f34a8393862702540c87310ea210442488a5111e06140c3839114ff15a40f54087810e279a53ec80113e5020e041800e94f71fc43f986ad0f1129e64e089c3122d023604689de94ef1f543eb86950ed929d62bf81eb031629ce4528a719366222a537c49309bd29b640b843108f129ae1e983cd100129a61cc839b0801295632c8743147d0c3e18789e094931c243898a49066911963b887730ede15c41ce873f0caa1e34232880488c3118452a4a678caa2932532c61b0ae1298e32a878d100129763b78a5d0e7e1e343ff4a618bc6137252fc6590e86200a52ec7710ae1296e32c867a94b31ce43de87fe8bb717442ed4a578ffa20143df8a5588ca0e72529c76f0fc929460bb817b1437001c50d856c949f1ae43cf4a4d8f1a16e2525c5570a7a275c524c13d13d5176e2ed8570945b153c29e89e713d619643a18a2c826b04d4097800e85bf0b7c08e8324948f01b4522c9df14870ddc3b04a4187061d82358c25d056a0ab435886828e7f1ce439f868a947f04f429b4a3d8cb2178c33d4a3b916a28e64ca88e8946f137c26e849109261a2c25a800e946b283426f84dd0cf6123c519c5b10ae1117622e89e29463270c49b4a2f827a05ca516c4af0a6d28ae3a18804938f22dc4b789c694531d744f74a278a8e27bc512c7330eb9288e4bd868294430b5c1924a1f8d2a1a641834a1d800e21444274a1b928e28664c5884a942f1ff44f94a158e52278a509c9c3116528461fc83f30739283e26e84df091e12442b884b1092612cc345800f09da0302506c5cf0bb215c2505c81b06ae11f211bc23713ad1d3e3a5874f060928262f185e713ce276403981cc940f03a41738312940b13a4287429b93be0a6c4f14a03892614bc500c4eb001d0b3e16789de93ff12ac24a857093fb277c4f0826f063127ee248851093f302e427a49f78a5e14dc05c84f293eb151c4f5813b0a6d) (q (ReplayFast.packedGroup 6 0x3b4007804d01f2161c2c78ad701022b6c4f3485590aa234a56dc0f913ae041456cc55113d12b5e26a809a95a7111c10d4ad1872a0b8447a89a711bd2b3e1b389ee95930e5446789b711e52b16012800e936315b434189b1128d2afe41a879e957b200c4f94ab9901a10c423e43198632278221ac707086a0c1a229c28708a60c9a558c2d7089e0c924bcc9790d0525de4bb8682955b137c26a879f009a1ae425f4aa58cb627aa54ec6250ae12a2e31f844b0435224e03f8089001d21464288892947f28fc4f84a8193e229fe3b887e48ebb045c08c89eb13c61cd41b3875c91f723ec2b68855129529d639a875c948323dc1ca4a3f8ee61f9251ec9eb14031444287802b1401201640289f2925724ac1ca4a2f86d628ba515c13b02e5289e2878939927213ac27485d3146d07de09681f6944b1cec4f148c390ce230a429c00710aa214a39ec73d13e52866231839c940b0e5434188f71363262c4bc493989d613a451b85df0ae118f631e88ea88871db43418443133524ae0038a1911ed0cd619a89e28fff1ffc4f948af909e258c4bd41e583ca27a21efc5e90f4e13740e983df0b6e12bc0d848a59482277a448c9af125518b60fa862c8f1b1e344f9488f91220622439c4e90a1921762a3855913d6279c048888e90930e5442a88fa908b2ac40c44841939a24e240fc0e30ca3001c43989b3107d18f64e68914845f276411789d685d30ba44f14443936625ca203c53113d50e9e2c1858d0f5108ee4eb89db04762762041c079010508ae4ed89d7045627720fbc133001d021603d808482af0b5406040e183ee276c070824302ad08a62ed83f10f25055e0ab80e103ee276c0ea8175018619e410441578ca2279407081f713b607540ba80c302ae0824311862113e2203440b89f313de27a40f4c53f0c79079650289ea831727cc3c687a682b32aac43f4157903e19444f280e103ee276c05081d5003205d4061884513ba08242fd86230c3a27c42b88597045225740ab840b0896110c0f28a7f085611f453c88ae82af279432880e103ee276c0ba80c303aa08244ae80190142207c42289dd0bf6188c4f8861d0ae208a42cb81570316056423d418b903e21144ee81f713b605d406181d5041217ec070862313e218742b88597003202844f28651045218844f484fd03d1056620383a714fe067448a891910d6217445c889f043a17cc0f588a511522104424888b108e062c003857700b6072a0abc65113ca07dc0508019022208340ab8159000e11ec41f884b122e2464420884d10b2217444589471382227c0e58577031610ac55c42298b2e0f941f58a7f0842102c11489c110b2245c23c895d86760d7c4a0c76113dd23c62ae854b13ce28f44f548af8faa1f6c2fb86d50f7607ac446c9bd10c7258c456484581c207dc11689da903f03840fb89db047a2762328c0e103ee17be4ed824113ad07a623b8a75123e2a2c114415f922a056e4e688b881c307dc4ed81d502ea030c4f680e102be056a0c2c9a30f11056e0fb89db030a056c07089ed03aa05d406189f1102a07a44f7457b95be15b20f4c5550ab615244f489e713d607a4104418582b603844f681f713b607540ba80c313ca20640c243bf85120c821d2c847000d08a61c9822887232b74423415b83ee276c0ad89e501c227b40ea8175018608242aa855f0ab615244f489ef13ce27ac0f4c62703d215c2129c847006a001a0f4c4ab106e2b04248875903cf1c9c396868a830f2154457415b81c227b40fb89db03aa05d4061815b030b27c40afc55513d218ac104415b81c2057c0fb89db03aa05d4061815b0bf608220adc019014207dc23780e102aa056c0d9825304162a944f6818508de03840aa815b0366094c10589ed03ee028400c81e7122e246448e885910ba218c4e0889f12da2af4337815d0a9217cc0f488a5114e22a442088451092222c4ae8847128a001c0c38ab90ca215fc3ea8a8707ca06840e541878ace168c0c583a50395056e070818702be056a114c41103ca1f520c3c1f70032028454080e113da0616217855501c9056e0fb89db13b208a44ee801901422a0407089ed077e245443588b9072215540ad80e5030e18fc0c24187877e2474431896d122a21ac45c83910ab619bc0c3859d157d06161df891710b2270431a82130cd62b240f588a5115a2104428888b137a06141d68a9d0faa1bcc3dd41878cde08742bb840b030e222c4468841108a22944a981eb0ad617321c8c6050bde207c1c881870ada001c445863902220694420821d114a102c0f540e183ee276c0ea81750186038410443918bde15ec41f8391108d207e2f7857b128225141c8c8411092222c45481eb0722062a070c1f713b6275c11f89e513da0384403881b1032204c4f789f113e618ac40f488f8ba628aa43acad713d5207e4f4853b0c7b27ac39887588c5316c435f44718e562ab2070c1f713b617ec4eb822b13ba08fc4f2823b13b227b405080190186038420383a710ea223c4f883950c5218ac221819d07ca27a42b885530a76153456989ef13d6279c255881f0cde25944b4896d10d6217443188b9113e247410e81cb08f6042c02c833b02e503864f681f713b6275c11d89d9047e279411589dd0bf626c407089f10c5218ac4f485710aa614ec2a68ad313de27ac4f38ad5095618f4337896d10c6) (ReplayFast.packedGroup 6 0x28244f645018a0227a2281c50313d113be27789ea89db13b44f444f389ee13ca27ac51309e913ae4f484eb13d5042617b81f509ee0422083c1f505ee0554083414b8636082c0aa814a829f0c6c10581550a26053a113c22713b914d629a89ea894713dc251419783ea065a0c9c1f50366064a250c4c10941174e2e989e68ba317444f6430d861a278207fc9e101fe276a07cc0f913b503f64f489d701fa27821bac9e113be0dd44eb436193c627841b089de86f727844f2837b13dd0de64f289d706f227821b1c9e113ca0d8c4f1410393c2040c4f440f593ae03d44f0436593c2275c1b289e28ccf144c3f3820b0ccd054e18d85130416054a0a8c31b0416144c0aa815087170c6c3a4846f02aa0bdc1c54387863611bc155815505ee0e1a1c6c31b055605543a4846f071905ce0b989d6820327a408089da81e327a407889e081d727a407589d681ef27a407b89d68bb7176c4f6462b8c56276a282c50513d1141e28389e88c3727b430d89f08c47276c4f8862313d929964f88a6513d9189e4f4862713b518964f4862513e118664f4861913d9187e4f489ed0c3e27c2316c6690f9218b2310c9e913b618844f646798cf227b232fc9f30cbe27aa329c9eb0ca627b232ac9f30caa27b2338c67113d919ce33989ec8ccb19a43f3820b0cc919864ee866113d5198e4f589f30cc62772112c22513b919d633a89ec8cbb27b44f9865d13b9281e4f68aa513b9195e4ee865713d919ee33d89ec907b278c4eb8a0713c11d663ac89ee8eb71d6c4f7462f8f9207d427b862e90731f24334846f0e921f9c41e436f93c627941b789ee86d30da44f2423993ca277411c89ec904f27cc41389e4900720e44f2438193ca27bc1c089de870b27bc4eb838513c9092e4eb89ed0496279239dc73b0e821a2a07cc9d701f227823fec81d0ee61ea21ecc80307b21ff2315c9f10c5627a21b4c9df06d2278a2f2c5e513b12a9e1d48188950b178c2f389e700de27621f8c3f707e20e72147c56d0cb6251c1478ac294ff10dc18c48ef85160a24457453189d614c2433c86711dd135e28380f701d6003c03e84b309ad29c608c864b0439290e2748530943312ac298488792de221a506c205040603340628179125528060588ac492f318642b848fb91f60e5241cc83913d9234e02380b7001d228e16882cb00520a0a444c305060e0b5c16d825904ba2812435c48f092215c434585b30d7d217e28484d10a6521662aa854d150a275a3b0c8671145022641a80890ec120fe0ec81d7125508260cf82088e63251c2b64247848e275a184ca71125902261be89d7011218644f4830915ad0c4e2258462861302242c5858306260c221b3c257057d0c26044861913d218744ed885f13ae034c2b78a6513e2162c2c1858d0bf620fc4f588350ec21d641bd89e508620d9c4f1833b0e62079c4f984d50d4a1124295851d06120c340148463001e245c060885903aa22cc102483f907e0222049c09313b1217e044837d0cf21d8241fc56f0b16160c2c68513106a2ab2044c83501111f8630181db04091d7e5628a0085db0bb40f6465b8f5a1ebc4d845dd872a2a9c0f6451188921fca278c3fb0cb50e464ec81d10f4d02265218088841315b44a3898b0336212c003414d8fc227c204cc047029902260448758812f14444f44089811217744f2408995960e444eb84f113d602244ee8233013219ec32e8097091e1d7a04bc9eb012e20fc1048746907f1b8c284875f8a7e27a204bc6b509a902264eb846f13d6025c105824d0a7e15144f489e7091e01fc04485110a1202d4007465b8eea1ea219bc33713c518f641f80068a5b18f419244f19596025c1c8867b0cb61d7c278852d0eb11d7e12685dd86f61d82278c3910cf609244f284f10bba21ac3ac852709a913c61c8867b13ce19644f9865b13ba112c4eb895d012e276c02c8a7f13e2118c48d885f110a13c456c850f0bbb14843ac44f193ae030c3ae816088c710c4406847888bf278c22f8a188667219c444424188c6278a0c7c08b0102003a04dc33313c5025e04d8096831b20d43d4409b906a290a04bc241012e0e4404d818d031e164404c800f0627013426a409b84820e444eb809b0b2a13c424789e9062614fc4f543398672278a189c495012e00ac007804d0626079c29b86750eb113c6120823d01310e4650685dd01310c4e04b809b008e003c01580270bb6165204bc24101da08f4006800b012a025c1bb80b706290bb61c88006817706740cd892a812f0034005809b012e025405d82ed06261a2c13784950d490c4e005800d012e0254506809b06261acc55f431386ee1d6a05dc377141a02ec07680c10626123c24a84d111a613c4345872d0ebe19d44fb48d38dc61d6a189c37709aa0c4c3ad826f0d6a1b8c345486b892a13440f38532817702ec076800d0016090411e886b012922e635f868a813708f404d484d909a25e204dc8d30b26161c2c7877101362762435c3770629026e12189e50482275c4f888350a22257433d89e90412278c04d83ef148908261b38760813718c411689dd0486279412089d7041207542238117043622e443589150a7e026c4f5880d0cb227ca04dc47b088e2b7204cc09b0012026256fc1ab112b15b444a89b7128522be34188af000d2b7611689dc95b70edc1404ad78aa2279a469c23d004a))) (q (ReplayFast.packedGroup 6 0x1dcc4f847c38f921f9c3e141cf839e2762295c52b13d5149e29389ea896312c44f344ad93ce12b44f544b7896e27aa516c9f313e229744f1474393d6278c3a189f288cb27cc4f189ed08ca27c23dfc9f30f7e27c21f9c3f313bd0fd61fa89d887f30fe44ef43ff93be0ffc4ec43f787ee27921fec9d907fa2792507c9e7141e27a22f4c9e70bd2276213dc27b13c109be4f0826f13bd09d613a89de84f309e44f0427384e6277a13bc27713c10b1e16389de85970b2c4ef42cd859a277a135c9df04d62782136c9e104da277a168c2d113bd09c613889de942328444ef408d93b202344eb43fb93be0fec4f248a593de22944eb450d8a1a27a2259c4b313cd12d625a89e6897712ec4f549db93da27cc51689e280fb279c03e89d680ff279c03f89d880f3276403c89d683df276c0f789dc8a3f147c4f545298a5227aa097c9e3025e275a09bc9eb026e275a098c9eb0262275a0a3c9eb028e278a0a1c9e3028627aa096c9d7025a277209fc9e3027e2772099c9d7026627720a2c9eb028a27720a0c9dd028227aa10fc21f13b904e64ee89e30272275a111c22313b918764f6861d13b51dc63b889f08bc317844ec465993da27cc32c89ea895727ac25589e689d327ac27489e88a3b14744f5451b8a3627aa290c52113d5148e29189ea8a4b14944f549ff93d627fc4f344af93ce12bc4f544b9897227aa09ec9eb13c604f44eb472d93d61cb44f74a35954227ca39ac9eb13de1cd44f1414993d6278c0a489dc827727ac4eb813b13b91cce4f989e30e6627ba164c2c913bd05a60b489d686d7278c4ef836b13ad0df64f089d706fa27ba1b9c9e113ca0dcc4ef49fb93c22b3c4f1436d93c627bc1b689de870727bc4ef838313ad1d5e3ab89ee86e3278c4f7837113ad0dfe4f289d706fe277a1bbc9e113de0ddc4ef448189022792287c50f13d1142628489e88a17142c4f4483b93ce27ec4f4483793d227b451a89e6906b27b44f98a5b13d520ce52689f28bcb279c2f289ec8bab27642ea89e68baf175c4ec45cf93da173c4f344d389a6279a2f3c9ed0bce27622efc5df13cd133e26789e68bb327b42ec89e68bc7279c2f189ec820b276c4f4810513c103ee4ed89e901f6275a185c30b13c103b64f080ed13b503a64f080e913ad03ce4ed80f313ad05960b289d682df05bc4eb40e793b6039c4eb40ef93d203bc4ed423593ba275c11a89e4846327944ee823113b108ce4ee89d9046627b2117c22f13b908b64ee89db045a27b233bc67713d9090e4ed89e5048627b211fc9db13ae08fc4f2424593ae276412289e4849327644f2824913d908de4f6823713b905ae0b589d682c7058c4eb41d183a2276211ec9db13b208f44f645ef8bde27b2411c9ef104627ca412c9ed104a27ca416c9f1105a27b2410c9f313da20844f8483193de20dc4f2482f93de20d44f6482b93de20ac4f8481d93e620744f8482993e220bc4f2479793de27cc41489ec8e9327bc4f6883113e119a64f289f1106627b2141c9e513da20ec4f7427d85560bdc13e425185ee0a0a09ac9e3026a275a0fac1f50cd2082c0aa846f04a109560fa866902aa06cc23782548e8b292c4f144c18fce1e5a25ec4c1097912fe28984be86370c6c3a487e70e891cfe4f9873f13c51df63e4877c8a6714cc4f543318662278a4fbc9e7146e27a227bc4f713ee27aa3e2c7c90f891f063e487e70f8127e628989f88e8f0c6c28987e70e8d1f1e3f387c694c727cc53189ec94bf27cc4f189eb14be27b20f9c1f5041607ca0f8c20b03ea07c20c8c1f503660642127c66903ea06cc237820b049d295e4f889f314ae278a52cc9e313e229644f942f385ee0bca174c2e913c10ca619489e285cf278417389e285df0bbc4f142eb85d62782178c31b05ee0bc217ac31b05e91f7e3ef89f0865b0cb44f142c18582277a14cc9e30532277a153c2ab054d0a7e14f89de85530c6c15442a18542278a14ec29d13bd0b1616289de85870b0c4ef42a585560c6c15242a386360aac15141b1841606c20d7c1b3041606ba0d6c1b3041606b20cac1b303ea0652230c9f308c2278a200c1b308de0aac20042e593c60b944f0446b88de1f9c105846a88b3279422c89f286570cac4f1445793c6115c4f2445b93ca116c4f142218442277223fc47f13c911b618d820b0fce11bc2364469863611bc105846888cf27cc4ee846713c5090612089dc88bb279422e89f2849b07d423781b302aa082c1264a6793e6299c4f6452f8a5e27aa29bc53713d529564f689f313ae278c52a89ea93eb275c4fa89dc893f127c4f4449193d212444f34a0393d227ac50189e68937126c4f4448f93d2123c4f3449d893a27a224bc49713cd124e4f4849313cd125624a89e6893312644f34a4993ae29244f142d385a6277a0e9c1d313b1091e4ec824713d9136e26d89e689b313644f344df89be279a26ec4dd13cd29864f38a6113d9135626a89e686230c444f04317862e27823f2c7e513e11f8e3f189f0862b0c544f04a5394a627c2241c48313c9134626889e68103279c04089de8123279c4eb809113bd023e4f389d7011e2762043c08713ad022e4f3808b13bd05b60b689d682cf059c4eb40938126279a03dc9d700f6277a0b8c17113ad025615581b302aa02521c4c2ab08de0c6c17b874907110a06155828084ff0aac17b827e9413) (q (ReplayFast.packedGroup 6 0x103433785a10b3e168c3a783010d62072a0f0c91d12de25b448c89af11ae17cc0f0866f072a0704146c28d05791a5e01a80c3060a10340558007108e269c45481ed0be619bc2dd85c90a8e0bb625784dc851f206c061860d086211f448b89c31166239c4e08207040a05dc2a980fd01d61bf400783050fae00d420680ab0bee0bb213cc235045e102c0b7823702d60e7c54e827914d610c4306881907de07dc061828f0d2e003c04e80e906a2290c383847d14ea245c34689c31166239c4e08207040a0c143ed87d702f610343b687af03da24de554899a8d2f10c4306881907de00d44f58345089211f448b8915123a270c4e6896f116624dc475896d040e0814337817702f6153429d86310c6e18cc55284af0ada1c2453a840709b225244a3868d09c212144b1898b09fe25ec42586f10d06001c14580a5064d17d638086970fb50a3e30688190b7616fc2e485c509be1374242828f01d2003c29d84ae851f10c41f780c306a20424383847d013a245c48a8919138627344d788b311ce24dc4e0890311ae081c1028307060a13fc3eb81770372070412e840d0bea0a3c15e865b0bba1aa422283ca84f3030c07e80eb001e09e4535c823128109e621883ef10320d4423e8917138624744b7896d123226bc46b8035073e09e42dd85c909be13742478561896615c213cc60d1166081c0bd89c10cde18ec31b863304f215b412e8943129226dc4b1893d11f226842b08a7700e61ec432d8395051a1b1415e477b8ef629aa56cc6330cdd2b5e25785329487182c216810908fa02d448e8a43159f25bc4b6866e958b136426e858509452716257891f880e23a628184d8896b28d429b446794220b4a205c05302de05ac1fc82d284ff1ebc3eb4253946a198c29b405382de07dc117823702d608d4061839f04ae12d440c860d0862094c135827f0dfa0d5c18388e711d2270c4ca891712ce22d44e28a0b08f2081c10287d707ca10ec20581c303aa17dc33785dd0ab2154c2a38631013a24e4113800f00a6101a13fc16b046e08bc0b783b1076e08d425a825308ce09cc13584310c1a206412b827f0cde25c4490891f158a2b2e238875a958b09cc135823513ce1ca40b7875a93cf0cfc224847888cf0e5c2dd85c9128227c43d284dd10461af4565427f83ee18c413f853b0212079c05a853484ff07dc06180eb001e09fc19f872905322b14233833684ff00d413c89c3122e11e445289f11046112414c42799166239c1038205060205dc2f9840d01560bb2129c4310c1a20641db83b104ae07dc061839707de2b3c13f8ad7122e24744e1896f1166239c4b68207040a19bc0bb86310be62b6413c8301060e1034055870703da03ac454800f134e094a13cc0e904f203f4007854d0a76079c4f34ad9868a0d44074827901fa003c394854d0a76279a56bc47d08ee0d141a8843b04f20c2c394833484ff16ec2e487a90f4a09fc41185b50d72130256ac81d0fbd09fe26e84d90d46161413f84a301f92b3e2ac85530a8e03f4075827f001e1a8c25784d8896b2a7411b816b0ab2154c25a4acb8b6a1302562c63b14862864560c4e9157f12ec34547fd9386239a25ac0eb001e277c1db83b1072e1e943fe84dd0b6a12d42604aad85b223ba552c63b095e2862550c82b14512a760b789e48b2316440c94a858bce1ea253ac53b03cd29be142832694d7124435241018202003a534c86713a9297602582a894b70ed41db82ca948b10b423e4a438c6218ec31f813b0a69286631d863f027618c431d853681e7039c079800e8a231c8c28849f3888e11e24f8c2cd07620b424f7c33b128127b6394875a93d714ec4f4c7350eb5279e257853693cb20ac4a049e3801e0a6416647c78f8e1f7a479c9b711e60e524f0c6e90299277e2e985df0ae127762a9853b13b3079c3ac473b93d61cec4f147fd93e21ff44f943d987b227ca4ebca8513d90fc61f889e48a6327a429889ea89af275c4f484d713cd0aae1558ada811327bc4f0808913d91ca64f7872913c513c64ef84f113c906364f7818d13d9063e4f3818f13bd25e64f58a1913cd1d7e4f4875f13d5217e4f389e910be27aa0f3c9eb03ce27ba435c9e910d6279a238c9f308e227ba451c9ed157e27ba22fc45f13b9224e4f78a4513c121664f3889313b10bde17b88a313bd144e42c89d8841727a452189ea82ab27a44bc89ec813305541058513013108a64f6822913c91d764f0875d13dd28f651e89e8810b275c04289de8107275c04189d8944f27a44f38a2713d521ce4f5887313d128ae4f589dd1456275a526c9ef13c629d44f5493993d2279c49c89ea90bb277c42e89d6945f27ac4ef89d7145e278a525c9e9153a27c20fbc9d703ee27721efc9eb13ce082c1ef89d8948f2b044f34a3793de275c56a89f0900327a453789e68f9327cc3e4880113d921d64f7887513e507a64f781e913e523c64f988f113d911be53589f283670aac0d9846f14d128964f78a4713c11cf639e89ea8e8327ac3a089e28e5727bc39589f28e5f27bc39789e2942b28944f5473793d61cdc4f9473993c61ce44f947fb942a27ba393c9eb0e4e27ba392c9f30e4a27ba3dec9f10f7a27ca3fbc7f713e51e563ca89f28ff31fe44f947e78ff627ca3c5c78b13e51dee3bd89f08edf1dbc4f847dd8fba27c2197c32f13c51e3e3c789f28ee7) (ReplayFast.packedGroup 6 0x178c400498b82aa26265728508930f14cc2818aba91ff076421387b111fd098e4a487311446098c561497f8a1e14d4329815492fb05542b8849d012d25de4b985370a6a12bc25584eb001e05544bac493012d25ce32981550ae225be247809692c718b42c184da92c317a426f49578a66140c2f484da820703c4081800e92a3124426c494f8a1a143c247862c929b04dc03e84af127214ca3bbc085001e1b3404343bb84e61ddc1dd494b8bbe2252489c50f0a6a14cc2d886268f2b1a243ca41e9904607a23a2c5530e8921f6489887c90f3244c43c48cd92262332472c91311c9226e489889a9293258c4a4494592c62582499c9631265249e4b1892690f7258c43d487792c621da44cc963113123264c588c891c3262c47048d1931623424a1c9a712ed240e4d38902872b269c1ca43a5934e0e92497c9a7134924964d3899c9243269c49248c7934e231a484c9b7121124064db8900800f26dc003490f936e26d2486c9b7125d229e4db88a6920f26cc48340239242008a2d4c96f0b5101164b78044908725bc42148b792de22da485c995121521864ca8860920b26bc482486f935e21ba432c9af10c905464d781508dbf270c36f469d93861a722fcc9c30bf116064e185808827270c20943af93860eba42bc9c310ad23f64e688fc90db2734436485b939a216a36fc9870dbd242e4c486de8d3b25fc34e468392fa1a0a484c9750d05241e4b986828bf3255c2fc45a992a216a22c0c94d0b0124164a785808adb252c2b64903928a15b2480c9430ad9104e486841291ff243c20948fd9216104a1e5c909079523d648383ca90df24141e5486d92060f2a1d7c8fd075d21a648083ae90cb23fc1d7439591ea0e52022c86f00892186436804490b721a4022402390ca008a42bc8570045210e430802282a3216c01140079086001a0a7c151001a053a112c6850449222619e888888cb20742324a09903a28b24fac5bb1411276e2a989f490eb208c43a48f18abe23c23a2c74513b50cc652d833095a7045c569485d8abe217216fc44d05bd27be1ae89ee94cf17445334aed93f62502553c36d1281229641588a494c72094531483d86ca20f2080c01f154d03be07781008c4f189c2b84aeb8282003a574c4eb0a652b9e18e82b88f2b19543ca841895cb123c2b8496d884625b2571c2d711f12b7612c82be95b7067c31c821c958f094416648dd936e237255dc5e309b522c6102821b02b622c217bc9cd05ed2ab60bb82069397072c0e6819d033605e40bb892a85ef272c3fa427180fa021c269800f01d6142a112c29b05960b4417b827104490c2618484e6925b26cc4964aa98286003a552c29905a12a763bf87f494d30b6c3d687190fe629a41924a7589261362475c28b050e2812473c34106a6220443f89c3139a239c4758a4988a6222248fc91f09cd290e3d587d6941703d40074949929215b2500c6590a6d1a6e0ce81ca8d231a6c348446784d6119a4fac53b149922b60f682e3115a258c471435386a601b40b049c586a605824e0c25d0d96235a4c9c28b0579235e46b8306910b221419249818cae15c24bdc5e309bd1096212896d85ae0c1221ac259086923e647c8394928f135426f804d097d247e429893491ef12ac26a4419942e201420c87c491db05e40bd876c91af0afc47389c311a9234e1f382bc916726cc563463d936618f244fc9df0ae2225624784d4910b0c9c16d8aac909f050429a484b89aa212c26e46918d220afa425c02b0945211e15f8919103326bc46b477b812e1d6c0f3874f8d460c623a5c1e70eb51ba64ca88ec8d63095c187469782c201642ad84de8b230b441ed81d28b130fec241445b820a0c5222bc3b70d42094220ac45708b60e72205ca530e510bce04d8337082a0bca17ac0b706290ba6374841b05e90a96174831481db03b415240ff81fe1d4a1fbc04714010cc617b86a105950be605f850e855703c4152c2e706290a3e0818752851b1a841554279912a06a2112c33111a60cda111c05900e201b411040bb82c2220444289c3132a22cc45f8207040a08740bc817703ae02ea110c5e909b9078635b82a683830fdc3b988290f51014e11b82790aa6014a0c9c56d04d225244b188ca80a70e7c11a8237045e102c1f7827906ba0a3c029816f03ee05ac06180fd01d610b4505800f122e245448c891b138627344d7899511ce23ac44f88d7132607042fd866d03c2151c2ac84af051a089403382210572088c15281930b12164426d4225846e151c11a881b060a1d5416a870913ea0894331871514910a962ac8547072e1d2c17c82a50d2e27d43bd873a8d2f19842b8877313be123c2ca42a58a8e0d7415283230d6e112433189f4844708dc2ac8547095e05ac02b8223123d088614282ad00ae0c1c18082210dde1be416a8aad065d0a360e582bd03320a1402b41e18d9a151c0efc4af03bb277c26e41c1885a0fbc505891d12de25b448c89af11ae245c4e188e7116600d440d835d0186081c10281770d2e1bbc37c81e103ba077c35881c1157625244b1897b11f21a0c1ca86c305191ac621683ef1416206c48e896f12da19bc2a385590c6227120f0c917138622cc103817b02ee081448e896f12da24644d7889f122a27344c088e7000e211c425884f134e262c4b188a911ee251c4bd86830d8607840f68abb0ada)))) (q (q (ReplayFast.packedGroup 6 0x2b0a427c4eb0e5a12b429947ed895e254207dc0ed046e03ec59145dd81ae2ab207dc0ed046a03b41178a6b1026112411580fb068a0fbc23d89e5122e245448c891d08622a0c5558a8d1532068207dc0ed14d603ec07e88130456112411788a5109e1834218896712e225945098ab5151211dc1f083e507d61fb431d85110f5e1ec447c887713fa021404e85dd040a080c00c80e293fb05cc169826d03ed1fb63ad80fd13fa079a07dcb1701da08bc535881308920cfc07d83ef08f6250448b8915123224744158a8315562a3454c842f0456068603985c9039a072c30685ff00d205e40bd866f0c6e252439889a114ee1fb43d888f90342114c1438ac3014e0c8a07dc33f14d6112440980ed045e1724452842f13ce245c48a891d14262aac54c884f018603ec57a80ff0c1a17fc01a866f040e081431b81770e622b0c3ad82d9014a1c24192484f914a29ac40980ed045e1724115860d0cde18c431d813b1456021403d84eb109e14c439684bd161628f22ffc5ff15b103fe0bd8607040d03b653580ff162e112c07680c301f603f457a842d006a01f44a0875b100e20bc4158709150e2c24231847706a20f845524a878c1a18fc48b8915123a284c5448a990fc2081c3fa866f0aee166c4808b2702a7254c2e640ed962e2cb4535863f01fe112c4098153128220ac543805900fa02440478087001e0fbc127809d0eb627b438487350e5217ec313868d0922165c07685230a1a10bc1a884a509c211dc48a8919123a21045448819153214643f987f50cde04943d785c50e62196c56186a9160d09fe2fe827e950f03fc0a989df1279054e07f8153011e17a4110817309be2004027823b091e003c05c89410a1e18b44154153849e29ac409844b0c7e03fc4a0875b10561c240a9805900fa0244043800f068a0fbc04e847b122a24640ad8aab15122a343f987af0f622ce40948a8b15b6114c5434b3989d6079c17ac4910a19054e384817302162cec59c82f502a6013c0ee4b399026112c31f833f085e11e448a815b15562a245458adb043a2ac419383250fe61fd40ce86af05b22ce259dcabb0a5629d2543ca8715c2073259cc7af03d61e2449788a8927b05cc486c8010269159628c856509ca243449e4b378f621fca59ac75b0ff627da4f6c83b13d92cce19e888492a325440f34b318e4604a422a863f067e2c2448a815b15562a24545821d064a0c9c55885110fea17dc2d3804105b60f143dc81a9113626fa08fc11f165f075c10d40ff81fe2cb641789409657180c13f406982ee01a40e64b2985b203241824b278c1a10dc102820703b62c960eb8a5081ff2c5c4f280ff01f603f45358af5006a030c58e8b238a8227a2590c17503a52c76306842d1026112c31f833f1612245c48a891d14261ff45418a891532081c102866f03b607640eb85c90b7a170c55787310ada222c4cd8ac3020205fc183884914ee1c0c32d871f16331e043fa4a9b82f2073207fc54101fd1dee4a0860d105503fe58b89e913ca2a6c07f817314d618fc58e891d15322c643bd4b1d94d6112c0b98b1d011a08ec1a28462963b29ac409844b0eb6079c58e89fc8ef729ac409866f0bf61dea54dc9e501fe05cc54d8b198b92020c03c823b09d628f458ac50d0b1618b254dca6b102610bc4f3891d1532246440c8a8d122a2a2419f844b00b218fc54d866f0bf6181451e807b0eb60fbc38481e703961fd43f9868d033e2c4632d86a913252a6e409808d04760d443068a9b08c5078e3b187a481ff150458b81e3157604f4588810b163227942fd8a6b1026004431f80ff122a24740ad8aab153219bc2e4823b162a0d1413683ff05a503fe409845501fe08ec218831308ee0d141f08b1f84da0b4a07fc24f01fe2c761a28b1b87de11ea58cc50f0a4a1d6a0f1c54103c62c5e418894083c7279409e833f14d6204c55d8011021610bc4f98917122a24743fe815b15562a6454581e304762c5653584550c7e087454588130c1a076c0eb866f0b7a170c3988ac300820c9c384875a83c7115431f8a690b922b6c58b866f03c60b6458a86050e620c94381871f10992c5e10e85c915b6066c3378ac30c0a17f43984b1585b202841824ac784b60c1a4f8c9f1158d2c4e136830e962300a418c4b0f885e10b43154b0d897e2c2e2b7862c961310b44f9c33f13e52c1e12d82be960b19542b84b0390a624d42724b01891e178c57fc5710caa19ea2b0c4dd0ac2003a4d9c04713652bf630f89cc95f71c443868a2295f31244284485f90b202d442f4957895e255a57bc009001a041a57ac0f701d6003a39bc73d0e6e1a2a579c94913561e22011c17704b6008a578c21b043a2bbe0eb81d9033a24aa55dc1370262003a516ca1d10a6288c3da856c939b176c4e1c67b0ca6265654085708afb15f4246496f8a1e13ac4ce8973031e26544bb46258ae218944b749b78f1a197c50b49b58d8e1b04426433186621ea24d9c02b001d26be043800e89a7143c2698a26931314742558988934f178c401867a934b1404291499d8a1e134c4c5c50f03ca13ac2f189f68a47277c26a44d38a4214743718097147a124424784d300921a2c2b886b30b7102c6291898b132a14bc25581550a1e1424058802f001d26564c5851f0bc6280c26d498b809e2982291c6530a46262a4c3c987095e12ac4c580b5001e) (q (ReplayFast.packedGroup 6 0x95403f427d843a066c5784263946a07d60b2875880ff00b40b2807f112610b4049884f1026279c22482630eb101fe0168019070e040c0fa807e8463161c3ac402d8a9200641c0837b04621a740b28a4b0a0e1d640f3876f0d4a16bc01683b104f9213e3ac81e709222b8c26c471f8bae062a34ec1650eb2294c0f342318ab608c234bca350eb101fe0a2807e8463152411843fd8922148a118c231022e05943ac870900320e041bd80c3067628d40f3880b0c7e115424883fd00da2c1c21b860d1162076405d43fd87fa17a43d386970efe0bdc43f42318a9208c22eac28b056d161e238872b0922137c26c85d3097d08c60b2875900320e041bd81e709222c1c2488af704620d042bdc9df09bd01fe03f8a9b12ad05960b2882e8683009404a422380fe175425984dc82cb00640b283710a9220bc415801902ca0dc42ad8823003205941b8836f13f6201c19d8223028e050c0a483f701de041c31f83130c1a200448e85bb159d088e00c8757044603bc25782418a66140c2914223904600640b2837113f60db43ab8af70446009404a885910be17a427580b3109e14cc29a84ab0c5a16343328241060307443d24241898209041ee8338844724e429984ab13be2b9426f4165905e059407e8549105e20ac0b280fd00320dec082810306ee030c218882300321d5c403833b089211e448d8ab70ab612bc180822302c10c06257834082cb20bc00c816f0a9205920eec25d0d390596415801902ca156c0b741659062208c21780190eae201c061833b02ca279c48d8ab70602058402c857b03ba12ac2b8457b8bbe123c34b430180321d5c0b283010683252c515430180321d5c0b2810f0226045c0858823106210bc40389e7123a2a6448a8a891556245c54187fd14260e1c22480c3067612bc2c380ef0a6a1834103872f0bbe123c26f857b01261c7c18f85dd02f20d04180863d0e062314133475f85b61bcc1824587895e03bc25584ad00321d5c0b285050a0613a4275868b0ae2041c3af8801005a161c352416582ca05b457a84af11d214ca36fc7190dbd2d0e12e8306966b281c59a81549683179404984dc967f02242b84b3d8f5a1b5c3eb4b3b8922135259ac1030a0a051425c8406964f02d427a4b2384ea0b4a586c10b022e281c29a469588da0e7408b869508391b7e16d86f30f5a1b7a1e7c2cd05a60f3c1544aa98a1614bc24e8aa4926b0a5442a8934930f1eb43eb401980322cb2058c0b1130e25da552c6530ae1006600c8a6a94df240c4af43d587aa0a9a50dc00b001a02524b1c49308bf051c554401988be27a42a4801888bf279400c854908bd104e22787b1082521ce27488730a12041408184af0a660fdc4b1445f954a286c22f80190eb6079c2488b17069611245378b0d0a1929be06181050206118c2578a6f1236088c585cab702c12a9600c81170216117c50d875b03ce12445528b0b161b14742914b0b8a1a101c2578102950f11543fa4a39857e0af412e88ee911723044e941899166222c0c4492b84b60964495444384b628721a0c34101a218341828307040e1f6c16d83ab0d3215fc2214a2b8216045c3978536943700641a0845f12821d6c40388311056112421784790a92098e48e8a9912362adc48a8a891556245c54187fd14261c240f384911616098c5158a1b1472030c1a9426386822454555832505b20c9c48e8a9912362adc544891715061ff450980d10c1a058434b80390b762a1c131866e9617079c24887090af628e4583c0ef095e148a51cc1e70922134c28686270a3a291a50dca3914de03ba2bdc10f0226045c1a080d10c1a081c10282630fea1fcc33787b10f5e15dc2cd857b03d9098e3068205040e18cc31b8a1b0bd2137c0498b07115207b43d882d712da1fbc3ea832306021bcc357857f04c52c1e481818107492b8e255851d14962be256dc32715b31ba445f4aa58922149c397852109aa160c57c4a2b83ce124454d80ef1672143442c8a2a953701fc3f64a6f81021fb2330c66112f1286e07f85dd143528e60f38491167214340c78a2b8a3a1362506c7b10f5e07b45064a0594de0b4234ac2d5064911163d78b2b0d2a1f5221fc47908fa111421f83e910910efe52587e484f309e44a48ae3077d27f61f68a9a88bf156c00c413f88be04fc19a49ed8bc215c2328c6e10fc50aae44c81a8851f0a3c155800e81cb1944072479985b621323bdc49f001d1cbe330857083ef1ec43d68a0482731a1c3428746826713b400740fb8eb60b4c13781e681db13ac29a40ad9472246a00cc0ed046e03b407d8235045608bc5358019018603dc07580fd15ea05ac029803503be25043ad882b0e1202b459a87290f321e7424886a509b209f402a82d0815b183431d842d102611244f38917122a2474509884115122a642ee80ff040a14443fa866f0f5e166c2dd873109ba2b0c2528121015a146200cc0fb01da08ac00c8139128205cc415807d0eb627b439a87290e5e12442868b0d1349006607d8a6b01da08d4409822b045e11244a0877b0eb620ac3848431026605cc03e8091010e003c1a283ef013a2ce423d863b122e245448e8a1315562a2454c85110fea19bc3d787b10b8a166c4a489030e6222a40f68205040600640bc8ac311f2049c229413383ee04ec09981670926200426c85d312a31ad425f48a5824e) (ReplayFast.packedGroup 6 0xb408280970926123c4038831105602dc2a4883b0a1e0df421783830e4618ec224875713ce245448e8a89153214443fa87af03ba181409989df024104ce3bf84ed0ae21a2c2cb81330d4e0a8c1de8af283bb124c247863b0cde16ec09080b9017e02f40b88a0e8243003c03e8560820b02dc2a08019005a201c418882b016e15241c1837d0eae17ec217833b0a921c8c31d844913ce245c48a891d14261ff40ad8aab10822a2454c85110fea113c33787ab0f5e1eb42dd859b0242189c09681050a0205c426f41058a1a124c2488105001d04b6259807d09b9041621787230c76112408281d503de04a454541218bf618b42b9894b091e1cc4252850d09be138404785190bba048445241058b36027408282d50dd60304345810b025a1a9c1938453043a2bcc3c480410b8a0aac4d5410586460c9401e8287051624ac3c48105060502de4188449105600643ab8807005a0cec05b86bf06fa0e0c2178695012e143c0f2848509c213ac00281dd0ade165c2588a190ca227cc48b89151232247436f8a89151a206454c87190cde18142fe8731129226ac11d83ef00e6072c0ce8a7b0f961f34314804504b2213436282be83bb006419d802d100e20c441580b70d7e0df41c186950a1e13842758005012e07943ab8571093a126c55d800f0d1612ec29b86650455011636581dc800b10bc224860d08c6068448b8915123624740ad8aab153208bc31f85f90cde16f42e184c7098613242b6872b000200140918289034601142c383e904f11a5600c86bf06fa201c418882b085e279c48e8a99016e17ec34a856f0c5a1ae433787198b9208ea35cc63f04551a562fd88311056006435f837d085e0e0c05b84490eae201c016833b0c4e118c48b891b123a1ff454c87190ae215cc2c1858d0b16143427086df034208bc31f866f0b7a13242fc856d12921cac33280350d721a52395cb1d01921ca606b88528bf31ebc0ed85f883431124231891d1532246454689151556245c54181a08d73003c25e80110d4e1ae451187a50e061b2c1f08b290b0d1c662758b148d7f156c05bc82b00321d5c016804b016e253435f800f0926021c49c850c8d7f04c427582c5929e244a025ca27012e079451e804d091e1244345804b0ae21e4435f40b7905620c400c8757005a02dc1808627058a0e1c0c7893916290c062e984ab09aa137428089b30a650b16313889f095a12bc007849310e61a2c13d862d0b1a1a9205bc00b001a13ac286858b09221bcc2e984ab09ba280c29985b3016e0c0416282c910d61e94375877d07321f0a180c387012a0c0414683168de713ac286858b0ae11a760a18ae88d2b05a429b465780e608ea328c72f027614da258c4b709721dec34542a3801a13b415188b8826712c425981330d1518a63d887af11f5052e25585370a5e02e40a58501008e1362227c44f166d17ce15f82bd051224aa2c3c8d914721c6416d87ad0de6242a205c1d9089a086a150c1550ce205963c68804820f10dc3af87e1136100b60b28759005a041c00c854502dd062e0ba867b0fce1e9a0bac1550cee062a082c703109a26a2016c02d02ca2bf400c8165005a05bc39a8a35020e030c19d817506ee0dec08280710892118c48d8ab702c21d7459a840a82eb00640b2802d02de079c34687350e4e28d4384810701860cec0fa880d0c5210bc1c380ef02ea0a84126840b940e0eee2ed867a85430ffc2f38a850f4e19ec3ba85b30ae105d6224880d08f2246c55b891515122aac48b8a130bf6055410382050b2e1f040ba81d5054201bc0b08113021e29443d785f30fe50a8633b844907fe08cc3c983bb0d2907d619d8381048608e41248071086e115408b8161110221fc55b8a130ffa2aac3af8ab108a60c9c442828b04b605dc2ee88e70d061f4442483ed10d1041e01681650032178c083816f0eb207d420585870c3e0a8433d8651020a03c43f187e50dc21dc44fb8981049a2162328c61f02de178c1c38657001a020432889f68caf178c30f867b01de1a7412689810cae25444a5469d8c3e024c41b440b82ca00b43ac81070bc611c4395849112f61a7426a867b009a102c0814587803205bc083802d0bc60594061833b0e1207d42c3837713f60414078810302361124218803508c6245c48a891b1426056c4208ab702c20164512806509ba27dc11984a50da6192c3f0821b0a32075c5814587820e102c2c387fb0e52124459385088b0f00b40b285e3081619ec3188019020e07d4217880d0e1205bc061833b0272046c224838713ce245448d8a89156e1fd40b0877f00b2228c3d3897b07f2123c3be440b803205bc01685e302ca18840aa850715ee291c4bd85b5004a1e9c00782c9143607420fac16f0bc60e0412484810b0e1e9c1a086b309ba16d425f4107805a07d40f3840b020e2bd23bcc07313951a7632a85e3128d18a60618af7085e279c116823d1236045c0378b0a8b0f0dec57b82428817079c01684af0922178c26a410781de040c248897b07ee009408384eb15f205543298978805b0064016816e83430fbc0d042a188161d6203fc7710ee61dbc03f8571073a1a2c52b82a10c5100b62a4802d0e6a07d203fc78d0f1e15c43bc839c805b156c0168165003201fc08280ef070e02043ac85490fd9098e3d587e280ff152403f42559026279a03fc02d04c6))) (q (ReplayFast.packedGroup 6 0x1441780bb006e1ccc3ac4037800a188400c80bb13f6034430f836f08620db403781550b2e17ec19d880d006e0fbc55c89171236284c5418ab70bba08141038353014a05ec0bc81150b6100de00c80bb06de001430f880d0c4227ec068843100de05542cb85fb067608cc08c864b08960c4c4588917122a246c2a281db03ae284c541815b10822adc1038a7102c20054113803700b21f543ed885304421eb43818683094a2c0c38e8518817701bc2a2811b000a20bc05d806f00321d640ba854108e20b24248897a8237001405d806f02aa1514002882f04461c7c0e88230817701bc08d80050c42187c2fd80190676053c0d5824d0c960dec1c0806d086e034422a89c50176221c16b88fe83570014310814f00de1c8c08d81550b2e187c2fd8019067608e4218880d0892118c48b89151236284c5558a89156e0c940d5837701a20b640b08205040e016c52886410bee14420d5c80d0862112423189171506046c391891515560c9459e8327142617e448d8ab712322a3403683ef08a6049c0b080c511de2b0c222889714a206ac0e2414f80de1514037800502aa20bc119864b08aa053c391811b0ba2188430f802d00320cec124880d062624540ad8aab15122b4c19287f503aa0b543bf8391141d01be002882f03ea01bc34b41f5800a01c641780b680df001441781050b1a01bc0aa85970c42187c2fd8019067607d411c807108622034224837708f2034448b891b14262a0c55b85dd040a081c0b080a502f605e408985b1958629444cf8acc83eb1634002882f020a188430f8019049a0dec3ac80d10e12079c34681f480e300142c6861f00320cec11c880d08920fbc23d8917122a246c5418aab156e01c42fd80050c420554417858d0c3e08e42188019067611241f7880d08f6245c50985f91232206448a8a8915562a0c082806f0b2e043c08985b10a021d6438481e70d1a16f436285c28bf3033455645c39586214c4d486830f5a2cf43f78323078e1e222dec68d057a0afc143828b04ae1a943b187d50f5a28340c386828b63042c00286530ba200b42868b0d080e079c2da869f11451636002882f0d2e001441780b700320cec00286210c3e05542e8882f04660924189891b156e245455589171506284c22584310bf6045c038837707fe03443d38161040e16dc02c8b2080e3001430f880d0c4210c441781050bf6006419d807102c2031406687590e12079c19383250d1a2cf447745878c9608da064c0c903ae08122b0c02d000a13222adc6bd059d152638487588a8300142f1802d0eb211c439284910a1a137c50d84f4828b051457544ed93661352264cb01012d130e30186450bf1110615e82bf0516097451142278afe0eb4422413988820a1c1934005800a04e411380050a8228d2258c73302710fd62d885b5142d0b160478960844f001409c8019058a089c002802d0eae11c439284910a1a13d4006817104610b162a4822684c7143428d84d4844f00140eeca350273208c3ac40b78e6a1d62002c019000a0dc42a480050e6a02dc3ac4005800a150409c802d03ba089c2878019070a112440980050c7602dc19d87590dc61d1c35a8279146e098c23d4279811e0882131c9151512098c2884227827200640ee83850892204c1c1837d000a1c8c31d80b7067617ec3158a4b161e279c2a08917122a246448e89df1426056c5558a89153214443fa866f0efe1e7c3d387630ee60f8413c85dd08020ef41e683d1024e089c094821b0816087457881d7125606e44324227825a165c0b4817109ba20042d8800f044e02740ea82a30405049e09382ab85120c9a151c17914a22b0c3db8a4084f3001400c81dd070a204c1be81390c562cc41174139800a150409c80050e4618ec00c81dd070a204c224837d085e279c48a8a890fea1dfc28887af123a2a644208aab070602dc016833b0eb220ec28780970dc61d1c270848f0d4e09e42dd87a70f3e0ed43be427990261c8c31d866f0c1a181413c851908a616945794279825208aa09cc0050e4618ec00c81dd070a204c224837d085e279c48a8a890fea1dfc48e8a99016e17ec33785bb0f4e1e7c1da858d0efa04e43ac41dd8a9200120d0c5b50f4d04ce08e8a8a800b006405b8133054607741c2837d085e11241c1880b005a0cec13c80970a1e138400287590e12079c346869f093615c42cb85af03420f8430285fd08ea252448b89190dbe206451186c50516195c15e42a3805a025c3f2869f13b1077609980b7005a1d642ad84d2826702dc00c81dd070a0df41c1881308922c3c0998a4b13ce245454488130eb21c2439381e70ede16bc3e381b30bae08bc3cf863f153904ce05b8759016e077413c8019070a0df458783830bf60cec384872d03ce04cc2b7862d0343165c34684491026279c48a8919123a2a2440c8a99045618fc33787f30fea16ec2e184c709921dfc3d3865b07c2264a099cb0f1026189c0d0813284f31d6401681e716721244286851d09b207be03e89ae83bb02dc2ad8104826715c41d385830b1a0fd4260879e820b00b43ac81e70922143428e89a4816f00b400c8757105602dc1b683710a92156c0824121896215c424e849b157e003a082c04b020a140427484eb1272277c26a830110b212b42578571012a1a2c2c680290d4904162868963058902de05b85410032) (q (ReplayFast.packedGroup 6 0x11242398917122a1ff45188a8315562214089810f0c7a0e944918931091617543a485df94ca19ea2eac42d0c262034383875f09fe2cac27345c385061d622ceca790fad161e2f185610956021c28984de8acb1d243ac4445905611122b0c9df09f9144e24b857089fb137401584d488ef10b423c418586fa250206fc3e9085211da010c5b100420d1419d80de82a706740cf80f991e6061206fc9eb000902a615e82b900ce09a2017c1d9129226f43dd40218b1a201c2d880051056208c304844b0c7e170c48b8915123224743fe8a8302b62aac5448819153219bc241853b00422a2c10e859d005e02a43d687b10f5e037c1be80f90fb61d6c3848735064a0c9c055828b05c223942b040f98f5e1eb42ce8575129224044a985cd07de06740de86290ece0eac51182b70d560afa06fc0050c121c1c3ed85750a26054a054c0050fe61f5c384870706fa1d6a017c59d0c7e16c4225842b0842177c2e2819d109218a44d68a7a8043001441586090b62208c31f88070b86247454c84830cde2454544815b089616340858021086210ac210842f0bbe03e41be85c50b7e05cc043807d001e027401787af0c522b840ce8218805f15943ad4021900e208c31f8005105618242e1891d153219bc48a815b122e2a0c3fe858d005e17142df851306fa201c2d888230c7e001441586090b86247454c866f005e16fc2e28587090616ec29d8919103224545448917150628c4225858d01be0084380875b0e121cd43f987f5024604743d7865b0d521abc2b682b9057a005c42940218c1209fc55789230042000c05484ff0bea122a010caaf1246240c498856d10fa1f5c3d684e709fe12142fa84df0916196c02c80010042175409540df900e20ac41185c3122e1ff4541891502b600bc2d8863f000a182448e8a990cde17142df85130b0e042c29d848312322064225858d0186027c27e81730fae09fc3ed824f00b21ec44a4856d15c2261443c887d0432037c0ce819b003623e409582b7057e1d9c14586ce8a2718fc2d8844b000a182438387d704fe1f6c3d889490ada26840c3830901ba036c06581eb10a6066c10c4309886a287c3b6402f821600144158609104618fc40385c3123a2a64241853b0cde245c5418a310ffa284c2c68513058a09e424284af0bfa05cc11d80c3005e081410387e1001e075c2bb80e90e0e1f5c18384ff0f5a0c2408045fd8b1a001441586091046201c2e18483058a121429d8917150628c43fe837106fa048c08e87070fae09fc3d685f9060e13fc12d891e8bf3037411d45878216001441586090b62208c31f88070b86247454c84830a7619bc48b8a830ffa284c2c683e307d20fbc28982c504f212bc2ef858706e20df4091811d0e0e1f5c3d885f391f224ac50e80db060d161e0b9823b018600bc1028207001e07642bb80e911f21c1c42885868bbf10c411d45c3904616c4225882b0b1a201c189847b07de08ea1b7c36f128116f61f3869a8b630e142c6c5550009054e48081528b0f0404183442383b2108a2b2c7090fe5158638086f10d0515363c4819d0786072a211c42304090e161c28b168a8b04a4599454195b608720afc21702be29b2244c0e91415120e2a6846f8ab20012222c76f02990eee223812904350e461018479065f22dc48e4235956a27ca118c231000a15742af85e4846315542a885e4844711741b4848283eb0f7435d85b3098107862ef87710f5106ae2ef87710f3d053e3b787de823307841974105895e003a037c2390abe08d2022c363063100de1f88829090500b6319863712910066257808109b90016002882f0eb2001401b8045020a091c00c8383023201cc11b837100de04a40168097090a0df41c285ef085a0cec22383ef08e62454555891d0e1211c4093832502721a3416c82d7110a24ac06b8177108504660828045023104160828005022904160028037046e00641b8810502521c8c0228587070a111c1c1837d005a0cec28782470dc605c42f783ef0e8e10b423986b5122a2464530815b15562a3440c80730436102c22981d71396131c2f9410580de01160028037105e011412381550caa1e342e8861f00320e0c1c2817511461d641da81b308021c943e2846e808b00143108019006e0e1411b81550b2e187c1b8844707060df419d880d020a053c18987230252192c48b891514d2056c5558a890436049c22983270fea076c0eb828b0f122bcc4d18909000e1c0c24487650089053e002882f0eb2006401b837d070a2c3c0028155048e17ec310838307de187c19d8ab9122e284c2ee8919103224545448aab150604140398237101a0dc422485970e12079c3468885024604742e18a1d0d021b142204105800a187c00c8037070a20341b884490c420df4417833b020a08dc39181290c962c24534891502e2056c4208a61043612940ed81d70ac9046e3998115905e1d6205dc3ef057d00de05d8545022a00dc08cc005105e158208ac0bb0a8a001441780370bc619ec08c8115017600b400c850f0eb21b8c41b866709ea16cc50d82c90f4d046605d8115000a20bc01b85e70cf6199c2a28005105e179c016850f012e1d6424886e3106e1a2c0e887910f4d0456002882f006e02ec08a85450bc6123c4c0867a822b00dc0168096817700dc037c005105e0eec002882f005a143c2908758806f) (ReplayFast.packedGroup 6 0x11fc33e854a899f178c30f89a70c62194c10e840b0ae215cc3b8848f0b2a06441cf819f11f511fe0318177022e0d3c066816111062a3438a845510fe2aac1938589050a2a240ad88810ffa284c2ab853f0aba157c23f863109a511fe08b84550bea1c541a78327064a000c10e821b08161fcc3fa86db0d5e133c23f45f583b6191410d458987820f140e2454b850a157c38a8455022e134c3188653043a086c3fa828f0ae2067c0ed857315e5134e2f189a70bf6187c0aa8627040e12ac4bc843709aa137428389b3143600da267c6d7078a169c35787891346237448486f905c111fe206800300021c541a7884d1212250c4558a41119e237c0f5829505c203342198a48851f0f1c1e2866882eb157405e862b0186031629f804b89a6012a05ec0d30a96001414780bd102e2044403861f11e102f606980050aba152c06980bd000a0a3c1af80cd01a20314061853f05ea045c0ba847f0603001438a84470bc617ec30f8155060210c42558917122a246c26e8a1315062aac5448aa30bb20c9c3aa86f7052623bc0ec844f0126080c0af864502f608220bac5e3104a093432c867b02aa05d425581d109b902f6069854b018602f4267853f05e90c0630f8431062611f441283e102e90bd6180899d0e76055431382f48603012c2fe830102a9133e05e80d3000a0a3c1af854b019a034406280c3022e111c29f874d0ea2105600282e9086229b448b891515062aac20a85fb08ff26740254415864a1f6c3eb868f0db6103c14942e9905a2bf205ec0d305d101de31e887100ed02e604b850f0926003c05e80bf0172283a18bc1b103a50be6301861112910b2e0cd821c851f0be4068854b01a611fc1474229900608a40aa428f90060fec1478373059609ac20a8588806f0fec40185e3006e1ea217cc0c301a603442a5847f05d20be418b83fb0bc61e9c3d4803707ba1aec0fa8a5d099e137201bc3fb06e600dc1658a5b04de1df42fa8619134d0a4e192832705c2237c4a1829307490c5e17483fb062e178c0ba86590caa1e9c580878b128d133e2da81550cf6133c04b46698fea222c10e42f98a96200a01bc61f0cd20be401b44e3874a214c49884e30ad9199e25581551315195e376870b0ea9138e27184c28ca309a446686828bfb050c4bb447f81a600142a580c308fe15742fe463392fa003a2fec5e3049217f44d381550a7e12ac30284d509ba286c4d9462789562692302c9a5080d17f62fe853f0ca517d62f188030bea17f633389728beb16cc3d3447f8a96034406980c308fe14fc32c447f85d20c5c4d385f5090211fc0aa8a6308360c5215dc90711de231415d45f587e20c5e40185f485d315740024037806e0ba418b45f582ea269a1cec321064e1b6417042e98c3e19a43f287e308360e741db831905d20d8a17cc7e3062e0ba617c82e8862f19a430f87e5062a0c5c1b9828d0062025a01bc397082a0d8c1cd80368bcb107c21488f88bb31bb44c3428f86c20a6414743a383b6080a15dc2bd05760e8c13445d5895613722dfc76f0f3d152e069855f0009060e29784af0956143428784930de6003a0c0c207040a076c0eb81d90e62060c0c08a4111de1144193453f8a9614fc00245858df22d0a2bdc0f712e90dee0b780968283168435689b0822b1634010837b022a08bc4158831085e00143838609067a008440383ef08fa245c50987fd15061f5c11580dd040a05044b6875f0bee1eec4468586828310bc403833d07de11f448b8a13000a037407f870702810dee2c6873506e21d6a110c4dd0b0a13620a0c0050c120084403833d01ba10dc41883ef1572245c50987fd1506081413f87db0b0e24dc1844115818e00ec43a40cf801e2164176403b818e2504403835b000a20c4417882b068a11240108609022a0fbc23d8915123224745558a89151a206454c80cf095e003c0a0875b0e12079c3468555013a03a4115817300b200ec2e285bf044218cc1bd8289050e294456f81c486f70c8c15b82d50d6108863fa8b110fe500ee33785ff039a072c31b8a51051200ec19340cf93be031c4a0882f0042137426a874b000a1254351872f0aaa07bc09d816b019d04560638941105e00840028555045d033e20380bf061d031e063811503ce1d5c2bd80cf0bd2088426a869f03a22a12067c4ab167e1752063c37b06fa0cec1ad800500da0fbc2bd81150e1228d40f387270eae112434685d9019e034c2f2847b018e246c5038ab702c2042c20385e309ba286c27945e5901a1dbc2f187a903661f1a067c68d045a031c406876f0c461f92063c11708920fbc036847b122a246c5558a89156e114c192832702c20a2414580cf018e2b0c47789a90db61fcc3f786490f11176625780950bab178c4ff84de822b04542bdc58d06f9158613683ce8a270fbc23e435b86b6021c2b084ab0a2615ea2c3cb2912da07b224cc917123a284c5418a9901fe081c3ed866f005a2684476435b8b1a022608a87350112161c08b800b03ce12641ad8a3508aa1a342b087090956004400285d5031e0d1c59f80d5110a05641a945d5822a079c24c897a811308dc005811503ce12641ad808904590d6e42c85e509bd02262b084ab011215c2087c3d30981022600280d3022a079c24c868d0ac2149c39a8a350e1212ac008800b0ae6176426f8239031e02241ad83ef085a))))) (q (q (q (ReplayFast.packedGroup 6 0xc9c191842f023a0b821b7c56b0ad217b42e6866e86a7120c2a3855306a6023c2f48715048a206c3aa836f09ba0dce25784ab15ea18921b7c483011e154c2a389390dfa03f4025850d0b1618b411d43538d861b2413c82c50d0612b424886d30d150d2e1f1884886671b7416c84e486231bf437d845a861b25b416d89b514810c061f28a4085f7207418082fb0f3d03c617380f1061d0c062ed848313bd0bf612c830c829b0bf417d881d029a0fc43d0414d8f7e11640a6830114f90c361f689fd15660afa180c5ab14950bf617d881d0f3d0bee40e878d077d02262ae808885bf1adc16742b1866a0b0c19c42318b6208c214ac4c10f490a3e51d830685070b8c4728682849309242af85b084c3175c4f6423185060dba0ddc61d0ae106364bc857082eb0084417415184b6121c0a8415987260a1c1ce40e187da098415f40898aa20012005c001000a15440054065943a238a005c00101c2002c1a583470075002e00080e10a7e002c001c82f0005002e29f80010016038441785e3011201940ac809307fe0f7c3d485930772065a0acc00100160384032824d0075019600580e1000220bc05e811702ea09242a4835302b201920bac3871281019622a8117064a0b6416d8ab1064e14fc000800b01c202f400285c30076079c2298289051624ac3468683110a2124032843302fe058444087fd10ae13e4444415d8c261c1c3eb414b8c26081a072c433060d0386000858c8017000400285550a7e002a03bca9d0f4d00ee14183811281002e000882f0016188c2f189c2801708f400082430696001422a8117101a002c03b803b112501de06a842f15260582005c5e300b201b426e897b095a12ac2b8858f031a228c1f984c08007224c06389408003155c00180e103361c5408b834f08aa002c4cc8867064e0a141928ab5066600042af814b017a028c07282fb00ee202423c8242829705842ae807700b2275c03681bb101211ec400880307f60b4416787a908ae0dca070c715022e0d3c22a800b1332219c1938285064a2ad446187610666263c50980030002157c10b8a71043a103405586310c9219142ae855700ee03840b0805b074a22a40f5831314a2134a070c0bd02ba03840f586210b12071445489a707d60e52083c6c9144501de2ae853f0aae01da005c557001503e60bd817911f5002e2ae855f001614fc03bc61f105a178c012c67b0ca62a94247852303c206ac256810e8017157c38a834f1012157429f855700161d5437e8025006f005c02540258abe186455281550c4e12ac29786210bc620240018001069e045c00b80f909ba003404e8a1b060200da005c55f0aba178c2ab853f00061c541a78455022e1d4400580250bf618840aa80bd086e165c25584dd00b20584440887f14261ff45558207060e0c9c0bd86930d56041a012c5e30096009426e8989016100961fb8025020a123c28184d100ed041628484d5016a041204ac90913061b42005c55f002e012c2af80f9013a003400580170bc6202400180010e2a0d3c22a81170c3218840aa8aa50956052c26e8095082a00de01b82290d6e0aa207cc0170bc625cc02581550956189c4bc84ed09b901de5528406802f178c08184af1296137426a8aa507ee140c2034003800602f4000855f0e2a0d3c22a81170aba155c1248811002e17ec0aa861f0b2e10c41898917122a246c5098a8315562adc3f08207040a17641938161044e075c01c87db00ee1bdc47740178abe14fc2f38017105a270a031c7711549005e001855d0abe14fc2ab8249002e02f438a834f08aa045c189891512362aac55b8aa3064e058414280591272018c1ff82d1059e0c345134063869e115408b8715064a0b54193881100020e34229828b05661d5432b86f70a122be4188868311de124c14082df073e212200bc0bd00021c541a78455022e204421689f3122e245448d87fd15562adc192832702c20b6c16c803900ee161447740038abe08f2000c55f002e0004031823c8003005c23f88110aae1c541a78455022e000407c816110fe2adc48d8479085e000a07cc557002e157c310853f0aba030c02540cd88aa0e4c3d8844f0fde1f5c3e986490c8a15e45794003884210ac40880030e2a11540ad8aab15120c9419380cd115629041e2828f042e19140f540cd8006238417086810db61fcc3f78649078e03e2000c001069e045c066817502c1033643f8ab7110e2aac48d8997064a0c9c23d847907820e842028a4111662344488843905fa1d5435582b10529005e23f88110aae14fc2ae80030abe1c541a78455022e033400b84cf0462058443f8ab7110e2aac48d8997064a0c9c23d847916121d541e083a1083e1b5c56842318abe155c00b853f0aba187c11844cf8c3e033400084cf04620582267c87f156e2aac48d832708f611e435583c105620e8420f8ac9052908c602c806500c602c44c48b40802f033423f88110aae14fc2ae80030022157c38a834f08aa045c2188313122e245448d8a130ffa2aac5448ab715461f84192816100b201940318017002a08c40ff8207081a18442678751019e2d0418380f10ccd133e3aa86570dfa1f3417087f311be1924481447f8abe090c29f855f0aae0924031855d00221c541a78455022e03340bb8161110221fc4418a1302b62aac5448a8d064e16242fa84cf1012) (q (ReplayFast.packedGroup 6 0x1cec1a4809d08aa06fc37281e5018207540ab85c502fa008c10c81b7117e22f446082870796236454689d30a821e0415e82b7038a1fcc091839a80472a941a985c50cbe1cbc0c185ab09aa124439d8455000a13740488349025a2bd40f7805909fa203c2cb86310e1206e401186c305160af440c899112321d5423d81c10c5a1bf41bc8310838307542fd8005069218ac0e081f305460a0417541b788aa00141a48219117e22f446088d9151a274c0e281c303c505f6552820106a5055e2fd8455000a1374048834903de1354242880f0cde259c4b889651186055c54482190fe605f41f083ef07da06dc3d287a70ec620a42c0862882fb17ec002880f0cde25c446d876109ba02441a48059039a05f40e1c6c3132505f64b28a8909ba02440f78005069211544b8815700b21354242817d03c506fe1a584070cbe1cbc0c185ab09aa124439d8455025a2bd426e81ef012201642428005154a16cc2cb83530c621c2418d86a7061e05f40e18263004608640ea80c105aa060c39d800506361a9c1a48aa5101e0d4c39786310e1206fc0e2820187c20fbc3d388290c5a08fa0dfc455114222743748a8906462a1c3f982870bee2bca011c5fb0cbe1cbc0c185ab09aa124439d845509ba07bc04e800501220d240968af509fa2a9440785b30b2e0d4c3188709033a066c01188b513a2246c4b58a870fe619bc0df878915e611ec4d187af0bee001c31581c11052080414087a701ae0bac1f840238bf6060c2d584d509221cec26e809100b20014552865f101e165c1a9872f0c621c2446c80230cde25945448388804723641a9872f0cbe060c2d584d509221cec22a800509ba02441a4812d15ea07bc02c848509fa2a9440785b30b2e18c438481bf0712273c4ea8a13156a11ec11f819b033a17ec04e862d004607044148209143a0a043d381db07e2080c20182eb086623e2011c62d038220a414087a707e20bac06b80228713067422a8349150e0e243f9426386361a9c22a84dd01220d2402c880f0e1222fc45e88c111b22a344e98a870fe6098c0e2819d07131e2457989a30f6a1edc484839302a5070e1a981830e120d2c2038631154a1cbc2cb865f0b5616cc26a848509ba016404881ef025a2bd4248873b000a0c6c353830f02fa17ec22a809d0692203c0e18a870fe6078c1e1819d050e055c4b8866f0a82048c1c48219117e236415b82bd0737007c3648a2c838717ec32f872f030616ac26a84910e76115426e81ef013a00140488349154a203c2cb83530c6227544e988c3156a2a6433781c3037211ec10c821d024608fc0ed8a50871317dc208839a83c71154002880f150e1fcc3c48af313461ebc3db862b02f223ca0bec5fb08aa00141a4880f0b8a19bc4b8896512d21d840ab8a89150e17ec2a689ad02fa073448283e103c505f60bd817d0c56113c424430f8696101c2d5812d0711055e43388c3033a0a1c10c832303aa055a175c37905d60c3a1cdca5115c10e4e36480e084c70f841f783ed07ce1e9c314882883070d2c13181830a6612bc1c4caf50a1d0d2e27581ef1271098e0c1838907260d2c4ef8262872b0a1415e4339818207cc20b839b054e0ce21c9c1830a6e14d425584e909d615c40f7858313ed060e55d808701ee124c26c85290a3e060a1c6c76904110e2607b8af50a0a2aec56b43438686245c48c891b0ffa2064551830315ce1d52147c25b01ae0a3c2ee438183f20722017c1db005d0dce255852e85ff1ba419142a388aa203c1b9821904360474151866f037e06f415e88d51032284c4c882fe86e722ec45f8a1315460bfe17f87548547259c4b8896b12ca284c4618aa3151208643aa87f3033a066c17f817705450bfe10182ff04010d4e04785e906a6123c2ea857086a7023c26f434b891e14042b884ab0a65063624785010319089e113839103b21eec4dc89030eca250a162c7370a4a0aae24f850c83fb1b0451140df81be151c09e84830aa6023c1b98939142a14cc29a84ab0cc9037e06f84830aa60b14247885d0ae105fe1ba80fd02e61d4c55d413386ea05ca06fc23b03fa0914225881b01be24540ad813281bf10fc23d80df083e0d2a099c2450266120c2a3855306e61b4c0bf835303fa226c04787150c7e112c40d8a890fea1fcc1c082ab072610442058219024606a21c0c5f70bea086409183c903510dce13c82c5095a124434542ab8e2a18fc225881b15121fcc3fa8aab11ca1ee44dc892f12060dbc19182e116120cbc155436f85160a1c3c442ab8c0e1c5431f844b10360e24584842d123a2a643378577040e030c06b817310a6042c155417f86a607f424185e90e2a18fc122844b103620e41b78917122a2a0c0ad8aab15121fd43f9844f0efe1eb43d7823b0c1a10c4099817f0dfa1f6c12fc7630f3d04ce0eb813282ff10c447282e1064a0c8c091828b050e214c579884902fe097c3b483e9075d0d4e0fe81870e2a18fc122844b103615ac1a9836f122a24740ad8a8915321fd422785a70b36087410c866f023a18340f5436f887e11ec210842b06950d4e2a9854709060dcc13c41fd8aa6120c38a863f048a112c40d89bf12aa256c4d68353133226344cb88c310ce2ad45448a9908f211ec3fa87f307420f8c2048a4111c20dbc1c087890ace169c2cd82190cde1f3c0fe861687031024340828b0f72) (ReplayFast.packedGroup 6 0x1df20c5c5ef046e092c0318023000a011c00e86cd00561ad435986b70e7a1d0434286890316176c3e0818d0cea14c404281f1032604cc17881a70f4a0b7c0e0c3b70ef9069e1f98a1108da1072099c0fd0265064e0428247046e15bc0c987a507e606bc02b8af50c65064e3cd858f06f60b420c6c02b0d6619ec3cf8521154a163c284406380561acc30f882d0bb619ec031879e8317008c0028047003a1b3401586b7157614940b1816702d2142c06fc0310599007600e824700561d0439e801d0316001406f822e831700141a68244803b00ac3a08023000a00741a685590495007600e8023000a15642f740cd8dfa10bc54b8754803b00ac39e87410e1200140df801d03e61124216822108f1010e21b81d905ae104a00ec1bf00561cf43a086a70e12008c002801d0b8e1704174824b089205342188917122a246c5418a8915461d5432b86f7120e288c484865b13360be44d187ef14ee0e3c3c4401d819a03f40df802b0e7a1d04353870900460014125844905d205342188917122a246448d8a1315062aac5448a8d11222a8c3aa86570dee241c4a18a231212248c4af8927134600fc2668485012e17ec0aa859700860074246857d0ad205ec3ea864f0722071c3d8821503ae0a4a00ec01d1559010e3fa854d046d00fe01f84a90b3e16943fa403f808600fc193414d8892118a066c0fd00561adc011805900e60dd4166817304da2aea015c1bf005608da03cc327064a0a2c3cc402b83e606fc01582e880d3076c2f68204805717bc034804700561c240118005086201e40618af501fa00d41ab86fd0626245c48d891d14261ff455183070eaa095c36684c7098a033414c817c819b1b0436386fd060e0c14594875f1446287400f8265040e0c3417c8649034e1e0c2d4407980d2112c023802b0e12008c002843100f20334366835d0626245448c891b1556224455187550cae1bdc0c0814d122d060609e836502e505365098023000a1b34384831b0d0e13a40f2850d0bf618640aa848509422a942cb8011029a042c091811d080e138c12384a50b8e01cc266414d864e0c9414588ef109a028c0c040cd805600145178375063605cc3728b13157501e621880690896011c0158709004600141ab86fd0626245c48a891b0ffa2a0c5558a8915461d5436386cd0d8228bc066831b16521b4c34384e9136a288c287850d0bf618640aa84a10fae1f6c2cb80110cb628743b4812314820a441934069808e00ac3848023000a1cdc3a1868d069a091c2f780690862012448b89191236284c3fe8a83151a20645518079029a05cc1628aba829b19640118005029a1d5437e86ed06ea01cc0ea8201057a073414585c70b822134511873105f20e8a0a6c0050d9a176c41283750cf61bf42fd81550fb61e3412f40798bde091c3848005018603f437e8b290eaa109426584c70bb620940c583e1139501a630f882113990126223834d14d9011e002814d049620440348736805700140158047009a06fc131804900f21964408824a80f3082c345824b00d30014408818c8093064c015807b008e06fc0f1807903aa008c00286cd009a00d402c8709009209c4105868b0d1a07cc14b844708f6245448c891b15562a3440c8aa30eaa05ac02c8023000a1b340f182bf04ae1c240e084470d9a17bc03488850dde047451c42978e121d0c225847b122a246448d8a89151a206455187f50fe616f415e87550d5e1b5414b88550d0509c60df8270841b0bf4002844b085a11ec0ab8917122a246448d817714261ff40ad8a89151a2064551827d0b0a1fd43f981cb057a1d5410686af0daa1bf410289070bda256430a4049837e0124138c521154a18640b5850e809300ac03c80230b82171c2dd819300f6011c0df81e303aa0014366804d00920164384820b05461a2c346824b089611ec48a8919151220643fa87f3057a1abc32d82e8832700ac03d81bf03c601e40ea8023000a1b34026804900b218c413181930b7605c412582a302d609c2151c833104a055441a42718e120014225847b1232246c40c8aa3057e1d5412b82e90dfa0c62131c1bf046d064e015804d008e18c4105807b037e078c03c81d50046001436680590e1207cc0b8816b0bde064c21685130443246c55187550dfa0ba20c9c68b0d1a001436682210e861914324844b08f624645468819039a27f403482bf02f6064a110c319088e095c423847a84030af415f828b0752007c32841f3837e092a0f1c00506ba092a0eac3ef0495020e537864c805706fc1258af5147a00ac2758083010a0fbc002835d001e00a43bb8af50e12187c3108817086211f448d8aa30eaa1bf40e0c171063106fe23780228057008c0028559005505360028815101e206c0a6876f0e6d00ae0b38af50a1e008c30c8155154a101c2d685b5005506de54a875480572bd428786190cf22bd4015850d09421a7c3cf402b805614320c6c005102e060e3b782fa82fb0dac166402383060d2c01184af0a56149c57a850f031a14320abc3ef0a262a3c0e6412d9292268439888e106aa1ec43d6865b0d860b8c3aa898f0ffa2a0c18187db07561db2060c6db0f75008e1a580c11576008c11088950b0609c2060c08714e9008e2b8834b080e2a941a9872f0c62060c38480050b2e197c2d585b3101e135426e812d0922016404881ef15ea))) (q (ReplayFast.packedGroup 6 0x218206fc9bd11c61eec0ac87d30ece23e2017c005027a00cc01186cd00ae0154174824b102e10c4085813b1576010c024891714262454555891b154601dc38a815b002200bc30186110106087410d81d70412091a017c005027a00cc01186cd00ae0154174824b102e10c4085813b1576010c024891714262454555891b154601dc388871500c6246440c8a8d1506004406f81d7005e1bf437b8afb0576018450e402f83ae076c0ec84310fb61f5c01782270b8e0fbc3bc40df827a001401980230d9a015c02a82e90496205c218810b02762aec0218049122e284c48a8aab12362a8c03b871502b62a0c10d839101be1f6c3eb857f0be2020a06fc24b02760014174813d0092245c5098431040a205c02b8043072224540ad810b043600cc01186cd00aa2aec555891b154601dc38a80631506004437e86f715f621dc4a280e30c9a028c2f8832111fa1f541d688ea80ef001403180110eaa0c9419386f7051623bc4be8a2303ae028c2cb82f90409018e38686ed0ea9015e0f1803280ab001400e803300461b3406180fd01ee2aec125842d048e05bc03980550c3e0fbc11b835515ea00d407585db105a20d433d8811089618c455285130ae61dc448b891512321ff40ad8a891032161415f82bd04b2096c142827d00ae1c54543828b023a08343f9859b1459015e17989e1013501561f78355102e1bf428989171232246c3fe881915460c1415e875505aa0a1418e809a808f168c10d4033806607ca021c13b088e04f2019c01d000a06fc11b824702fe2044225804307c200cc0858abb027a04dc0b1816702d2069c38a834d035a11ec48a8aab064e0a14023851f01be1432023c0470d1613a455486710a5d011e142804701be025a023c1550cee19c43c885b88067010c0df85ef048e007402b80330a6614dc27484eb154a19c4042813306f605cc07b8af5008e1a2c14f89f0808f064c3ba86a48067015c02181bf0bde091c023816f02e20b1c02a818b004612f42b7865301da003c01983b3032901560238057037e12dc098404780ae06fc02a84bb096e2bd40aa8173008e142a02ac057003a06fc02185ef048e01dc345818d00c614d40b980f715ea141402a84b9059a064c2b8418d8ce2146c2844077803a008c34384e90a6a194c33884bd0a160024026805513e203f202bc043037e063403b8056831b06fc00e8023001a13ac0768533154a194c33a86730b1e293c25e4057803a091c11b8085024214cc29b8503154a194c0b9849d0586003c02b83d1035d01de0df801d00461a1c34484e90a6a14cc5528653093a12f40268055026627c40b7897e808700140bf8811037e08dc225818d03fa04cc1ab85ef085a11e448c8a8d122a2a2448b87fd03ca1a1c123801d00460644517817304021c5403b80ed0a6a14dc2708121038e1bf402186df165226d426584c703a906462f78247003a03dc57a816f05a20b4c02a86a10d4609cc29985370322141455286730b290806002817f102206fc11b844b031a07f4099835703ca1a1c00e8a2f02e61c5406681c712fe126c2758aa5024214da0fec1bf02d6021403184eb154a19c433a86730a16163c3d441e5831a06fc11b817f0896001440885ef02660d5c2168479122a2a240f2820103fa28bc38a80768403007407685350a6e2b0400740778c6219d4339807683fb04cc1238237003a2bd40b781fd05a21a2c02a84e90a6507f625d82d3053e14dc02b82510ca60e5c0d741e5800a05fc40881bf046e112c0c6813306ae17bc216847912362a8c48a8aab0046004407b8a2f02e61c5410081e5050a0b3a0f2c00506ae0c9c1918123023a0b6c50e81fd019a1d5430f86f903ca288c353868a83fb1b1c0fe420182fe001438a8811037e08dc22583570bde10b423c8919151a245c3fe82470046095c01881c70dfa03340218b2906061b1c36084cb098e0b6c42681d593960fac18041c78c3e0dea0c6c1bf046e05fc2258005102217bc0858abb027a059c0b48715069a0b4c1368b09122a2aac502417f837e007432c8063031a2aec0b1816903aa05fc29784e916461964031801d0d160b4c018809702aa187c33c879482ff06340b48163026e2aec0df865900c6008c28f82ab02fe19dc2d6850b006208020bfc18d027a06fc2f7865900c605fc2168237003a0014105861f038e29e4024420b904a20d20eac1bf046e063409e844702d2058c09b8abb0bde1964031817f085a00141ab8247003a0f8423989171506069c0e381ad03a9080625e81f18d7a0b320eac50f0a3e299c4be41ad87a206b20e3c659000a17ec0aa861f0cf2205c37e87950fae1a2c3d584e907ea14ba0d3c68504ea0f3a0c6c1bf0cb203b42f78063048e0074500853509d204840c680f715ea05bc28284bb00aa12e4345857105a20b340c9c3b10d4206442ed8594831b06fc32c80ed003a14d42748a01024217bc0318247004605cc0c6800f0326069c13a868b096e25f20d3c55b097a16d41bd861f0cf210620c9c65901da003c0b9801d0a6a13a45008121058e00cc1d981950ade25f20c6c1bf0cb2018c0b980ed003a14d42748a010242062e25c813182aa0dea076c01d026203b2031c01d02ce03b4042404789d60212015c77105f5007601180050ab2018c0118005008e0074366802b0d661a140c586190cf219dc3d3879f07f2) (q (ReplayFast.packedGroup 6 0x29cc08040db821e1372035c0db00d507c606b80ac819f0d6c067407f903a296439f87ff0f7e01fa004c00904da07c41e7429782e20c5214ac09106d609d4400817309222bd414c89f0830b20ac0c241c79056071a03ec07d036301440d842938e2e0c9213fc091121a04ca03ec19100f909c639b881d136d09461cc846683cf137426f84ad03ce1d6a0b6c361028e0a6416882cd142209bc172873b013501f62dd85c900fa05b42e485bb04a20144135c115018d099619a809b0a6e1af41ea425189120942129c35d069a09c2128c375012228bc26e8173095a158455d416d80a205b203ec07d05d905b62dd85c9048a0994129816d04d616ec2e4824504ca094c1ad816d095e003c05984ad022a09fc26f8191070603cc127805303ce04fc4ff8251079d079e0f387350d460f3a13fc5c904fd05b626e816d04ff04540c8809082db25040c8816c84eb024426f4271812228ba135c2630b7617240878609048a09c43d4826b0f3d09c621781d30ec61f6c0ee875913921cd455a825484d7172425684ab04d5094e13182450b9216ec0c880510cd609c44158275067e094c087c4ab095a07744ec81cd021e16fa129ca3706b62aec26a825308f62454544827f0ee21dbc251427f90561e7c3bf87df0f561fc43fc84b484e306442e4805104e2024408a8171128109d6028819106e2276a129c4470892094a139c0db158d09c6122842f03a606442e4805106b62aec33685bb09ba05cc25584ad06760e0c08a8513122e2a0c3ed87630f521e7c135c3d309820772132c81310360772131c0510009098601180050e6e000439d414589aa13f44a581450e5e101c280825f8a06012a100c4fd001d009e0138594820f1b0c08341ff84020afc0ff82bc8493092c122c0510b61089e06d80cb143908561bf821484430f7435d82a88433024413782d2842b2c5c028824a841b1b0c364868284171134510420187da2b720ffc25d11d507f6124824483f707ec17140af815e0b82095c219043a075c09541fb91ca26fa0f9c2db0e1a0c920f4c1d903fd0436088810d1439079631e887083c723ac15e41d58e121c5455e41d38e0e1bf4002406580ca0b8a07cc423040a081c0ed80f8839b1dbc3d440ad88660fa41a8847d015a015a0e3c371128106fe1b88a290e6618ec39a4003800606120d8c53b0009000e0c8800315d906be0c8822c818f25040638376800714fc0448002835b1dbc2df87f715a9069e0058232834b0ffc04982d2825b202409641979276158a0cac93f0ac5064e00e8539000906462af858c831b183424c418b801a0ce203fc81d00fd05fe19e8a3880f30cf403c40cd902e03320a8c33d088101ae035815082df20941504061824601820aec43702b905a638a854882cf03542fc416586aa1612063c0c713f5058e40485d882bf202432b4139868a04e209bc80b04fd04c60f4800480a7014c115403b8b6200ea00ec089003901462af805081ef10ac54f40ed8e2a03b200ec4830a9e150c00e40e38f7621344dd4021848e0084028c54701c50086123822f06fa014401089408143111c094821c811b081c10180a103d9014611d822f011a0ffc1ba80f705a609bc13682d1026215bc2f08051001e03a409b87a50b26164418b40518bc215bc1ff82d304de0b4414e8051053e074c2c98295159504c604683ff06ea03dc16882d304da09ac1378197026209840e9413787ba1aec34582a9054904c602883db036216dc2eb87a50f4e1df441540fb86ea03ea07bc0f701fa154c12340f781ee02341ba824702e6151c55d40f787fe02341ba8b1e81db1c24389845f01350156228828705fe0152072c96d1476108a01ec737100a285c52b87bd0f7e11a4345857107ae00f2071c5530045037e02f812303360a2442d4063886605e4103405784b2039202ac45107ce067414388f4804700140118559003900f625b85b880671dcc17d402f8cbe059200ec5ef048e018c00e802f05d2092c2188005102e015402b802300661b341f780730a26246454680eb007a18640aa8aa50a6a14dc27084e90b6a12dc345868d046e037c412841881bf0fbc40b84310a26246440c82bf04ae0af448d8aa3122e2a0c32b844b098625240718a23019a0a2c03bc365063100f6011824b00660fbc039800505d2205c21880570a26246454680eb0d9a206415e82bf12362a8c48a815b122e284c031823701be112c32b80770fc217d400d809f007a138a03bc05705d200141258817086200cc289891b1546008c06f823707de01cc48c8a8d01d6206448a8a89122e2a0c031802f00aa01da075c5c702f6073203bc005102e008c01986cd0cae112c03983ef057a00744a480770c62038c3fa83c70d5e2bca071c3ef057a0a1415f88170e2a1c3c51186f701c2097434c83650fa60cdc04d862905ca0ef42354077803a03b429a80770a6d037e00e802f00aa196450080ed0a6a01de2748121012d018e11b824b05d210c4002881700ae00cc011824700870fbc03985130b82067c548402f85d2092c2188005102e015402b802300661b34085813b157604f402180490022245c48a891b14261ff4541815b15562a8c03180770e2a1c44017856b00c2011c0ec81d701be214c4df86830f761bdc3eb4047808e057a06fc1d903ae07ec4298a1d0d061bdc2c280de80c3018414481a5094e) (ReplayFast.packedGroup 6 0x11c17c4147808a12bc0a38241036f0ff439d404b800a0d7c0078811008a098c014804a82f3003c022826302f202c4126809281630114131897b038601140584179808a178c00c862101de0526022896e802f14fc0228263002e0bd2090c90d0529003e13182370a7e003a013c65d104a19ea007c0450292098c2f18a07001e1cec2488179028a147457c400f808a178c29a853709d224e427584ab095a12bc09081550ae21a2c0078775004d060e40387e280ff1cc4520817b03d100ce015818305f600cc23085710f1a01fa0dac6db03f506861318236831702ac45640a9800a0d741238b1b08960bec01984610151029e50e892b01ae0c1a04fc0a7013e0c120a1c59b0fe904be2058ad90415042e22e82fb015328243df846480ef19643a1816f0cf5016e14388d2808b0074002400d801a05541fd88030ba2141c04481a109a900c61fd8803044500361fd880302aa174430c861f001a00c43d440298c3e186400680310c4200140228023005202f433b86790efe1e7a018c3b70d421df2014c61f02aa003402286550cf219dc01480310d42016a018c67902aa1954310861f086217ec002873f02de10ec536891715061f5c3d5878d142d00a60e98365006205cc014826f0e7e02a2018c023026a09ec13b80310e7e11842868abd0dce27e2014c029051a016e3c6879e808b18840aa8619049a179c002801d0a7e07e42558aa510b2050c2984011836e144a006c0110a7e00440068089029218644c0820102a9004611b800d808a092c022805b0046188430f81b502aa17ec00288170022042c03b81d3001a20941238513122e2a0c3eb87db032604bc3d587630bc6086c0b883f509b504be011861f03a6064c41284910e7e14040aa80050c3e205c2fd82470f2a144c0b7868b122e0ca45418a430dd5003630f8045002217ec0aa862100b6042c03b81d3000a205c01181b5048e144c48b8a830fae1f6c3d587630326085c0978679001a1404248873f0f2a062c177868a801b003432a850d017e086c04d879507b20a9a10dc6a50e7d085e2f1802302aa07bc09684db0a1a19e41fa873909e904b60f78493026a05ca085c005004606d42cb80770e26205c225864b0626245454487f30f5e1ec448b8a8302c6056c50980bd03a6033406487db041a1b0c364812d109a15fc3b48a41040e0f2406b821d024a214a008c045004600440c98090817b205c189844b0c961c4c17b8914802301141b58247000a187c40b805b004618840da85fb02e6042c09a80110632074c0be832d065605bc189844b0c96245c48a8a131506056c06487db165608741c6827c80b7001419d824b06ae0c62022c00500b6284c48b8217017a0d6402240bd8c42016c45a8ab7017a055430c80890bc614fc25581f900b22a940b0810b0c09085e310861f000a0d7c189821280b7188405e861f036a05542cb86190bf6001402d835f003a14fc10985e3095607e4552831300b2246c55b81610216044429881b910b1084e0aa8655000a007429f84ab0e86189c2974201895618120fcc4ab0162136c0e1c4910e75016e0da80bd040a075c3f08207038207f40dc817b0222016c398894911c22684022835903a6058444087fd15060c1417186db0cfe23b43ec41b9840a081c3f08b24836b10dc218836314fd05e60aa85cf11ed0566385870f10990006000862704be148a000c9df004600142b785330a5e197c3978001028e1a7410040e18f161e3425e40a986ca0214173883d0582026a00ac44711220d2414288531252287446580150ad617d40ed821b042e18c431a86430be217ac0cc819d0bca11cc48b891b14262adc1018205042605e40da81b90046070c15f80dd053e12a413488210d22133403a85df0956299a00ac447151a0d241428a1d002a086c10b8631033e06741048a510bca11cc48b891b14262adc10182130bf61844303860f0046192c40e89f50cf500562238349050a28740548473122a246c5558ab71546084c00a8afb064e2ccc19288ef05aa1b5c3aa801d100e206c40b881100ea00e429e861f01fa0a5c41b40158692111c054847312362adc10989151556245c3fe81d9050a287447180e102b20a1c156883f02f2005443286f9060e0d0c3b1876701ba204417d4159857209741ce40a9888e2a341a48285143a238c46589a9085a10a40fc85e504fa0a1c0ce8159015207244378aab0cfa166448a847b10221e1a142c28900be0af2109c06d017a0582070c2bd01c20a1c520401587de111c1a48473123207640eb805f143a214c4718159073a20fc15688650ed615b41048015043907964d381550c4e0dca0e0c42703b2081203ac051003a178a01ec35d02ad00e61258659103a19ec11b8a650c361e343cf87a7076a1dbc01e4015803a16642d18213054a07640eb86470c72084432485a10c62165c1518285054224645468075002a0f841f780910bc6209413a867b0f520e9c167869f0382299200ac1cb0392005401c883e80eb0a1c1f282910396072400a81e500e90a8e152859705520a8c1908aab122a0a8653682a085530f944368915113a0e0423942a5885205e41f581c9151e11ca151c0230ad6165c42489bf01820a7c150ca651042178c41a429f8862184c40b8a6d0df6167214ec1d301ba184c50987fd1506081c102830702ba1f6c2fb857f0b0e)))) (q (q (ReplayFast.packedGroup 6 0x6e32085f70fe5005e3a481cd13b100564178aec80271c3c3aa400d83b2075c03240078fc2271c595400585320a6c25f40018002098c125853f0002098c11c80450bc6001c41386590cf607940aa826109562cea000c007008a098c2f18825000200ac0124001801a098c2f78013085a000411b8447004604a40028717069a205c02481d3019a005c48b891505b60b6416b87fd1556005409c8127014e041a00ac001000a0d340068263000e209411b8447002601140118717019a04a42f78049122a2aac19386ab122e2a0c2168817002e0b6c0e98091012a20dc34785fb0fb5004e0038263104a011400680fd0026187c2644013800200341318007104a08dc22380230252011412385ef0bc6001438b834d102e01242188917122a246400b8a1302b62aac5468819064e009c1f781270026047c205801b1396019c1598ac30029004e2188005102e008c31886430c8e19ec2fd81b90146207c52880130722083c0e2401b800a001c00682630bde08dc0008049122a056c022824700460eec05081db033e06f400d86550ae215cc48089530b95006e131800d000e01141238825046e000400285ef009224540ad80230142067c0cc81290816111c08f871715560d3401381271232206442089171426205c21880170bc619ec2fd8155037220cc40f84a50036146405d86dd015e23941064027800200141a6800d00461c5c13182370252205c22385ef0862005c16a80fd06ea0c52012c61f15fd003629f800c802f14b423c400d800a01440068045000e178c41286590cf6055431084ab106609340e7871e801b0114003866304c6178c01381550f1a189c25585b9043e1982003c007002e0032007c09114c1001e00785fb0002001438a834d0892005c01180250252192c13181550c42187c2cb8431017a0c4c48b891514262a0c0ad8aab02c6028408f840b05260c9c1e480410d5e1e244d189ab11ba001c44c82e10bba06a2012c1a1002f14fc000800b001e098c0aa80450ba612ac0a2400f801e098c125800f0046005c3258001025211540028715069a2044012802900622c6c48a815b15562a241dd80a10416049c149832703e62a1c28880ab0bee067c145836f02a6268c48788a7000e24243dc81eb0dee07c2018c029004a005c131800f00460004022809114c212942f7800510220d34325812908aa1c54584891502b62aac4208a89014217d414983270a322a1c0ce819b06661abc49a4029802e0094002881100020d3400780230c9604a422a871500522c6c48a815b15562a241dd80a105260c9c5438511081a02ac0cf836f0db6268c46e82e08053003c07e804504c6178c048813314c2013c05c402584c6003c123401784c608dc007c001000a002c037853f008a098c2f180010892002c002834f0e2a08cc503867b045a20b45368431122e246c3fe8ab7001e01b400b80d10ebe03340e989c5020e0c1c59481130885003e000800b04c601142f1822d000a0d3c2248a070cf620b453689170ffa10c40078145095a005c1c5814901a2074c1838257079e022c2688104802f011401b400f808a02040ef4001808a003c13185e3004a07f4401801700021174085807700520554114816f0f1a00c4531873f0f921e9c20d84910a4612044bd84b31436026408c402984c6009402280011006178c22e8077002e090c0fe89a70caa2c042b880290066011c57b8341106d011e1318025008a000440184c8806711741fd836909e2251c39f82248053098c0128803000201145808097020600041318045004a269c32a85711006178c41b804d112900060008017804a0036131824a8003098c022853f001a055425581b70001003600b800d004a07f4014826304862bdc1a080b080530114062400d84c6009440180450bc60fec1b4800d0f4e0cc40fa89a6804b011413185e3009600a401284d702a90096012826300960114014816b104a20da014c005008e0d5c0128033102e098c41280450052003a023c0250066098c0258005102e0114412800f01fa011c1ae802980521322025c00504c60094109882511e100960028811001e112c01280230c961c4c131804b01860174054891515121fcc3d5861f105a1f8a061c263105a187c02280fd06ca011c41d857b012e28fc096828101e1012e0618025009601740e9842f000a0d5c0118713001e192c408844b008a0c4c0668917122a1ff4541815b10822a2459587f30f5a1ec4083820d1266239408f82e301de0c1418184a50a2a035c12c827d04f103be47284e505c6146418281250e51030e01282630bdd017602282630bc60244090404b804a011413185e3001e008402385ef08620014408844b00461c4c325835d1636245454487f30f621eb43fa891b1546246440c8a8d122e2a0c1f78365008a012c02c81ef013a272c2cd805d0eaa1aa436481070cb60be42ba87da80bb00143a8836701e1012e1b280fd008a24f2023c04504c6178c13f40258a7e011413185e3008e187c4168024808f005c002835f001e2044225842f03a611e448b891b0ffa2a0c55b81790096030c183816504b2096c0a380ef008e1b0c15a8161021a268451187ad02c61f4c308876c808f074c1af844b102210bc23c89170ffa0c1c12d816512362a8c55b891502b6284c066815f0e1e1a0c511810d02c2017442981d70192) (q (ReplayFast.packedGroup 6 0x12bc06184d90d4603c408f803b8c7e19bc11a8970803f008400781d3009e00a400f813b0076120c028809106b605d409680e901460434059805300fa00fc19f8255122e1ff454180c70fb61a640c6403f8e6a04fa01dc149003f003c0278021003e120c028803b01220d6c096814d01d2093c05180b5016600fc12a833f122e1ff40638257034900fe1ad814d025a1cd404d853507fe17a40d281f508ae1e9200fc029001e013c01081d3007e05d419f8b09122e284c3fe8a83040e031c3ed80f70afe007c34c826711962324428899f11da040201fc0bf02ea112c014800f009e00840e9835701a20c4c3d687b1122e284c3fe8a830296081c06485dd018e0c143ed80f70d320b8c13388c711bd0086007842f086e0462007c00f036200fc010800f090609aa01fc00f0362008400780030906024406e879d01f50086028800f801e20bc001400f801e042a00cc5750221003e007871501de0d340118449004210c40148a6d01a2245c48a891b0f5a1ebc3d8801d009a01d45098a8315562a2455187db0eaa1a3c00486c3020e21344318927133e00fc4768203040e0174046801581be075c50e4009828e02440058019001205b40a680e8801f005402c81488017002c0074039801600e20bcc00b04e905d6005821482e7002c0c241718016071a0b7c00b043104ae005812a82db002c2444021801600820b5c00b032d059e005819482c3002c0df40fb801603ea0afc00b03010576005817c82ab002c0f7415380161dda0a6c00b1575052e00582468277002c09d4149801608da0a3c00b06e90516005836480f7002c03d408f8016023a048c00b0121050e0058170827b002c0b540f3801603ca09ac00b14a904ce0058a2e810b002c042413180160daa096c00b07050496005813480a7002c0294121801608ea08fc00b04550466005823e822f002c1b8411380160df207ac00b0279039e00580e681db002c07a40e9801605ca04ec00b1079016600585ef003a0162043c00b091203a4042816c80b3002c01480ef08620084225802306ca0134087825303020c4c06880590122021c0f78917122a246448d87b107de02741738a8315122a3440c8aa30fb6272c2ba81110e9a0e54076411180461d5436186c90cb619240a1410f8016178c244816b05d90436005822e81bb002c04880dc8217002c2f741098d522a1a082c00b01220b3413780c281fb002c12540ef80160922067c00b0709031e0e980ce812710bc406851281131b144264077805210c40dc406d94461a0c4a488490b8216f2005c0890015012e0e9842f11ae270423a8259122e24643fe88190ebe10940f1401780ce2522005c00b009604c2005c1910016005c406804b0bc6201c03680c714ca01dc3ee89410eb216d42d786e109ba024c3e340c78bc619ec04085b31329024e0e881b3059102062df81ab146602a2036c00b002e20342f1880700da186c53280770b6a1f7c3b780a880ef002c00b880d14ca186c2f188070b7e02a429f84aa80db002c00b880d0305005e02580928017005c03b800b0096208c29f80c68017005c040806d001606ba036c04b002e01dc0c88014802f01b400b804b0322036e40e85e30aca06b423840278bc6207432c85df09561e342df873704e21ef4013401780da012c4158017032214fc04989e5018e0e1c069c7350ac900960f08024816f20ac06d409381fa08e200bc06d0096064429f85e3012627941648016812720ac2f184dd0a7e043a036c093035e064405b811701a60d1c049823d00da058455b891b0486111c58d40b7816e024c0d740b78a7e034c0258175016d034e29f80930096064401d85e3105e031c553822d03a610bc00589f30cb228d448b867b150617ec0dd87d70f5626da067c42f060d024e025853f03ba14fc0258191105e031c0858105012604240d340938a7e012c0c8882f018e074c049810b0862178c082802901de033c119809d0626245c50987fd1506034c0e083050fb602ee59e82e30afe02ec49288de81df14fc0258191105e031c0e98093021610c4082802900da0a3c28989171236284c3fe8a83156e0814182816101de2cf4088800c8217077407e81910471024e02581910a7e178c417835b0032031c553810b07fe024c54287a708ae0884167410b809614fc0c8882f154e00ec08280c703ba042621b81d30052002c0a6891714261ff454180d3040a1f6c5958587143e24dc4764105832220bc19d895d162d02fe417836d1499029e05f80a68117162c04541038f5a1ebc27340fd801608c2078c18f13c503be1168029040a2cac59e840d0315037600c837703cd03060e9802914261ff454187e10192070418280bd036a030206cc0090049035e3a48aa681ab12ac2ef4001853a0002069c14b0001034614f80008197089c000406b80d60002062c2730001030e5628000817b057400040bb8612000205cc5f3000102c60b38000815f10d400040a990960002053c4f30001028e084800081331d14000409793ba0002045c62f00010206069800080ef0354000406f8c1e0002033c60100010196065800080bb0364000404f81ba0002026c53d0001012e2ab8000808f182400040458c160002020c705000100de37a800080671bfc000403189f60002015c4ff000100a63098000804f13dc000402589460002011c6fb0001) (ReplayFast.packedGroup 6 0x64003817e805b05dc035402b80e60d142de84c700b500864f285e3028602da00dc001002e2044406802a802f03f4009c0011026000440780ce8003004c0d88000800f1b2c36288ae8003052400981b10296000441680130c96005c22580070042011c0948345163624540ad8aab15120eec39180a1064a0c9c3fa87f3003610440cf86db06de1ee448789a280430134009401781fa06c4009c0130906000400b80210bd2023c05b4021805a047c00380ef00420d44009803f08920fbc23d891d15322454544807d002e0004415863f0cde17ec0b48017000220ac077803f0892004c3f987ab088a025a016c00701de00841a88013007e11241f7847b123a2a6448a8aab122e1ff4509807d0002005c4158045085a013c2ff82050cde00ec07f80370c6e00b42b68731030e161c0208169144601e414580a506460b5c0f6403f802600040288170804300040b9801780a2004e0778007000220b40a4844b002600841a8814b07de2c6c0398917122a246450987fd02b62a245468819003a042c06980eb085a013c0218037007e016c0a8801701f100fe0278037000e1b2c362803f144619144a4403785b600dc182403f800e00d400c803f0a921fca01fc6c50d96013c0348a2d14a201aa010c013000220b400e80028027004c000810b00b2013c077842d029220b400389ef0896052c58d891515122aac48b8a130bc6012c3bf80210fea18c4324867b0bf6081407c82110271008638487150ac9004e000810b00b2013c077842d029220b400389ef0896052c58d891b1546246454689151512056c48b87fd14260fbc2f181710066059418280130eaa1c2c3878159007e288c2fd806700de21ec33d87310c62067c030859b00a5004e0778001029220b400389ef0896052c58d89170ffa042c02c804f085a05c40198307060a015c0b289151512056c50983ef0d860abc025877f00c219243228021002501860278033060a001c02b80c502ca1fd413e87f10e16027c207828280b300044168059154a19c45404059905a178c2ef84ab0cf6186c53080a909aa050c09e874e80a7072c02f812a8097178c41685bf03562a9406a80a8808f045c4a0403f809e108c0648282800f0004015800700a20522003c001000e00ae4158025825a2502003c00700a2042a003c00700a2052a003c0070e2a03bc1a68001004a00cc027842d1612014448b8915123620b4026801d00ea1ff45448aa300160c1c182875509561a4c16d85df012a18c40844025800e009431f864b003a00262f18008804b0004077802b07c200740a3809102de0b4c136824f105a00944bd402b81de001c38a834d08aa000423d891515122a1c3f9877f0f56014400e802a806b0474597402b8122051c4168a6112f6053c0d580d8803f12bc0b6401982460b2a003c007036204c44f48051000d003e0278062801b04c4166800f01d1001e00080d7001a000407e800700660d5c026801d02160244216804f08f2245c3fe830704ae01d4416800b095605742ef81f50101004e02780f900fe01bc426894905ba23e2006c00101ae04c4026801d012200340af400f84da0492006c16d01da0a642578104800f03f42258148800300040d8803f001e001c21781d3003e00ac48b89150ffa2a0c5558a890fae1f6c3d687b1003200040098723000e1124007833f024e074c217800d018a28740578a1f01722ccc5118517163100ae0078007002610bc4f3401f800201340968b2c8033013c0854013800206c4009810b029600a4007804f000e0d4421781d30126245c50987fd1506081410383050fb6103405580ba802704c4596804d0001003603282d90609001e00081b101f90006006811f001a003c009842f003e0d44003804703a6013c01589e7122e24745098a8300022a6407f813700fa006433788a90c6e240a015c00d001e004c217801f06a2001c0288483008e043403e8513123a2a64337811502c100360078013085e007c1a8800700a2011c0e9863f089611e448b8915123a284c3fe8a8302b62a6406287d70fb619bc3d687b100fa15d40588305015e287c09080c9040e08140c4888f001a048c0d14013848a001e0a4803f021603f42258013003a003c217801f06a2074c0278313122e246448d8007015a284c3fe8a83151a032410382050382031418283070fb615fc59e825d001a00ac4228061111d00ae1a883ef00e601b4362804a801b0b5408b80f50e6a00341418335013600d435383d48027004c0a44019889200a4007804f085e0d440e983ef08ea245c50987fd150608145958586802700fc07e801302ce24840b5892d0216003c217801f06a2074c0278313122e284c3fe8a311506032410380c5060e02f43ed81030afe0974245802a8027052400f800f01fa0d4422580130e2a033401f801f01fa004c38a80190295004e009803f8052042a009c0fd003e004c0854021833a21b200cc6c90d86112c007842f06a2074c58d8917122a246c3fe8a8315122a8c3eb87db02c6041c0108019001e074c217844b06a22c6c48b8a830fae246454685bd02ae03dc0fb402186a2017c15a80cb018d004e225800f085e0d440e9804f0626245c48d80d114261ff455187ad0f6203240b2830505061b0c009401f801e008400f81190216011c241805101220d6c096814d01d2048407380f300fa))) (q (ReplayFast.packedGroup 5 0x1c2402680fd0862205c32c802900460014388870d069a111c02480d1122e1eac50987fd150607541ec87db08d2100c00e8009009e01a450f80e2800b000441280070e1203f440b865901ea04c429a800506ae004c48b84770876297c19a86e7014d00160008659000e1c2407a8535026a2094002808702be01ec04280e109de1062003c1490296000407e8007003201c422386590022042c216804f001a0d4441283ef08e6245c48c8a13151a206400d80270056176c33d85fb14ca165c07c401b86a210b402783ef088e11cc48b87fd006e24545558a131232074c01487e1018e02bc21280c51652081c12e88ef02f62ccc104812300ee287405c8a230f0a21ba00cc14b0002001c00880fd021610b4027800d06a220941f7801b01b6011c0398447025211cc48b891512321ff45558819005a00dc00c820b0d9607fa00dc011085e074c1f783510052013c147801b088e04a42398917122a284c555800f040a049c09c883e8037000425840118002044c53540078296000400680fd009a042c00d801f000210b402783ef06ba205c0148011148a001c36186c9122e284c3fe8a83002e1f8401b80e30179006e000804d001a03f4412801b003f0074013401b80020fbc1ae8817004610c4014851300ea245c48c891b14262a0c5468aa30fb61f5c3aa87630d861b243cf87a90efe1e3c200839f0762006c010899b11da1db410382030aea007c02e81c900be2bba010c9070db61ecc02a88b2803f10c40148023102e0d74289891715061f6c0bd85750079006e0008099013a05b40a9815e8033111c2a2400d800200340968a6a801b042c0008825003a178c0bc804d004e022c41a400b8002176c01c4007809e10b421e8423065e11ca002c001026220942f1800b012205e4002825108c1001600080070216024409880190caa2c140028497092a0b34168800d024a1cfc18582b08033022c33d401786ae004a008c35d006610b40084013800210bc02780c0800f00040488135003e04ca000c001100e004c00c87090fd21fac00b8811101a05245508047022604b4391810b0042052c1f78345085a013c2398917122a24643fe815b103200b401b80068033052c01d800101fa20440a4801b100e011c0948025068a042c325812f009e10b422583ef08e6245c48a8a130ffa056c555803500320874229892b033e0c1c01880f88077000407e8811100e000a012c001100e03f4408802480370004009801b002e2044406810b0296034c0b98149085a013c1f78345089211cc48b891512321ff40ad8a8d103200dc010807301d600b400386490c8a252439881510d960222003c073006a) (q (ReplayFast.packedGroup 3 0x21bc00588f8802700a40e98437067a0a3c02781290e421c6c22383ef08e6245c48a8a130ffa056c3f0800f040e03241828307111209f40bd8209063a09740a0886c80230004002811a800700040028797000500160a580050291002e103820502ee0052002c005021500262ed800101fa20940038709106a29943c6802f136e1efc3ee8469079a1e8a002c005009a002a002c001104a001c38480230052013432c80fd102e10c4002835d0a26245c00e8a830bc61f6c3eb87630f562af41ec800908d206cc3d440098002001c384865901fa205c00e80f5026a005c08784af028a057c13282e702a900160008825000e) (ReplayFast.packedGroup 2 0x200140ee81b10005001602880038292052c002801100060022002c001000a000c0c980da8007042c000800301fa10bc0e98011067e111c003804f00520034072828f00260fbc2398917122a246450987fd02b61f840078207019200dc182830702f6082418e831f04ba08740a080830b3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok680450 : (runProg 6 (evenMask 217) (s680450,get4 s680450 0) p680450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  intro h40 h60 h80 h94 h109 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u104 := (R u40 Z2030 40)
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
  have good : Claims4 f s680450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3260,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z693 u16 16),Z1441,Z2338⟩,⟨⟨Z177,Z3393,Z177,Z177⟩,(R Z933 u81 81),(R u80 Z1649 80),(R u49 Z2495 49)⟩,⟨⟨Z291,Z3568,Z291,Z291⟩,Z1116,Z1955,Z2751⟩,⟨⟨Z477,Z3784,Z477,Z477⟩,Z1245,Z2143,Z3017⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3293,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u80 Z756 80),Z1504,Z2370⟩,⟨⟨(R u1 Z199 1),Z3436,(R u1 Z199 1),(R u1 Z199 1)⟩,Z980,(R Z1762 u97 97),(R u113 Z2557 113)⟩,⟨⟨Z316,Z3620,Z316,Z316⟩,Z1169,Z2017,Z2806⟩,⟨⟨Z520,Z3848,Z520,Z520⟩,(R u25 Z1289 25),(R u41 Z2182 41),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3318,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u80 Z818 80),Z1558,Z2396⟩,⟨⟨Z244,Z3465,Z244,Z244⟩,Z1018,Z1818,Z2634⟩,⟨⟨Z341,Z3697,Z341,Z341⟩,Z1204,(R u40 Z2035 40),Z2832⟩,⟨⟨Z580,Z3874,Z580,Z580⟩,(R u25 Z1343 25),Z2232,(R (R Z3152 u109 109) u121 121)⟩⟩,⟨⟨⟨Z151,Z3336,Z151,Z151⟩,Z898,Z1594,Z2426⟩,⟨⟨Z269,Z3522,Z269,Z269⟩,(R Z1067 u17 17),Z1871,(R u113 Z2718 113)⟩,⟨⟨(R Z374 u16 16),Z3755,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1228,(R u40 Z2053 40),(R (R (R Z2892 u104 104) u116 116) u118 118)⟩,⟨⟨Z628,Z3902,Z628,Z628⟩,Z1394,(R u124 Z2265 124),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3266,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z722 u94 94),(R u25 Z1454 25),Z2343⟩,⟨⟨Z182,Z3399,Z182,Z182⟩,Z942,Z1728,(R u113 Z2511 113)⟩,⟨⟨Z298,Z3578,Z298,Z298⟩,Z1122,(R (R Z1971 u104 104) u118 118),Z2787⟩,⟨⟨(R Z483 u9 9),Z3806,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1249,(R u105 Z2147 105),(R (R Z3023 u57 57) u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3298,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u80 Z804 80),Z1512,Z2374⟩,⟨⟨(R u1 Z207 1),Z3445,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z988 u81 81),(R Z1791 u33 33),(R u49 Z2577 49)⟩,⟨⟨Z320,Z3651,Z320,Z320⟩,Z1176,Z2021,Z2817⟩,⟨⟨(R Z536 u9 9),Z3855,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1296 25),Z2195,(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3322,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u80 Z822 80),Z1562,Z2401⟩,⟨⟨Z255,Z3493,Z255,Z255⟩,Z1032,(R u40 Z1836 40),Z2641⟩,⟨⟨Z346,Z3704,Z346,Z346⟩,Z1208,(R u40 Z2039 40),Z2840⟩,⟨⟨(R Z588 u16 16),Z3879,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u25 Z1357 25),Z2241,Z3158⟩⟩,⟨⟨⟨Z156,Z3340,Z156,Z156⟩,(R Z908 u17 17),Z1600,Z2435⟩,⟨⟨Z276,Z3531,Z276,Z276⟩,Z1072,Z1900,(R u113 Z2725 113)⟩,⟨⟨(R u80 Z387 80),Z3760,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1232,(R u41 Z2086 41),Z2965⟩,⟨⟨(R Z640 u9 9),Z3908,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1405,(R u124 Z2269 124),Z3219⟩⟩⟩,⟨⟨⟨⟨Z35,Z3273,Z35,Z35⟩,Z739,(R u25 Z1466 25),Z2348⟩,⟨⟨Z186,Z3417,Z186,Z186⟩,Z953,Z1750,(R u49 Z2525 49)⟩,⟨⟨Z305,Z3598,Z305,Z305⟩,(R (R Z1143 u94 94) u118 118),(R (R Z1976 u104 104) u118 118),Z2794⟩,⟨⟨(R Z506 u73 73),Z3828,(R Z506 u73 73),(R Z506 u73 73)⟩,(R u25 Z1257 25),(R u105 Z2152 105),(R u124 Z3033 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3304,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u80 Z809 80),Z1516,Z2382⟩,⟨⟨(R u65 Z221 65),Z3451,(R u65 Z221 65),(R u65 Z221 65)⟩,Z998,Z1799,Z2600⟩,⟨⟨Z330,Z3665,Z330,Z330⟩,Z1196,(R Z2025 u104 104),Z2821⟩,⟨⟨(R Z564 u73 73),Z3865,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1316 89),(R u105 Z2207 105),Z3109⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3326,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u80 Z827 80),Z1570,Z2408⟩,⟨⟨Z261,Z3503,Z261,Z261⟩,(R Z1040 u116 116),Z1848,(R Z2652 u60 60)⟩,⟨⟨Z351,Z3722,Z351,Z351⟩,Z1212,(R u40 Z2043 40),(R u40 Z2852 40)⟩,⟨⟨(R u80 Z608 80),Z3884,(R u80 Z608 80),(R u80 Z608 80)⟩,(R u89 Z1370 89),(R u124 Z2255 124),Z3175⟩⟩,⟨⟨⟨Z160,Z3351,Z160,Z160⟩,Z923,Z1611,(R u80 Z2465 80)⟩,⟨⟨Z283,Z3553,Z283,Z283⟩,(R Z1091 u81 81),(R (R Z1918 u97 97) u109 109),Z2742⟩,⟨⟨(R u80 Z396 80),Z3764,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1237,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121),(R u124 Z2984 124)⟩,⟨⟨(R (R Z666 u73 73) u109 109),Z3915,(R (R Z666 u73 73) u109 109),(R (R Z666 u73 73) u109 109)⟩,(R u124 Z1427 124),(R u41 Z2288 41),Z3234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3280,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z747 u16 16),(R u89 Z1486 89),Z2366⟩,⟨⟨Z192,Z3428,Z192,Z192⟩,Z968,Z1754,(R u49 Z2531 49)⟩,⟨⟨Z309,Z3616,Z309,Z309⟩,(R (R Z1147 u94 94) u118 118),Z2003,Z2802⟩,⟨⟨Z512,Z3832,Z512,Z512⟩,(R u89 Z1273 89),(R u41 Z2171 41),(R u124 Z3090 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u124 Z3309 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u80 Z813 80),Z1525,Z2389⟩,⟨⟨(R u65 Z233 65),Z3460,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1011,Z1809,(R u113 Z2615 113)⟩,⟨⟨Z334,Z3680,Z334,Z334⟩,Z1200,(R u40 Z2031 40),Z2828⟩,⟨⟨Z569,Z3869,Z569,Z569⟩,(R u89 Z1324 89),Z2221,(R Z3130 u57 57)⟩⟩,⟨⟨⟨Z141,Z3331,Z141,Z141⟩,Z894,Z1583,Z2416⟩,⟨⟨Z265,Z3512,Z265,Z265⟩,Z1045,(R (R Z1867 u104 104) u116 116),(R u49 Z2694 49)⟩,⟨⟨Z356,Z3742,Z356,Z356⟩,Z1217,(R u40 Z2047 40),(R (R (R Z2887 u104 104) u116 116) u118 118)⟩,⟨⟨Z621,Z3896,Z621,Z621⟩,(R u89 Z1380 89),Z2260,Z3183⟩⟩,⟨⟨⟨Z172,Z3380,Z172,Z172⟩,Z927,(R Z1630 u16 16),(R u80 Z2477 80)⟩,⟨⟨Z287,Z3560,Z287,Z287⟩,Z1102,(R u40 Z1936 40),Z2747⟩,⟨⟨Z471,Z3771,Z471,Z471⟩,Z1241,(R u41 Z2123 41),(R u124 Z2988 124)⟩,⟨Z677,(R u124 Z1435 124),Z2300,Z3249⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3261,(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z694 u16 16),Z1447,Z2339⟩,⟨⟨Z178,Z3394,Z178,Z178⟩,(R Z934 u81 81),(R Z1654 u94 94),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,Z1117,Z1957,Z2752⟩,⟨⟨Z478,Z3794,Z478,Z478⟩,Z1246,(R u105 Z2144 105),Z3018⟩⟩,⟨⟨⟨Z61,(R u124 Z3295 124),Z61,Z61⟩,(R u80 Z757 80),Z1508,Z2371⟩,⟨⟨(R u1 Z200 1),Z3439,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z983 u81 81),(R Z1763 u97 97),(R u113 Z2558 113)⟩,⟨⟨Z317,Z3632,Z317,Z317⟩,Z1170,Z2018,Z2807⟩,⟨⟨Z529,Z3852,Z529,Z529⟩,(R u25 Z1290 25),(R u41 Z2183 41),(R u124 Z3101 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u80 Z819 80),Z1559,Z2397⟩,⟨⟨Z247,Z3467,Z247,Z247⟩,Z1020,(R u40 Z1823 40),Z2635⟩,⟨⟨Z342,Z3699,Z342,Z342⟩,Z1205,(R u40 Z2036 40),Z2833⟩,⟨⟨Z581,Z3875,Z581,Z581⟩,(R u25 Z1345 25),Z2234,(R (R Z3154 u109 109) u121 121)⟩⟩,⟨⟨⟨Z152,Z3337,Z152,Z152⟩,Z899,Z1596,Z2428⟩,⟨⟨Z270,Z3524,Z270,Z270⟩,(R Z1068 u17 17),(R Z1894 u33 33),(R u113 Z2719 113)⟩,⟨⟨(R u80 Z381 80),Z3756,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1229,(R u40 Z2055 40),Z2946⟩,⟨⟨Z633,Z3903,Z633,Z633⟩,Z1399,(R u124 Z2266 124),(R (R Z3208 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3267,(R u65 Z20 65),(R u65 Z20 65)⟩,Z724,(R u25 Z1459 25),Z2344⟩,⟨⟨Z183,Z3412,Z183,Z183⟩,Z943,(R Z1736 u33 33),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z300,Z3589,Z300,Z300⟩,Z1127,(R Z1972 u104 104),Z2789⟩,⟨⟨(R Z484 u9 9),Z3823,(R Z484 u9 9),(R Z484 u9 9)⟩,Z1251,(R u105 Z2148 105),(R u124 Z3030 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3301 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u80 Z805 80),Z1513,Z2375⟩,⟨⟨(R u1 Z211 1),Z3446,(R u1 Z211 1),(R u1 Z211 1)⟩,Z989,Z1796,(R u49 Z2579 49)⟩,⟨⟨Z323,Z3654,Z323,Z323⟩,Z1191,Z2022,Z2818⟩,⟨⟨(R Z538 u9 9),Z3856,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1297 25),(R u105 Z2197 105),Z3105⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3323,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u80 Z823 80),Z1563,Z2402⟩,⟨⟨Z257,Z3495,Z257,Z257⟩,(R Z1037 u116 116),(R u40 Z1837 40),Z2644⟩,⟨⟨Z347,Z3706,Z347,Z347⟩,Z1209,(R u40 Z2040 40),(R u40 Z2843 40)⟩,⟨⟨(R Z590 u16 16),Z3880,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1366,(R Z2244 u60 60),Z3164⟩⟩,⟨⟨⟨Z157,Z3341,Z157,Z157⟩,Z920,Z1602,(R u40 Z2440 40)⟩,⟨⟨Z277,Z3536,Z277,Z277⟩,Z1076,Z1901,(R Z2731 u118 118)⟩,⟨⟨(R u80 Z390 80),Z3761,(R u80 Z390 80),(R u80 Z390 80)⟩,Z1233,(R u41 Z2090 41),Z2966⟩,⟨⟨(R Z643 u9 9),Z3909,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1406,(R u41 Z2277 41),Z3220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3274,(R u1 Z36 1),(R u1 Z36 1)⟩,Z740,Z1471,Z2349⟩,⟨⟨Z187,Z3418,Z187,Z187⟩,Z955,Z1751,(R u49 Z2526 49)⟩,⟨⟨Z306,Z3613,Z306,Z306⟩,(R Z1144 u118 118),Z1977,Z2795⟩,⟨⟨(R Z507 u73 73),Z3829,(R Z507 u73 73),(R Z507 u73 73)⟩,(R u25 Z1261 25),(R u105 Z2153 105),(R u124 Z3035 124)⟩⟩,⟨⟨⟨Z87,Z3306,Z87,Z87⟩,(R u80 Z810 80),Z1517,Z2385⟩,⟨⟨(R u65 Z226 65),Z3452,(R u65 Z226 65),(R u65 Z226 65)⟩,Z999,Z1800,(R u113 Z2612 113)⟩,⟨⟨Z331,Z3668,Z331,Z331⟩,Z1197,(R Z2026 u104 104),Z2822⟩,⟨⟨Z565,Z3866,Z565,Z565⟩,(R u89 Z1317 89),(R u105 Z2208 105),Z3114⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3327,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u80 Z828 80),Z1571,Z2413⟩,⟨⟨Z262,Z3506,Z262,Z262⟩,(R Z1041 u116 116),Z1859,Z2681⟩,⟨⟨Z352,Z3726,Z352,Z352⟩,Z1213,(R u40 Z2044 40),(R u40 Z2856 40)⟩,⟨⟨Z615,Z3885,Z615,Z615⟩,(R u89 Z1371 89),(R u124 Z2257 124),Z3180⟩⟩,⟨⟨⟨Z161,Z3372,Z161,Z161⟩,Z924,(R Z1627 u16 16),(R u80 Z2468 80)⟩,⟨⟨Z284,Z3555,Z284,Z284⟩,(R Z1093 u81 81),(R (R Z1922 u97 97) u109 109),Z2743⟩,⟨⟨(R Z402 u104 104),Z3765,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1238,Z2117,(R u124 Z2985 124)⟩,⟨⟨(R (R Z667 u73 73) u109 109),Z3916,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,(R u124 Z1429 124),(R u41 Z2289 41),Z3235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3284,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z748 u16 16),(R u89 Z1491 89),Z2367⟩,⟨⟨Z193,Z3430,Z193,Z193⟩,Z969,Z1755,(R u49 Z2532 49)⟩,⟨⟨Z310,Z3617,Z310,Z310⟩,Z1148,Z2014,Z2803⟩,⟨⟨Z517,Z3842,Z517,Z517⟩,(R u89 Z1277 89),(R u41 Z2173 41),(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3310,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u80 Z814 80),Z1553,Z2390⟩,⟨⟨(R u65 Z237 65),Z3462,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1012,Z1810,(R u113 Z2616 113)⟩,⟨⟨Z335,Z3689,Z335,Z335⟩,Z1201,(R u40 Z2032 40),Z2829⟩,⟨⟨Z573,Z3870,Z573,Z573⟩,(R Z1340 u94 94),Z2223,(R Z3131 u57 57)⟩⟩,⟨⟨⟨Z146,Z3332,Z146,Z146⟩,Z895,Z1584,Z2417⟩,⟨⟨Z266,Z3515,Z266,Z266⟩,Z1046,(R Z1868 u116 116),(R u49 Z2699 49)⟩,⟨⟨(R u40 Z357 40),Z3749,(R u40 Z357 40),(R u40 Z357 40)⟩,Z1218,(R u40 Z2048 40),(R (R (R Z2889 u104 104) u116 116) u118 118)⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,(R u89 Z1381 89),(R u124 Z2261 124),Z3184⟩⟩,⟨⟨⟨Z173,Z3388,Z173,Z173⟩,Z928,(R Z1631 u16 16),(R Z2482 u104 104)⟩,⟨⟨Z288,Z3561,Z288,Z288⟩,Z1103,(R u40 Z1938 40),Z2748⟩,⟨⟨Z472,Z3773,Z472,Z472⟩,Z1242,(R u41 Z2124 41),Z2990⟩,⟨Z680,(R u124 Z1438 124),Z2329,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3262,(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z695 u16 16),(R u25 Z1452 25),Z2341⟩,⟨⟨Z179,Z3395,Z179,Z179⟩,Z936,Z1712,(R u113 Z2506 113)⟩,⟨⟨Z293,Z3575,Z293,Z293⟩,Z1119,Z1959,Z2753⟩,⟨⟨(R Z480 u9 9),Z3799,(R Z480 u9 9),(R Z480 u9 9)⟩,Z1247,(R u105 Z2145 105),Z3019⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u124 Z3296 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u80 Z760 80),Z1509,Z2372⟩,⟨⟨(R u1 Z205 1),Z3441,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z984 u81 81),Z1765,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨Z318,Z3635,Z318,Z318⟩,Z1172,Z2019,Z2815⟩,⟨⟨Z530,Z3853,Z530,Z530⟩,(R u25 Z1291 25),(R u41 Z2184 41),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨⟨Z113,Z3320,Z113,Z113⟩,(R u80 Z820 80),Z1560,Z2398⟩,⟨⟨Z249,Z3488,Z249,Z249⟩,Z1021,(R u40 Z1824 40),Z2638⟩,⟨⟨Z344,Z3701,Z344,Z344⟩,Z1206,(R u40 Z2037 40),Z2835⟩,⟨⟨(R Z586 u16 16),Z3877,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u25 Z1355 25),Z2236,(R (R Z3156 u109 109) u121 121)⟩⟩,⟨⟨⟨Z153,Z3338,Z153,Z153⟩,Z900,Z1597,(R Z2431 u109 109)⟩,⟨⟨Z272,Z3525,Z272,Z272⟩,Z1070,(R Z1896 u33 33),(R u113 Z2720 113)⟩,⟨⟨Z382,Z3758,Z382,Z382⟩,Z1230,(R u40 Z2056 40),Z2963⟩,⟨⟨Z634,Z3904,Z634,Z634⟩,Z1400,Z2267,(R (R Z3210 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3268,(R u65 Z24 65),(R u65 Z24 65)⟩,Z735,(R u25 Z1464 25),Z2345⟩,⟨⟨Z184,Z3413,Z184,Z184⟩,Z945,(R Z1737 u33 33),Z2522⟩,⟨⟨Z302,Z3591,Z302,Z302⟩,Z1133,(R (R Z1973 u104 104) u118 118),Z2791⟩,⟨⟨Z498,Z3826,Z498,Z498⟩,Z1252,(R u105 Z2149 105),(R u124 Z3031 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u124 Z3302 124),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u80 Z807 80),Z1514,(R Z2378 u109 109)⟩,⟨⟨(R u1 Z212 1),Z3447,(R u1 Z212 1),(R u1 Z212 1)⟩,Z992,Z1797,(R u49 Z2586 49)⟩,⟨⟨Z328,Z3661,Z328,Z328⟩,Z1193,Z2023,Z2819⟩,⟨⟨(R Z559 u73 73),Z3857,(R Z559 u73 73),(R Z559 u73 73)⟩,(R u25 Z1298 25),(R u105 Z2198 105),Z3107⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3324,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u80 Z824 80),Z1567,Z2403⟩,⟨⟨Z258,Z3496,Z258,Z258⟩,(R Z1038 u116 116),Z1842,Z2647⟩,⟨⟨Z348,Z3708,Z348,Z348⟩,Z1210,(R u40 Z2041 40),(R u40 Z2846 40)⟩,⟨⟨(R Z591 u16 16),Z3881,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u89 Z1368 89),(R Z2247 u60 60),Z3166⟩⟩,⟨⟨⟨Z158,Z3345,Z158,Z158⟩,Z921,Z1604,(R u40 Z2446 40)⟩,⟨⟨Z281,Z3540,Z281,Z281⟩,Z1078,Z1907,Z2736⟩,⟨⟨Z391,Z3762,Z391,Z391⟩,Z1234,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R (R Z2970 u57 57) u60 60)⟩,⟨⟨(R Z644 u9 9),Z3910,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1408,(R u41 Z2282 41),Z3225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3278,(R u1 Z37 1),(R u1 Z37 1)⟩,Z742,(R u89 Z1484 89),Z2350⟩,⟨⟨Z188,Z3424,Z188,Z188⟩,(R Z960 u17 17),Z1752,(R u49 Z2527 49)⟩,⟨⟨Z307,Z3614,Z307,Z307⟩,(R (R Z1145 u94 94) u118 118),(R u40 Z1984 40),Z2796⟩,⟨⟨(R Z508 u73 73),Z3830,(R Z508 u73 73),(R Z508 u73 73)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z2169,Z3042⟩⟩,⟨⟨⟨Z88,(R u124 Z3307 124),Z88,Z88⟩,(R u80 Z811 80),Z1518,Z2386⟩,⟨⟨(R u65 Z227 65),Z3455,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1005,Z1801,(R u113 Z2613 113)⟩,⟨⟨Z332,Z3670,Z332,Z332⟩,Z1198,(R Z2027 u104 104),Z2823⟩,⟨⟨Z567,Z3867,Z567,Z567⟩,(R u89 Z1318 89),(R u105 Z2210 105),Z3119⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u80 Z829 80),Z1573,Z2414⟩,⟨⟨Z263,Z3509,Z263,Z263⟩,Z1042,(R (R Z1865 u104 104) u116 116),(R u49 Z2686 49)⟩,⟨⟨Z353,Z3732,Z353,Z353⟩,Z1214,(R u40 Z2045 40),Z2862⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,(R u89 Z1378 89),Z2258,Z3181⟩⟩,⟨⟨⟨Z164,Z3375,Z164,Z164⟩,Z925,Z1628,(R u80 Z2471 80)⟩,⟨⟨Z285,Z3557,Z285,Z285⟩,(R Z1094 u81 81),(R (R Z1923 u97 97) u109 109),Z2744⟩,⟨⟨Z459,Z3767,Z459,Z459⟩,Z1239,(R u41 Z2120 41),(R u124 Z2986 124)⟩,⟨Z671,(R u124 Z1430 124),(R u41 Z2294 41),Z3236⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R u124 Z3291 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z749 u16 16),(R Z1497 u94 94),Z2368⟩,⟨⟨Z194,Z3432,Z194,Z194⟩,Z970,Z1756,Z2548⟩,⟨⟨Z314,Z3618,Z314,Z314⟩,Z1161,Z2015,Z2804⟩,⟨⟨Z518,Z3845,Z518,Z518⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u41 Z2174 41),(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3314,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u80 Z816 80),Z1556,Z2391⟩,⟨⟨(R u65 Z238 65),Z3463,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1014,(R Z1815 u97 97),(R u113 Z2617 113)⟩,⟨⟨Z336,Z3690,Z336,Z336⟩,Z1202,(R u40 Z2033 40),Z2830⟩,⟨⟨Z574,Z3871,Z574,Z574⟩,Z1341,Z2228,Z3133⟩⟩,⟨⟨⟨Z147,Z3333,Z147,Z147⟩,Z896,Z1588,Z2418⟩,⟨⟨Z267,Z3519,Z267,Z267⟩,Z1051,(R (R Z1869 u104 104) u116 116),(R u49 Z2700 49)⟩,⟨⟨(R u40 Z366 40),Z3752,(R u40 Z366 40),(R u40 Z366 40)⟩,Z1219,(R u40 Z2049 40),(R (R Z2890 u104 104) u118 118)⟩,⟨⟨Z626,Z3898,Z626,Z626⟩,(R u89 Z1382 89),Z2262,Z3190⟩⟩,⟨⟨⟨Z174,Z3390,Z174,Z174⟩,(R Z930 u81 81),(R Z1632 u16 16),(R u49 Z2490 49)⟩,⟨⟨Z289,Z3564,Z289,Z289⟩,Z1104,(R u40 Z1940 40),Z2749⟩,⟨⟨Z475,Z3774,Z475,Z475⟩,Z1243,(R u41 Z2125 41),(R Z2997 u121 121)⟩,⟨Z681,(R u124 Z1439 124),Z2332,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3264,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,(R Z697 u16 16),(R u25 Z1453 25),Z2342⟩,⟨⟨Z180,Z3397,Z180,Z180⟩,Z941,Z1725,(R u113 Z2507 113)⟩,⟨⟨Z294,Z3577,Z294,Z294⟩,Z1121,Z1968,Z2754⟩,⟨⟨(R Z481 u9 9),Z3803,(R Z481 u9 9),(R Z481 u9 9)⟩,Z1248,(R u105 Z2146 105),(R (R Z3020 u57 57) u60 60)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3297 124),(R u65 Z63 65),(R u65 Z63 65)⟩,Z776,Z1510,Z2373⟩,⟨⟨(R u1 Z206 1),Z3443,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z986 u81 81),Z1774,Z2575⟩,⟨⟨Z319,Z3649,Z319,Z319⟩,Z1173,Z2020,Z2816⟩,⟨⟨Z531,Z3854,Z531,Z531⟩,(R u25 Z1294 25),(R u41 Z2186 41),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3321,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u80 Z821 80),Z1561,Z2400⟩,⟨⟨Z251,Z3491,Z251,Z251⟩,Z1026,(R u40 Z1835 40),Z2640⟩,⟨⟨Z345,Z3703,Z345,Z345⟩,Z1207,(R u40 Z2038 40),Z2839⟩,⟨⟨(R Z587 u16 16),Z3878,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u25 Z1356 25),Z2238,(R (R Z3157 u109 109) u121 121)⟩⟩,⟨⟨⟨Z155,Z3339,Z155,Z155⟩,(R Z907 u17 17),Z1599,(R Z2434 u109 109)⟩,⟨⟨Z275,Z3528,Z275,Z275⟩,Z1071,(R Z1897 u33 33),(R u113 Z2724 113)⟩,⟨⟨(R u80 Z384 80),Z3759,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1231,(R u41 Z2085 41),Z2964⟩,⟨⟨(R Z639 u9 9),Z3907,(R Z639 u9 9),(R Z639 u9 9)⟩,Z1402,(R u124 Z2268 124),Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z3272,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,Z737,(R u25 Z1465 25),Z2347⟩,⟨⟨Z185,Z3415,Z185,Z185⟩,Z946,Z1749,(R u49 Z2524 49)⟩,⟨⟨Z303,Z3595,Z303,Z303⟩,(R Z1142 u94 94),(R (R Z1974 u104 104) u118 118),Z2792⟩,⟨⟨Z503,Z3827,Z503,Z503⟩,(R u25 Z1256 25),(R u105 Z2151 105),(R u124 Z3032 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u124 Z3303 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u80 Z808 80),Z1515,(R Z2380 u109 109)⟩,⟨⟨(R u1 Z213 1),Z3449,(R u1 Z213 1),(R u1 Z213 1)⟩,Z993,Z1798,(R u49 Z2590 49)⟩,⟨⟨Z329,Z3663,Z329,Z329⟩,Z1195,(R Z2024 u104 104),Z2820⟩,⟨⟨(R Z561 u73 73),Z3861,(R Z561 u73 73),(R Z561 u73 73)⟩,Z1314,(R u105 Z2199 105),Z3108⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u80 Z826 80),Z1568,Z2404⟩,⟨⟨Z260,Z3500,Z260,Z260⟩,(R Z1039 u116 116),Z1846,(R Z2649 u60 60)⟩,⟨⟨Z350,Z3710,Z350,Z350⟩,Z1211,(R u40 Z2042 40),(R u40 Z2850 40)⟩,⟨⟨(R u80 Z597 80),Z3882,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u89 Z1369 89),Z2254,Z3168⟩⟩,⟨⟨⟨Z159,Z3347,Z159,Z159⟩,Z922,Z1606,(R Z2458 u16 16)⟩,⟨⟨Z282,Z3543,Z282,Z282⟩,Z1084,Z1913,Z2738⟩,⟨⟨(R u80 Z393 80),Z3763,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1236,(R u105 Z2101 105),(R u124 Z2983 124)⟩,⟨⟨Z646,Z3911,Z646,Z646⟩,Z1411,(R u41 Z2283 41),Z3233⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3279,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z745 u16 16),(R u89 Z1485 89),Z2354⟩,⟨⟨Z189,Z3427,Z189,Z189⟩,(R Z962 u17 17),Z1753,(R u49 Z2530 49)⟩,⟨⟨Z308,Z3615,Z308,Z308⟩,(R (R Z1146 u94 94) u118 118),(R u40 Z1986 40),Z2797⟩,⟨⟨(R Z510 u73 73),Z3831,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1272 89),Z2170,(R Z3051 u121 121)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u124 Z3308 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u80 Z812 80),Z1520,Z2388⟩,⟨⟨(R u65 Z232 65),Z3456,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1010,Z1808,(R u113 Z2614 113)⟩,⟨⟨Z333,Z3672,Z333,Z333⟩,Z1199,(R Z2028 u104 104),Z2827⟩,⟨⟨Z568,Z3868,Z568,Z568⟩,(R u89 Z1323 89),(R u105 Z2212 105),Z3121⟩⟩,⟨⟨⟨Z139,Z3330,Z139,Z139⟩,Z883,Z1581,Z2415⟩,⟨⟨Z264,Z3510,Z264,Z264⟩,Z1044,(R Z1866 u104 104),(R u49 Z2688 49)⟩,⟨⟨Z354,Z3735,Z354,Z354⟩,Z1216,(R u40 Z2046 40),Z2875⟩,⟨⟨Z620,Z3893,Z620,Z620⟩,(R u89 Z1379 89),(R u124 Z2259 124),Z3182⟩⟩,⟨⟨⟨Z165,Z3378,Z165,Z165⟩,Z926,(R Z1629 u16 16),(R u80 Z2474 80)⟩,⟨⟨Z286,Z3559,Z286,Z286⟩,Z1095,Z1924,Z2745⟩,⟨⟨Z470,Z3769,Z470,Z470⟩,Z1240,(R u41 Z2121 41),(R u124 Z2987 124)⟩,⟨Z676,(R u124 Z1433 124),(R u41 Z2295 41),Z3248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3292,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u80 Z755 80),Z1503,Z2369⟩,⟨⟨(R u1 Z195 1),Z3434,(R u1 Z195 1),(R u1 Z195 1)⟩,Z972,Z1757,(R u113 Z2556 113)⟩,⟨⟨Z315,Z3619,Z315,Z315⟩,Z1164,Z2016,Z2805⟩,⟨⟨Z519,Z3847,Z519,Z519⟩,Z1288,(R u41 Z2181 41),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3317,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u80 Z817 80),Z1557,Z2392⟩,⟨⟨(R u65 Z239 65),Z3464,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1015,(R Z1817 u97 97),(R Z2626 u116 116)⟩,⟨⟨Z340,Z3691,Z340,Z340⟩,Z1203,(R u40 Z2034 40),Z2831⟩,⟨⟨Z575,Z3872,Z575,Z575⟩,(R u25 Z1342 25),Z2230,Z3135⟩⟩,⟨⟨⟨Z149,Z3335,Z149,Z149⟩,Z897,Z1593,Z2425⟩,⟨⟨Z268,Z3521,Z268,Z268⟩,Z1056,(R (R Z1870 u104 104) u116 116),Z2705⟩,⟨⟨(R u40 Z369 40),Z3753,(R u40 Z369 40),(R u40 Z369 40)⟩,Z1221,(R u40 Z2050 40),(R (R Z2891 u104 104) u116 116)⟩,⟨⟨Z627,Z3901,Z627,Z627⟩,(R u89 Z1383 89),(R u124 Z2263 124),(R (R Z3206 u94 94) u118 118)⟩⟩,⟨⟨⟨Z176,Z3392,Z176,Z176⟩,(R Z932 u81 81),(R u80 Z1638 80),(R u49 Z2491 49)⟩,⟨⟨Z290,Z3566,Z290,Z290⟩,Z1115,Z1949,Z2750⟩,⟨⟨Z476,Z3776,Z476,Z476⟩,Z1244,(R u41 Z2127 41),Z2999⟩,⟨(R Z692 u16 16),(R u124 Z1440 124),Z2333,Z3259⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p680450 ok680450)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s700027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203907735727) (lf 57349) (lf 57349)) (node (lf 119309428072601) (lf 3440927) (lf 119309428072601) (lf 119309428072601)) (lf 132504104607889) (lf 1679563)) (node (node (lf 22541666164741) (lf 139654554501302) (lf 22541666164741) (lf 22541666164741)) (node (lf 106113677910161) (lf 3178821) (lf 106113677910161) (lf 106113677910161)) (lf 35737953542185) (lf 53332287348761)) (node (node (lf 5167521805) (lf 139105000128732) (lf 5167521805) (lf 5167521805)) (node (lf 22542605918217) (lf 3309929) (lf 22542605918217) (lf 22542605918217)) (lf 68723839311917) (lf 141302345490649)) (node (node (lf 6493974569610265067656) (lf 3195139) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 97318390292645) (lf 1638472) (lf 97318390292645) (lf 97318390292645)) (lf 1153027620231119008) (lf 66527500738633))) (node (node (node (lf 2483200005) (lf 202317723713640) (lf 2483200005) (lf 2483200005)) (node (lf 12550660251) (lf 3506473) (lf 12550660251) (lf 12550660251)) (lf 4094107701) (lf 121509793849541)) (node (node (lf 92918464454789) (lf 13872496543862660726840) (lf 92918464454789) (lf 92918464454789)) (node (lf 29139809902597) (lf 3244363) (lf 29139809902597) (lf 29139809902597)) (lf 101717107875993) (lf 123709622395033)) (node (node (lf 918828891648401546) (lf 14093884496544365527102) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101716705222823) (lf 3539313) (lf 101716705222823) (lf 101716705222823)) (lf 69823350956063) (lf 1892581)) (node (node (lf 99516071190661) (lf 3547567) (lf 99516071190661) (lf 99516071190661)) (lf 34637770711055) (lf 11953940565911115702276) (lf 7449960523))) (node (node (node (lf 1006706695) (lf 68727329169461) (lf 1006706695) (lf 1006706695)) (node (lf 34636696870927) (lf 3457327) (lf 34636696870927) (lf 34636696870927)) (lf 16443154581) (lf 14966907023)) (node (node (lf 1006739467) (lf 69827377979451) (lf 1006739467) (lf 1006739467)) (node (lf 125905692565637) (lf 3359063) (lf 125905692565637) (lf 125905692565637)) (lf 9150418326558640242840) (lf 2056347)) (node (node (lf 9731956875) (lf 9445881521099733975230) (lf 9731956875) (lf 9731956875)) (node (lf 10994736874783114616842) (lf 3449251) (lf 10994736874783114616842) (lf 10994736874783114616842)) (lf 140200686117039) (lf 16443547845)) (node (node (lf 87421443301511) (lf 3457297) (lf 87421443301511) (lf 87421443301511)) (lf 96218744414351) (lf 15503794375) (lf 68726792478765))) (node (node (node (lf 11208351879) (lf 66528440279127) (lf 11208351879) (lf 11208351879)) (node (lf 87421577519247) (lf 3211577) (lf 87421577519247) (lf 87421577519247)) (lf 12416639127) (lf 12544308436063486509076)) (node (node (lf 13624270987) (lf 68727732084797) (lf 13624270987) (lf 13624270987)) (node (lf 10847144912192706764806) (lf 3490145) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 12819325083) (lf 17114603743)) (node (node (lf 9346855575561) (lf 141304224751809) (lf 9346855575561) (lf 9346855575561)) (node (lf 1053944579064422538) (lf 3506557) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 1441187619047702584) (lf 16577847527)) (node (node (lf 10330428896601853558792) (lf 3473689) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 132503030849709) (lf 12101532526851584983048) (lf 69826572574827)))) (node (node (node (node (lf 1106053) (lf 16040943791) (lf 1106053) (lf 1106053)) (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8855301943827497320592) (lf 13758980235)) (node (node (lf 40133852274697) (lf 66528440393785) (lf 40133852274697) (lf 40133852274697)) (node (lf 123705863905425) (lf 3342661) (lf 123705863905425) (lf 123705863905425)) (lf 66524279119913) (lf 53332287332425)) (node (node (lf 42334217674757) (lf 69827243728991) (lf 42334217674757) (lf 42334217674757)) (node (lf 57727112241161) (lf 3244397) (lf 57727112241161) (lf 57727112241161)) (lf 8389107765) (lf 141302345474209)) (node (node (lf 792721505079378056) (lf 3260675) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 792728653582860428) (lf 2031736) (lf 792728653582860428) (lf 792728653582860428)) (lf 1613893) (lf 66528037642281))) (node (node (node (lf 9463472261) (lf 140753663541424) (lf 9463472261) (lf 9463472261)) (node (lf 4093861901) (lf 3260715) (lf 4093861901) (lf 4093861901)) (lf 4094074917) (lf 120960038027460)) (node (node (lf 110512261111941) (lf 136905775325369) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528357404677) (lf 3391821) (lf 55528357404677) (lf 55528357404677)) (lf 106115288703129) (lf 123159866572952)) (node (node (lf 17043571204107) (lf 141304358953183) (lf 17043571204107) (lf 17043571204107)) (node (lf 6789194545579406164104) (lf 3277173) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 34638307647519) (lf 1876069)) (node (node (lf 1237015) (lf 3490055) (lf 1237015) (lf 1237015)) (lf 11142112669538808283150) (lf 125907840311429) (lf 7181262891))) (node (node (node (lf 1543626759) (lf 13724936101521842143284) (lf 1543626759) (lf 1543626759)) (node (lf 52228882882575) (lf 3195187) (lf 52228882882575) (lf 52228882882575)) (lf 3825655847) (lf 130855441318030)) (node (node (lf 2885804043) (lf 140204713140459) (lf 2885804043) (lf 2885804043)) (node (lf 1026919682362613892) (lf 3211609) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4228358203) (lf 16980353229)) (node (node (lf 96217938927759) (lf 141304359002361) (lf 96217938927759) (lf 96217938927759)) (node (lf 96218878664843) (lf 3162491) (lf 96218878664843) (lf 96218878664843)) (lf 140200551866527) (lf 1892455)) (node (node (lf 100066162565254) (lf 3195157) (lf 100066162565254) (lf 100066162565254)) (lf 105015105872015) (lf 126457260597382) (lf 62129722662957))) (node (node (node (lf 13356032135) (lf 69826975162423) (lf 13356032135) (lf 13356032135)) (node (lf 105014031999119) (lf 3178813) (lf 105014031999119) (lf 105014031999119)) (lf 16577454263) (lf 5973401623)) (node (node (lf 7453250302387237781643) (lf 14020088513050675347516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 127005338443943) (lf 3195235) (lf 127005338443943) (lf 127005338443943)) (lf 16845856923) (lf 140202833862815)) (node (node (lf 149534722342924) (lf 141303956250849) (lf 149534722342924) (lf 149534722342924)) (node (lf 33538124898317) (lf 3408255) (lf 33538124898317) (lf 33538124898317)) (lf 175926223011896) (lf 16577781927)) (node (node (lf 10330573028832560971784) (lf 3195163) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 106114751783057) (lf 119310502125765) (lf 69826572574767)))) (node (node (node (node (lf 1089541) (lf 17114718383) (lf 1089541) (lf 1089541)) (node (lf 1269787) (lf 3326245) (lf 1269787) (lf 1269787)) (lf 483381) (lf 1679437)) (node (node (lf 79791760605869319544422404) (lf 66528306077785) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1008894837821472912) (lf 3293511) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 66524816023577) (lf 48933972287513)) (node (node (lf 112709673787531) (lf 69827243532351) (lf 112709673787531) (lf 112709673787531)) (node (lf 57728185999369) (lf 3285391) (lf 57728185999369) (lf 57728185999369)) (lf 35738356244527) (lf 9445746397716005191840)) (node (node (lf 3556974613) (lf 3326211) (lf 3556974613) (lf 3556974613)) (lf 95119165653132) (lf 55531042054213) (lf 108807456308923179341512744))) (node (node (node (lf 10000375941) (lf 17181843632) (lf 10000375941) (lf 10000375941)) (node (lf 156134677889044) (lf 3391789) (lf 156134677889044) (lf 156134677889044)) (lf 7852171301) (lf 120960037978252)) (node (node (lf 110512261243017) (lf 1153058410315284696) (lf 110512261243017) (lf 110512261243017)) (node (lf 99517413531813) (lf 3162451) (lf 99517413531813) (lf 99517413531813)) (lf 136901614280857) (lf 1810635)) (node (node (lf 25840603766799) (lf 140204578889967) (lf 25840603766799) (lf 25840603766799)) (node (lf 828759099802173576) (lf 3228023) (lf 828759099802173576) (lf 828759099802173576)) (lf 96114251522628260181950494) (lf 7047258149)) (node (node (lf 30238247673863) (lf 3195149) (lf 30238247673863) (lf 30238247673863)) (lf 11142328850567594819598) (lf 125358017388676) (lf 16846250187))) (node (node (node (lf 4764917767) (lf 139104664461493) (lf 4764917767) (lf 4764917767)) (node (lf 10551960965571011592206) (lf 3326259) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 4228309015) (lf 712789)) (node (node (lf 5033517067) (lf 139105067163835) (lf 5033517067) (lf 5033517067)) (node (lf 25841275035655) (lf 3277151) (lf 25841275035655) (lf 25841275035655)) (lf 4228341803) (lf 69825498701911)) (node (node (lf 10671480971) (lf 141304358969585) (lf 10671480971) (lf 10671480971)) (node (lf 129204227498123) (lf 3244411) (lf 129204227498123) (lf 129204227498123)) (lf 140200551768223) (lf 7047274535)) (node (node (lf 48929945346069) (lf 3326229) (lf 48929945346069) (lf 48929945346069)) (lf 8781505959783715651750) (lf 57730333745223) (lf 68726792429645))) (node (node (node (lf 22541129293831) (lf 13798705064517816729654) (lf 22541129293831) (lf 22541129293831)) (node (lf 8191075032088930599054) (lf 3350935) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9076653869361651826838) (lf 6376054807)) (node (node (lf 42332338626571) (lf 1711436585663037500) (lf 42332338626571) (lf 42332338626571)) (node (lf 100617059360903) (lf 3342691) (lf 100617059360903) (lf 100617059360903)) (lf 68723839311931) (lf 17114587295)) (node (node (lf 97316511015053) (lf 9482770506747171700960) (lf 97316511015053) (lf 97316511015053)) (node (lf 59927477723173) (lf 3539327) (lf 59927477723173) (lf 59927477723173)) (lf 141300197744817) (lf 62129454243913)) (node (node (lf 101715094462601) (lf 3326235) (lf 101715094462601) (lf 101715094462601)) (lf 97318390276241) (lf 110514207752328) (lf 13503584176538450182190)))) (node (node (node (node (lf 4630585349) (lf 1657386792662171752) (lf 4630585349) (lf 4630585349)) (node (lf 32437673615371) (lf 3326247) (lf 32437673615371) (lf 32437673615371)) (lf 1532085) (lf 12249124496039062568972)) (node (node (lf 92919001325703) (lf 13872496543863466164312) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351717) (lf 3457353) (lf 1351717) (lf 1351717)) (lf 94300641405253634983526424) (lf 66526963769369)) (node (node (lf 112711552868493) (lf 69826438225983) (lf 112711552868493) (lf 112711552868493)) (node (lf 10920940896786378440712) (lf 3441009) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 35738356211743) (lf 843877)) (node (node (lf 3556941829) (lf 3424517) (lf 3556941829) (lf 3556941829)) (lf 25841409253391) (lf 55530505150469) (lf 8255283307))) (node (node (node (lf 13221666949) (lf 68727597867061) (lf 13221666949) (lf 13221666949)) (node (lf 1302559) (lf 3522861) (lf 1302559) (lf 1302559)) (lf 12416622741) (lf 16040845515)) (node (node (lf 7379454317793297612932) (lf 1153058410315055288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 125906229469349) (lf 3293523) (lf 125906229469349) (lf 125906229469349)) (lf 136901614182553) (lf 2056415)) (node (node (lf 9961448974183116652550) (lf 140204310388927) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 25841543503883) (lf 3342711) (lf 25841543503883) (lf 25841543503883)) (lf 106115691372719) (lf 7852564549)) (node (node (lf 47830836371463) (lf 3293455) (lf 47830836371463) (lf 47830836371463)) (lf 131403519221927) (lf 56629748359175) (lf 68727060930667))) (node (node (node (lf 10134560903) (lf 2023543) (lf 10134560903) (lf 10134560903)) (node (lf 88521357615247) (lf 3473719) (lf 88521357615247) (lf 88521357615247)) (lf 7986405399) (lf 5973385237)) (node (node (lf 11476770955) (lf 17114816699) (lf 11476770955) (lf 11476770955)) (node (lf 56627600613383) (lf 3375457) (lf 56627600613383) (lf 56627600613383)) (lf 8254873643) (lf 1576329145255452758)) (node (node (lf 11745222791) (lf 141304358904001) (lf 11745222791) (lf 11745222791)) (node (lf 837765199746654346) (lf 3391869) (lf 837765199746654346) (lf 837765199746654346)) (lf 9371806279240076607646) (lf 7986798663)) (node (node (lf 31337759285257) (lf 3293463) (lf 31337759285257) (lf 31337759285257)) (lf 8781505959233624260750) (lf 57729259970569) (lf 110016824881924623630630988))) (node (node (node (lf 40134925950983) (lf 136905775440055) (lf 40134925950983) (lf 40134925950983)) (node (lf 8191210140077751713934) (lf 3473729) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 66524816023607) (lf 103367511432038939215052822)) (node (node (lf 1140957189) (lf 1153060609606975708) (lf 1140957189) (lf 1140957189)) (node (lf 1035927981128999046) (lf 3359079) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 35738221977645) (lf 193520556818520)) (node (node (lf 88520417976457) (lf 9482770504547611443392) (lf 88520417976457) (lf 88520417976457)) (node (lf 11068532857727317475340) (lf 1376296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 141300197695649) (lf 57731273269289)) (node (node (lf 119307817394325) (lf 3473693) (lf 119307817394325) (lf 119307817394325)) (lf 132503030833297) (lf 1663051) (lf 140203907735783))))) (node (node (node (node (node (lf 90117) (lf 16175194287) (lf 90117) (lf 90117)) (node (lf 119309428007049) (lf 3473695) (lf 119309428007049) (lf 119309428007049)) (lf 7084346957107568115856) (lf 15772262603)) (node (node (lf 40133852209157) (lf 2039929) (lf 40133852209157) (lf 40133852209157)) (node (lf 123705863954577) (lf 3227973) (lf 123705863954577) (lf 123705863954577)) (lf 35737953542169) (lf 66526426882121)) (node (node (lf 42334217707533) (lf 140754468896988) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241189) (lf 3391851) (lf 57727112241189) (lf 57727112241189)) (lf 8389140541) (lf 141302345490593)) (node (node (lf 720655664502898824) (lf 3219847) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 97318390292621) (lf 1671244) (lf 97318390292621) (lf 97318390292621)) (lf 1153027620231053472) (lf 66527500738601))) (node (node (node (lf 4630683653) (lf 202317723697256) (lf 4630683653) (lf 4630683653)) (node (lf 12550627467) (lf 3522857) (lf 12550627467) (lf 12550627467)) (lf 3825639461) (lf 112713566560397)) (node (node (lf 110510650499205) (lf 13872496542763149099064) (lf 110510650499205) (lf 110510650499205)) (node (lf 55528894308389) (lf 3260747) (lf 55528894308389) (lf 55528894308389)) (lf 136901614297257) (lf 136904298930329)) (node (node (lf 918828891447050372) (lf 14093884494345342271550) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318121824393) (lf 3178869) (lf 97318121824393) (lf 97318121824393)) (lf 34638576082975) (lf 1925349)) (node (node (lf 10201768068) (lf 3358983) (lf 10201768068) (lf 10201768068)) (lf 61027123585063) (lf 125907840344261) (lf 7449960491))) (node (node (node (lf 1543577607) (lf 13724936103172250566708) (lf 1543577607) (lf 1543577607)) (node (lf 52228882915343) (lf 3506479) (lf 52228882915343) (lf 52228882915343)) (lf 1098979476296204436) (lf 16040648847)) (node (node (lf 1812045835) (lf 68727732002875) (lf 1812045835) (lf 1812045835)) (node (lf 125906229436549) (lf 3490135) (lf 125906229436549) (lf 125906229436549)) (lf 9150449853405433495704) (lf 1126021967398912154)) (node (node (lf 87420906365063) (lf 9445881521099197104318) (lf 87420906365063) (lf 87420906365063)) (node (lf 10994736881380184383498) (lf 3473785) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 140200686117023) (lf 16443547813)) (node (node (lf 100615985504407) (lf 3490065) (lf 100615985504407) (lf 100615985504407)) (lf 131403384971431) (lf 13490512007) (lf 59930564993069))) (node (node (node (lf 13355835527) (lf 66528440279095) (lf 13355835527) (lf 13355835527)) (node (lf 105014032031895) (lf 3277113) (lf 105014032031895) (lf 105014032031895)) (lf 16577405111) (lf 6376071255)) (node (node (lf 11476885643) (lf 68727732019261) (lf 11476885643) (lf 11476885643)) (node (lf 10847144912193109417990) (lf 3514795) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16845889723) (lf 15101321375)) (node (node (lf 1224988445433233416) (lf 141304224686305) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (lf 1441187619047702584) (lf 16040911047)) (node (node (lf 10330573011789929414664) (lf 3490073) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 106114751783081) (lf 99135754527523827993837576) (lf 62129856929839)))) (node (node (node (node (lf 1138821) (lf 17114718439) (lf 1138821) (lf 1138821)) (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8855301943827497287824) (lf 1925323)) (node (node (lf 40134926016521) (lf 66528440295513) (lf 40134926016521) (lf 40134926016521)) (node (lf 123708011454617) (lf 3211591) (lf 123708011454617) (lf 123708011454617)) (lf 66524279119897) (lf 66526963769429)) (node (node (lf 5167751181) (lf 69827243728959) (lf 5167751181) (lf 5167751181)) (node (lf 31338833158153) (lf 3309933) (lf 31338833158153) (lf 31338833158153)) (lf 8389107757) (lf 141302345441441)) (node (node (lf 792721505079361672) (lf 3285391) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 96768634470564) (lf 2064508) (lf 96768634470564) (lf 96768634470564)) (lf 46734412161093) (lf 62129453998121))) (node (node (node (lf 10000343173) (lf 16175186096) (lf 10000343173) (lf 10000343173)) (node (lf 4093812749) (lf 3309867) (lf 4093812749) (lf 4093812749)) (lf 4094074901) (lf 990904631520952460)) (node (node (lf 92919001391241) (lf 141303956283609) (lf 92919001391241) (lf 92919001391241)) (node (lf 10773348927599370633253) (lf 3457357) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 136902151184565) (lf 136354476007576)) (node (node (lf 25839664226315) (lf 141304358953151) (lf 25839664226315) (lf 25839664226315)) (node (lf 828759099802173604) (lf 3309941) (lf 828759099802173604) (lf 828759099802173604)) (lf 69823216672815) (lf 7315726437)) (node (node (lf 17044108140551) (lf 3178761) (lf 17044108140551) (lf 17044108140551)) (lf 11142328850567594852390) (lf 125358017413317) (lf 109412288176133265261412394))) (node (node (node (lf 2617368583) (lf 139104933028069) (lf 2617368583) (lf 2617368583)) (node (lf 52231030431767) (lf 3227955) (lf 52231030431767) (lf 52231030431767)) (lf 3825655831) (lf 130856783528078)) (node (node (lf 5033287691) (lf 17114833147) (lf 5033287691) (lf 5033287691)) (node (lf 1026919682631049348) (lf 3293529) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 4094124075) (lf 139103322218701)) (node (node (lf 10671497359) (lf 141304359002353) (lf 10671497359) (lf 10671497359)) (node (lf 129204361732267) (lf 3187075) (lf 129204361732267) (lf 129204361732267)) (lf 105015642808479) (lf 7449944167)) (node (node (lf 1253401) (lf 3227925) (lf 1253401) (lf 1253401)) (lf 131404458746023) (lf 1646665) (lf 68727060930637))) (node (node (node (lf 7305658333200028598407) (lf 69826975031351) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 122606218043535) (lf 3244349) (lf 122606218043535) (lf 122606218043535)) (lf 12282290327) (lf 52232775720983)) (node (node (lf 1155085) (lf 1711436586065756220) (lf 1155085) (lf 1155085)) (node (lf 100616656707719) (lf 3228003) (lf 100616656707719) (lf 100616656707719)) (lf 1126004372998013082) (lf 2089183)) (node (node (lf 149534722342920) (lf 141303956250817) (lf 149534722342920) (lf 149534722342920)) (node (lf 59927477723179) (lf 3441023) (lf 59927477723179) (lf 59927477723179)) (lf 106115691389089) (lf 15503777959)) (node (node (lf 84122774184073) (lf 3244315) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607919) (lf 110514274869385) (lf 69826438324271)))) (node (node (node (node (lf 872488965) (lf 9372026984762366017710) (lf 872488965) (lf 872488965)) (node (lf 2080595979) (lf 3211559) (lf 2080595979) (lf 2080595979)) (lf 483383) (lf 59928551661581)) (node (node (lf 84122371432583) (lf 66528306077753) (lf 84122371432583) (lf 84122371432583)) (node (lf 1008911880453079192) (lf 3342663) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 66524279021593) (lf 66526426865689)) (node (node (lf 112711552835723) (lf 69826975227999) (lf 112711552835723) (lf 112711552835723)) (node (lf 10920724715757726105608) (lf 3309935) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356244511) (lf 1153045214564941984)) (node (node (lf 5704458261) (lf 3350935) (lf 5704458261) (lf 5704458261)) (lf 96768634421388) (lf 46734143692805) (lf 108807751456828358694338600))) (node (node (node (lf 11074117765) (lf 2007157) (lf 11074117765) (lf 11074117765)) (node (lf 156134677889036) (lf 3440941) (lf 156134677889036) (lf 156134677889036)) (lf 7852171285) (lf 14966939847)) (node (node (lf 6198790635083801870468) (lf 1153058410315284664) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95119098552453) (lf 3195219) (lf 95119098552453) (lf 95119098552453)) (lf 106115288604825) (lf 2056413)) (node (node (lf 25840603750411) (lf 140204578889919) (lf 25840603750411) (lf 25840603750411)) (node (lf 828759099802157192) (lf 3252619) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691405487) (lf 7852630117)) (node (node (lf 47830433718279) (lf 3244301) (lf 47830433718279) (lf 47830433718279)) (lf 91277957943849737030778894) (lf 1630279) (lf 16846250155))) (node (node (node (lf 4765048839) (lf 138555110105268) (lf 4765048839) (lf 4765048839)) (node (lf 10551960982613777399830) (lf 3522869) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 7986470967) (lf 22683500628)) (node (node (lf 80396297311661228071944203) (lf 16980598971) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 56628003282983) (lf 3293535) (lf 56628003282983) (lf 56628003282983)) (lf 4228341787) (lf 53332690001951)) (node (node (lf 11745222795) (lf 141304358969569) (lf 11745222795) (lf 11745222795)) (node (lf 102816082649227) (lf 3277179) (lf 102816082649227) (lf 102816082649227)) (lf 7084410014100092207262) (lf 7986864231)) (node (node (lf 31337759301641) (lf 3162391) (lf 31337759301641) (lf 31337759301641)) (lf 8781442908838841073806) (lf 57729259986953) (lf 68726792429613))) (node (node (node (lf 40133315338247) (lf 13798732086115580952630) (lf 40133315338247) (lf 40133315338247)) (node (lf 8191210140627843104918) (lf 3375425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1515577) (lf 7986667591)) (node (node (lf 3020005387) (lf 141304224768245) (lf 3020005387) (lf 3020005387)) (node (lf 127005875364007) (lf 3391845) (lf 127005875364007) (lf 127005875364007)) (lf 4094124077) (lf 1843297)) (node (node (lf 88520417992841) (lf 9482770506747171700928) (lf 88520417992841) (lf 88520417992841)) (node (lf 59926403915789) (lf 1179664) (lf 59926403915789) (lf 59926403915789)) (lf 141300197744801) (lf 62129454243881)) (node (node (lf 119307280507017) (lf 3375389) (lf 119307280507017) (lf 119307280507017)) (lf 132503030833321) (lf 972888033719779464) (lf 140203907735787)))) (node (node (node (node (lf 1409392645) (lf 1657386792662171752) (lf 1409392645) (lf 1409392645)) (node (lf 1270046982769172490) (lf 3408169) (lf 1270046982769172490) (lf 1270046982769172490)) (lf 1532087) (lf 1495254455082893324)) (node (node (lf 110511187370119) (lf 13872496543863466164280) (lf 110511187370119) (lf 110511187370119)) (node (lf 29140078370853) (lf 3490121) (lf 29140078370853) (lf 29140078370853)) (lf 106115288719529) (lf 66526426767385)) (node (node (lf 112711552835717) (lf 14093884496544902529118) (lf 112711552835717) (lf 112711552835717)) (node (lf 10920940896786378424328) (lf 3457393) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 69823350956087) (lf 876645)) (node (node (lf 5704425477) (lf 3449251) (lf 5704425477) (lf 5704425477)) (lf 34637770743823) (lf 55531042021381) (lf 7315742795))) (node (node (node (lf 13221798021) (lf 66528306045013) (lf 13221798021) (lf 13221798021)) (node (lf 17044242358287) (lf 3359023) (lf 17044242358287) (lf 17044242358287)) (lf 16443187381) (lf 14966939791)) (node (node (lf 7379454317793767399558) (lf 1153058410180837560) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 125905424130181) (lf 3342675) (lf 125905424130181) (lf 125905424130181)) (lf 7084382990303170461848) (lf 1826971)) (node (node (lf 9961448981879698046982) (lf 140204310257855) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 58827026571307) (lf 3375481) (lf 58827026571307) (lf 58827026571307)) (lf 106115691372703) (lf 7852564517)) (node (node (lf 47832447049751) (lf 3375377) (lf 47832447049751) (lf 47832447049751)) (lf 105015240155279) (lf 1468229559387750471) (lf 62129722712141))) (node (node (node (lf 11208302727) (lf 69827109511271) (lf 11208302727) (lf 11208302727)) (node (lf 122606352326807) (lf 3506487) (lf 122606352326807) (lf 122606352326807)) (lf 93696104730989123407757334) (lf 7852433477)) (node (node (lf 13624254603) (lf 1144052860663447738) (lf 13624254603) (lf 13624254603)) (node (lf 30239724199943) (lf 3408225) (lf 30239724199943) (lf 30239724199943)) (lf 8254873627) (lf 1576312652513853470)) (node (node (lf 11745353871) (lf 141304358772929) (lf 11745353871) (lf 11745353871)) (node (lf 1053944579064430763) (lf 3416479) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1581121) (lf 7986798631)) (node (node (lf 48929945329673) (lf 3326231) (lf 48929945329673) (lf 48929945329673)) (lf 97318524526761) (lf 57730333745161) (lf 110016382146554406048989228))) (node (node (node (lf 13745036271621) (lf 139654621749478) (lf 13745036271621) (lf 13745036271621)) (node (lf 88521357598865) (lf 3506497) (lf 88521357598865) (lf 88521357598865)) (lf 31339772715033) (lf 1777753)) (node (node (lf 24740152582149) (lf 140754468946164) (lf 24740152582149) (lf 24740152582149)) (node (lf 1035927981531652230) (lf 3424615) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 4362575925) (lf 23623114846)) (node (node (lf 97316510998665) (lf 9482761497348356702400) (lf 97316510998665) (lf 97316510998665)) (node (lf 11068532865973856059404) (lf 1409068) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 141300197630113) (lf 66528037642341)) (node (node (lf 119309428007061) (lf 3490077) (lf 119309428007061) (lf 119309428007061)) (lf 106114751733905) (lf 58829040082955) (lf 16175194343))))) (node (node (node (node (node (lf 90119) (lf 17114718443) (lf 90119) (lf 90119)) (node (lf 6789122479188201341064) (lf 3490079) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8855301943827497320616) (lf 13758980235)) (node (node (lf 40134925950981) (lf 66528440393833) (lf 40134925950981) (lf 40134925950981)) (node (lf 123708011454623) (lf 3260741) (lf 123708011454623) (lf 123708011454623)) (lf 66524816023605) (lf 48934106505241)) (node (node (lf 3020005381) (lf 2089087) (lf 3020005381) (lf 3020005381)) (node (lf 31338833174537) (lf 3457387) (lf 31338833174537) (lf 31338833174537)) (lf 4094074925) (lf 141302345474265)) (node (node (lf 792713258540826760) (lf 3227907) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 95119232770189) (lf 1835104) (lf 95119232770189) (lf 95119232770189)) (lf 9445602264933327044768) (lf 57731139051561))) (node (node (node (lf 4630814725) (lf 141303419363505) (lf 4630814725) (lf 4630814725)) (node (lf 1812111373) (lf 3162411) (lf 1812111373) (lf 1812111373)) (lf 3825639445) (lf 121509793849485)) (node (node (lf 92919001325701) (lf 136905775554777) (lf 92919001325701) (lf 92919001325701)) (node (lf 55528088969221) (lf 3293515) (lf 55528088969221) (lf 55528088969221)) (lf 136901614297241) (lf 136903761928345)) (node (node (lf 918828891648401540) (lf 115457101795695841518534718) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101716168335497) (lf 3195253) (lf 101716168335497) (lf 101716168335497)) (lf 69823216705583) (lf 1925351)) (node (node (lf 12080840853) (lf 3383707) (lf 12080840853) (lf 12080840853)) (lf 61026049777679) (lf 112713432342661) (lf 8255266891))) (node (node (node (lf 2617319431) (lf 13724936103172250435636) (lf 2617319431) (lf 2617319431)) (node (lf 52231030431771) (lf 3522863) (lf 52231030431771) (lf 52231030431771)) (lf 1499191) (lf 130856783528134)) (node (node (lf 2885787659) (lf 1702428837122228282) (lf 2885787659) (lf 2885787659)) (node (lf 810742502202318980) (lf 3539287) (lf 810742502202318980) (lf 810742502202318980)) (lf 9150449853405299277976) (lf 15101305037)) (node (node (lf 96216999387271) (lf 9445881518900173848766) (lf 96216999387271) (lf 96216999387271)) (node (lf 10994736881380318601226) (lf 3506553) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 105015911243935) (lf 15369543845)) (node (node (lf 100615985488007) (lf 3522833) (lf 100615985488007) (lf 100615985488007)) (lf 131404458746027) (lf 127007083520135) (lf 68727060930661))) (node (node (node (lf 11208417415) (lf 66528440148023) (lf 11208417415) (lf 11208417415)) (node (lf 122606218076311) (lf 3391803) (lf 122606218076311) (lf 122606218076311)) (lf 12819292327) (lf 5973401671)) (node (node (lf 13624369291) (lf 68727329366077) (lf 13624369291) (lf 13624369291)) (node (lf 100617059377319) (lf 3539297) (lf 100617059377319) (lf 100617059377319)) (lf 12550758555) (lf 17114603743)) (node (node (lf 1224988445433233416) (lf 141304224686273) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 24741897609229) (lf 3359103) (lf 24741897609229) (lf 24741897609229)) (lf 175926223028284) (lf 16040911015)) (node (node (lf 10330573028832560988180) (lf 3522841) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 97318524493969) (lf 12101532535098123534344) (lf 69826572574823)))) (node (node (node (node (lf 1138823) (lf 140203773452463) (lf 1138823) (lf 1138823)) (node (lf 7969822190145161576584) (lf 3260709) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8855301943827363070096) (lf 1663115)) (node (node (lf 40134926082057) (lf 66528440295481) (lf 40134926082057) (lf 40134926082057)) (node (lf 123708011454609) (lf 3227975) (lf 123708011454609) (lf 123708011454609)) (lf 35737953443865) (lf 53332287332377)) (node (node (lf 81000834017446539126980612) (lf 69827243663455) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57728185999397) (lf 3244399) (lf 57728185999397) (lf 57728185999397)) (lf 95509714830349899919687724) (lf 1153045214564942040)) (node (node (lf 1220629) (lf 3293443) (lf 1220629) (lf 1220629)) (node (lf 792728653582860428) (lf 2080894) (lf 792728653582860428) (lf 792728653582860428)) (lf 55530505183301) (lf 66527500509225))) (node (node (node (lf 11074084997) (lf 140753663541424) (lf 11074084997) (lf 11074084997)) (node (lf 1279055281267048460) (lf 3326251) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 7852236853) (lf 112713499443340)) (node (node (lf 110511187435657) (lf 136905641107641) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773348927599102173188) (lf 3490125) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 101716973658265) (lf 136354006106264)) (node (node (lf 17043571204103) (lf 141304358887647) (lf 17043571204103) (lf 17043571204103)) (node (lf 792726454291169416) (lf 3342709) (lf 792726454291169416) (lf 792726454291169416)) (lf 69823216672799) (lf 7852597349)) (node (node (lf 30238650343447) (lf 3211529) (lf 30238650343447) (lf 30238650343447)) (lf 11142328842320922066958) (lf 112163609419908) (lf 16846282987))) (node (node (node (lf 4764852231) (lf 139104933028021) (lf 4764852231) (lf 4764852231)) (node (lf 52231030431759) (lf 3277107) (lf 52231030431759) (lf 52231030431759)) (lf 7986421815) (lf 130856783495310)) (node (node (lf 2885902347) (lf 140204713140411) (lf 2885902347) (lf 2885902347)) (node (lf 1368103) (lf 3211615) (lf 1368103) (lf 1368103)) (lf 4094124059) (lf 138553499295948)) (node (node (lf 11745239183) (lf 141304359002337) (lf 11745239183) (lf 11745239183)) (node (lf 102815948431499) (lf 3195259) (lf 102815948431499) (lf 102815948431499)) (lf 140200551833775) (lf 7986815079)) (node (node (lf 13745439023113) (lf 3277077) (lf 13745439023113) (lf 13745439023113)) (lf 131403384938639) (lf 48933166964805) (lf 68727060930605))) (node (node (node (lf 1122313) (lf 65427854778423) (lf 1122313) (lf 1122313)) (node (lf 122608365592727) (lf 3211583) (lf 122608365592727) (lf 122608365592727)) (lf 16577388711) (lf 6376054855)) (node (node (lf 1140957195) (lf 1711436586065690684) (lf 1140957195) (lf 1140957195)) (node (lf 127005875314855) (lf 3260771) (lf 127005875314855) (lf 127005875314855)) (lf 35738222026797) (lf 1826975)) (node (node (lf 149534722326536) (lf 141303956119745) (lf 149534722326536) (lf 149534722326536)) (node (lf 59926403964941) (lf 3473791) (lf 59926403964941) (lf 59926403964941)) (lf 141300197744825) (lf 1108016365720617126)) (node (node (lf 101715094462613) (lf 3277083) (lf 101715094462613) (lf 101715094462613)) (lf 132503030849681) (lf 119310502125705) (lf 69826438291503)))) (node (node (node (node (lf 1409359877) (lf 1974385) (lf 1409359877) (lf 1409359877)) (node (lf 3959676955) (lf 3260711) (lf 3959676955) (lf 3959676955)) (lf 168229171806260) (lf 1495254455082893380)) (node (node (lf 92918464454791) (lf 66528305946681) (lf 92918464454791) (lf 92918464454791)) (node (lf 1008911880453079184) (lf 3408201) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 94300641436780481776877608) (lf 66526963769417)) (node (node (lf 95117487743109) (lf 69826975227967) (lf 95117487743109) (lf 95117487743109)) (node (lf 10920940896786378440740) (lf 3375473) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 69823350956091) (lf 1153045214564909216)) (node (node (lf 46730922074117) (lf 3391749) (lf 46730922074117) (lf 46730922074117)) (lf 1433647) (lf 55531042086981) (lf 1925227))) (node (node (node (lf 13221601413) (lf 68727597867109) (lf 13221601413) (lf 13221601413)) (node (lf 1279055281267048460) (lf 3457325) (lf 1279055281267048460) (lf 1279055281267048460)) (lf 93091568025198314593222676) (lf 16040681671)) (node (node (lf 7379382255801213173892) (lf 9445854497302812229816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692598437) (lf 3227987) (lf 125905692598437) (lf 125905692598437)) (lf 136902151184553) (lf 1810587)) (node (node (lf 25840603750407) (lf 140204578824415) (lf 25840603750407) (lf 25840603750407)) (node (lf 1400875) (lf 3277175) (lf 1400875) (lf 1400875)) (lf 106115691405471) (lf 7315693637)) (node (node (lf 47832447000599) (lf 3211535) (lf 47832447000599) (lf 47832447000599)) (lf 97318524510351) (lf 56630687899719) (lf 15772246187))) (node (node (node (lf 79187223900077411688054791) (lf 136355885383860) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 10551960982613777399822) (lf 3359031) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 3691307031) (lf 5973385285)) (node (node (lf 9597722763) (lf 17114816747) (lf 9597722763) (lf 9597722763)) (node (lf 30239321546759) (lf 3318163) (lf 30239321546759) (lf 30239321546759)) (lf 8254906427) (lf 69825498701855)) (node (node (lf 96217938911367) (lf 141304358969537) (lf 96217938911367) (lf 96217938911367)) (node (lf 129205167055019) (lf 3309947) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751548590) (lf 7449927751)) (node (node (lf 48929945346057) (lf 3211543) (lf 48929945346057) (lf 48929945346057)) (lf 8781505959783715651726) (lf 57730333745221) (lf 59930162339885))) (node (node (node (lf 22541666164743) (lf 140204444672231) (lf 22541666164743) (lf 22541666164743)) (node (lf 8191210140627843104910) (lf 3408193) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35737953558569) (lf 5839052823)) (node (node (lf 5167489035) (lf 139105067245789) (lf 5167489035) (lf 5167489035)) (node (lf 127005338427527) (lf 3424613) (lf 127005338427527) (lf 127005338427527)) (lf 68723570860077) (lf 193520556818520)) (node (node (lf 97316511015049) (lf 9482770506747171569856) (lf 97316511015049) (lf 97316511015049)) (node (lf 11068316684945203691532) (lf 1245208) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 106115288670369) (lf 66527500755017)) (node (node (lf 119309428007063) (lf 3391773) (lf 119309428007063) (lf 119309428007063)) (lf 106114751766673) (lf 118760746303624) (lf 16175194347)))) (node (node (node (node (lf 2483134469) (lf 1657386792662171752) (lf 2483134469) (lf 2483134469)) (node (lf 102815008776331) (lf 3424553) (lf 102815008776331) (lf 102815008776331)) (lf 12483739828) (lf 12249124496039062568972)) (node (node (lf 110512261111943) (lf 13872496543863466033208) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741763391493) (lf 3539273) (lf 24741763391493) (lf 24741763391493)) (lf 106115288719513) (lf 103972048106303450790821912)) (node (node (lf 774698310208405636) (lf 14093884496544902529086) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101716168335525) (lf 3482023) (lf 101716168335525) (lf 101716168335525)) (lf 35738356146207) (lf 876647)) (node (node (lf 5704687637) (lf 3482023) (lf 5704687637) (lf 5704687637)) (lf 61027123585067) (lf 11953940565911115726917) (lf 7315742763))) (node (node (node (lf 7231862348606289805445) (lf 66528305913909) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34636696870935) (lf 3408175) (lf 34636696870935) (lf 34636696870935)) (lf 12148056213) (lf 16040681615)) (node (node (lf 7379454317793767399556) (lf 2056315) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 99517413499013) (lf 3391829) (lf 99517413499013) (lf 99517413499013)) (lf 9150449853405433594024) (lf 2056395)) (node (node (lf 87420906365067) (lf 9445881521099734106334) (lf 87420906365067) (lf 87420906365067)) (node (lf 32438747488267) (lf 3408249) (lf 32438747488267) (lf 32438747488267)) (lf 140200686117047) (lf 6778560549)) (node (node (lf 10256777044238889312262) (lf 3408145) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 131404458762415) (lf 1468229558448218118) (lf 62129722712109))) (node (node (node (lf 13355786375) (lf 69827109511255) (lf 13355786375) (lf 13355786375)) (node (lf 105014166282383) (lf 3522871) (lf 105014166282383) (lf 105014166282383)) (lf 12819308727) (lf 5704818709)) (node (node (lf 10403045515) (lf 2072701) (lf 10403045515) (lf 10403045515)) (node (lf 56628540203047) (lf 3440993) (lf 56628540203047) (lf 56628540203047)) (lf 94905178124558541550600218) (lf 1576329145188270110)) (node (node (lf 6420178585566483398790) (lf 141304224751857) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1053937981860438154) (lf 3441021) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 35738356260921) (lf 6912794663)) (node (node (lf 48932092846101) (lf 3408153) (lf 48932092846101) (lf 48932092846101)) (lf 106114751783085) (lf 12101532535098123534404) (lf 110016824868412175078228012))) (node (node (node (lf 22541129293829) (lf 139654621749430) (lf 22541129293829) (lf 22541129293829)) (node (lf 106113677910169) (lf 3522881) (lf 106113677910169) (lf 106113677910169)) (lf 66524279136297) (lf 53332287348809)) (node (node (lf 42332338626565) (lf 1153060609606975708) (lf 42332338626565) (lf 42332338626565)) (node (lf 1384489) (lf 3178857) (lf 1384489) (lf 1384489)) (lf 68723839311925) (lf 193520556818520)) (node (node (lf 97317584773261) (lf 3162371) (lf 97317584773261) (lf 97317584773261)) (node (lf 90673421238057828838834188) (lf 1425454) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 869299194036617376) (lf 62129454227529)) (node (node (lf 101715631349897) (lf 3522845) (lf 101715631349897) (lf 101715631349897)) (lf 132504104607913) (lf 181424519471114) (lf 132507192058031))))) (node (node (node (node (node (lf 141837671120900) (lf 140203773485231) (lf 141837671120900) (lf 141837671120900)) (node (lf 7969714099905612644488) (lf 3522847) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8855234388183685070992) (lf 15772262603)) (node (node (lf 22541666230281) (lf 66528440393817) (lf 22541666230281) (lf 22541666230281)) (node (lf 106113677861009) (lf 3293509) (lf 106113677861009) (lf 106113677861009)) (lf 31339638497305) (lf 66526426882073)) (node (node (lf 5167489029) (lf 69827243729007) (lf 5167489029) (lf 5167489029)) (node (lf 57728185999399) (lf 3178861) (lf 57728185999399) (lf 57728185999399)) (lf 68723570810925) (lf 123709890961569)) (node (node (lf 792721505079378060) (lf 3252619) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 97318390243469) (lf 1966192) (lf 97318390243469) (lf 97318390243469)) (lf 1153027619828400288) (lf 66528037642313))) (node (node (node (lf 78582687194285503361908741) (lf 17181843694) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 4093861909) (lf 3244331) (lf 4093861909) (lf 4093861909)) (lf 7852204085) (lf 121509793800333)) (node (node (lf 110511187370117) (lf 136905775554745) (lf 110511187370117) (lf 110511187370117)) (node (lf 55528894341157) (lf 3342667) (lf 55528894341157) (lf 55528894341157)) (lf 106115288703145) (lf 136354476007624)) (node (node (lf 1171471) (lf 141304358985951) (lf 1171471) (lf 1171471)) (node (lf 101716705222793) (lf 3228021) (lf 101716705222793) (lf 101716705222793)) (lf 69823216705567) (lf 15705358564)) (node (node (lf 12080816260) (lf 3424519) (lf 12080816260) (lf 12080816260)) (lf 61027123585039) (lf 125907571875973) (lf 8255266859))) (node (node (node (lf 4764803079) (lf 13724918087123332661300) (lf 4764803079) (lf 4764803079)) (node (lf 34636696838159) (lf 3162419) (lf 34636696838159) (lf 34636696838159)) (lf 4228325431) (lf 122059348295822)) (node (node (lf 1812062219) (lf 1702429936633856058) (lf 1812062219) (lf 1812062219)) (node (lf 1026915284316102788) (lf 3178841) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1531963) (lf 16980386013)) (node (node (lf 9731956871) (lf 9408965512754617893054) (lf 9731956871) (lf 9731956871)) (node (lf 102816082665643) (lf 3539321) (lf 102816082665643) (lf 102816082665643)) (lf 140200551866543) (lf 134155788124324)) (node (node (lf 100065759912070) (lf 3178773) (lf 100065759912070) (lf 100065759912070)) (lf 131403384971407) (lf 15503777927) (lf 62129722662989))) (node (node (node (lf 13355901063) (lf 69826975162455) (lf 13355901063) (lf 13355901063)) (node (lf 105014032031887) (lf 3506491) (lf 105014032031887) (lf 105014032031887)) (lf 12819292311) (lf 7986683991)) (node (node (lf 13624500363) (lf 1711436586065756268) (lf 13624500363) (lf 13624500363)) (node (lf 96218610196615) (lf 3162467) (lf 96218610196615) (lf 96218610196615)) (lf 16845856939) (lf 15101321375)) (node (node (lf 1224988445433233416) (lf 141304224555201) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 59926403964965) (lf 3383707) (lf 59926403964965) (lf 59926403964965)) (lf 175926223028280) (lf 16577781959)) (node (node (lf 10330573028832560988168) (lf 3162395) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 132503030849705) (lf 12101532535098123517960) (lf 62129856897071)))) (node (node (node (node (lf 9262121092) (lf 16040911023) (lf 9262121092) (lf 9262121092)) (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 450613) (lf 15772246155)) (node (node (lf 79791760533807327459983364) (lf 66528440164409) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 864779649745617040) (lf 3260743) (lf 864779649745617040) (lf 864779649745617040)) (lf 66524816023593) (lf 66526426865737)) (node (node (lf 95117487743115) (lf 69827243663423) (lf 95117487743115) (lf 95117487743115)) (node (lf 57727112224777) (lf 3260783) (lf 57727112224777) (lf 57727112224777)) (lf 1564735) (lf 1013431976714764448)) (node (node (lf 1677893637) (lf 3318163) (lf 1677893637) (lf 1677893637)) (lf 96768634470540) (lf 42336097181701) (lf 108807751488355205487820840))) (node (node (node (lf 13221568645) (lf 140753663541424) (lf 13221568645) (lf 13221568645)) (node (lf 156132396138508) (lf 3375405) (lf 156132396138508) (lf 156132396138508)) (lf 3557072917) (lf 120960038027404)) (node (node (lf 110512261177481) (lf 141303956054201) (lf 110512261177481) (lf 110512261177481)) (node (lf 10773348927599370608644) (lf 3539277) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 136901614280873) (lf 1827037)) (node (node (lf 25839664226311) (lf 141304358756543) (lf 25839664226311) (lf 25839664226311)) (node (lf 828755251310133384) (lf 3211639) (lf 828755251310133384) (lf 828755251310133384)) (lf 69823216607263) (lf 7047258181)) (node (node (lf 47830836387863) (lf 3358987) (lf 47830836387863) (lf 47830836387863)) (lf 11142328850567594852366) (lf 125357748953220) (lf 16040943787))) (node (node (node (lf 2617434119) (lf 136905641205941) (lf 2617434119) (lf 2617434119)) (node (lf 10551816850382935736334) (lf 3309875) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 4228309031) (lf 1071978770662473870)) (node (node (lf 5033385995) (lf 16980599019) (lf 5033385995) (lf 5033385995)) (node (lf 30239724216359) (lf 3244383) (lf 30239724216359) (lf 30239724216359)) (lf 8254890043) (lf 1826911)) (node (node (lf 96217938911371) (lf 141304359002305) (lf 96217938911371) (lf 96217938911371)) (node (lf 129205167038635) (lf 3219847) (lf 129205167038635) (lf 129205167038635)) (lf 140200551833759) (lf 7047274567)) (node (node (lf 31337759301653) (lf 3293461) (lf 31337759301653) (lf 31337759301653)) (lf 7010555477762724118670) (lf 40136939708425) (lf 62129722466349))) (node (node (node (lf 13745036271623) (lf 13798732086666477748310) (lf 13745036271623) (lf 13745036271623)) (node (lf 7010483411371519295630) (lf 3244351) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16577388695) (lf 7986733143)) (node (node (lf 24740152582155) (lf 14020088513050675347516) (lf 24740152582155) (lf 24740152582155)) (node (lf 127004935774343) (lf 3309923) (lf 127004935774343) (lf 127004935774343)) (lf 4362575931) (lf 17114587295)) (node (node (lf 88520417992845) (lf 141303419248833) (lf 88520417992845) (lf 88520417992845)) (node (lf 33538124849165) (lf 3506559) (lf 33538124849165) (lf 33538124849165)) (lf 106115691323553) (lf 66528037642343)) (node (node (lf 119307280507029) (lf 3293467) (lf 119307280507029) (lf 119307280507029)) (lf 106114751766697) (lf 118760746303684) (lf 13503584177088541573222)))) (node (node (node (node (lf 2483101701) (lf 62129856946281) (lf 2483101701) (lf 2483101701)) (node (lf 3959644171) (lf 3309863) (lf 3959644171) (lf 3959644171)) (lf 1499317) (lf 1495237412451287052)) (node (node (lf 110510650499207) (lf 66527500640313) (lf 110510650499207) (lf 110510650499207)) (node (lf 1008911880453030032) (lf 3424585) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 94300641436780481776877592) (lf 53332287234073)) (node (node (lf 112709673787525) (lf 69826975096895) (lf 112709673787525) (lf 112709673787525)) (node (lf 10920940888539839889416) (lf 3408241) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 35738356211759) (lf 1153045214430691488)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 34637770743847) (lf 46734412128261) (lf 7449976939))) (node (node (node (lf 11074183301) (lf 68727597867093) (lf 11074183301) (lf 11074183301)) (node (lf 156134677839884) (lf 3506477) (lf 156134677839884) (lf 156134677839884)) (lf 12416622757) (lf 13624729743)) (node (node (lf 7379454313395251101828) (lf 1121531563521802424) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 99517145063557) (lf 3277139) (lf 99517145063557) (lf 99517145063557)) (lf 136902151184537) (lf 1827019)) (node (node (lf 9961376916589078724614) (lf 140204578693311) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 32438747504683) (lf 3309943) (lf 32438747504683) (lf 32438747504683)) (lf 140200686117051) (lf 7315693605)) (node (node (lf 30238650327047) (lf 3244303) (lf 30238650327047) (lf 30238650327047)) (lf 97318524477583) (lf 47833655336967) (lf 1126030764498567338))) (node (node (node (lf 9597689991) (lf 138554908639412) (lf 9597689991) (lf 9597689991)) (node (lf 10551960982613777367054) (lf 3424567) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 7986405415) (lf 7852466261)) (node (node (lf 10403029131) (lf 140204578791611) (lf 10403029131) (lf 10403029131)) (node (lf 56628540153895) (lf 3342687) (lf 56628540153895) (lf 56628540153895)) (lf 3959775259) (lf 69825364418591)) (node (node (lf 10671480967) (lf 141304358904033) (lf 10671480967) (lf 10671480967)) (node (lf 129204361715851) (lf 3342715) (lf 129204361715851) (lf 129204361715851)) (lf 9371810785588751548574) (lf 7449927719)) (node (node (lf 48932092846103) (lf 3277079) (lf 48932092846103) (lf 48932092846103)) (lf 8781505959783715618958) (lf 48933166948361) (lf 68726792233005))) (node (node (node (lf 40133852209159) (lf 140204444672183) (lf 40133852209159) (lf 40133852209159)) (node (lf 8191210140627843072142) (lf 3440961) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35737953558553) (lf 7986667543)) (node (node (lf 42334217674763) (lf 141304224719069) (lf 42334217674763) (lf 42334217674763)) (node (lf 1035923583082487942) (lf 3539301) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8389107771) (lf 193520556818520)) (node (node (lf 97317584773263) (lf 9482770506746634698944) (lf 97317584773263) (lf 97317584773263)) (node (lf 11068532865973856059428) (lf 1294366) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 141300197695665) (lf 66527500754985)) (node (node (lf 88520954912905) (lf 3440925) (lf 88520954912905) (lf 88520954912905)) (lf 132504104607917) (lf 118760746287240) (lf 132507192090799)))) (node (node (node (node (lf 4630618117) (lf 202317723713644) (lf 4630618117) (lf 4630618117)) (node (lf 10671579275) (lf 3457321) (lf 10671579275) (lf 10671579275)) (lf 1482805) (lf 1495254455082844172)) (node (node (lf 84122371432581) (lf 113643491687329514818043960) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528357437477) (lf 3162443) (lf 55528357437477) (lf 55528357437477)) (lf 136902151184567) (lf 136904298930377)) (node (node (lf 918813498284261508) (lf 14093884496544902398014) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 92919941079177) (lf 3506545) (lf 92919941079177) (lf 92919941079177)) (lf 69823350956079) (lf 194620672491620)) (node (node (lf 10182981059645284720644) (lf 3514795) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 61026049810447) (lf 11953940565910847266820) (lf 8255299691))) (node (node (node (lf 1105927) (lf 68727329300565) (lf 1105927) (lf 1105927)) (node (lf 52228882915351) (lf 3440943) (lf 52228882915351) (lf 52228882915351)) (lf 16443154597) (lf 16040845511)) (node (node (lf 1138699) (lf 69827377979499) (lf 1138699) (lf 1138699)) (node (lf 125906229502117) (lf 3473749) (lf 125906229502117) (lf 125906229502117)) (lf 9150449853405433594008) (lf 1663131)) (node (node (lf 96216999387275) (lf 9445881521099734106302) (lf 96216999387275) (lf 96216999387275)) (node (lf 58827026554891) (lf 3424633) (lf 58827026554891) (lf 58827026554891)) (lf 106115691307167) (lf 107598678076773038304034852)) (node (node (lf 10256777044239291965446) (lf 3440913) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 105015105904807) (lf 1468229559387742214) (lf 68726792478797))) (node (node (node (lf 10134610055) (lf 69827109511223) (lf 10134610055) (lf 10134610055)) (node (lf 122608365609119) (lf 3178809) (lf 122608365609119) (lf 122608365609119)) (lf 12416639143) (lf 7852433429)) (node (node (lf 11476787339) (lf 68727732084845) (lf 11476787339) (lf 11476787339)) (node (lf 56628003266567) (lf 3473761) (lf 56628003266567) (lf 56628003266567)) (lf 12819325099) (lf 1843423)) (node (node (lf 1187857) (lf 141304224751841) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204810) (lf 3473789) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 1441187619047702584) (lf 108203214782563847118569510)) (node (node (lf 48932092846089) (lf 3424537) (lf 48932092846089) (lf 48932092846089)) (lf 97318524526737) (lf 12101460469257547055112) (lf 1957999))) (node (node (node (lf 40133315338245) (lf 136356019617974) (lf 40133315338245) (lf 40133315338245)) (node (lf 123705863954585) (lf 3547567) (lf 123705863954585) (lf 123705863954585)) (lf 66524279136281) (lf 66526963769431)) (node (node (lf 3020038157) (lf 140754468946140) (lf 3020038157) (lf 3020038157)) (node (lf 31338833174565) (lf 3211625) (lf 31338833174565) (lf 31338833174565)) (lf 4362575917) (lf 23623114840)) (node (node (lf 97317584773257) (lf 3187075) (lf 97317584773257) (lf 97317584773257)) (node (lf 11068532865973856010252) (lf 1572928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 1153027620231119024) (lf 62129454227497)) (node (node (lf 119307817394313) (lf 3359007) (lf 119307817394313) (lf 119307817394313)) (lf 132503030800529) (lf 181426532737034) (lf 17114734831))))))
set_option maxRecDepth 524288 in
private def p700027 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35ce0cf89c712fe25f45238ab1000e10542898d731a4215926bbcb6714e535ce2898d730ca535d633881bc8cd7093c12a866b037935ce36981b904a535c628e8b7c9adf15946b6c50f1ad7148428e8c21971a30845be4d498daa14846a486fa9ad314746584d67841231ec23788b89acb213447d4d4182162dec1f88181027a35041994d638dfe354e62d881e98ab2dcc1158b8516fe354c35786b50dfe2b844cf8a7b0aca2dd413d850f18a935863ca871e9abf1e2c6aec8211ab7316c37f4d598a1e250a6abc99d1636208a69acd350126062a6aac50f0ac9354e0c6847316ea2dcc13d8425170a006c33d8659041e067c05689c7170225fc33e8c9e9aa30d2c5be4d4f96962b9a6a6c24f17861bfa6a5c6d50a421be46a4cbc304a531460498c509a8f1fa440f4d458286003a649c0951925350e0c08333027a050c6a0c2b3001d34fe6308ad89a7b33a42b24d3b933e2b8437f4d3994622d6447688f10cbe211c38d873b118e13641bb4bad9282250c3b08bac9a6f28ec5b38b149a6b061c0c5813d18a134ce1f4840107f62df45c38b790fd234c63c4881a9a5f05ac1d78d2d992a26ea695c831170d209e4138b8693c72d1457189e29a53198c0f34d2796aa349656a89ee9a4719ec38a4d2194e6347e5b389fe9a3b11cc249857f16f20ac46834d1b965e21c2676cced0ca534665bc82e516f9345e39688469a2b22e4105846f0391344e16883a89a2311bc0e34d0f930a001a414c801105134360b58d0b98da157a684cd070afe12d45e88855119a23ea683c5370a7a1072682c2b10725340e4b288309a03179c2ef874f0b7d33fe4758cfd8f32231a67dc82f130933e63fa87fb0e4d32e665c86fc93e3264c4f84cf7835a095c22381e699eb2ccc55a4c85990a1bfa679c6010c5d33c634c8b8912ba20c23fcc08d03cd1fce3fc87f299df2e1c5c68b7d100220aa618cb7b18622de2676cab5105f2ccc4f547ff8ffe20ba5a4cb4b169133ae2b38ce998ea1bfa673c6fb19cb31d42b34ce395c629ea670ca470829337e63e856899bb1bfc66dcbcd11e133664e68cd797aa001a502c99f1409335628c81b704ad334e32989c716962ac2668c20708c2083a667cb4b148d33363fe87f70e4d279e5a589e6816302c45bc4ccb8d021a343294cc998da1592663c569198b31bc4114cc38352079a660c565197f31b40b54cbd8cbe23aa65dc6ff197305ac65bcadf196b2c744e04cb38ad231b663689c099632b94657c565195b268453e4cab80ea0b440f38ca98632329e4f08a1f963a287a652cc730df5328e45c8b889913322437f4ca192fe327e558865297d32b845f488ec993b1f3c64dc81f1933316c37d47f38fe61c9a64bcad9192b2d9c51d4c938142003a648ca7d0df626845724c8f93d632365998a4a99171bec644cc5b1045321e58e8b1a990b079c6338adc99071ffc5c34c8184e609d40a181c698ff10cc4784c7d989a23c263dc209041e01640e4495192a22e2263cc56318ef1be463aca7b18e72b8c5704c718aca31be58d8c6d963a29e2635c1e718d329dc633cb4113bd3196590831918c726845114c6196ce2d9262fcb5b16b1028e0518b8098bb1bd462dcb1b163a2b7a62cc94117192f365e68b5898af1b3c62ac14b04e9314e29d81c30d5e09ca628c09f001d313e48f89210ea621c2626cb5916b629d2625c0ab16f1312647588ed0e66211a623c9e71696271a622c78b1045310e287852116ee052413b4c418b4a17da61fc5030ac930f620c841b097530ee2c185870a6a14ec255841c98731b8c61bc6c70e2530d635a87129867143c2b34c3185660e4a617c115022e2dec3e78b828dcb1b94408814d0c9930b61c48b7a98571f7c0a683d498530a241064c27839a07442f3454d8a8e153260ec8cb1839309634f85f498471b94610c8111285307e27f8c0d055e291c5a58a08983b1b844a14c1b835206340e68c19840a2dd260bc84b116515362a6841c926f212c4814935926e24d41eb4c158a26157a609c18f03262f5a608c58f0b162f5e0038bd70ca5303e3708712981b13ec27784149817051409f800e98130cf409983ae980f2de4602c3f31061300e1ff8830901b201c4068726980320d44514bff86f62ff64fc8bfb963a28d25fcc5f70bea168c2d287270b8a003a5fac8f111462fd45ac4bf78dbe1b1c3864bf596b62cf22a0c54116f92fce37b8bf18c3e2fbe56d8bed96b62aa25f5c14d03092fa65718b6097cf20b45c34be5866a0dea5f1caef0e3d2f8619b83ae97bf2d2c5914bdd87520ebc509875705c12f6e399873b06fd2f66003898f13192f5e55b8bd5962226225e9c93d17192f4624d84a708392f3e5e386fe979b2d6c56d4bcb8ff220ba5e4c7f716f92f1e56d8bc596b627d25e1c9ff16ce2b625e0c8bb1172213443c841c977f12bc251841c977b1e1c4514bbb8f12228a5dcc28316e52ede28a8562976b1a7c3518b8116ea02340f44bb3821e0d241c64bb18ede1dec38f4baf8c0618ba5d6c46f10fd2eae2208854975312445cf80b116e92e9e5bc82e916f92e963e387bb0e3d2e8e2d28645174318140074b9f88e6123c197c32f16f12e763c386950bb92e6e5bc8b7b056a0e4a5ccc5a30c612e5e1c88393076a0d825cac7cf10452e4e41088230ea61e5c38f4b91914622642268872971f179c2ee80470b7d) (ReplayFast.packedGroup 6 0x2b7456f899b133a2a5c58d85e5104216cc3ef86489b272dd40568b810f1601b4212801b1b25365e5ba8b7300da02b46288b81017e089400d822b1b0a35cc56e86590cba36564cd8a970bcd364e6bd86ff15ba2b7c4cd899d152e2c6c2f3861318892ebe5d78b8290630e344188cf399e62e0a6c8ccb11b0933ce0758cf290632dcc5c3810b16f60fe44184c9f9af61bfa4c3c38d170a2dfc5c58c9f130d363e13d814b0305327e64f8b729b1b09ec6b5c1490301327e5c280eb193e350e6798b82993f2dd400d822b1ad615946c68b7704f61094239818d01d6042c3e58b7b193e34e45bc80ab07e2350a69cc473091e1e2c5c48b81015a1a941074c9f90462c5c58d8997133a2d6456f88f10df61bfc32f8c9e930f2e2c5b9898716fd34d66018b7899ff09ec69a4987970e08ac5ba8425003603ac6b58565088e36345bb827b1a6a0ffc1fc83ed16f22dec5be848f0a3e144420a8a47149625fc4c389c716462d440cf86590cbe1bfc56d899716b233fc69c4d8d884a13542908513148e292c4bf8987138e2d440cf86590cbe1bfc56d899716b2362e4758cfd11e1362656e8d8796822a5a6b5c4251b0d269632c8cd289ab111c2898414871b0e344d284d485cb0f6c1eb83d505ca0d1c20e4c058fbe207a26acb8516fe0e3426a81d903ba1bfc56f899d138205ac0938ae1133e29ec0e5815f171630fc14b850f0d5e1acc35a82751ad62dda3edc2b50e4d13565bf838d0fb613544d2c1010d922e0a26acb85084a006c5c580ff0456269423c8c051b161bfc56d8adf15c2265c4ce899f16b22c6c53d8c3f09aa10545238a4b149a25fc4c3898b138e2d44576819f0cbe23c44758799118e2ec4487882089ab2e2c26a88eb112636244104d8b970a10944e94d898a1e1f7c289851516ee2e3437886b3128530165bd8c05170d26965c28b8b05fa10944d28447187e361e53d899f15c2361637f86fb0cb2327e0cf89c712fe198c64f49a5884a126452f8a6112fe260c52389c9164a10540cf89a51b07196437f4d81888e333e24c8415199e297a6bfc0730bca01340b547db871a2dfc00d80ff020208ac0768b830d921f6a66ccc6114e52ac60b589ff996e1bea3edcb7908ea123c5c2842517162ac43ed86ff15b62b7c5708997133a267c5ac8b1b14f615944ff819f0cbe23c447587990f8a135420a8a4b149a261c4c58b5115da231c38f890f19031dcc41049ff938e273c4bf898f148e2cac64047db970a2e2c2478475084a27fc32f86ff15b62b7457089971336267c5ac8a1d14f623c447585650f32135420a8a47149629344bf898713162c1c5a889890fb6231c003872b0e6e24440388317009632e24ffc19f138e273c4bf898f148e2cac4ff8414997b33640cf4c81934a1052558cb8517162de42478475084a19640cf89c7139e25fc4c78a4715622cac20a89a50ca6198c37d4c559a3e26ea4ffc6ff134b13c456d8ae1132e267c5ac8a7b0aca135465e8c48871b10942398b7f044a006c0758b7304560e340e5849108ee073c24681dd03b22e245bc89ff16ee0a4c4d286c9170a11cc6a58b8d01d62e0c0858b7b0d5e1acc69e83f10a1e1474640894316fa1aa440680af056a0cca4d2cb851a962e345c58c03170e1abc35989a516f634f41f8850f0a3a250c5be880d056a0ccc5d98c92934b269405781830316049c1f28b7d0a3a1594690824e93ff2dfc4ff86c918a935e620e854b079d353638f85a115ce2d2c5404c55970a03ac5c1810b16f60fc437f8ae1133e29ec35786b30d6a15942878c810d5202bc1988c5516fa147c6a68b8c98ab052417282e718a935364a088a511f5320628788bb117235344258b7d071e147c5c6894310ea32026a6c8bb10960e3c1a5834717821c9a640c7af0e4d27fe5c28b7f01d62e2c3668c03170e1abc35886b30d6a32045bd83f113fe2e0435488bb0dfe20cc56d8add15c2265c4cd899f16b22a5c53d88f111d61e643e28d4d0ee2159438f84d515e235be20a8d6d932629426a6c5e70b1218b2640cb87170a03ac07989a513fe0f945be8ce90aca143c288851f082a2e345268941131621dc4c48c81000e05dc01f8c55838e09e24ffc0af1363052c0c249a58f9a2e1437f8adb132e2d6447888330d5222ea1c6cb7f18aa2dcc5ba8d7916f202ac5bb847301d6269435786b30d922e0c0858b7b07e226c428785210a3a2e345be8943101a0ad419483c3071926c65bc810b16f60fc45ba80ab04562e145bc8d3d16ea11cc0c6867b1a9a082c2358330934b2dcc5ba8d7916f202ac5bb8b85044a03ac6b78b7b07e21b3435786b31362111428c844b1a9a1bfc56c89a513fe093c09381849a9b2dd4239818d0cf6082c0e48065066126c65c286110456109400d8d6d1362126469e89d38cb219fc66949b1844a006c52f8a6112fe260c4e989b1139204340cf80050182194432c81bd1a9935be5c58b77045610945c28225003603cc35786b318062e1c3e68d7f1ae6197c4788b5916b629d46b74d7f884a1464225856514e629d44d2899713fe2d6412988f10da6197c6694d7d898e10726bccd7916ed35ee32c867d19a7334c0cf466b845619aa6bcc6b30d5e2e146b6847504561094335c56514f6267c570866b0dfd1ffe1fc87fe8cd708ac2b28a73134a27fc112801b0cb2067c6b989c7000a03044bf89d30cd5)) (q (ReplayFast.packedGroup 6 0x5b2714ca7d0bce268454e4e27999205b2712c7fd02d9388e6e68ba09c4333ec10d4e1f88d21db270ac00b1c2938765558b1d16bd323e45f8ba49537267c54d43d3882a323c10d434b86960f4a417c71f043620bc5754d599ab22e3270dc7d11c33163430f4e178922338a70ac00d0169384e6c38a769c23194c55b8b11035626240034e0f97da186a706c21318212a565f68a949c17265c5ac88f087af09ac13683d69c13161c2548d070b0523f647e8b8a9c0f29446064e058a06380e24785688c6318c45c14e018ec617ba6ffc0db001d37f61eb8b7c92fb25f400340b98016003405c4dfb8016003405b454b96fa15142a54df98b062dfa6fbc4a5096210726facc6d02c91ff64d089c48fb70fcc1e987f70ffa1f6c1c54df3815202740074df1882e106c22e82e506c137be1e98b7c9bdb147c6f34deb91762e226f4c96f12d22dfc2488b889bcf1a6c0f48c690acd379653c856687b30f645be4cfb99f6001a4c2cb33130936a60d681ab19e5315641a88f092831ba44ab89409317262c6d440bd98aa095205dc0bd001202ea6f1c1bf1bc3194c4ea8b4f156535ee38f8d7b000d33662b18cd91bb5377e28f8ce294331a6c3c085e6931f10fc164498d931e177c4c6858f000d264e4c98a189bbb10540df8a49169e27526edc921124622fc6ecc85d10b62e926ebc347079d338e671816c9bab147412a4dd391f22d0a1f0c3e1170d37461718dcf882a284c5a78a488413082410780591b9b00a40074dcb88e6123c2488b7916ea083c6e4c099014a003a6e3c20916e91b9e13f86e70e1d2e96329871f174a2ada6e2c9691161370e14285849b831ba44a14dbf92862e326dec5030ad1338e4e18ce30acd36ee075810307270e4c5bd4db98eba1d442f24db78fae141c1bf4db5859e14ac1d84db38f0a0c6a6d8c3370a4a0eba6d7c339075d36b630f8bed137936ae2c385830a6a2f426d4caed0e3d369e575871e9b4b12a420e4da38a6a16026d0c187031604f46494d9f903e208c47888ed0e961e7c39684d49b3b1b5429082549b37026c053800e9b33263c4e7438d8b7e001c5458b4f1301006e075838d0036350a6bccd791715365e5c58b8d119623fa416c1311059364e045816a905b2df440183e1105926764e0899d1b232b7c37f4a5194a2194c4c98aba9b0b293420a4d79909a240a6bbc007027626045a789b490530f9c4144d7382d6315412749cb9666272a6b8c78b0bcd2e86318862f005e2e826b5cd87137d006e080801a928b25145c64cf385d2105200dc38d003633ca5f5c3e517d535064268d158562110a1c4c3e51ad5006e5bf8b8516e6006c1c4848d16f207740e580eb1a822ddc0858b7b07e208ac14981811a2a05345be4d4f873e207a6a5c21d09d5351609e8d449a8303ac0a5810b16f60fc40c24d3990122df24c8c9a1140d1bc6003899313210e265b98b7f003612345bc8c93071a03ac1c486f1170534d62ef85e50e5e16825ccc1c704dd1bc6302862e87132dfc5c28b7300362e645c3848d16f2324c0ee81cf044a03ac3788b77028208ac0858d4b16f62e341f88d1516fa20441c44d158a3a34f2405c80b1719300e2d985de8de312345bc81dd08ee1094075822b02161bfc5bd8adf15c226744cf8b1b14f61bc25efc7650e4d2f5618f82b11af1152e2a5841c8de30fc4649813d015e2e0404a86f10fbe2f545be8809101e1c9c15a8bb297ab1594410881f0a221df43b887bb1763105438f8a4d174b2c4457646f18de22df41c4c34907a60c7c1c446f18aca143c28f8b8d0de219344a287670b912e662468d34961f0ffc5d987f70ffa1f6a4cdc14b0dda192a4c3c3e51ae230fa4c1cbdf148d25fe6bb8a3a91f3267454c483181821574127460993162c3a26ac8470e3e353c59143d58aa21bc413b42e9800e2f54526420587aa2df2055cb7918062dca00dc38d16fe261c4188b7316ea2e143048b7901561094239801b01d608145c18ba516ee08ac6c288f915ba2b7c22384d50a4214744cd899d148e29245268b7d167e2c6c4bf898313160f944e38a5f165e2bb4198819f09320ba432886590cbe24fc5d887870f2a2e045cc8726927f24fc4104ba596ea2de40558ba4840b2dd4055842508e6006c0c6820516ee08ac0858b7b07e20ccc15882b3056a364428785210a3a2e345be880d18160b92102c0ab01d609ec10281c11a8124fe44c8753172123e600d8d90917302ac1f28d8c8cd724fc5c64609891e2e245ba8b73084a11cc00d818d01d618243358b831a7209ec5bb822b1b0a364456f850f0a4214744ce8b8d16fa2c6c45c87df101a20845cc878b170122e645c88cb11f122e645c88bb041634542378875109a212c02f80650e4e10741aa83d89a73123c5c48b75084a11cc112801b031a34e410782050cf606a45d28b77045636146c88d4b15be143c5c6899d11962c6c41087df11f324fc45288f8974b03ac6c7466b891e2e2423a8b75084a11cc112801b031a364c13d8b77045619ac07a84d51ae6293432c898b1312001c01f8d150d4a2e043c58ba49b27123c5c48b7508e6063469c820f0cf61a945c08ba5803603d437f8add15be266c4ce8a971636208462286130bce177403c8755000e2e946bdc98d15aa2bba304c47516ea2dcc212801b00da02b46288b810f16364c5c18d9716ee04f43048d7b0dfe) (ReplayFast.packedGroup 6 0xd1e5be834716f5236646c8b8c91a7234c5c5422184422dda29ecb7f0a7a2e322a3cb8d0a8e2df22abc55b120a08e42ab453796fe14dc5c643c987922df21ddc3bb16f914ce5be853316fd14e65bf853916f909b61368b7684bb09745bb426984d22dda133c26716ed15ce2b98b7e8ae315c45bf456f8ade2dfa2b6c56d16fd15ae2b58b7e8aab0e542ad89050aa9154e1ca855b0472154a2a8cb8d16ee15445be4549971a15245bb454596ee15145be454396fe2ddc2a18b8c8a832dfc2a08b8c8a7f2dfc5bb853f16f914ee5bf853b16ed14d65bf853516ed0a3e2ad81cb02be08e414746e5970a2e345b986e516f916a62d48b828b472e0c2d18b8097472e0c5d18b808b57172c30885aa8b4b2e0c2d28b808b4f169c5c045ad8c22172c2d6497191ba220c3798905102a25c24bcc883102a1bcc482855b12f130ae5b98c2b16f90cce1998b78916b22d45c4420f841e2dd2105c20b16e908361068b7498532dd45c28c2916e515f62be8b7e8b0b16145bf48b7916e2e22459c8b3171122c64588b888be717cc5c04bc197122f045c545f18be22e022fbc5f7170117d62fa8b80984b2e245c08c25170917be2f78b8097532e045d48b78972f2e5c5bd438b87162dea1c8c39116f5240e4818b8a91ff23fc5c5438f871e2dea49bcb89126e2e2a2c3c58716fd16062c08b7e8aff15fc5bf45eb8bd62e0204ecb81013a2de2057cb8116e602bc5bc40a79702029c5ba41f383e62dd20ffc1ff16e902b65c08b73015a2dd2051c0a316e5027e5b9809f16e902a65c080a916f102965bc80a516e905ee0bd8b7282e705cc5b940b181622e02050cb7901422dca04acb73012a2de20bfc17f16e502ce17e81cb02be02ca05dc2fd0396057c2e580ba816b057c0e585cb0169101e1ca881502be0bf41b18406880b0bf42ad839506c6205420242c985fa0b22163c2fd06c60b1a261c2fd0ab6220c0e584c2976b2e145da8b888c4318845c146238c462e0a303c607170518163028b82816f057c2e582fd016d048e1b18611024504761b1815f023905761ca823902be05720c0c18116e509d613a8b7684f309e45bb427784ee2dda0c1c18316e506260c48b728b6318442d841a38396068a2d7c5cb0b5d0e0e1c18b7a870f0e1c5bd411997062dcc08c8b7a87e32dec5bc83f116e50f6e5be8b7b07b62de21fbcb7b16fe0fdc5c343f596fe2dcc1fa8b7a87bb2dec5bf83dd16f9046e5bd811b170504565b9811516f50f7e5bd8b7307be2df2204c395102a156c0af83630811100e1ca855b05fa057c1b1840288170e5417e815f102a156c2054187830e2dca0c2c18516e5062e0c58b7298772e245bb8c3b16fd044e5c1811316f504465c1811116e5045e5c1811716e518963128b828c4f189c5c146c797161b1c5c246c997061b245c546c597061b145c246cb97062e143658b8a8d9b237437986110d991c263848b848dc32e343708b848ddb1bb45bb46ef971a1bbc5bb492f925e2e3212fc25f16ed09ae1358b768e071c0c5c246e9970a2e343748b768dc72ddc3718b848e2f1c5c5c2470f8e1e2e12386c70d17091c5638a8b8497672df45b98bb316f520ae4158b8692ef2374379855b102a24144bb497391ba220c2ad8905102a25ca4bac8dd120a156c379888312e930e65bb8b8b18722e121f5cb7d16fe0fac5c343e387c62dfa1f4cb7f16e60fa45be428596fe2ddc1428b8492ab2e245c6895516fd25b65bf8b8912da2e121fecb7f170e0ff45bc4401970e2dcc2008b7e851b2dcc5c2828d16fd2026404880f0e4d09be13b86bb04dd22ee4a4884d11753a4e47888ed1072230420a4e918d32124437f894391422b7449ecb41167d11a64a1846912793a3e36a86fc9d1b05b40b4808702620f8e5bc83e316f93a2e045808717021a863508b749d1302240b64e87919220144a14e858d3e1c52741c28b0d423a0636387169cff1bac300864a9cfb10bc0cf4e7b8d3e1a8c5c0808916e939e636586a105161c5a73bc4ab093e107261bc837106a37624e1c963186d034e09480d2933f270c18c899f144139d641b81930d2639c2739c9f516b62772738c1e913c6228a4d7c653191e2adc16c8cd681a703b4109816301a626ec5b389ae9cdf0b4c1688d7a948b181432349979036265c5908db5134326845224e6d832608da301c6030c8d39ae0b18237010e0634103c20716e939a64108e6782d2399658f8e6395c6270a730ce5d11362264245869314a1265e40d8b17132e2d6472fc8ed11e2230472ec837107229426e6c0d51b99396e36287129cb32e64032826e9caf062c08b8d4503113956119822f0a12064c528ca510829394e34c86fc9ca304c436a8cb89c9f0d1c29983d09c9b015c06f800e9c970cc4195802d059539261bd837f066e0cec14d829f1761391e31485eb0c91391624785669c8727fc0b64da5893a3692720c50f0a3a38fe1378b769c7b00a408f4dd7829e08742a282748b07375c5be44c58b0e2f4429b85828987131420b84c29c7726844f24e39842a084c6794e37835e384271acab70ca538ce64788ec9c6310dc164427184e22dda139c27316ed38be4b782850e2938b62908c3e99f7131c1e9821b033233ea715c997042227d411940b181622dd2141c283027a061a62ac1af0d0e079a3fbc7d118a90d2e3fb834a99ff33fc5bb4cb39966))) (q (q (ReplayFast.packedGroup 6 0x235e46b8b8c91ab23545c648cf919e2e2a468c8d1171523265c588c9171924c64988b8c927324e45c6493392662e3243cc879171121d65c68875171122964528b88914f229c5c4484f909e2e22428c8511715212e5c4884b171523d647a8b8a91e723cc5c5426184c22dda132c26516ed098e1318b76879f0f3c5be4877971221dc5c641c5838a2dda426cb89109a2e2a0d0c1a116e907065ba81c116ed07ae0f58b7483872dd40e18b7689432de42508b748b8317045c048cb971a232c5c5481196fa20445c64935971a24d45be493b92762e32466cb8d119a2e2a2a7cb8d0a9e2dda456c8ad171122a64548b88893b2dfc24e8b7489672dd45bf84b316f1128e5c484a316f112965c484a516e912be5c484af16f112a65ba84a916fd12b65ba84ad16f112c65c484b116e912e65c48b7909722dd20f8c1f116e912ae5c484ab16fd127e5c4849f16fd07b60f68b7483eb07d45ba44b797122dd425b8b7e8d4b2e045c486a516e90b061608b7a856b2dec15a8b7885770aec5bc42bf857e2dea15cc2b916f10af615e8b7a982f2e2c60b8b8886570cac5bc432d865a2de2194c32916f10ac65bc82b116f50ace5bd82b316f10cc61988b78856f0adc5bc44a796f2129c5bf449b96fe126c5bc4bd196f22f445bf4bbf97122efc5bc4bcb96ea312c5b944b597122de425a8b7e920b2e1c5e58b8c815702ac5c3462d8c5a2e0a2e2c5c51701025e5c0809716e5026e5c0809b16e902665ba809916f1024e5ba809316e5087610e8b76843f087c5bb413f96fa04fc5b9414596fa05145b94147828e2dca0a0c14116e505660ac8b7c82a7054c5be413d96e604f45bb414f96fa053c5bb415596fa05545bb414396e6050c5bb415782ae2dda12cc25916ed05460a88b7682932ddc5be814916e5096e12d8b7690fb220c482887c8b87170c5c0414d96fa05345b947fb8ff62e1a607cc831719200e5c3880316f9056e5be815b16ed052e5b9814b16ed20065c68b7d10022e1a1dec3bd16f90c9e1938b7882ef05dc5b9417582ea2dca1f2cb7d16f20f945b943f996f62dcc1fc8b8687df2dec5bf83ef16f10f865bd83e116f90f9e5be8b8707ce2de21ffcb8716f20ffc5b94825904a2e1a1f6cb7d170e0fb45b943fb96fe2dcc1fd8b7887e72dec5c383f316f115de2bb8b7e8aeb15d45bf46018c022e0a5fbcb8517ee2e2a375c6eb17191b7e36f8b848c5f18bc5c146298c522e0a315c62b17052ee65c68c0f17091c463888b84975730d45c247138e262e120fdc1fb16e91a865c086a1170907be0f78b7483f307e45ba420384062dd2100c20116e917b62f68b808d472e245c286a316e917a62f48b808d3f2e045c2869f17111aa637981cb0b961aa2355c1cb0de6220c35546a78de6172c44186a6915722ac5c448af915e2e221c2c38516f5043e5bd810f16e505c60b88b7282fb05f45b9428196ee2dcc1408b7e84fb2dfc5bb827d16e909fe5bb8b7504fe2e1213dcb7716e609ec5ba47078e0e2e12143cb7316ea0a1c5bf428b96ea2dfc1458b8492f72e145dc8b7683ef07dc5ba417982f22dca0b7c16f16e507f60fe8b7485132e145ba828916e524ae4958b8c925324a45c64927924e2e32380c701170923de47b8b8a8e0b1c145c2492d925a2e324a8cb8712a22e324a9cb89170a254c5c6495f97122e2c4af8b84929b2e345c2894d171525ae5c48b8712d62dfa4b4cb87171225a45c2495d970e2e244ae8b8a92932e345c48949171525865c48b8b12c22dfa4a7cb7f171a253c5c5494b970e2e344a58b8a92cb2e1c5c5896516fd25665c38b8d12b22dfa4abcb87171a255c5c24963970e2e144b18b8a8e171c2c5c2496796fe2e2c4b38b848af315e45bf496f96fe2e144b78b8692b72dfc5c2895b171915ee2bd8b7e91bb220c5d5487b9106241443d46ad9106172c0e586ac902b220c46e88150ab61bcc4bd42c585fa0d8c16242cb86c60b2a092c36302be1844092411f8c22057c08f4c0b96fa302c5b9440d86c60bf40af88150ab61032090c3630c22057c09042958de608e40af855b05290a4637981cb0472057c14842978de6057c0e5855b052d22066178b729027241444045c98b9617221cac395102a2414409480d971a20345be485791ba215a42ac88310a930765c58b8d183a2e121e8c3d116f92fe65c08bf91705236e46e890511b5251e4a38b8c98472e345be8c2317090a4e37981cb0ab608e4149435586aa2df21afc36306bd0d6e1ca836306b50d3e1a78b7a9aa335445bd43c7878e2df21c0c38116f50f161e28b7c876b0ed45be435186a22dea1a4cb7b06922df21a9c35316f90d5e1ab8b7c869b0d345bd4359872a0d8c1ac435d872a0d8c1ae4361872a0d82480c901171523ee47d8b8a879b0f345be43cb87962df21e0c3c116f90f0e1e18b7c877f0efc5be431d863a2de218fc31f16f10c961928b7885cf2df41738b7885f30bf417c43b7876e2df217ac2f516f90ee61dc8b7c85df0bbc5bc42fb872a0bea179c2f316f90bb61768b7885d70bac5bc42f185e22df217bc39505fa0bda191c32316f10c861908b788ab30e5411c89050ab121fe441887e839308e40e441c78396071a0d2c1cb034915365c6854d16f912ee0e5855b05fa12ea429c8dd1106214a25fc8830396156c25f44c191060bf40e584c0897b220c17e855b0979) (ReplayFast.packedGroup 6 0x21f621c83b31daa252c158887d066510e676a896312ba0ecc7748d91056210e4682838b00b600a406c800e88730ac41d98ed5129610e47698b7b10fb36ec2398ddf10f93bc60ad8dfc9ddf01b470b80b0938b29fc4e281689dd710647754eed85620caa76ec9a116e136466c881031db93bae1588d05071603641b04ee98d2a1a640584ee78a1e2512772c8cb11f53b8e01785ac9dc332d40b44edf820601b476ecb1d138205b276dc2b11d893b565f38ed50b953b661998ed780b60bea76ac8511c8d0ece1d980aa9da710ec21f832a98af25ec13b43b3929620ac1d98ab78a3e200a51dc4ff0ad10ece62b8bcb12c602bc4ae869b0922159c53d8ae315c21bf462b8bcb00da258c057895d0d3612442b38a771682277c0f381a9152e29cc5b38a3b1296379c41587df175a02fc20b84190d9e1b5436888030b96052c2aa872910a20ae43a3827704f216240bc80e51a0a063c0c986470ca616cc55c8ab70bc62b54588877515de262438f80070676013c02483b298af315c7554ed18d9e1b540a5864a98af02ac20b8c57012a20ac3b282fb10053b3e36a814b1d953b3633d86950be9315e62b882a9d971b3c3264c5798ae0b3420b876505f60024006806100d23b2c15c85ca9d9706143ef894b0a3e0ccc239843b0ace29cc5b38a3b07560cd41c581230b961d1c31386230c8e3b2635c890098af258c4158c57079a33340c482b906660a4c2564ec79066110a762cd5107153b0e303864a98af25740a4818904f612444b18c571056333415c833310fa3b0627f8eae9d7f10ec21f83289d7b0adc1994ebb85620e2a75cc51d0ac93ade21d8e4699cb339437e4eb595ca26841d84eb38fe62f9a758c4911d5f1bfc63acc750ad138262488e089d5b25744b184910d2a3822755c32d086e0cc221cc439087a0caa754c11518153a9e5d3832a9d4b258c6954ea384f60622750c0d907153a7e15883329d3b2de41994e9b999a20aa74cc80310553a5e2e1864c9d2b21246508b229d1b1c7c5848b3315d53a2e42d89229d0f2b6c56f8b5b163a2aa458d8e809d0b06a40e6806b1d0716cc2f242e985d23032740c7bb10321e8430d4e7f93f22aae58e8aaa9cf72cfc5a08b6a9cf329346064e778e120622727cd150d7609da43ec419087610dc1c5839301b2393c25784171aa23964196802916f2003c02e80571cee240443e87470b5a189a43ecccd0e4e21f43b64e778d72396e35e86469cb32e9c1738727001e00d43a34e57822a2eb400782e70659393e4a588fb11920d844144e4b8eea2282723c8fb1c7b1acc4814e31817e003a717c8491139385628a8e149c4706342214e158a3614846ee4a49969e292420a4e0999d2158a700c43d06652f1e37f8bc7046d2e3615c8332971733345f34b89929620a25bec5cb104d2dde6fc85870a662f42404c80916f909be1378b7691772e245c588bb171911a62348b8c96ff3a345bf4b859d162e126fdcb8b1d0e2e325c0cb8517123a145c04b7596ea2e2c5c08b851d062dfa6fbcb8b1d022e125c1cb831cfe2e326f9cb891cf62e125c3cb8317162dfc5c28b751cf22e02522cb891cee2dfa4e1cb87170a270c5c5498f948a2e0a17ec2fd131d37c617e8e309bd32e1c6f48b84999b2e1c6668b7c9baf2dd46fb8b889b932e1c5bf8b771c5e2e125bccb811be62de267cce23170518465c08e471705172e67c8b8682bf057c3088e3c8397072c0af85cb1c291fce5c687f3170d37165c28b871b8a2e22104c20916e925065c68b85170e25045bb4b9983962e645bb4d15839639645bb454b8a962dda5bdcb791a2a2dea6a5cd4b16ed370e5be8b7f1c9e2dea2c1c58316f51f6e5c38b7d16f21f6c5bd44c596fe2e342628b78980f2e1c6038b7a9b832dec6f88b789b572ddc5c28dc117190d2e5c38b7b06962df21ebcb7707ae2df25b9cb7d1bae2dda141cb8516ee0a0c5b94da596fe2ddc6d58b789b372e046cd8b7486c70d8c7258b789b472dfc6d18b769b432dfc5c28dc316ed363e5bb8b831cae2dca6c6cb751b4a2dfa6bccb751b922de26b3cb7f171a38245ba46e7970a2ddc3738b748c07180c5c14d659c022e0205cc2fd0b96072c05c4d4585fa172c0af8dfa9a832e0c72d8b849a0b2dec6828b78961f2dcc5bc8b8716f62c3c5be42e596f62df41728b7899272de45c48b8b1a822dea628cd79171120b65bd882d170d0f565c68b7d07aa2dda5d0cba117052eb65b98c9316f1261e5b98c5116e91bce5b98b791b422dda2adcb73130e2de200dc6f30ab6006a441cb8d11062eb24d8cb7713622dca4cdcb7313362dda67fcb7519fe2dca688c1cb1a212fae5bc8b7317d62df245ccb7516fa2de45b988b916ed20a65c38b7d171a20a45bc438996f22df45b9838916ed34ce5ba8b7316fa36345bb4d2396ea2dcc6c78b7684732e2411c8d6716e934765c48d6517152f565bc8b7d16f62f545bb4d0996fe34cc5b94d0796e635145bb47ff971a2e1c5b987ff16f531ee5ba823918f5314e5bb8b7518a62dfa681cb7f171a34745bd4c41970631045c04cf196fe341c5c64cd19a462e12641ccd116e9315e5c38cf11715312e5c58b7f171a34245bc4c43970e2e2c6818b7e987b0bf40e5855b187930d65be8c4316e530be5b98c5716ed203e4078b7c900b20145c6480796fa201c5c64bc997922e1a3fac7f5170d)) (q (ReplayFast.packedGroup 6 0x2ae456a8aef1d421dfc3b98d6117f13a8641188210f7a1f243ef871f0b861f947884b3f93d6086a4d7c0eb0a0615a453a8a7914f62d6c58e8ae313ea28c45ac8b1b15c208dc119818f032626bc08c81110f9a003c1bd803f1d9d26be37f87cb0d32367a4c4c28104f6096c163817d12f605e4075841f1d42140c7968f311312380c2818a7514ee29ec5ad8b4115c627d45ac8b3f15c208dc0c68ef29313140c24680eb135e262400780bf021e3c9c3eb85690b9629d43948b5b13ea28c45ac823704660dec478819309ae211c10d8a4793ce2c8a4c4c03f0a061bfc56d8ae516b629fc4fa8aa916b229f411b8233031e064c2468bb70ac6146c20a8a47149a293c5a58b1115aa2a045918aed13122ae46248007117e244406786530df22b7c58e8a990c2e3cd438f859f0b6a1de404685e49e6b1f4439c88f0935f19ec34086970d1a17d44d7810f1df93cce63a86fa94ab29fc53e8568935f140c24680eb02461f5c2b480bf14ea29cc53b8b5b16ce2d044fa8a3116b2295450e823704660dfc1bd88ed031e07440ed829f09ae26bc18c8c8f07a61d3428d845a9e633cbc28186990dfe2b9453f8a7d1c053cb60888f2d001d3cbe4a88d2a9e5b140c246856914f62b8c57086ff0cf61a5c791c5c30be93bce24684c30d32110c37c8833113a24244754ea1850209ec12d848d058e05f44bd8f2312ba3a8408c811109fe003c2b4803f14ee2d044ef8b3f1e5620ac2e588511de53cae34c808d0f1a079c0f488a108b219dc0c98de29d4325ec791895d050205e40be8ea110553c9e27f81230ad2036c53d8ed11e4b2b8c57086f89e4705f46954a3586c20e2a12dc2c702fa341c0bc82811e462b9453f8a7d146a140c27f810f001e3c94793825f04b61bbc79582e71bfa18fc0354f2b8a3e159c23983329e5316c42f84f278c8e01a47554f2588320e2c3da836105ce1af43588ebf12013c8e20c817912f609ec0be82c70dfe3c8634c8f1c9e3f303c3264f1d977e0cca78dc6230be128d6163817d02f228d41404f19981e3c46377864c946b0ccc1d9c4730ad10b1e13d897b02f20a04075841f05320ecc28182c705623c443e6837f146228d45ad8b1d14ea2c5c4fc8b5f0ad208dc24881931b3d3c46140817912f609ec0be83b3058e0ae4281843f086e3c4437f8ae514fe29f478c8f151d353c663f9882a9e2f1bbc3254f158a3e1592788c4170cf61a6434b8d2b1d5622dc2fa89510ed6204a783c0db0c953b3e26b80cd1c410b1e281843f086e107c20b848d1d9e3abc33d86990d2e37ac45b82c712a21d9c4094ecf891a140c075856914ea29e453d8b5b163a2b8c4fa8b5916362b8411b86ff03261a646cf8c338f961f3408c43b3853205f4683827b12f605e414083b31d9e1f7c783848d1e1e0b1c3b18f110f1230cc0888efd8b86003a619c7df1e2a207c3b1843f1a0e1f3c08782bf001e1c9c0338efd0f5a19ec48086ff0d5e1ad4572827914fe29f46194f1596422c6c53f8b1d14fa2b7c2b484ff021e003c77e8f138cf61bfa788c48d0fbe10fc14c882116422c6c53f8b1d144629f456f83150ad2159c16684ff0a1e0afc1c28727079e1eb437f851f11f61a644a44f0f811a1e2c18d88211e1b28745a08b18858f17c43a282c70b620462783cecf076605f413d897b02f20a04783843f086e105c33d86991d5622dc45d876510253c1e15884ff053203ac78387cf0dfe3c2e1bf8f0995b63c0e5ad8a309d9f0a040bc897b04f6341c0be83b31d9e0ac427f843f086e105c78485690aca12442878eab1e06003406c820505f6147c43a894911653c0e158800f02463c0a784c2b1053205f40bc80eb14ea2d6c518837f0f9e3c1e088800f1e070ae421f8eab05de1b2439388cf12013b3e767867b0d321a5c78182c71e0b1d142fb4f03821e003c77ec43f086e105c45b88bb0bea17144094ecf891a10fc77e87890f163b3c16383850dfe2b9453f8a7d0ace143c102851f1e0325247234ecf887e0a6407582bf09fe15a453a8a7b16b62b8c5188ae106fe1f3c37e81110d92003c4818ecf12913bf6246829901d63bf427f82c70ad21ca453a8a7716b62d045188a1d06fe0dd418d83150f7a0cd404082cd1bde3bfe19c8e6e9dfb0a641c286ff15ca2b7c53f8b1d144629f458d83150ace208416683a31bdd0ece0be83b310553b3e2e18ece9df725745f343b382fa0ecc575c95d1a550ece4bd827b0d320a040bc817d076612347508aea9deb252c6954aeb853203ac08c8d2b09fe0b1c4a585690e5229d453b8b5b168228c459f837f06ea1e743ec8b0916662bac38f885b0eee2282750c439091e3bd42e588511d421d1c76082be9df3071c13c4ea190a200d43a28ea104f6130c0d184429d430494750811e9deb1a64775827b006a049408f80d907160afc2e54eeb8cf61a542fb4ed58d4637aa65fc5890c3d21f665f8e4488733bac1d9806d08710ece1d98ed512c620ac4ae84171d561d9477a85cb05720ccc256887d0112200c17d8d918b861aac2fa487d9dd63b544b183b31b2221f277aceab0eca105c34c8ecd095a01a419982fb05723332775c82b10063b541d9882b1296172c15c87210e46105c28f8eeb1dea01b476b832b08e63be277ac51f1dea0ae41998473095a022477cc0ff19c53bde16683b09deb214415c8ef38b461d1a6efc5890c51) (q (ReplayFast.packedGroup 6 0x1fdc70e861e8f2314bc37c879115b2216c3f68ae196ce2b8281cc6c111f940de0c78236952b187c54a85e69d27079c0f481ad035606440c78cf296cb23b447888bf186e22845a38a7f13ca31540f381ad1cbd2d6641b8cbc95fb217c4504aed96ce2164570cb65124529364c38188827f062c0c3813f130d1e4634c86d50df22b6c5728ad915c22d6c53f8b6715c62d644f28a5d15822d1447888ed106a20dc45f8c8f1bb21c7c0d78ae715da19e45a58b1115fa2934749847f0a5a3154450845b0612174c3c850358d2a40ce4ce816c9e173c2c37c5031974e0cac1988363056e3932817c4b301622e9c1984a9f96962a7a816c6950dfd40ae65b8e8ea053054c0075027813240961738330a0471bec65b8168a04320d414f878306fe1cfc5198b4115e9407e19d88bf0fd6248476e83aea03b16942f8501b85a60b3c5d84a8596222a1280ccdb51c91405e30086449f6304b47d885fea02b021c0b65013974e37f46f7853306bd40360c4900d0315404604b80a31a0e003c0878186a01f1bcc7fd900d822a341a7ffd009130e06247ff818aa01704540075009821e05040c34ab99572194a803ccf10afd4016370864ca00707a40d58c12a003043c7ffc115028e003a7fec8bd12413fee0c48187021e2eb27fcc47f1fef06b40f34ff59cba23c27f9c27d0b0e363429a8df89fe332342be4fef868e0e3a7f6c3471b193f762c38fdd1b193fae41b859e9fd312cc1984e939d2613dc28484149fcf1b8c0ab864c952f1e0c60049cf952e273a7f2cbd1174e370a7f1c28118753e3639e8f8c9fc30d1c1024fdf90b2328a7eec5331bf13f6e5d38eec9fb3204c4594a25969628927ebcbc5137927be10d834513de2b545154fd58a7e37e27e9c85711613f464018be69f9f021c0b14fcd955e28e653f8a389f970dec7e4cf0313793f1e6fc8533148a161a7e2c29f0f0a28c27e1c2d3063128c6518837e9dff3bfc1d74fc18dc61c4a7dfc6df0e253ef66fc8cf10956161a7ddc69f0bed3ee627a8fb7866e0dea7dac29b1b6d293e52784149f673e842ff85971f631bc455349ff93fe3eb27d7ccf10b013eb6081816c9f5704c465c4fa98322064c4234fa78052048a518c31b14622d6c50d4fa588f60c627d1c1470b9133865a58ce0983701b460d497d969625f27d0c6d319eb17fc3298cf515413e7e4638b49138d3e767128ae49f3704c40b44eff87620cec77f4f999b8e069c015c20d0056371a7cbc28b0e2d3e560a8864a9f1f1a8c38b4c8d8a6a3e3a535c415191a29aa7c9c6cf0c893e463548ca29f1f14ec20e4f8b8bde3e2c2fa4f8d8e5e0c6a7c5c02f0b613e2636a852f026209527c3c8ad0d8e234c47e4f858cd63e0e4268cf09f031ecc273835a9eff25742e58be69efb29dc50ecb4114393dee4dd81689ef317d42fb87630e8a1c9a7bbc69719713dd6318882b0b963dce3a2839294832c745204f718b9620aa759c9511d653dbe14c8c2c9edb181c3db4f6b824e0e9432586cf12413da64a58eb29ecf01b404484a106613d963a285ae9ec70e4c7b0c2b50b9536a66a882e7068e0f145e8832b05620ad420e8da90e4d3d7e21f874305953d6e2998f5a9ebb193435b86489eb714e420e4f5997a215fa7abcb7906593d562a08dfc9ea737bc6fe84df06bd3d4646788fe9e9f1ecc27383609e9b35441c74f4985ce3d227a5c347070a2f441944f4997a20cc27a3c85d14a1373602b8dcc9e8b0d8c3a1832a9e8703541e74f4181d60e3a79fcbd10a7215fa79ec1a71831387e1738ccd0e4e370402b80630662118c3b64dc19bde370470f838506553cee35e864e9e7321544804f3782263cc61a4838e9e5b046c6184f2797a20caa17ec74305f93bce3a182fd00761af43154de19bc206f270fc393071e0ac415982b5068e35441a4841d001e1c9c68c83311c9a017470f4ec185d60bb400783510e4d3a86198832b005a39361e88e4d1bf93a1602b800e9b531d84198805908e135b620a88c514962ccc5a84cbf8d4a0832606c06d0116021c58d4b938f96207a4e0c163137a27045ad8b1d13ea280c11b823304ae06440c782131b512c6e35285f494fb0ac4256832e9447005432c8cbc93bf1d9417c49af810e26263c485c582da399441042c7895621344b08dea84b703ac20f828102f225ec13d8d07058e096c2468989135e277c51187890f16213453e810f001e3c8c0d18443115e2aa42d885f10b8a1c9c46788fa95533b3c49b4a998d6a23fa53ec4ff0ad21f3c7608a750cf62d6c2fb8aa9197d288e2468a23001e043c27f856918de2e52511c48d01d6107c00681231d4229f434b808d0dfe2b9456f8a7f163a288c4f28a991d0929f677986ff15ca2b7c5708a7f163a2b8c53e8b1b168a159c41187c7172622844268f230346110c4578e4697272e4c2298af11ada3032779c67b1e453b3e35988fa9d4312342b48a7514ee29e453d8b5b16822c7457189f5143a2c6c570823710461bfc0c7819303b61f1c340831b15df194c1578ab9152f2b5450749df850225ec13d825b091a262468381790232044427f8569001e29dc53c8a7b16822c7457189df143a2a5c58d8ae115de3a847674c2b8fd230aa4c1c41513062122767cecf011a3a160f381e906320b347424ecf90421f7c37e86cf1d2d3a863c58d618b861804665c6ed0c8d2bbe33d86971996) (ReplayFast.packedGroup 6 0x50400750ed8df6316e62d8820961b1fc45718b0c9f0725842bf8f83120543ae36a86faa1d3196c2d050e791fe23345e850e58d92350a871c5410afd276e71a865319ae276c094821302d226ec68f825504a214b40de50e18efa1dc44c550df8f7a43763f1881e859712d44b08ca3058e37ac86b884b08da1da417d8ed700120b2c19950db82da05ac07780fb025a335a86cc955211d435e7698deaa1ab1b7c869c6010c8d43463628716a19f061c0c5863d028e050431690cd805e003a865c0a3012e05cc00786050c5a17ac864c6af0c8d431e0c3818b028e0504862c0a3001d430e302863d175a0612860c6971ab6206285fc187031605045d650bd904239940b550b78c6a18a401a85a3216d42ee34f896d0e1942e63e288351567206c5598b18a16f1d8c2e18727001e1eb406b86c2a16b18d478d50b381f2063c858c163215f3f5c11b50ad8a160e3a855c9dd03c52f7e19983310e8a2f7a854c7870f16429e25a8332a14b1b7c85286010d8a18bc31480d5006a003a852c063202d428e4b687871045428630086df0c95427e36f864c9497085427b88c114953d963438f3f90ba2282756cab91c6a2f8c1528cd69caf1b143174e1f8b4a37b6300862c9b83044c08d800e9b533c6c3244da780763d92687c6010c5a18bc2d285a30d5e1acc32280630b82003c39380df1ed92e1e2d185f096cf18bc5adc6af0c9529361438a4c969f1a5c37f8adb15be2f1462f8c87169b08dc47881911697197c6cf4b41828e2cce2e18b318c021922588c2871ffd2c0e5888b02964f12dc592c9550afd2c760ac8dfd00d21932588c7cd01fe142c0b689bd196a398c62f8adf163e23c437f889110452c1668282e496071f3407f850b02da26f465a8e63178a317c56f8b1f046e23c437f86590866367a57dc205068e2f442be42f38572213c22142bd85ea0bcc00782bd08392be65d38e4d06612bde1ed8dc095eb0fcc70f4af39d5a2592578c3dd1b512ba62488dec95cf043c72b4ad592ce2e1a538c3e31e7d274653889d0942329c45084a2d94e228b24edca7113b52ae656a8ab895a72b545694acb95aa2b2a552cad515492a4656a8a90950f2b5454349b995aa26e24eccad513b12a8e5888aa2951f2c445474a0d96222832514cb11145128565888a1495c72ccc6d34a579666295a20acb3308292b165998d0e95872ccc5984ac196662c9a546cb3315192a0e5998a8294172ccc5054a67969e299a529cb4f14a5001e5a78006957f2d3c5a64a7f969e2c924f4cb4f13d127265a789c894cb2d2c532445b94fe116a21aca7f086927f653f89fc8cf32b8c33c405595c60152556cae3155927ee57189fa957b2c7455e475f96821d7a559cb411565268e5a089a293332d044cc4981968226023d5cb5b0f551cfe5ad873e8cc32d6c33044dd96b61372013cb5b004d2aee5b38aba94b72d9c52d499596ce26523d5cb030f552af658287aa8ebf2bec3af4abb95f21d7a39fcaf30e7d2ad657b873e95672bd439f471f95e21c7a533cae90e3d2996573871e8cf32b0c33c4a5d958a19e252dcac10cf1198655e866094b32afc33046539576194a52bcab50ca5294e559865289bb299426e4a4b94ce137222dca5d08b526a652d845a934f296422d49a394ae116a21aca5308691056525841480ab26a402a4999934e01524cac9a300a9009e4ca80269303266401340079302001a84ec2fb0651426e67f810f04f6261c8064dc19a3237027b5c3a11ed5387e0068e1ea0771f4481d4c4b929e312a6f3c4911bcd40c63909030a0431f4c8104d6182ae3582681c4911a05382634c8e089bdb02246f64bd587b62f5284cc94911fd395e1f28e56976b19ec5da502f87c640ba7d8c0cb1f614046808900c9fcb0f6c7f24fdb87b63f6a7c3c95f1f0d3d9e0458f669e8b140c49b4c2f8daa30ba76dc3db1db52ea62478ba89553212c5544ed39da63d1279fc41b1e7d3a9e1f28ea6986b147c61a4dd5826237524e9c69913a5314e13e8c5299a31a646684c098a46302260fc429183d2eee2478bbaa0cf259c8335097929e359a84ac94f09892dde1f18b76a01f0fc48074ffb87e23fea849c3dd1fb93f1e1ee8fc6a12325547de4a2383b6288a847c3ef098942364af8c3896eb259c5ba508b87de36921eac15b07a9370e1ee8dc2a113254c5dc4c1d929a3072843c3e11a550d2e1f0834aa10b0f9c69540ab929602aa841c95d0155324e2578c92a1030fdc6214bb387be2eca73ec0211cf941fe29f8204a0fb1724324507b99fe04444c35075893a14ec83a50799b362fe283bc155001d41d60e18470a0e703fc81a4ef18a7e3bc2838c151001d41be784837aa0db1814324506b859e378a834c8391139419e363905aa0cb192c32280630b91418e2c48eeaa0c3225418d505f859e0c6282ec6c520b70a2c7df502ba0563e6a82cc29d06f1384662a8e1103cd3ede2798fb6a0af0cdc527505585360c6a829c1af0da6095a828c1b904ad413e42e8922a09b0b2c196504b8d323a3a824c33100da0592823c4b30b0d41164658bd2930b001c4c28b50a08737644504e7b8cf61a546fb4a07a03e39ea4fac67b0d2a1c524f2d03d0df208541098adb15ca2d6c53f89f5140e279411b8257039a3a4a820cf03167939ee6ec8ddb1cf6228281fc081053a28c281ec23304aa347c4f9503b8b1a))))) (q (q (q (ReplayFast.packedGroup 6 0x46bc53b8e44a35f1e346338a1d127a45f48c681e90326228c4248b2d063628441575167821a452434a91510a3e33fc2b38a7314ee29ec4d88c9518ce24f4639806d03ce45f46f381931056459c34a87df0b961ca437c86950da22ae47258a1716561c7419d8849075e0eac44e88a30092115c3c682e0a35b052c0c351ab8daa29d45398a7b178a3184639823712461be432c866714a646048d4cac90d39469641591a5012e028c00791a78c0a172c2d1862ca34b061487786432039468e36588fea343170c0c4870b0be9467e4608920a33b20ac5e48bf8a30737643d391829c3f062c0c380a3181512a6254820c821b043470f919ba20a025c08b90ef0b862cc48cbcb870b95432e87781889c3f04348638d432196061470f90eea32b0a2409f519184260952708c6011cad043674c810d1c22463e4b48d2a9c23043470890cf92de34aa708c10d219e1a6c70850cfa322045c88290ef233138460868f73219e45240868e1101d6045c882913f21de29dc656919918ce24f42489197035e21747b290c3a32a3152708c10d1d4a4524297810d232212442b38a7718ce463450e8a73192a433c861852f0922159c53b8c67231a13fc49e8a7518be3c0c65691892316463c70881af10ba3d948cac5d314b9433e08691951ee70464695882b219e172c3848f730c6146568a486d7021a46540758117220a43bc8cc9197a32e3a928ccc289012606228cbd13f14ee24f453a8bc509fe12448c787c10fa639b4725cab91bb2392c5f15195821a3a948a4913f14ee319c08691910922463450e8a73192a1b5c8c790c38f821f4c8615193914630dc45050c3821a46448a4852f105634ac3ef90cf0e1218bc861878d011a0c6477f81331cdd463e89f8a7718ce29d462f8f0309fe46248c5918f0ca54646144818b030e027c877518f8922463437880771c2146360c7808303d1462e19c80f306f5462641b88f0a30f21242d09185950e2caa8c0c50b223708cc11b821318251e4688d8628821b46040869105007e0464088811701d643bc8ba8a4d0d2a3a648a49175188614bc36a850b0f221be43e087d315b62b645e28c61046e08cc0c7819304261bc46ed87ed0e3d4606086811922921b5429084ff23022bac34a8cb10df9460e3cc837aa30345248b6c5210daa45b28bfc4ff0a421b5489f8a7514e629ec5e28f0318be3184639823704661be410a82130d2a1a5c33e8689194238d432989c71646335c73e819906fe35bc62487d3191e1fb44348922a2fb122c8b7c19103d131de49189211bb6217c460819318ee36128b6c6fb21ef2b9421accad187d043674c843518864524297843522ea1a540868187050e061403686d50df22b9456c8e3b18c220ac3ef85cb12462484394885f10b622fc4608ddb0e3e064c6b78c77891607a221ace99021a061c0c2843515d61a5463b8ae5195a455c1498bca98ef3a3c8a449e5a27e29ec6398e8e886b04340c284350d2e261c049809f0c0a2e8431685af0d5e1c842e48646886b452429086d518ee30fa086c435024e4524877814d002214bc8b68b110d2e04344b28be713670e4c16085ca821b45248ba8b110daa1be4572899104aa095c10981ab21ee2b142458509136604344f2516da1de0534093916f15d64524008916d1c5945ee239917985660cca8bbc48d0acd45be8a4843521de053436a86950df22b9465691571e5910d68b78c4322de45d40a0917321de00440a68127086a45228bac96b1a5545ce1438987031510d634a852f0daa1be4572899104ae06b40d5905304aa142c3c8821521ee39742458191086a0dcc4f2516fa2de2bac0a6914922e31b5434a8c77227d45be0a690ef0022049c2808eb922db29cc53d8d1f192a31cc8a4852f0daa095c6ce82130df219f43448e3519ae013c1d8916b8fbe20aa8b4c7ed1315459e4ba8d2aa2cb0ce4061837aa2c71aac5fc4e97981e1bbc74b5161853a0dfa826ceab2099457e3748712a2bb2a4459b514b8b4a452a8adc2930159456628985191ade2ce443951578a3a39128aac02d0725454e0a58f16a2a31244247827b1796363a8a7c699015a3baa8a6c5a322971ac43165149981e20aa8a3c501091e2a5c45088a31dfe20dc3f786091c691fbe3a987ef0f8245163cf88eca28702540a28184a28313fc7018a7b18e63bac37c513f89fe3ae289ec9591a5512a610384a9034d44ee5428d84a2731f3440f51378dc21c3289ac95b05162ee2899c08b0b8944c65528a2aa25f14cc2c1512d8cf61a5c25b8deaa25715044068204a25321dc651512781121a6c89051259bfa2bc41e75123974e0cb2890c7870bcd447e04485f4a19b015c8664d7180da025c04a86971ae144763c380890b89446e42585aea233290c1d651178fce1f8c5f15115929e240c47f857f119233c44288726a1cf253c87350e3929e438a889c78722113d1e451889908fe3d1a888c5a30c5118466cd80db0c21443e0ac8b32a21b021c7ce904aa2170024006811ca213316c72951078012003408e8147012a0622882c1170222003a881c15905ce37f2880c81d1c9243fe51c8b20a1fb202c4028726a1f72ae459b8870a1f30de41bb80f309e633ca87bc6f915ca264487ac25504ae084c10a81ad19e543ce14390969f0725847c188ff119a2912878c06d011a0a1c0c54ab38f920a7c55950ef828e) (ReplayFast.packedGroup 6 0x13127b1c73921d10dbe5ee8695021a3d8c3c6808b06de473c81a8cbb024e475437786ff1e3e2b7c2d991d791f217928e7c08b239d4756060848f01161e3434a839305320c6c5108a1f1536398c6398b430bca179c6bf86fd0cda007c8dc436f9ec604345ee836ea3a72a1471a51d1811640d21b7d1cb091e022c3c68695206a32ec1b78127153a303c37785e50b6619328e7c0eb2069472e247808b0f1a1a5481a8cbb01de03ec1b78a9d15ca2d1c2f285e70dfa19b402691b886df318c656831b06de15a27b1c10d17ba1a547b180eb2396044c6e0803f239e1bfc81a8ae500fe32b43fe91cd02d2140c27d84ef02563bd45ec851f149e11e42b351cfa10a0b9c0aa882b100233344ba82b508720cb42a58d7900b20a5c13751cba39620aa8e6ccad0ffa46f40b4812b17b1472e6078e992286472627f8f14a38f0b9c0aa8dfc9ec720ac7b18802a38b15942b485150a3612146c24f639ec613fc8a491431e29470e10084e184ee138413851c181de2f627b1cf63105546fe6c28a0d05593f2e09580ef06723f2c0b451bd8aca15a42238511090a293a8ddc7550b7d46e6003897d15162a042df871910b643a444c51b7800e284a8dac34709d52d66475883916b146b63d288ec97bb1a540868bdd227a3a3c56f88f915ca1ff48d6878d011605b42f380eb236716246f651ad9d3246b434a810d17ba44f4728806d011212cc8d7c82b1ec20cca8d6c10d17ba44f474c91518d2a03fc8154cef8d4e08325eec10d17ba33bc34a8e8f15b2318456f88f915ca1ff465685210daa3dcc2b38e4508e6108424884791e5a20ac3ef8923111a35fc8a88f37234b409c0075197824e05a28a8ce8f15ca1ff44c881311ca23e240b4807f018613346794cef8d2a3a3c56c8c6115ca32b429086d51ee6159c27c84ed08f236148a8888d10561f7c4914bdd821a2f7467751838da62ae28a8cae515be1ff447c8d7f21b601fc66b812901de05a25eec6950262147477a91510dfe32ec572808b00e6268465687fd0aca159c0b484fd09e211e4075838f14920cd45ee51518a023ae48a1ca7b210731cc8164f739d1e14846584bb78c0a192a5b5cbfb14f12c3e0348330936324848c18922821b26c4882810d012e20ac50bc5c3232d26c68d2810d821a26c44bd8a1712d229fe3628fc0942f26c4867810d209e1a6c4d88f7312f6363c036914922a2285c0a48187220a46bc27f803f0f1a15a453b8c67143a24f40f3831911423d9422a885b037e0b8c50a89d6942f452428f810d22a2413c34d89b112f6363c03685671bce29d453b8f0318ce287449e81e7142e03ac088910509fe45f40c98bad007e1e34450831b11463d9442f885b053e06fc72489d514fe299c3e08848942f04344bd91ac9363285c8ba8a1715d604348278b6b029226c408c818500da2c3c246869722921bfc5728e3b03d2064c0c881e7231a2b7c47c8cad0a06420c2b18bb7000a146c70a8d850cea2a1469a4b0f975a2c3c41549b1821a413c34b84ff15f226c48828111021a2dac0a482e7175a3aac2a588031bf926c6086904f0d2e13fc4d88af9891a3aba4d8c10d16d605240c384ff030a01b48a4904f228626c45d680a115ca02fc6568e3b210611cc57c516783260f4c118507d820a40da57cc10d0292200c3028f9520fa097c57c50838d2e158c5db81e903ce463428d81910326293c5ec81b315712dae50b810d16d625ac7f14b6b942e043482791490a3e2dac246856715d629d45398a7714f6140c62f8c9518ce31cc5e44b6b96d620ac08c8f6296d7285c8ba8a17021a413c8a4851f16d612342b38d2b14ea29cc53b8a7b12ba317c64a8c6718e614045e4c08d0d2e07a40f3918d0322064c37c86d1157238d45958c49121a230452781b11b6a0b3c66b80c907552dae8a4851f142e043482786972106140478a8a7514e629ec5e28c9518e626c407591051cda00fc37c823704661b440c78e3519ae20ac19c80c70fbe0eba4d8c10d209e1a5c37c86cf029626c45d680950c0a3e544c787fb0b91285e0868a170502363c5b581490a7e061c0888119220a016c02c8dfd079e38fc5e48f2b89ca0d7a5b5ca17021a0a048d68119229204348278a170502363c03691ad01d637340888bad220a00fc02e91670b961ca43ef84930f1a1a5c79589f714662dac8d98b471686318c71d88f9063246340f3917d03d20b3c0c98de30da2217433a89230bc6149489d85a0a367124c45088a31eca20cc8d8850b12ca391a8d8c85b10be39b47248dd915720cec3e08b2b06ea0a6c4244f2b89263caa8b3c4930f1a1a5c5f38ecb12ca39d437c8ae515ba318c71d893d0632079c4508f6508ae378a50bc10d209e45448b38a170232441427f803f235e15a453b8f2b98ce24f479551af821a052488281190222045c8278bad05ce363c12d854b1bfa0f3c5e4835f083641ee25f8330a09f09ec83d8d8e942f45248b3811909fe3c5453b893d18ce441401f810d22a23cac8b380eb023213fc8a48f1514ea2f147368695021a454453b8c67231a24f45398c61192a3c0c28f9105007e20ac3ef85cb0e5246bc3ba8a170da2413a50bcab91c96285c507833b081e0ab41ba51af91423d9442f885b142f392c55c833b142e0b841d551679d3234ac8a491670d2a25d4415810d136201b48a4851f19fe45442e587291736)) (q (ReplayFast.packedGroup 6 0x49d456d8a1d24fd4a06095812f0262049c07f86cf0da22cfc2878c8d05fe107c2cec68b0ca605b437889bb137e31842ce4b3f84fa15f455e827685ff143c646841f05fd2af60fa81f10bed0bfe28582ff13ee28cc5ae8233046e49f414e819b06ea295c19b8b3e85ff142c50e893d24fe28f45b4859d0de2335c55386530bfa20dc17f889d10b6242438f88eb06761f0455e8b5e85ff11f46c288c1066e23ac1d58b6305fe47ae51c83748b3b2874285829d0b3a066c11b89f917f647ac1ba847d066e0cec1cc90579ade1c7c3bb83168b3b0a7450e850b14ae32844f58a810b3a260482b8a3717f627ec5af82330436104c4608e5f123a23ac3e08c36a4ff142c5e28f0318be08cc11b905724fb335c66989ed106e485c10d50578a160a740cd91eb06ea2ae423e9056a4f728fc4df8eff01f6058a93cc6ab0bdd49d656e86f89a7f376c69f86f8a3d70c6c1898777059e47aa936c777191d41ae2498c67143a24f40f481e720d61bc466b865313ae20dc0df885f113941ae14e819520d60c4a916c09b142d0bae695897524da01b41b7882b0fbe1fec2e592770b4642d42fb86ab0d6a12cc175927506622b9416682fb134248b46295277813a285a93ac36f0b96168c3fd80b109660cc450b8eeb0be20bec37c86430c7e119423586d50d6a09e2936cd2b12ea49b2909d17d1cda41f46ed8cd7242515ce138857304f149ce736907d17ad49c60c781e2a4db0dbc415926d01d6172c2d1810d24de02c41758eeb197549be34c9032a4db172c2d191a70c5a47965bc86350be10bae0868131024e02c4259827d23ca0baa85ac5a3222218c485a91ed8c0a2de21b7d1ed06de3cba935c5110ac949a625a857ea4cf152c172525fa4be488a932c47524c7146c2b3526181f22f628f6d1ed1d31497e044808b0972409a8f6c36f23da2baa77bcef70661497619a838ea4b729e453d8cb518e605ac37d812724b31b3c32551ed821a47b4045836f22ea496433e86890a060dbc8ba851f021a15947138a79196a05ac0979231825638d407c8cd6a3db0dbc8ba923110561fec2e582b524b219ec34b84b923da46bc1958dc11af23b5c302846d0c5a1d0445b52598a3e43de87b86fea4af15a42b2848108ea495628a8a4ea4a703fc27f8cb2a46348c474c5251995a194c926c565249a15a2927ce271966493628d8515090235ba925c6051ea549263648902a47f0a7c18b47d986ea0dfc19d87d8a2df121c8b7523793e22a9a918c10d2462022c91b52319d320dbc797923109fe043407f836f247e01b404484b906660a6403f80731e2a29d453d8f0318e60dd419c9234a48f152c0a78204a48b1a2432952439096490633d8dea90532544414523fa46e3a6291cc515247148de91b9230a47b08dc37d86ff0cb2109491dc66314a148e62418a4e9db31c846518ed91bd548de086836f1e5e34ac28f895d0a023c547138a7914f603bc07d8cb518e605ac097923599ae1bfc919c67d0d1238d2918c36f22e948be0ff8330a45b14bc1d84ed98e8621dc76c522b86720dd2914c3850659489e1a48d7894fb35e41968a7d070a48962a583ce95eb0e3c1c992231aa20d1c15882b515e9488e7968f37001d488623c85170acd153e2a4854f08393d267968f37071e003c1a38f48a43f0ac41944d8b9072362a90ec7fd02d52bd657a841ca43728744df521994222a2290bc8c111d548560078d7922f1484e29585251b09484639a85e6a3c31bc466b865313ae064c8f0520f9b0a483623c920b8a32159a904c5690aca121423c92078a263612902c4f909da361269acd351ad605aa901c1c918313da63908f68a3ab20e48ea52018116123c65951ff8a8237e28fec85f149d47e660d8256a3ab1224451456d8676262a1b7ce99021a15b48ea91f901160dbc249878d07262f7614c831b210628821b7c10d0ada0dbc045878d17ba1a547f991e312b232ec37f9035025e04ac56f8add01f223e449e897d0bca179c54091b90ca221742d08835113147ee0e0826ea3f304348e7856ca3ef19746f151f58b52003a8f9c1c1001d47c66c6857ca3d70e641ba837909ea1f045d851e392ca3fca8eac10d0ada41ce04590728adb0dbc2b68d2b0af2478c086836f23aa15b48d781cb1e5a47c4007456d821a0dbc8ea869517ba478c2b686ff15ca38ec6828c8d011247ac2398bd103ce3cb41c7834d09ca06a400781571c7d47ae5ee836f23aa1a548f191eb0adb37042b691f1980e15e48f6456d9b8203ac08680890dfe2b9471d87fd02ca049c845810d011220ac8f685cb08e615b45e882b503ce0e2c27291ef835238fa8f6c82b235e172c02d82b50655478e5ee836f04fa12cc8ea91e323d734147f851e3896609f40898dc11af2478a8f4c839118222fc5d851e789a6086a8eecf090dfd4766781837e85d712cc41582eb0fea2f7c31e862ca3ab0dbc5ee810d23aa03ac8ec806d011209f4259902d15ca1ff40b491dd024e0dbc2598bdd04fa04348f2d10b10560ccc19887fb0066047417d80d70a7611ac71f51e3838233ba8f0c1e908fe06fc0f151d586de2f7408691d900da02248ea902d021a2b943fe8169024e0bae259827d10560ccc19885cb0e8a0aec15c862d0c72181400781c105d609dc29a841ca3bf25946d251dd8a7e15f28edcd191ecd4766086903523ab03fc08644c592b2) (q (ReplayFast.packedGroup 6 0x28f2986ccad0ac14bbe17592ef12ae34aa977d2ef1a554c2e6d3832c83631bc40d88d6e98031e046004cc9999205a2714c4910d3638a42b45307801e35e4982c2bb06654bbe977882aa6033c5453c8cb502c64bee093813125e31b8c32552efa5e20434983808900da4bbc17589630a02200c78a8a73192a147c97d86c510061fd42e587fb0fbe4bc4175810d26021d145ef832d09420b3417d83b100c204c498247ab86761f0445f87aaa613180431453038c024c0a983c10d01fe4bbc17589630a02200c78a8a79196a04340b1812702621b1417587fb25e20434982c6010dc64c0e317864722161722980c10d0c5218c4302910b19f2003c15d92ff865a0ccc22f82faa5f70bac75292fb1a554bf636f8644a5f74bc417589690f1a4bbc24785011c0629dc50e8a73192a4bec53a524ba496192a97dc10d25e2022c18d829f053a0c6474c882b0a3e0b443ef8eff02560e6437892ab154e1f0445f85fd0f554be645f88eca5ef04c4297816324f626ec6338c95231a3bfa97ac6a10dcd4bce371870e998722fc49047018cf61a84380870b0e0a124431485690d7e29dc1388c67198546de8db82e0a14b429485052f185d620ac2e592f10d8a42d2978c10d05d620ac07f85cb0b463a64978806d170a17da978c2eb1a564bbc4b1850112ae147c713810ca5df0bac86752ed8d421c5a975c6c51f2d4ba61428a7ea5cf4b6432952e5817e1bc2971c15b1e214b8633d92df840e320c0e452dd82b63c5a96dc12702623c5a175c2eb10554b6634586fea5af1b7496aca57159d4b4e2f88d9b0c0a4b46375864485d70bac60752cfa21e3702966c46505f14b2e102806107a14b26005800d01654b1e35585f6a58b1694961c15920514b063408e34a57f123452a52bd97b2495a95dc48d010e32ca0eccadb15ca2f1465687fd046e15a40ec816ca4f327b410d52779bb2226a1b7c6cf0daa056c32542eb9d3249dc1b782eb1a5649e44ae52b98a4a230426e4fe981623fa293bd2b905d60dbc086882b0b96168c95d91750a3e37b40758dc1187e170c93b8a79181a32d40b152bb86de0bac93cc82b0c02172c2d1862d1b82170c93c922ca5730434098812706de0bac41592b78b964ace2d186ed0c024aca95ace7303d14ace31686470b863702950d021254222f464787b705a60cd41d652b18a5e248a957c98b255a06ec6c252ad9316323c6c2885f123d3b7677f8edd1bb54aae18d831925470a7c737529b921e361441c88ea940b28145b74887937632d46308adf0df219fc3458c8f110e247a820c8391761237e29585250a5e142c07f92a302c63f3c03e807104fa4a6c954867f0d16397c82089f313ee318449e88dea0831a2c33f867b0a1640840368237031a083c2398dd91cba4a64820889aa5531be456d8add178a24f411b92a5107220dc953cce1138e067a952c8eb12162262951c9bd137626fc65a8c5f18c224f456f86f90cfe1a2c72f88dfa542242c46f8653113612246b752a19236221e44388eaa53f1be433f929d8d1638d294dc50b01fe2d8c5b089fd14721ff4639823702c61be403e807125331a2c33f89d30ca60a6c91586f0a52f2d8c5ae89a1127a2a5c77f52958da21b5428589bd13762f1462f8c95046e08cc81092810fda24344c5929391d620dc71a5291853a0a6c679528f8a164084095812f251e376c652cca516dd4a3e3f6839f17c60dd493fc29d17b126c628589b1204320d43e988f09363142c81089b116e22dbc6318c730df219fc34c927f0ca60664378502194362b6c5b486f91246376c4478f8d2041135607f837b06fe08dc478833b08621cec32f84d4a51b049c0988ced8dda1932175c2eb021a0dbc695882b12d6257428f85010aca199e53d8c7314e6318464a8a7518be3c0c5e2866714f232d407f81688ccf172c2d187df025604bc09880ff046e08cc946892312421be446086590cce33b410d528d846608dc36892730d4a17dc058928713d6086c46083371f6e247447583ab06ea1f043ad865f1d594a1e52b819b15890bae086836f1a5620ac175928712c94a2e31a86c922214a1e2e585a3250e4a262e586c921694a1e27f8f1514f631cc07f851f091e338c0368eeb0dfd4a161d892839482280a909c9bd137632d47818c6115be26c464bc68b0df12cfe2d186ed04ea055c0a886430c7a003c2f880290c590bae175836f1a5625d441587df021a172c39485a3242601b4038808700fa3bac2f886430c7e03fc2859283167e1b5429786f9192e3bfa59fc06d0a163bac59f850f191a3bfc20f8a3d147e290c5e28f0318be24f46398233046e1be43688cd324fa20dc19c88eb06ea2424185889ca50701b4775813102562cfc37f8cd7191a2b6c4e6841f178a317c119823724fa19440cf521386de20ac2e585a30e520bac69589750fbe043407f850b2426058c4de89bb196a2f1462f8c9518c22b7c119823725061b5429786f90d16376a941c7df25021be433d868b0bde376c321863f0a1e1a6459f52819b6a36c428586d11cba23ac4888eff000606641e952138a1603fc3ef8131025e04ac940869920d61be456d8ae515b22f1471d8c61242541ae34c850b0da241ac4fb9272a50304ac0978131024e03fc3ef92811a7e1bb459f4d3f8a1e323420f92830ca219fc69f5283a5061a2c6ed8b6916e2318c93f52838df2) (ReplayFast.packedGroup 6 0x634108922b0352070434b848d0ff148ae13886cf0df219ec34b8206a0d7147c2808f151c4e29e453d807300fe32d46398169025648d278fc2c50c12254428f8501021a20940758b5d08063c5453a8a7314f22f1468f8c95196a3c7c0b1806d20d6405c58d86ed20a601bc8c051f98fda2e92835c6010b8241ac08e80d901aa192c35786b9222247ae7b68726a0d718042d28c41006618a445588af0e8e0cbc3598727059a3db419a83a89e3f04344128b5d02622b3e0938abf8c020d72304c2c50a0204340758975157e1a54835817107fe05f4882848f0f1a15a453a8a7314ee29ec5e28f0318be325449e8c7304662e8c81088a111461be4108866f106e1b3c71a8a571e3e18244c58acf00ce1fbc16986dd1c82090c1d8506b8a021a54075906b20eb26740b4506b81d604bc82bc695206a1bfc03f91cd15c92afe1628975021a209455f8ba98dd6405a55fc2c512ea04344128b5d20ae2afc28080eb0b8617043008ba9052a147489f8a7514e629e453d8bc51a3e32d4639823704ae058c37c818d035201b40e6867b040d2ea628086ef1e2e3e546e6811d0b4a00cc3148eeb0d661be45728cad0aca15a42878ba9128e11b417d5057821a20945ae901f8c024b6a55fc2c5021a20945ae840312ea03ac36790170b86170430092db0c9603546e6815d023a00442d28c41006618a435986ab157e143c4a3887f094211b41974abf8d9e405c2e085010aca29d45398a79178a3c0c62f8c95196a08dc1198163157e2e8c4e48005008a0ea419a83371eda086c3938d250e8e2d544198f9d918e23aa4e4c091135a27240038e7d24552e8e19d87c106f52afe328883723121b7447587c1159a136c55f88c696bb05c40bd91050b8636a23d5c7eb0f5526c67ce86fc91bf20dc330457b853e0dfa162c10d0af610041fe857712d625644b280eb11be474416248df8a161b54098852f203e40f4443821302c601c403e8cd7253e2b6c5728bc5132247e411b42c592ca142c08684010ae215ec1fe896b12b203ac1628699010e124c46f8fcf137a26fc65a8bc518ce2b7c11981e70df208440d486cf04e5237e04386990a1604bc09583a120d61be456d8bc51e06317c736823713621fac94742c5821a100488585710af60ff42bb896b12b2259441280eb11be16cc2e082f710f641d416287950c0e2d745d1905700da01c403e91eb24da19ec620811d0dda3e52936c52b0a4a142c37c8adb1e06317c81092a90eee0c3c5f1837524270ce45ec51eb96ba1e54075929502d1415e29585250f2a142c0758163137a26ec65a9295178a3c0c62f8c9518c22b7c11b86f9031a19ec33f868b2542371c104839d074606a405f8375132a4a425d1c0eb16ba1e540b488878a1626f494a8c5f2042221a5aec607024e0d76376864a858b142c07587270e52168c162806d00e201f477586ed0c023e54888864b06ba047435986b5024e13ac019841d0e8e107c41989070a4a14ac5278bd906722d7437c8adb15ba3c0c62f893d06ea0c3c9524b5d9232244482b83ad11d60c048f58b62920f2d7437c8adb15ca2b7462f89a1127a23ac77f890717452d7682b8eff0fda1fac489890d17c623ac5ec8b5d067224f41d48899060e227282bca3d147e317c49e88eb12122e8e44c83111139237e08688250dda2e8c3268dcd0be10b1628580eb0e52168c90985250a560e840b189bd137e32d47818c5f143a2b7c1628747106623c447587c11222243c37c88df0cfe1a2c93642c581d60a6401982c506ea107c19d839720ad4a0618b877713150e862958525025e04ac1d0839b25220dd45198a37143a27ec189823309120f4a909c7290a1603ac9798163137a26ec5e28c5f192a08dc1198887252a1fac9404887937a317c90987ed110d4bce300812716b64442086c10d1a554bbe1459092a33b1ba413f8d409d370a2c6b3487d811621f257ac6a1016217d2086c10d2626350a380c5af0c510bae15a832c821b3a64175896f12c6140c075810d0e02255c2908ae98262332253ecee114f11c06574931314fa0bac4b1896912de4bbc08685030e0218c42c48e9b15ea38a6044878d1c511c06175896f12c6140c4b48a7d0922043407587011ecf0224659470195d24bbc6e0815514fa0bac4b4896f021a1c04036808705ce0cc47559229079e117425f470195d20bac380870b1d363d9a7baca77143a0c627b3d2ef1b82044c8ce805d0bdd1c0698982eb25e62ba49778dc102aa0bac4b789690e023a6e2d18e9a95d34c4c57492ef1ee92ba617580eb26364c5c38592ef1b8200fc4b78963021a25a453e849112ae147c2b38a79196a29dc6338a7318c23d9c044869b15d246340b181e7032604ac66b8fe710561f7c2e5872918ed3f9e3388e349ecf170c7b38fe6a6370bac3715317a5de3704175896914fa4c4c98b870ea633001c19e8a48a62f055c86a86ad0b854c5645f879d11d93d9e2e585a30bdd29f617592ef0d8a29f431892f51b4e0e4a53ec2eb0dc64bbc6e081c11ece055408980eb021a0bac4b789630a061b1413f870f04ee143c41583cb14fa2e147134f6785d625bc4ab851f021a258c4b492ef187e29dc6c3931304fe1b8c373867b0d421804314862f0b12369c6e08157038209dc13890d5044216cc034805d0aaa3d9c196878d0bc54c4e17586c4a6231804325530f9e06)))) (q (q (ReplayFast.packedGroup 6 0x4340758667011605b465a8a790806473c1c3851f253e30fc03088270b963d1442586270e8d43d645e88fe947b212c3a3488784ae06ac87a466785fe39ac28f8a3d245a0184413928905fe0184735851f147a48b460384ff1e2a29d45e280eb104e172c11b87290fbe39b453c8cb50cce221c2488cd900da2de43688163017e04bc609522d80c203ac0868403091a021c2b38a79196a058c093882d256e209a735cc0f14b701844134a3d85fe018451e8c0709fe02c48a880eb1e2a29d45e28237046629ec6398a79196a29cc64a8c5f1e06147c41387df0b96199c2d18eeb0df21b543688a5b02c60ec41d78015008a0ce44e4819d24f9296e097812b250e27ac10d8411066e49f40108374947b0bfc28f8061021a100c0898dc11b36296c51e882d0daa0a5402f915101d6140c61f8a7514f229ec5e28cb518e639ac33d86f8a3971bbc6df5151904e172c2d1928b0be1417e3648d969e4b11f482f4aed8a1e160217fc2ff15da01847928695225a209c42585ca9e4b04341fe82ff1e4a2bb281ec6c9207945062d98644a07b01844138f3f926e172a792c0eb167f022c8194aed80c2209c2e586c9167d0bfe576810d07fa03ac17f90151dbb32d456f8d458d2e1bfa69fcc0f104d32fe13e8580966703540ae4aed821a0ff417f808b07ee018407588270fbe303c59991511ca23e6c36a852f096e19ec4dd8aed19452cce08683fd05fe0fdc13e9073096e2cca629cc8d0b012cce075808b02da32d456f89bd178a142c37f82370cf606341048d45041d296e0ab8a3c8b3b026c58d42ff8b3a04c417f8061104e1f7c08683fd07ee03ac60786d50a5e296c0438b32967f18048884b338a1640f410a89c094b712dc3528ca302d2216457089ba93ef12dc0e0809b197d167617f8061104e04341fe83f70ff6303c2e586ed0b461ca43ef80eb0a16442c2ce80871e3e18042fb85f1222219ec2d986430d6a2aec0d481c71a22127c459883313ee058c85989bd137632d462f8c9515be23ac77f89110df127de285812f025627dc36886f915b62b645e28f0314b641f45d188671af527de9398c1313ee319c0f14abb84f215bc138459d8dda168c25b86a5194617bc2fb8813216e366c06b8c5285ff04341fb82ff02620ff403080eb104e303c297859d02d128f69168b3285ff04341fb910b07fa0bfc78f8886920f24f4450488780c2209c2e585a3258d0bfe17f827d021a0ff41fb806101d6209c60785cb0b461bb444381690bde17dc2ce86431b36143c06b8274910f168c39487df04fa142c33d86010c521ad459f850f191a107c2ce816300e201f44838eff106e28f476e8bc50da2334c11b459d8a1626f444383a19e062e8a17fc12b025e09f408683f70a160ff403080eb104e1f7c60785cb0e52168c55d85f700da366c1d080d7167e323469f841f0da2167417f4abb8dda168c39487df025604bc093827d0cf6180431486470d6a16cc59f82ff00fa2b145ec86ff15422b6c56c85fd0f562aea17fcd3f0da20bfa78fc029016533e62808df51c050186030923496b71a0c79f43bb906e1a3c4514061821a01841f083bb07da25741f583e71296472c78f882522162d6c32481531b9a407408e4b5b821a01841f083bb07da25741f583e71296472c78f86250c46181467c85f08777043403083ed07d60f841f380eb0a020eec4a88b5b011605b49278cb515be1bfc33e924496b70eec4a8810d00c20fb41f583e116b6054c0ad8dcd023a1b547168c4114f619ec7924b5b821a01841f683e107ce20948859141005202cc5ad8d9aa2831804324864b0b8245042f486af0c5145062fb8c410b46047439380d90d723db21ddc10d00c20fac1f0850107da0f9c41280eb12ea123c7018a7514ee29e45e2893d196a48049548fcf02c601b4038807d04664a940a9815b0776047410985a519ae4b4c8a08eeb0c02190436986291c6a1acc41b894710b22272952c10d00c24a941f54b5b8c0a2d6c30852a9821a01841f58127254b25d44128b82a52b1bac3254f938a063322030c10d104a42940308119021a0fdc6e083f3104a03ac7c9894b12ba147c8e78e450b8629e465a929502c601b404385f11666189c31185a302ae017c32286b9052a240446e88550876306294ac5c3021a20949464f9380c2046408683f71b820fcc41280eb0a064a544a891cf1c06170c53c8a7b196a31cc950816300da3b342f886f90c463e4a950c12702623a5a94ac10d104a25d428f856514f232d494f85c3252a30340b1529f8116389a94ac5c325192aee7378be30eee216c55d5213a426293a821cc0120854a3e6ed926d8fda2f8a030c061246b043441290a4a3db064c0c78cd71fcd36a655c8b5511891cfe0b48c6d1e2918263c182c5853e1cfa030c10d104a0b14304894b12ba018434a8da902e20ffc24784ff0ad229ec63986f90d9e4c4279cc07f19ad36a60758da902d232d453c91c89b5303ac34a902b159d2d7609784ff20ad0186304895d058a04344128b5d08063c7c80b8da901aa37342fa85f10c4e16942d186ab001e1ae40308f39095a24047af832e9e3f04344128b5d0b821804364862922221694393811d119e03647b64da99b5247b43244609858a03ac08685010c12254428f8f1f20d605c41ff817b02fa441461f803f14ea29dc53d917f178a319c63982370466) (ReplayFast.packedGroup 6 0x293a835cd4b0839410e6918605130d300e039812f02d516a62d48bc980c2350a2d4c5a90d911f0614f831a8b53496c41387c124b6300c835810d08020fe41ff80610ff6172c30086af0c5a16a487786470b9200345e447c198060434200851f0d9204341ff8401091e0fe427f856114ee24f492d906b0f1a1a54450885f16b629d462f83bb1cbe1f04821506b904e01842e591a70b4618b431a85f11ca3025c8624c038d92496c41386b11ca2172c3fd810d24b641cc8a680610c5a16243a08c0301160fcc07f906a98074c5c3768c030cf637ac45892b788c6204a728c6b124b641cc8a6810d07fa022c2e580610c5a16243a0912d1ca21bb4601c6ff19762b7c09388f91806191a839d2b70d2a41cc28f92f2a0e74adc08683f720e60ff295bd25b229b45344135273954a2f8a8a6c061229a172a92dc061021a209495b896b12ba49cc1f383e107da14049908d4301161ac492d53238d2e2be292dc36f24b62ac42b281270a420d72990cd430d624b1631692c516cd4c7e8eb8adea63b324478a531b995a3c52939c06124e6350a162c78505892f26280851f187e2f2453d898718e643ac69153138352081a939d2b712d62574086931324e6147c4128061187e29ec639931a9793147c61f8a7b18e629dc6338a73192a29d462f8bc8a6371abc300899b0c963b44316817521de051c0bb86f9007219ec34b92dea62701846a186b126254c5e36a813115614c4e93992b712d6147c4ae810d104a30fc357925b0c96022c09392f707e549ce03092731a85452e03085c32296003a8f5c6050c5a168c3578b670d66191406f85c123d541b60a9906ca56f4adc4ba806121c94c0e036808d1a454bde27f80ff199147d68fa8726a5e7043437f8ae5195a159472284ff07e54b4e68381c104f609c295bc0611a86043420083fd07ee41cc93952a990b6262a3e9c8c114a1182641a87d30c11467e292919ea54b0c6c18c82d1252149ce086882500c21ac4927cd0f16cd46c610a852304a939ae2858ba317490bfe42d885f05c5018603082ff104d285e362870c905b262c59a47d98d8a422217fc7d905fe01842e5882d0d9624da416c10d00c20bfc3ec922b02fa200c60787df142e03ac73583f307ee3704045851f187e00fc5398a7714f231846338cb502c620b409586c504fe1b8c246870d176a19ec0c7819303ce335c7f38c130cee248a735c10d00c20bfc3ec922b02fa172c39488030ff6303c3ef8a1701d639ac28f85010aca29e465a86c52362022414781630dc6049c98151b18d46416e36f870c9cd70ff4142828b0116142c297813102c626f44dd8bc5192a41f477f4a5b895e215a50bc2ff14b6172c50b91b122092c2e03f8bd8940f1ab438648e997b22d545f188c7106a23a23ecce6b05fe01840868a070fb205f494447d985fe018482d8a07104e1f7c365810d1006172c92792890a3e1ca43ec83f3091e1e3472288ff120629cc53b88bd1066318449e892111461b3c33d870c8fb3147c17f80eb09fe159453a8a7714f23c0c6338cb524e613fc086840309221a6c044918d02c645f4097812b17b2283c58582ad0fb1416e08683eb07fa0fdc03082ff140e209c3ef86cb01d6172c82d87290926021c927869b25124bdc14252898d963efa927c06105fe209c2e58a172361281e030882705fe0184075810d0fbe281c20083f907da0ffc0be8d4109fe147c247856114ea3c0c5d18a7318c22f1436789231d16217c72487d324f9281e50387df05fe0184075810d1006172c3948a1725124a9428f910b07e6123c045878d1c8a140c53b8a7918ce24f465a83bb02c63364416924f04fd4a9688583f6a5130bfc030922a942f0bfc50b85c31b9a435293dc29b09120c6a503cdc10a161f7c17f806101d6200c2e587292362281c28f8f1514ea29cc5e28f0318c22e8c93e86cf24f6350293ecddb1242248c74588c110be1c7c11b819d1add49ee2858f1514f232d453b8c67249e49ce7cd827ea49f147c044869b1bce12448c681e702c6064c7f39235825e47760958cd6940f0bfc08685cb23621ca44018dc10fbe018482e83fd01121a6c249878d1cea47749748493026214bc503522b8dbe35028eed05d092602243c68e750e52370428580eb0d9e47741428d40a3bb124c34d8089026214bc36b8fcf24f626f449e8f031746392a8d8cdc10b4646c4014811d0c0a1b1488851b18be218fc36290b6a337212c8a8c6c9119623f217fc2ff00c2209c8a88aa90b950bfe03082ff1a7d45fe33d91dc85ff0bfc086840122a2441401f83f909fe05f40bd83ff02e20fb4075851f1e2a29d45398a7714f62f1462f8c9518ce31cc1198237042206348cd917f245607045e4c48d179145460308d3f021a0bfc20083f909fe0ffc247856914f631cc53b893d14ea3c0c5e2910502fa05c41f680eb22a21a543c68b5b1142228c5ed91b10df21b3c36a81c104e208441195151821a0bfc91a806102f6454291ace6b021a0bfc1fc840109fe0ffc247856914ea317c81080eb07da3c0c5d18a77127a48d48cdc2ff233548d634a878d16b60eec725522d927a20cc45151cf81161a544d842ff85fe200c52d503d85de21d4197805d0ed92d760e08c188ccf236435c841d10ee251217fc0611a7e0bfc03091cf180e13fc33380eb0a3e41ac6648b5d2079473e0308d3f05fe)) (q (ReplayFast.packedGroup 6 0x1d9417c82bf80ca09ba15ec53f07ba056c5bd82bd079e41fc3b282bf050215f422f82f900b6062217ac96727290afe0ad83dd057a41fc3ef853f16f60f3c15f89610f1220845908c63059a0e3c075906b0afa11cc18a829907150afe1668ff30afe021c239838f01d605b44df838b143a0a6418942bd96f6056c1ee853f068e0d24925878923e20afc17a880f1bfa0b3415e939f08e303ac1c942f5857e14fc1ee83470692056c17a880f1bf90bd617a82bd001e04541c942bf8a7e0f741a391f1249635445bd815b0e4e11c46fe82cd057e0e4c075887b05f201949d082811c9d4e8692591f10f124e7e24980870632486c0b6487b81d62dec1ee853f08be15fc2be896704fa0a04178c08724dd0afe1a48347057e0b0420e82f1001d11c66a8872706920d1c5bd815b07ba14fc3ef83c3273e10749d0839305320b043a1800f038a4e8c723924b0f12253c4108b2118c64e9443d8470a74b11cc6c6808706354e8e1408186a743492c075906b0afa1184137539f8fbe1c9c92582bf072603ac835857d1b1a26bc08a800f273e4e82835c27d0502021c83553a1a49615f46c680eb0fbe26bc0c4539f81d6492c036805904de41ae3c485c505012dee0ad83dd0a7e2dec8358349001e2bc48e3506b96f60f7429f83cf20fe34645d382e7001e3d2c39387ad1db641aa7a5c2b507152dee1ee82b3071614fc159939f00523d2c68c939d00620d1c6a883c3083a1c9c4288b7a9e970f747a583cea73f0f741c9539d974e0f74196539b80da0cb29ccc7871d3947c613e91f0a72f259c6fc5395850a37e2925ca4512c215fa5bdd26717a22dea761cec324954e4e4088c1ca7231484722538f835a06ac6e851dd9806040427791dd02d94e3660181031f5a13b48eec16900fe47746c2538b8f1a022c2f3537f8da22ae29bcced706553a661f38e98a5334de494c937f270d4e262d3800ea70f200c9c05385856a0e2c1e1832ca70701f4679538187c220aa9bfc80300c2040c415937d87ce123c27f92530ad24dee03e807114ea29e453d8bc5196a31cc11981690df61bfc06386d10d162f5a9bcd29926c141de0a79076a6c30fac74c5299a6c2018428f937325324dd453a8a7914f62f1465a8c730df61bfc9bbc6d10d16194c4f8810102d205b4095812f0de2005411b822f09de04c410d53759c8a159c1f980b108e646ba9b9c699092233aa94cc1031393147c27f92f70aca389c0978a7514f62f147818c73046e1bfc00a92990d162722657c4ff195d4dc61fb882aa6df0704035536d943e2d0a9b5c07117b14da679292a4a6cf24244735365906e2ae29b1c6ed04e9116e167845aa6c301843668964a6bf170c9aec09d0be94d6e3eb81031f5a187c03693598b1217da9abc7d70fbe26f44dd8f0317da32547da8fb90c3e36d46b785890bde190c13a850f07620ebc169935586761c7a9a9c47d059e217c4d152818d6a09d25b7c67f16dd0e66368812f0256049c081857304ea06a42878c8d083e0e6423e82cf10be3eb473189a896df2174368867916de248a1ccc7d726a613d45278d8525222f6455c85970c3e2abc51c8c6306f20cec1cc9280a6a7397c5b18a3906fe3ee494851378d3e44da9a8c97b14fd4d3e246831aa69b1b8c525c15b26212706043850b01fe14bc0b189c11cc60cdc525534b81f240da9a4d3151cdd4d1e1448fbea5db0a24976534581e6084c119534389fe44fc2b4849104fd23a65d18fb906f60ce4474534180be003a99fc6931c694cf628192baa4ab2f6428d925498ef275c54b81e718ee19c40df515f8ed60cba8a8c7df104d33f662f8bc5046608dc10a8213203e2f6447888eb16aa33f28a5c64720e3055c8385147837e27645074bc9850a457a030c061179142ce1428fc080c301843624e6b810e03fc285852f026242cc7e789bd13762f147818c5f192a08dc81081931dfe1fb4735504386320c6c169829f17c5407e32f843319a535660118cbc8b5321d439340618b5201844a5905e8fdf1d048a8410d917a3562030c5a9267e407c4138951021a10041ff848f22961e3434a83f90a020fb42d48e0314ea29dc7818c67143a24f454b88a100c202340f383190636116433b82d105a60a744398b2f14ce001c0798ba280c30434200914b07fe123c3c683f90a02380c53b893d07761a541f685a900c21fbc82191528fdf123c2808e0314ee24f44508a7b18e61be43378a9714e6325453a8c5f1e062f1428e8ab91c6a2c4c3f7933d228e0ec408282d31cd54cf609981350486335c0828232a5e70ce41d4505781de1bc280fd33f0b52209c4a8905722961a542d4810d07e60f84045901f1975415e2d4933f104e25644a8914b021a140499e83e70b5225648a589510d2a4bcc81685110a2e2b9465687fd0ad2300c24290571b0a03ec0778cd6a67f16a4607533d8a02450c701533b8d122ae299cc27d038209ca995c6b726554cde05686a50bed4cd616983b0a667341c056933184f6060a997c0ed0de24b9a996c68b0ca531d62488c751ca54cae35e8bd2a65348846b75327810e1a6465d51eb8d323ac28a5c0611a8616a437580610b52303c8f5914a972f1d1c4298419172d452e2d48c0f22961ac432253258b4637b295ec803104d496e0b680fb17b1469e65692bc8b5316a4401925b104d45360568b1aa18b0644528507389da) (q (ReplayFast.packedGroup 6 0x14fc4b3858108c20edc00486e3038e12760fa83d6876f09943718265050a14fc4b3858108c20bd41f183b7093a00345b981c71b191276230800f02aa070413a84c10d8e10ec81c42bd91a623fa132c2bd05ea0f8c1f483b70b8e09f429f82650b0236340ad849d0d9e2e6224ec15b057a0bd41f183e9076e171c13e853f04ca160424e8d8d01fe1e248e790ed0df61f7c56f8c8710461f3c364910f166223fc2e084e720d5099615e82f507d20f8c1db85c701fe09f429f857702b64d8c108878904ca171403e8610a777217c23e88a08c23208458f8c73162e2f1411782330dfe14144e94265a776070c0e0826504221e240ad87df0c2247449e087cf277e208c0c68b1f2787083c6398f12a7831f7c325864d0c0e17045bd906b85f241aa9dfc7cf104608bc4fe8b20a77b035c018800e8c231e24036816d196a398c56f8b1f10461f3c81686c90c2243929ddc15b04dd171e07f82f08773056c13b43b787720bd42e383b707c60fa429f896115320af437693af050a160413b849f277301940e353af81fe021c80a8cb51cc62b7c58f93b127664edc9dc8be326fe4eba9dcc7e50ee617129dbc7c9276b1dfc41153b38fc21ef440f53b18d1a1bfa9d7c0ff010e26c49d6c6810d1a2ae29d5c46d23971da440943b985ea171c1dc853f12c2351646591ca8b8f0af417a83e90b8e258429f8d45148a16041428a99275303fc76ecedd1d11351646982f507c6171c3c583e9011614fc15e8d4509ca03fc83585c49a8b0bd41f183e90a7e258454c82bd09d603fc1da9015196a2b7c6a293a7850a4e963718274a7471b8c388506b8fbe056c1ec4f2b8fc21ef440e4ddd88aa013c6ee4dd183ce36e422a804f1ba12a6625b8cbe8b8f258417a83e907c60af429f85c7148a160413e828501fe405465a8adf153241aa68ac6010d852a669d189610a7e171c522858104fa0af417a83e307d203fc80a89bd17da056c7958a990dda3452795c9611e554e8e4b0853f0b8e29142c0827d057a0bd41f183e901fe0a1480a8cb515be26f45f6815b20d61bb49d18aa910114e8e1ec8d150f662dea835cf131945171e46989610a7e171c83593990b0141ae2e3815b12c20bd41f483e3057a14fc13e80ff202a26f45f6906aa7430884275506b81fe1bb479583d909ca345613c8d110b86193c6b085f90f9e186a2e3c41b02b6258417a83e907c60af429f8d150aea09f414288b3194603fc043884b0cf626c411086cf09d62aec4048355038e1c9c2e3876c9a2b056c29f86ed1733088413a43d78d8e1c421afc8b10eda212c39342f582b614fc1af924b12c249a41eb827d057a0afc07f82f5202a32d456f841b173241ac68a8dfca733229c47d4d159a2a019413c91638d9e1bea835d16320d613ac1e780650d7209e28b1c41b13be0f3c835c4e71e55404e42588fa9e5723ec42588089df3106c20c800d029e0d4c92389df079d0d7e15f82bd07ae03fc13e853f05ea1a641af80bf133a352e0b4816d008204ec03d89b7958a26da47ac8cd1a9521ee62c8dbf0ec221fa1b1c87f0cd50d7e1af836309ce14fc43d8811129e472a43dc3d704fa14fc17a86990dfe056c1af836309ce0d5419a853f05ea0afc15e83d701fe09f456d8ae515be3c0c3fe8c8702da4054744806d00f621ec3bd876f11ea207c3e78ef91012404c3934ef99df2168c77e85f09df30aec9cc85791c9f1b2447f48f5902e1f841bc837b0e3e10a4468ca11055921ee15e88230f9e458a1b1c35f083614fc17a8b99057e0af41eb80ff04fa13ac1b188d102b641fc3ef83cf05ce23d44108b1f18e621ea47ac7870fbe2e9c1738727001e169c15d887b15be321c40f87cf0e8e23d485a487b9ca61b3c77c435f857e0af41eb80ff06be0d8c5e8887b0f0e4e645bc83311a320b9c20e82b7001d21ee15f82bd07ae03fc1af836317a2056c83f87df10f601b42e2436384fa14fc83587890fbe4e7c16683d086bf0f5c15e835f0e461ecc1b1857911f610ec42a43638a7e0bd415f82bd07ae03fc13e82f10a7e0af41af87af0e462e641eb827d1c9e107468c83629c9f471c20b815b1a2b1bb477c4b99857e0af41eb80ff04fa14fc17a82590442492c68a907f1bfa2dec16687230f664e8435a890117a2215421f8b990665345629f82f50442492c1eb82bf057a03fc13e87df20d62f4443d8b9980da49ba43dc3310666346420e82b91011126e037807b17b10f5e15e82bf0a7e0bd42be8df908e625841eb815b093621ec13b81a908c203fc5cc8d8d038213941e789df20fd2e66043869902da079c440cc67137d21ee35d849b8a7e056c9b143d782b614fc6fc896105ea15f4259869909362f4415e887b110209d45cc8d150d9e0f5c0048059079e1bf43ef84e715be321c40f832d209a1f3c3a186c912012206259849b17a214fc440487b8a7e09ba15fc53f02920a042be82bf04de126c2598bd10502052429f887b110313941e782e7038d21ee0a48b9900b2062215fc53f050237e44b0857d02920af443d82bf1bfa1ebc5bd8e3f08c222041af91f1001a2e62440c461029210641a984c114990afe43d853f050237e44b08789057a253c2be814905ea117c15f82f90e4a1dac5bd8b991c7e30bc6c681f503e20d4c0c0800f006a22042f988230d2a31725bdc0e31e5521ee29f82810afa05241e7907f08be) (ReplayFast.packedGroup 6 0x25b41438419088216049ff88b512761c52987d0ff06fd39de046808b02860a1c0368473041e0c14185930f0832105c220808d01160a1c03c808500da072402f93f70d8e1abc38a896f12b6348473b53f7a7b24fdc9ff896f031234861f483f524261fa429787cd1a4243e29ffc5870b0215641f453f792ce1c4435c88fca61f0234045814300da4c3a9ecc6e112b61c42987c28708e6069c1074d21a61e0eaa0a1c311061611cc23a848f09024f640a1808d00da1a8c107818d011630a403c80850e2e4fdc22081a11a42257c76a4d218e2e1a8c28193ff1a421f649f480eb023238b43e6940196d60dfa9ffc5030e2e1a8c3e58823162e2f1462f93f511da1b8c0e0800f017e2f6452788c112a61c5238bc6a312d21c5c9fec6af0e294fde046806d0d46083c0d38031031a022c6148079010a4fda1ebc95f07ad4fee3e588230c364fe65568b1ea7ef34847c787cb0a06208c64389f91a464fd671c82309f1f257c784c6c71f1d34860d486a30306049c78487d927864fa471c8d20a7d31b1437353c38a42147c0a44f0992be1b2c7c74d21849e348461f471792d21c5a718c6ef0a9e09d2418c0c707a5050e41893d9090211d403c8085011a01b42398143178a2b6c37f867b0cfa1a249f4820d041e38d40d081c11c62335a0a1c08500f211d42408143042220c49ec83050616022c046806d08e63c249e184ef149e2f6405f93f5022a003c37692d2a7eb022c98153e387be34ca9e1d3c3046e06341078c190cf6070437f8ae5195a159426983d3017e003c08a8d22a7874f8c07580c317b2001c52789b509a64fdc2b283df14e6325409b83a89e134f8c27f8f0901d6348a784c23706ea06349e18a3682873c24240848f062201e4042814309fe4fd4119823101e6006c5ec8a230dfe2b9456f8cad190e495c41187cd12914fd64fc8bc5190e29d456d882110462e542b286fb12321f349f6c6c916bb25246cb41439e1220c49ec8481091e11d41888305011601e4042808d00da11cc0a183df27da13bc2818a4f17b22d744fc8c8710421fa44a493f526052d7605f8d2301d60454117800f031a2d729f6c4731a4603ac08781150466003c5e281c115b63c4c106414388e64fb49fc81430382060410680eb0cf62f3c11953f9a7ee402e087900aa7db11cc277855d149e2f6405f93ed0382003c08a93f7829606029f6cc19041a063433d86ff15b62b945e289a1045e03ac06080c5075234ca9f5c8ff1156240291ec1c104c2003c08a81809e1320c49ec830b011601e4042808d00da11cc784923d27da2b94656856509fe4faa9fac10f022a003c0e08c19119634740d353ed84221bfc33d820d041e0704130818d277a06049eb84ff07f148f61088061090211d423993ed0dfe19ec106820f038209849de818107da0fe4085923ca7db1574030848f15b62b945e28cad046608c407a801b17b2495c4a84f09811a021403c808b061611d424093d910624fb478493eaa7e72f145f682370c2e162c0cf53f1829234cc71f810f022a47ca784c55d0a1e01840858f09185e1bec56d8bc51e0608cc9f183749e130184085855d0a1e48f478453ef829609d2784c3ed0292200413a82050d9e0cd437d8f0906e948f62ae92130a220dd451b89fb18e648f29f6c06d011a021403c808b06160c1423a848127b220c403093eb09fe042c9f6921306ea28bc51b8f03192a27ec6398a75075208dc1198f15018e335c65e8a2315a2194436e86f6a7db0fb40a48188996332c437d53eb87f2426a9f4c67b0cfa1a241068ab9038635f45275213866e484a9f3c84b11f94f965b5837490630234042807908ea123c24093d9062220c29f1c4d7019a33ca9f0c6890dfd46ee29086d50df62b6c5728ad917da26446568c610aca13345278d6f13b22f645ab80c3018e033c12b861b037a19dc491891f0f2e238c4624d4991da306e5fd8b5e906346ec60d8adb193e20c260dc83117da2f140308e3908e6306c6a4801b27c2347c56c8c9e9a9335244a853d98902123c23a8311011601e4042808d04f60a248dd806127b2327c56d8ae5178a2fb44c88cad27c208ac00d85650a4225429f0ce39046613bc2ae8a4f13b236645ec819f0ca219740de86170196093a9efc4c7149d4f66144827b106320c471c93d8a37738e48dd883127b34f64289855d149e08c45e28adb27bd4f6671c93d709de293c5ec93d915ca4f7e37f86fb0cc62ae29ecc9fd132208bc0608255049e1b4c6f048319c72194434493d9037a4f4c37f8a4f15b62b945ec8bc5132208bc4188230a37738e464f8adb15ca2b7c5e28c5f195a321c47c882110461e5c8dd85130a4215745278d6f046636645ab801b033e252432f8f9ca37715942778a4f1b322a440cf86510d1219748dd85dca7bb1b4c33e86fca7b703045eb53d993aa2924277851327af08c42b289fb14f52f0e5e186faa7ab1b5460753d389de144c2b28a7514f62f146398231134a1bfa9e8c94d17714f3e3d485ff22620d129e6ce8f279719fc32953c98f0e2e529e3c7fd195a05b40b4920900e601fc9e2c12919ad4f062908e26a77f29f42b451cf962e3c0c1bd506b824e04045bdce6710452dce1fe8be6966315041f1857e8c231fa40ad45c78f5e2dea230c8cb1b7d0ede29f83e905021612132c2650dc60edc13282850a7e0ee21dbc265050a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149c27b8231039e094a444c06118be11fca1a848b092611cc20091e909ee35bc7a388df11ce2224a1b48df89ee22fc47088df0e3d3d1e05791ae91bf1e042c68f470326237aa16d41521f25094652861308e6506c0a18401050e018437c8adb18be50b45e5847d1ffe50d63eb850b23d150b662f84730316062487780090062045490187d70a1611148f4541b880219ec34c8695050e4d06056818b03124c4e107820d01aa00c49a04613a1f250540a194250802184c33d86990d2a0a1c056942d0316062468f8127050e506c877825700624c4a309c6f915b62b7449e86130e523dc2309cc5f178a0184a1c94352876227442f882b0fbe24846ed88c11ade14240ce91e9046e184c46f543b906e45ac6ed543998be01843e8871f117e239c41b865310ba50de8b5891aa86b14b42938d6f0a1220e4475890b113950ce3f58ddaa3d31fdc47691e911e150c656d8ad918be31844788c37124550be3ef8be6a84b100489e541588021b549ea895917cd050ea0a828721f21004a12885b02855096a0a82870802050ca0a828721f21004a128695015a0624a168c6128520532a16cad90df55096a12942b95b21be2a14c7ed2561509637a8c61282a0a1c2008adf11f2506c491874b0fda1d540a6818900da1794056541b850e1004287852f029a200c09f820501b22932a0ad0f908021a64a0889590daa1be456c8c6110b620ac3ef92b1100550462008d2a92871a644a18e52a81721347234e7f9cfe08da3e8c7d10f7e1c7aa03c287096e161aa02c4f3046543e62009174a1e308cca0a82369cef04c40b54d678a4e293a64fc96b12770fdc695448987ee050e4ac8d6681e701b4046808500f2022c1858143050e24ec079813712ca10044ac896b08fa1a542448aed0dea2b6c5e28f03193e0234045828700f2021403690f1031203ac0a48c0b022a38e42858232993f01847ff87d728352bb636a85cf8296062229ec33507150c166058145284904de046808b02860a1c036813707d205340c44137811a022c0a18287280e03cc0a18311061601e40428137129e25543e6847d091250444114137927603cc18887e910422c546308b2113422c5c7818143060a0c2c0458079010a0234036813712c211f424492130756143c29e413790422c5c62f8f0300da1f3428588ed23160ddc26c81368a7b1fa4143896108fa1224909940b075643e41d6852f0a4a1ef43e781271ade060c5ab871f220a231442d81c112361b3c13b40f38b9e022c0a184731cee0fa4a02808d050e0c44185806d01e62bb43f4858107ea0a1c678853d284e060c0758c9f0f9a142c987882295db50141888aed1041509e0a590ef028e50960d0920295db022c49d806d011a021403c8305028611cc73b83e907ea0a1c5768339066e04daa11c581193f33c44269248826f001c4da8bd9163e31cc59089a1162e2f141439423149e111c1d88127026e060c07586fb193e090c1175423963e31cc59089a1162e2f1421284212846049c0a583b10df609141185423850e060ca10c0eb046d03ce045814308e639dc1fa83e9280a02341438311060a0c2c03c808508fa1224909940b01e62084576cb2113422bb41d5540b8f92502c9db40f38fc61f9c909911713162f646c280f3042e13cc1ba8a3713f608ca2e7d4050116050c2398e7707ea1f3c042807906160fa408583050622173ca108b17188950863e78f0317da0de430f83390b1a507e5ec91168b9f042c3e7881d162e2c647818bed06f20dfc30f8339067614142c685cf17b2484c5f1844d0ebd4a169428256a83b105c2338f3ca837484c1bb837909ea03dc6795419884e108447854178a861602a01c287280550562128e38a8272134772540f800e26d409b540d8fd2357269bc3b11a6e2082a02c08d0116050c1438473280939de046808b050e161a49dc08d0116050c1438311061601b4239893b18320834351847d0912503473b94058802161a73bc06d011a022c1438c19041a5034a02808d00da022c1438c19041a023473b940d811a1a8c0458079010a25bc4b3895b281a1f34a0783e91a125046909940aa81f0234045828700da43c40c4803121dd5036046808b28130a1ca03c3f51ffd24ee046808b02860a1c1888305061601b4239893b0d4611f4244940712de259c4ad940907ea43c40c48115021e4d02a04c08b00f202143e69409281a0fa468492130fd214bc59089a107555036046808b050e01b40c4805f0392119c2be5409811a022c143806d281205241f48188a81301e404292130fd25032a03c08d03de022c143806d280a50241db9407080236841348188a80f021403c9213011a1b8c04582870e261b1ca0387cd2815503640e940b962e3c0c87c540981160234143940500da502414384010b0a0624233805f240550260468e7781160a1ca038b171e06419c82e87cd1ced501e41187cf0f9a4a22a02c3f50b0d500e1f48fdc9cef142c690c10b06fd24ee046808b02860a1c9fb808d0116050c143806d08e6083c49d803103420c141858079010a25bc4b3895b12da11f42448e771a4243c273bc28703863234371841d04424fba49dc08d0116050c143806d12760704683800f0dc6087c13a87150ae2062249dc08d0116050c143893b1cee12244b693f7a7fa3e5a49dc08d0116050c143806d08e6083c222847d034e) (ReplayFast.packedGroup 6 0x217442f828f0202064c0b1812f1bc5396e36f800b00120a140ae8e5b11fd029ea56800b2246172c2d385f100da029c5bc80a300c219ec00886ab0dfe52c4572896b0ffa34ac7d683f6a7cf25749f34b8ba6c214745c55123a24652bc7ae5123a2463d72a57c14b298620aa891d4ad0cf6004400591230be201b405394b316f1448e8918645138a529e2d3860b0e4d4f3601480350be1448e0938011001600248918d9b16361bb4375936102ba14849e6948387ce20aa891d4ad0016448c2f88b79295e1bb2891c1270016002401d86ed0d564d84a60815d0dd60f8429092f6938b002c00487fb296a17c42c4803b297a520c7ae89c50c8a1bb4375936102ba1484a539122938b049c2fc80610202185c4e28aaea90752b43fd94bd296a17c401a803b29061aac69194c503162f9c100906306655316a5e9483296a17c401a94ad0ff61aac69194c3a95e0ffaa41d4b50be252b43fd94bd0076002ca4186ed0dd64d84a60852117160ffaa41d4b50be252b43fd94bd0076002c3268645029a052c9b0851d29820ffca418b8b10ea4caaa60cbe720c622bc74e54bda96a17c401a85890ff652b434f86a10dbe193432285f90d6252e424894bd2982062c3858be6a98301841fc81770e26042ca5f54bd8d421a7c3fd94b909220184a5e8087020220ac1f98827297f01844b194bb0fae29d45f6861ca2470f9c89154bd8ff652e42488127297a0182a5ac7fb295a19ec005806100da029c5bc80a3296a1a7c24986df0c9a049ca5c94bd8202058c65a8a79104e52ee6de89629beb04046fa54b992de209aa5bc963104d52d63fd80112967018437f8ae50ffa52c47d69370a9631bfc5728cad1c761ff424681e903ce159c2b48cbb02da10ac22884c9009203c467954afa0c6209aa56c5f5005e17baa55c94b1a7d52a60f3824902d5529e5c594a5a0c634faa4ed36100c2527412a54a38d2e1bf25c5c6d517862e2aa50c4ff0ac9527e1fc8d2aa8fb1e7c462542f890213ec2b14b8b80c24d8400886d528fa367412b949d20c64f542b3856508ea120427f8e390df60fe408a804f15ca2e2c4d0942f0761527637d8ae50ffa32b4a4d85670aca11d424084cd1b09526e0b4816b01e201c466b53cd80c24d8436a8e4514f229ec65a8c7302d205ac37e80f100e21a2c37893cca8fb51f49b090eb15ca32b42b3856508ea12040938011001613fc2778d85278a261c1fc8115030951f69b0848d28f95266656856697170e4c1608b8aa2b706148ad81869a37292468d54978b1616345d254958716045416454938b863d72831d3612906418c4a585211c8a4f5653d91bb98e643aa831d3610a064d84a41848f0ad229ec63986fb237601849b09483091e15a453a8c5f20c623b43eb83f927aa20aa831d3612906123c2b48a7b18e61bfca4a93d50da61b3c03093612906123c2b48a7518be1fdc53b8a1d14e6347c5f68bc512ea46ec34c868b0d2a02b455c8ca116aa2a04a4c88f120c6525c44888c70826524c6f0549980c24d843df88c70822136c119810727a5525e34a868b26c2018483188c70a26136c12781270c9617e430a861b003e167a831c0610f4a418c30a5495a6c2520c2478f32a927010c0278318a9230854a47cab9291b2d54463548392a21b546489482a917018449088ed0fbe1f5ca44c3f91055521e7da8bdb108d5216527929117b204241bf548392a24d84716895ca8f70fe47ff51bba6c20184a3d895d12a2148436a86fb15ca1ff44c88cad28ee159c2b28475090212342788d85278a36745588071237551ee9b0848f28f6252ca40c52128fb1b54673547ba6c2123c030947b0da651f4126856714f229ec65a8c7328ee1bfc9e2929ca8fb01849b0947d15ca1bfc3458ab90ca6520453c8cb502d205ac078807128ee1bc2a40ce451c061464289947f89fa293aa3ec06126c21ff4656947702d205ac7228e0301e201c428c851309fa33caa3dc06126c21bec57287fd195a391470185190a2613f45278d8528ee4f14558816900e251e60788bd8a8ef01f407e816ca8eb20e445154739a320cc2a38c0871ced517e6fc858708ba517a7fbc47b1fed51be18c83130e620a6c5d8517587fa45d29b0d46f028604c49b0546fa86e1b540a180610202408a0dcc19f1b32359c4e693c504ae09541098cbd0372334a6b3c52d1acd4f1609693c4a8db294c8d4546b825a51a60388ab0a8cf19442c58d00a467335c9195465846608bc2158cbca8c715fc2998539058e1072a30c2271c6a0dd45148344a8bf137c2ac4e438202390aa2ec58f0bcd516e1a4838aa8b304b4a2bc07302c9515621e81a6a8a30184a2885f6a8a70d3c27554518076513e3a285b0a89b01b4199544b9b2e1abc6df4f9f9f3e39f2a24c3350f6d511e0018005287d511630d837b279f03449e754438b7e16342f05441842a093aa1fc9d10de2084c119822f0a0a067aa02c215280950f66078be6a8771094669543997ce0ccc15a87f2a7e7040403f807312fa2b144e38aa10bfe4fcaa1bc9591a7d50b6117823f03c550969d68a4e898b0ff426254159aa208127a3c1311975329621b843b11bf0e2c1c988fb01b23d3a444c8fb0c2710fc293c74310a9050e0a189652821050e87c9415284a329403081430c2611cca0d86f915b62b9456e8bc5132224f4a16847f091622243e88d6f042a)) (q (ReplayFast.packedGroup 6 0xb0c37680a70b82018410b810b0fae2e5c285800b024227040368b7902da27fc93792bb137a25ac5e28f0318be34fc73688f11cd74dfc5959486938327044e24b9780c216242d3861f0b961c9c557860b0ffa465c32549c58bee00f433d818d178d270614c803b06fe45fc2fb42c38a160184085936123d64aec12e83e722da3cba12ec51d02624bda10bc0a70016018410b8c0f1006172c31f87290b4e12f4161852f04ba04c45cb8fbb23c2048489189c51cd61b5c4e0512392c61b1c89151e184ba0b0c00582170b96169c25e80a70c7e47844e1828f2101478610b85cb0582169c053874710061fd431f8729001612f41618c0f0a5e09745cb8fbb00c204040988853138a1064043849306c20e2c0b183f722cb32d453c8dbc972f018408081310fbe0044005806d16f200b401485ed02c626ec64a8eff07262094a0083f684bb085c2e585a7014617dc33d8fbb0586002c25e80a70c8618fc4018c0f0b82018412e870b0e0e0a34a4f849109fe3c540858a7514ee3c0c633893d172e34ac0be9123834a1d0c4814b9780220024030906907fe0aec5cb425d80c2270c0c18189022a00cc200913f0a161f5c12e42c3842e172c2d380a70c8618fc4018c0f00c20b0c051897b1386060c0c481150066100428587d71e2a097612e874699f320cc70542c38016085c2e585a7058612f66cd86a10bed0b0e0308101042e172c2d380a70c7e200c6078011097a271416182c10e8e20cc54b8c7d92de24ea54bc0870a0612346de8a7514f22f1462f8cb5046623ac0b184db025e04ac71042c3814e085c60788030b9618fc25e89c5058625a434f8dc9080634aa161c0a7042e303c40185cb0c7e12f4285800b00c204844e280870202169c3218011092631f44b78dc9050a42cc2f686b5152e09d41618c8c98fb1f5c28581011e2a33e453a812f02562f147818cd704663ee493c4a978bee00f433d818d256a08da4e2c2170b96169c005806116f20aec7dd8a970242271254bc3f3235e1d1c21d8852897b018408085a70016270c4b1828517ee34ac2f6869f097a0fcc15d8121034b1d1c01e8851034912f628f84910ace29e465a8a77127a319c33d8011170a100c0f3816305820124095874723c220cc42e889c876b1b1c386425d906631f210bd4b90dbe448c54b80a70b8252dc008800b0012018412e8d9b0bee16242d380390e4e1e54305864b024e0ed4373827f02b61acc107820719061c54080850308e606a44ab89692976147c53a8a7314ee2f1462f8c9504661fdc8b2882b0f6e0fcc19a84bd26a60ebc1d4841f0fda39bc4c582171b094596a5d8a751e06140c03087d71f6e52fc8b2944984364a5e91b85fe876b1b7c305864b296e01840ae850327021f5c41583b5104e1edc4ab88bd1c5a38ae62688ec9bd338ac53a425da246018412e882b104e0fcc1f089571bd2147c043810119c5097689194b70016097494b8b78a6032a0c4f5529780c2040c28092ba84bb448c0308103014e1704a5b87d70dbe2a5c00885f70b4e1c9c305864b252e056c12e870d2602255a12ec6df0c96056c03081030fae1acc98089571b56097438a53018a02147c61f930114ea01bc5e28f0304663ee48c58e20a52f1b7c305864b001600240ae929728030a3c38a52978dbe182c325812700c2040c4ab8de90a42159c53c8cb51f9e520a891ca97014e1704a5b85b30022002405185f70b12169c01c87270c161b7c325899b252e52249e6912312dd4f3614492dea247182c4cd86df0c96053428e92970a02159453a8a7314f632544158f0300c21f5c4b489570dbe182c325814d07fe05dc304870f22461acca24837aa52f2f9c0bb8714a3db1af4995846910fd2e5e83492fe952f1a8434f80a70bda19eca5b85b300220184415882712de1c2c6f48957172e0fe41f683ff0a02147c2b08a7514e629dc53d8f03192a319c49e8a9720d2448e03080eb01ee060c093814b1dfe1fb43f5871f1cde1bc40d5807500a941a654b87d71f6a2e8c1bd8fb906fe464c19c8777061e1c7c0d881e6972f209c4ab86a11bd225bc415869f014e17a42f6867b0b8252dc0088061172e0f9c1f9851f02061f5c280856714ea29dc781893d17460dec1bf919306721cc4891806f17b2283c5f182ad10b641a2891c6a100c2040c38586df0cf637d25cbc82712de255c6f4870b0dbe19eca5b8b85172e03ac6fac96f1bd2140ca5d8a7514ee29e45e28c67196a08cc0f38163042208ec0d4812704e12e5e4158061172e1c9c305864b024e33e41f0851f1bea391272dc10102c52e5e4e282990582040c3eb8501280215a24e2c03d0e8e110442940a7801652b44e293cd014e1a7c36f8e5b1eba191430587272972169c2f8806d16f2028c01694b7024e01845cb8cf9820633e272dc0a7295a1a8434f867b001601843ef8c0f1006172c39485a70be201b45bc80a3005a124c72d91ed22461b7c008800b001201844b787130d621ad40808647024e05740b189bb137e325463381e7035209cc2878eff127547b624987290cf60044030870b23da0a1429781310e8e34ac41983f70fae4a5c28588f0a3db124c891c51f1c8a29dc53c8c67196a07a40f38cd98a3e0404281819302c63364097812b23d9396e24986df00c2270c4b186c70e8e20cc72d851f1c8a29dc53c8c67127a32d40f481e7113a) (ReplayFast.packedGroup 6 0x38f6014859d001e054467648ab981e22aa070c3f701c20fe40308c0f020238f465a8a792802209a71ecc0f005205a495092db0c1a003a63bc1571d2d03861fb83f900c2038451ac51f1c8a29ec6398a79196a29d45e286fb26ee2ba24d9c275069a45fc2aa40e187ee123c10b83f90052018435089b3104e0404a5d8a79196a038451a8b598b86026c2fa4a358dbe1a84007860d25f6192c0b180df01aa01b42fb8745072103861fb80e1296e085c28183f900c204042478827297629d45e2823714f232d462f86a100521c9c51a85c3001e02fc1a8860f25f61edc0b188bd00fa01c45ac4a359f1601824d9c3f9042e1a8441282c10262172c39487df07ee147c014806102024dd453a8a7314f2317c64a8cb502c60ebc1d8806d00fa17d42e18bf7001e140c05f934885831b8c13f8714842f0fdc1fc802900c2021c246821705821f7c60785cb104a147c4d981010ace31dc5398a7714f21b8c6308cb502c6049c3238e3d0cf61a7c633810102c604ac51a4e3d8d621c3263bc51f152f12342b38a79196a51c24d9c7290a3e1f7c24680870b8618fc00780bf136619ec34f8e4514e629dc53c8c6118ce32d451ac1e903ce27140808c13025e058a4e2c85d0ce2248a4d9c51f091a021c5fb87150ace0404281828f14ea29cc53b8a79178a3184633893d196a08cc11b934b02c62a5c0978c1319ae27b4594821b1f52104c3438c768583085c1fb848d07f200a441389570a3e159c53c8cb50582170c00786df0c1a51c47ca42c187ee12341fc8217104e255c28f856714f232d40438061251a396a070c02900c21c842e086df1eba16c432280e11d0a17c210bc21707f201841fb848d010e0b0407e926f19c6147c455c951104d0b061fc808723c20fda10bc3f900c20fdc2468087181e147c2b38ce314f203f40788cb502d6029e0978cd7010e52c434692c08053018400880a70b82085c0d293870582271401483f907ee0404043848d23c2338c28f8c0e8053029c2e081a5270e271416082171a5620ac4d985cb01d60454014803500661d1c04385f724de22aa4e2c00b00122de41f9885385664bfa160c0a70b8206949c3800b0012366c160885307e64bfa429c00b1b36271401a85f70d4a0b040d293871c7a4dc484083f70b961fd43a38853083228d271ec1a5042e27140058d9b006a17dc33d86ff15ca32b4352938715d2123c2b4850326f9271605385c1034a085c03089b307f20f841f983f7020227142d385cb104e418c71e812702d232d453c94010a3e30fc9ba895ca8032544702894a938b01840d289b307f2040410b83f707e60f84160800b1b3617dc4e2867b0d4a140c574937d8a3e52aa160c0a70b8206940058d9b042e0acc01982c1007626cc2e587270bee0f841fb83810cf61a94574860b0a3e23543db49b3936620aa8f0c0611056209c9c083f32966123434c868d0d02254428f856719c629e40788cb523c205aa8bfc63f0c8645fa95ac48d0ad147860978bd6a0e713e483951d98922159a8bfc27108ce09d2815c27104ea3b1e23381c6971717fc068837895d333a472249c19c6a2a142cf48af933a40521cdc39b0ac920be28e8ae885ef06b40f24055835601d4168813500a9069610b80a70b82069405182f7105e4d8414989c107da2e2c1ff482f915e303c4178826915f22bc69581a50146029c2e0814b1c7a17dc10b8ec709fe19ec1f68ce91e2922be0d280a30296029c2e08e3d0bee0bdc45782169d8f100414081889d47124427f810b1e2a29d453b8a7b178a3c0c49e8c73046608dc37c81910da24dfc3298b2b13e23a743ea87c31092376444e4e9da3163edc10d48af8cf6018408586ab12ba25ac457850b0fae3a7440185cb1e2a1ca47514e9d80c21f5c28586ed0296028c085800b0c96182c39387291d463c541f681851b7a00cc2468e9c9d4729d453d8bc518be31cc736823711e21be49bf8b2b1f5138f62d385cb0e4e1bb4305864a905f085c17b81a50146029c2e08c0f12a2454c35594a70bed0bde0d280a300c2042c10b80a70b82004400482c309fe38f41f683ff05ee3a8c0a58d2304f600d401980310bee4cdc5cf867b0ad21bb453a8a7314ee29ec5e28f0318be32546398233046e1be4108827104ea06a40e181f5105e38c4815894b0fae3b1c478482f8a1e24f4368855526a6407c263889d1146216c48987831c923bfc3e180c7105d448e692821aa0571bb460791ed13353a8e0d28e3d07fe0fb410b8b8b9716529271ec217034a028c05385c10016173c4e08e3d030a00d401985f704023a748318be7181e2e2c4014e3d8c8620aa5cbca7513930a648ec49c1801206240c58643029a00cc5f3906325fd173e0a58ea28587050c20082870b9d069610b82c300c21f5c285800b034a366c090810b014e170400489c10bd200e45cb86ed26c20a5496f42c3834a085c030810b0586209c415895d12ca252c4e4937c858706940058d9b00c2048410b810b0022303c40185cb0b4e17dc33d86a50dfe40ac4e48adb15ca478c4b283fd178a1ff40b6816900e204ac66b89ed1c7a271401e84f3031a0b0a71ec7431c7a2222161c21b045d0696161800b00c2048410b810b2246172c3fa85a722fe2de415d81a4a2ff169c043901524de32d44258adf0e8e1bfc016867b1ef1448e413895d12ca13fc8f542c3842e))) (q (q (ReplayFast.packedGroup 6 0x40b434a878715be2b7464388f9127a2e742f28073104625f4003873515022cbc874893e9edf022c3c586d31cee26fc7318d87163e17842f286891572208c4108735222d3b1e36786011d2d3a8e2f5862c9d2f343c3254e8587de3412735c1bd049d38f611b82330426085471a819d033636147378529076137961f98ef49b8b20046a4c3e117cd349e32e802319a533ee247848d0d4515ee3e4857a999709fc374871098b7316c37e4c8380da17947284c778daa2042523c67f0de928d65a18b5f26ce2262366c8c109ea35247dc46398c9619343078efc87334bfc032832c85071bb4306821f0c9603a43fa835a842f00a48319071146a18e410b860d0731085e366802920c641c451a8639014e018410b8a47091a0a0c08584ff12ba252c2b4869914ea3a8c5e28e6c948f41c499980ad0b9e036c412864a8507085c28080610fae418c246856914ea2f147818c5f11da042c11982831f6e2e8c4638d271d390a0e280848d0ad229d45e28061021639b43eb8c5f11e23c0c4ba8283021639b47354217801a418c030840112ca25ac4ac828111b6061c10b80d7185e3b1c2b94a358052418c838880319da00a42e1800f1006418c74286cda0c61bb2252c5c105f10e66831835d20c6018431c800d181e2094523839923c628d4575447189c61b0a1ccc02920c6303c3fa86ed08e201840538399196a2aac9ad44718d4a25d4238439980c200a483185cb0dda1ca441287f5181e029c0818adf16be1bec37f86d10cf631dc5298ac90d3a25d494c827d094a01b40b686cd07324d5a63bc0610fae195c34588f10a0225aa523c061014e040c01480b3202a26f465a8bed14f22b7c78985f70b12291c588c7d70c3d291e4128c0f15d6259428f8e448c73418c053802900c2003c2e18a47104a2c4431c8cca9623394409181848c73018452386bf0c72418c014800f18ee170c05381031622320c0e0859d146a15ca641c029001e170c2fa867b00c2040c4574b119b36016480a8573196a147c2468de4948f00a4a49800e91b702b42e7428380c2418c085850b042e25ac2468dbd14ea2f147818c5f046623c474e8a47290d085e285810b0d32124c37c8adb15ca2b745e28f031c7624f483e9068814f03848a480e11a5600a403080a7042e25bc83188db05062c4414090109623040493748db81c234ac10b896f20c64dc43fa9081014e00a458886ed08e34a6423846cd8422038c06b8101215a05b47eb823288e309f4238800f0b8607040ab86470d7e15ca238c1510c1a11c2252c6ed04fa26cc2fa81510c6a11c610f86c304ea14d446d4217814e03846958061042e11c407080a71056085c695851f26ea29dc252806d14e6325453a8c5f178a1f7c01480610d42258c4d985f5001a02fc31f864319b2140c036851f00fa01c40808cd717b208cc11b89ed14560634366827f026208541d7931506851b3610892df1906086c13a84c70aa9129610b80e10052129435089b30d9a33661448ffe9367003c6cd8f228d9b038469584a512c6029c415851f042e4dd453c8cb514ea2f1405f86cd01d6036c06a80d702c6140c0978131046608dc371827f0c8e09c413a917f035215549a98cfa8d9b34ac4b180610dbe1834080850302c608cc09381310422191c13f89b301d112960708d2b014e085c0308471a0c628d484d421781c2029c415851f1a5600a41418e4514e6085c53b428380da021c8778185021e003c6c88470842f32543ef80a7091e147c0148c67143a085c14186991c8a29ec63984a5017e003c7288d90850700a42e5872901c234ac3ef80a7091e147c03089630a0630fc53a8bc518be11c405f810f05061b3462a82cf1cbe1efc7378107206d11c6877800f1ca2468210bc5cb0e521f7c053848f0a3e038469580611c8a29d453c8bc5196a085c4b181010a0611c40b180c7046511c60808163025e140c9a582370326336437881e70d0e194a10bc69915d1029e0708d2b005201844b589690a3e418c10b848d0ace29cc53b8a7914f632546338a1d196a31cc23885c3001e02fc0a8882b0fbe3714043816b28ee029a6e2c0bf021e061403684a50d1a1a0436682d1059e304c6f181e08d9b0eac18983351edd129637c81e903ce1b4460982d100920ec2238c0e11a5625ac4b4851f042e12342b38a7b18e63c4c0708d2b12d625a428f821700c2418c2fa85ef1f161d1437684711ca2052c8088179094911c6036848d08e2338a10bc0e11a5625a4831896b0a3e2574030909b042e4a82252c64701ce30b210bc0e11a5625a40309063213625ac4ae80290b86003c41585cb0dda18d439486cc81c300a403083f907ee085c07086a51156147c71e87df0b961fec41287291d2e0b0409884a50b86003c5fb80bf0202140c61f8a7514e629e462f8c95196a0ebc1d88163262a01f473744a58d4a17bc3a08ed5094a371274bce3d104a1fec2e580e1042e1a944558e97109622c46f584a5894a204a74bc0e111560fdc1fc80611c7a172c28f80291d2e4784950cc0d1cb5478639485c30c6a18fc366800e9d2f04c436a93170df601f4572899129391b3605f851f043e04043668503187e396c3618a7514f601f403888bd178a317c6398cd711d608dc37f8b290cae10cc4234e3d81c2085c014882712d2418c71e85c3001e1bb4742c60d1f29396e08085031c4d) (ReplayFast.packedGroup 6 0x3d3c073862e8947259c36588ff12060e3c1c88ef307dd0f1e27b8509149d08a620b8f5b07ba106c365896724960e4c293890280a303e407f80ed020203ac7b783c700a20f6c7f792231a0a0e3c20e803f088a2f640b08af11609058627784fb149d01461e3822900a205845e18dd4878f01441e381610a3a32c20b0c1310202018407f81611ede03ac1f78d05071e0cd4251909519e2253c14884b30afd128e3f4852f075e46ec52143c7820203fc7b780eb07b6128c1e384a30fbe0584028810100c203e407f80ed1e9204b469a880912fa14843948b070aca29cc53c8c61190e248440f87990fb93d267a48ea18a423a827a4c4a31ede03fc1ed80eb1fde341420e8d19101a0ad49cd919a894703ac07f8f6f02020f6c6828b050946143c2a68ea1a7aa1592251c10101d603fc7b78b0507b63fbc02882e5083a049c68c83d106923a8419884a318ea1282750c06d1af23ddc5bc4b0587b634149a48f491e5a17467ad8e4c82c33dbc028810101fe03ac2e8816100c21f1437d8adf190e2b6c62f881f10462ac43ef872d024e04c447883db0a062c146828f5a82c3040403085d10f8a014437d8adf190e2b944c88adb18be03e4076816110461cb447388f1099e08a428482512582293c0218bd88ba3040403080510df62b7c6438ae513221ff456d8c5f01f203b47508131236205ac2e8881f0fd2445c3f187e717b2262c0218b5304a208a49b8c8c711d91746075810101da03fc07c806100a23a8409886fb15ca1ff40b593710ba2445c5ec8c031a1e2d9e3008b668ba301843dc93710df62b646308ae521da174438f87710e9a180474b94290dd54dc603086fb15b2318456f8c8715ca1f7c876881f0f72174438f87710e9a1804a1493678c5a4be62d190fc8ba328b437880450ba13a8608080510df62b946568f6f01fe4be42818c3f1c5a15a4287847310220f6c9a48ea0a5f304047b780ff01d64be49b38bd12692370a9b3c3db26ce0a44682936b9eb615f29b3c3db1a0a4d247ad83d1069235e47a452f99ede03fc08080eb07b60f1e1e38fef17a10f1e1ed8d051eb64d241e3838ea24b1ee497c43c787b60f1c1a4936705664494007536787b60caa9a4c3db05ce488a582c3db16094b0612a845104a145163cb9144a5432d4c6c28427283223ac3cb88c6a4bf0f6c6824f6f80a2040403080f901fe03b4075925f25323dbc37d8ae515be1ff46318c8725824ccc9a4946b12fa1bc450490e90fc21f9438f50e980c24ccc874808b264143a62a083dd02d6049c6fe82cd26ae1e244aa92a121d14d5e18c831708460aba9a4d11726d639da999c77f0f8a208a992c9550a820f742bf50e99cee43a2960c6fb15ca32b42818c3f0ad214642898481149e36145ec93c528d14a8614894711f8d48462408568a343468433e86fd15be321c47c9211104546862df86fb15be321c47c91a0a533040407590e4a4bf0144080806101f203b407587df1ede43928f2d3251011466e0288ab09edf1bec8768adf0ee61dfc643881f0f721c7ca3586f09db325248cd4d3582622042679c84b116117464c889a123620eb43ce834280a3040403080f901fe03b407586d30daa01443ef8c7721fa04c439485d1264a1e2c0458f6f02d60e344dd89bf192a28741d883170632111c2918423055e28346c245d18daa43f42e88b278b4618b430291e48ba301843ef85d10ba71a543c38d5c8ba31b5487e8c770ba233cc28189490d923d122e8c2b507de436425a895506660a4419581ff1db1014636a86d30202018407c80ff01da03ac76385d30d121a5434b8e35141a4f1466b80731a6a17441c68d7300a20fbc6828cf1164d0146080806101da03fc07c80eb1d8e174c36986891c6a335c01f8a0d278a01cc69a85d1071a35cc81b8c031376347c0288cf30a3a08a41274d7382d626fc7318a1d163e0c5c18c882308461cdc1574d3581d6040407f8ec701da03e436985d30d1238d466b807315721a5c34a86d500c234d43c58f6f1ae643a269accd700e600fc9e28061206e300c69a89bf1cc6445c6c38b1f0efa46862f08735104540de1ed92229a6b01cc6018e63163e208440f90e10f3a34bc287851d07de46822e9c0eb020203fc76386d50da6018407c80ed1a6a022c039816112fa001c3788bd9160e284c54586530dfe2b9456f89a1190e174c81b92990efa1dc438f925f222e207c3ce83ad075e113c170525f81160f6c92f529980c21bfc56f88f9190e177441188210b221e5c88b87dd2532140c679529987b61b542a091a08ba7174c2df8755104134d607581011d8e018407c80ed253234d21c6c75d00a60e3294cc6d30dfe32ec56f812d190e001c54585bf0eaa1dc441051e18e722e428d0c6d5234134d6075810101fe03e469a51a1a1b20a445934d359d8e1b4c0308d35234217942ef87870f16197437f8cbb15ca09240988e3b03c641a61ed84b920d146866c3914995ba1bfa874c54107ba2c9a69ace35150a4f1469a4d738da603e40768cf309de13ec1148d730d1242b698f86fea1030f6c834d027244535ce71a8ab9278a335c52780730a3206dc6b94cf38da633cc37f86891c6a2ae49e28cd700e605ac66089bd196a14642898245178a29e45278231084a15a2679cadb15ca2f143fe8cad0aca15a428c8513049a09140b5823100e61094679503780c2)) (q (ReplayFast.packedGroup 6 0x3148338a7d1dc1398620f872910aa1dec41e848b0d26228c5a38b43195a321c8ec881b0f8a2c2636588e392ce240a0eac131018a1fa43a88e6883a711543f489c513aa284c0de8b0902c6021c0ea81cd03a60b843a8875b123a228445e8b3d168e2d0c5e28cad190e476440d822d11c6259c8d14b098fd226fc65a8e63143a24f453c8b1f23b23984170808709261e2418d881b0e6e2b8c5f1871f16122ae46b787dd0d264752730c7510eb6398448e86cb12ce43d28cdc937032a1fa4297813100a205a44dd8e631a3e325458f83af0762208440f876f0f121dec3dd87cf14ce1c7c5099441000a0334a8082e09dc315942b3920d099610845274dcf96421ff47704937926e2c843fe81311dc124de8cd81950fd214bc09895151b9e01440b489bd13762fb468f8c95075e0ec449b95112a12093aa88d5192a0d542629781310fd201440b489bb192a0ebc26b83b12a2a373c49b8751137a2fb40ca95092a2254663ce87a90c35544657182df15421f3c2ff861aaa131f1c397861eaa0f1d440d581ad17b246dca79c77f17c524dea8494f31f121b2c3f481310a5e01440b489bb192a0ec41d7895f2a0e08a449b811b2a22180438054f3aa2a1fa4098852f1f1254248cd805102d226ec64a83b1075e26fc6338c611a3e373c0ca833b29e61b2c3a8895f0d9e1b5ca8880890efa43843868be31c6a19ec5ec8193009e078a6e7c7e90a5e04c46e79517875e290ca52ce631dc301440b44dcf800a54548cd87e90a5e04c406680c51dc229e4501824f294a159c0e98dcf02c552968cd8131019a14bc0628ee11406093c0d680c5067e0014a8a95091f121fa42978131017a05a436789bb192a0ec43a895170efa1e2c53394a4aa2f1b1c85d55158fd22082862c1932189544e6dc85e514ce2a2c2df55118d96257ca87c69f20b53bf631485ef01b63bf2a86ca6715fe1e4aa85c69f1b82170c2fa85ef0dbe37343118646aa1339548cd550188aa093aa20c3b1075e1bc416f804f09ae093a72ac7e9103e1f34410872b032a14bc098805102d226f44dd8bc51a3e32541d783b10ea2510405e8c09019a1b5c12784551ca9466e3f4813100a205a47318b1f23362e4c7c4895f026214bc3f4805102d226ec64a83af0762541c14586a32a01541e0b48e63163e32d453c8cc90ace208440f84ef09f611243a8872b0f3a2ec28cdc52f02621fa402881691cc62c7c65a8a791f121a8c8cd895f0d96541c66485671e8a11cca7188feaa0f3e2482e519b9c5a25b414584b70b0e466c410881f0f161f341f7550592be416aa81c051032a1fa4297813109fe3ae453a8a7314f23c0c64a8cb5075e0ec40b1833b06720114048857b1cdd54067c493f6a9ff163430a54fd8f9a140489b8eb8a9f3207c7328166a9ef207c9fc861e9b9f26ec65a8c9514f20ec42b385650ea21124183842109de373c1704a0590ba28120cac7e90a5e04c400989bb137e398c68f8c95163e0ebc1d894f70dae53e4127881f0f3a0652a7dc19b045d065622a8c67000220843a8872b1316299c4eb8e35142606f4170807b032a0c1c18181e90caa01444c054f9a9ee1b5c3f481310a5e004c4dd8c9507620ebc7318b1f137a2f1400184d71042207c3a8872b0f3a2b8c4c58a271c6a0d0c07c819b06d608da898c7a9068644c42ff54f78fd204c42978013137632541d883af1cc62c7c6308d1f000653ce12a84d71242208440f94f30f4e1cac4c58ae316a6289c46287cd0685004e0988169002639da05ec0c5019a02f40b454f5963e207aa79c7510eb6208449194f198c22c527c4c6d50fd214bc09890eb262e43b45728ad90ffa26444d08c6102d23e2412b83b11246004c061804306121d4422b91b6a9df257c33354ed90461f1c88b54eb83c207a43498e369ce31244044869b1ce153a643f8946a9cf10fc42a54e598c60c5aa71d4e3119e1c9aa71c8d317815386894841ca9bf1e746bd54dd901a0ad4a6a54db8a0630fc99985690a2614644c584811b0953663708a16a9af120c2b454d587b60e4aa69c47702c1489e0938131101e0f6c5d38def244e0cc2a68cc3f226f31bc40f49ab92a61b1489b409192fa26ac04854cf856a1c9aa66c5130a323612a65c6cb1a8553260e4820aa98f208441187c5222d531634786831571530e3c38fe8a98311fc2458a4ea97f078c8be81ab1c7152f60d5825686831c7c5168340a96b216445a42df875e0ec41a18a2715c60b7c56254b3945a194a502c6d7035e248c5028256a9632db4a57cc87103d529e0378cd69c6746247195441903e1ee4571871f144e1bc4098806f035605ac69789bb0686347ca2054a594260b82a4ec7b9103d411e145904695e30b3419442298d96259c5788228a91306aca41c19103c151ae2d2862aa8d3355c5af54298d8a18c2a00c28b0d424df29eac7b90fc2206a9cdcb6912410bfe50e893d06320bfc44d537d8dbe2f0a9bbcab91acd4dd615792eb94221c7a960cc551571488e6c385e10bca19542d04051820201448ddc0eb1c21466e34f896d25d53dde1ee834718593dbe5328e6f14124d5a293c7b91af5128e35186c50e2108a6114852709453d2636290ba9de705ac658ce6510452f0e362870e960f0ea41d887a306852c1603087e912b64172293c6cb12ce240c47f84e7083a10fc1c9852707b92bc647f84a30a4f) (q (ReplayFast.packedGroup 6 0x5a465a8a7905b606547bd8c7d036e01cc03f813100c201440b489bb1a3e14bc04489bd178a2fb465a8a7906d609541098cd7139a095c781823708aa19440dd81b91cfa43c498c855f180e36dc833445580a206540308c7d026205a44de8bc5046e26ec68f852f04aa084c5f68073011201fc4ed8e0d033a187c30b879b27e50dae03086d705b608cc1098e0d0de2187c30b8aa729490b6e8238e2d09fe07464b18c06836f065463e852f026201447bd816b137a26ec4df8bc51a3e32546c381b7042a46c412786d703a208cc277904683a3085403081ab234608fc71a8a8f05b634040e8822d09de398216dc58d182230243f5926c847f064c11741b7826214bc0ca806118fa05ac4dd8d1f137e361c64a89bd17da2f147bd805124ee06dc1b586d7047e093c0d581ad2346293a11fc6d70d9e01842978213047e539c52784550b1a383416d8999076216e43f58be288ab0184546861e86d7095412b8213035a06bca738a4e836f06547bd9277026214bc0308c7d02d626ec68f89bf1b0e32544de8bed178a0144735836b04aa095c10981bb036e1154a738c1107620ea451587eb0fda0d0c5f191418faa187a1b5c0611b0e39ac29786cf0dae450411f8455046608bc1d48d270c3e185c1b5928781a244c28a0c0611b0e39ac297824f0426450430d861f0b16383471a82db15460ec43f585fea283018410994e714562a347068d2705b608dc1d4836b160d2a3603086170f3617e42ff8aa1151a0b6c1d889990fbe4502546ca57151a361c5628d01250e1a3c11b898112d20dc460354e7954a2ae42c5861f0c2e52963cd85fe9cd714bc5278d6f1b0a2a944ec8a151452529436b8ab90b16187c30b879b0bfe00141098e6aa94b14bc12a8257042652941d88b070fd61fb42ff871f297f16343ea8618a94b013c17081bd0cd236e293bc52f032a3dec098816b196a29e498c9277180d4c664b4896f090a159a93bc1951ef604c40b58cb514f214bc93b8d2b29420ff293bd2f712dd4756153843124ed411e4b783fd208d46de24184f90abd468e5488ab90d22519a3c7ca6715fe1e3a8cdcbd914552cee4b48b3aa23f0a2c87ac6df170142e660980150121408e3eb88ec9f1314141bf4c7d80a204c40b48cb514f206547bd8c7d014e301c7308e2d12c531f663e813100a205a44dd8cb514f232544de8bed1ef6065489f8f88a033196c32a88989f1325bc36b80610a5e3984a5c91510b960ebc1d8872906720cec1698e6f17c62a9455c85ff0b2e185a63ec1310a5e01440b489bb1a3e318464a89bd1e0626fc0ca8f7b00c2095412b91b104263e244b7902318fa39848a88db5075e0ec4491833b05a619dc85c901910e21f5441650b99b6a0ec4491804f05a64a4480c87d51cde376403e819b0b2e260263ec1951ef63e2463e5023832a3dec7c4896f12763e24098805102d226ec68f91b118c232547bd81950a1614144b7852f1cc245446da83af124235bc19d8b5711893e26098805102d226ec68f91b10a5e095c65a8a7918c232547bd81951c5a33242b3896309f6112c8a88d6f075e24845ab87a711893dee02881311dc31b548114e6192de373e1fe8d2a9677301c0708d2a947f1f2c30d4a0590ba1b5c49148e38f8e1c7a1b6c85f0892228216ec67b0bc9074e3c38820832b14bc09887e9032a545a0cbc77b0f92206a0cad19b126e3e240cb82dd0f0e1e2457a81951cee398c58f81d51f121fa4a81913915a9065649b82dd0f0e466c7c481970d421e2457a81d3032a1fa42978131012201141d88c9514e6075436f86c50e1e4d0c14542dd8fd204c46e78820832f074c49b81950fd2238c19b833b147e065c16e8087092639bc95587c9143a2c6440d4197826214bc3f48937140a06543b7877b2a0e2f8c38f8bd900de0b6c6b7819713c232d453e4197891607840cb8ab885bb04c416e806f06da2c843fe8a7c86db28fc16e82db009e24dc3f4806f11c60cdc098852f140a074c0ca881b06da058c4dd89bf1a3e319c730824e85bb28fc471833b066e04c429787e9126e074c0ca8bd929820b743788bd9140a46dc5f1885f0f92206c3298b190d26241a16eca3f11c60cec19b919b126e3e243f487190eb62cec3e682dd1036321c5a14b3ba9822d543f4852f167639a66308e55918a247259dc6cb14e62cec8ec88a112ce19ec82d4a3f91c60cec19b81d3126e06543f4852f02620ec45218c951482398c58a8b6d147e206c3e6836d0f92058c0378bd916aa2f8c462885b123928fe3f481310a5e0ec451f8937140a06543c3876f0ef6299c5f18a8b17b201bc0d585bb1331238e09894a511c62c7c72a4e61a18a53aca5f94c10d262ae253ec05102c5238e098852f126e01444718a7d23b1238e3f489372336014488e8f890d96074c19a8967045223fc6e088bd007e238c098852f0fd224dc502819502c626ec4df8c9518c2319c1d8891d18261d6c22b94eb092646da471c6cb11c6021c85283ef216a539c1c541d38fd214bc09880c503a60ec42c8ca431cc605a20e9c0c50262074c7bd433d80da447a16ed4c117c60b743ad8a4f1072226a0eac5c31b8238420e9c0c5067a033419f8339000a02fc8cd8937032a3e243f4852f0262347c630824f138a11540e9931914a60754533877b1cc206f44eb89d9142a0b841518e69217216242c884bc9cd3) (ReplayFast.packedGroup 6 0x7dc2598cf10a7a32d47318adf163e2cc42bf8323131a232c33387cd180926368b18c5910ea21dc17d800900ca069c789820a8a7b3e6c40886eb131907de25983ef03ee2554a8481311f3626ec64a8eed200e0b344aa83ef09660ac42bf850f0a7a0ea2a8fc009001a047a776c3ef09663bb44aa9006aa1325542598b3083ef0fbc11c828b096606ec36a86fb15ca1ff4a8f81f7204e3d6c8248727056a4c1ca84833306921af435c80b1185a172406a8646aa3f06eca8f8f5b1aa20fbc2598f4d071600cc8d28d5101aa34e4102551f83763b6a913c96107c6518a824d227174e4122a84c3e30966409c15a930706560d2468c841d185a035c27541f787c612cc1588fdb06661c9c0fb82f2a89b049c1e74e6b8f9a142c26a87e7103d13164aa8dea847339ac09881b7289a131411c8f9b196a398c56f8b1f0dd606dc7899508a0cb232c5e98875114a23f43589064aa3b546c0e4550989665424a8c551b80ce017c327551992aa0b1c7d75509a6c225543e6881f0fbe37ac651887718f61104678898d8cce36fa11cce6b036e13144aa8131289a12cc3518f9b137a2f14a8487110d8e263411c55099cd606dc3704ad58dc21c52262ce6b036e2b5426249cf939e067a56ace6b026206dca268f9b1cc62c7ca848ad4aa2f1b1c6cb53d98d8e4f6256ad5172272208440f87870f9e2b52a8bc95b160a1f3c37088230f0e54463508714aa1339ac09881b7289a4d84a81cf9b196a398c56f8b1f294a4b64a80d0df1c6a2ae4a5c87c9222e53ae4c594bf8ede2082a5cc823103e1dec88b54a58cfe1b4c37e54678a161bfc44888f0a89b05a465a8adf211e256c86c83ef096615f467882b10dfe510e77483329cd739ac25983e322614fce3ef83d09cd712cc7358c091af20d241f18ebb1eb54dae3c38a9117b2163c2f091210d0616fa98cd36112dd39ae7359361208d4c5e4b685869cd739ac51b8e6307c612cc0b6806d22630cc48138d1922624daa735c3e3096639ac2a0857ca5bf2f1411b4e6b87c612cc2be83e3096614e47ad8e6b0f9a3f744b389610daa45049364db797b236dc62d52778fca2e92936d027226145060368ee9136139ae7ad853907c612cc7358fdd12c2409c898806d01621e1c6585131866610f49014e6b87c612cc285837f053251341f184b3160639ac828c0b1066532c6658816c9cd705b47318b1f2146161a6f0c3e30af936de3f28be29b671f845f14db18b66191a689c7cd104534066588166993f03f403e816698fb25bc2c84c0987ba15f2546ce65103d276e045806d02062e14145861f0b1217cc4ccc5c325be26360c6850b046d260641193b3276e21f63b98be285471e246628e4483af040c0eb906312d2258c4b7848f0a021f5c290855f19c633249008a7500fa01c40948f0312fa0dfc540829f05451e6e45f891c8cd316348a0459187d634aa22ac29d0b1e2602151c4ff18be2fb43eb861f11e2097632d859e83af06ec95e41bd87d62f9a0ddc1310a5e065463e81b7011605ac98b89bb192a06f40dd81d708aa09741518db488ab0a8c6d8425d832a31f40db808b262e075c098852f037a06ec12e8339054634ba19fd2730bfd09760ca8c7d036e022c98b81d704ba0a8e3ef94b884bb14bc0988c7d036e022c0ca806102d626ec68f9317037a06ec08189bf1b0e32544de8bed178a34bc1d8833b05a20b4c948825d297e08645f1425d97da2f142ff82191542293c5f18ac50b1a066401341d7826214bc0ca8c7d036e022c98b81bd04ba06ea0dec96910fa25ba0ddcc7d036e022c0ca8061026205ac65a8a79137e361c4dd8c951a3e26f45f68bc5262e14bc0eb8051043228ac0dd81bd000a344c1688b070996135c11941bb8a5e1b5c12b91b103760cfa0dec52f00c2086451582a305b606f410a833f949e0cfc49d836b8902157a19fc4fb078e419a0dec24f037a37844ea94fb000d0b6e20982cf160d0a8e29782190006084c12a824f0d9e0a8c16d8a531bc22a2c6da8d010fd61fb42c68be285b7162ca3385e70c2e2a2c3bc87850bf6299a151c67b0e2a0a2c119822f09f6269210cca9104320a8ca738ab90426519c152c659045d0a8e36b825504ae084c33486751319086600294e70dae41420ebcc7d036e022c0ca8061026205ac4df8d8718ce02f436b81d723462ae40d586910326078a0ebc2a3017a1b5c0ca8c7d036e022c030813102d626fc6c38a1d1376325468f89bd17da14bc10c8d2f07620b441698c1103ae1e743d4861483af28ac5f1834305b61e1415284d70bce0c6c0eb824e854702f436b8c7d036e022c0ca8061026205ac4df8d87143a26ec64a852f000a468c10c8d2f0762302419f82d317c61e141518db5149d0a8e24382a3063508660ca8c7d036e022c030813102d626fc6c3852f0fd61fb45f18a970b1a286464f40bd98fa06dc045819500c204c40b589bf1b0e28744dd8d1f0a5e095412b81ad035606bc05e87eb0fda0dac16d82192346293c5f18487054636ca1b5c1af0356361c04580fd0b1e468c5f18785054a309c4c042db97b21bc45f18a930f0a510a05ec52f026231f40db808b032a01840b589bb1a3e26fc6c389bd17da34bc05e82550372135c12b81af0356468c6088a2b06861e7402886188373135c89840bd826202f40788591075d06de63e81b70112065409880511ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x540c2708277083a5074a94c03926131e1c4108b210ffa32b4984552589f64772984d2210e262534a92851f090a15948ee9308aa4f31bc410449d8dc6022c04484a10966107424e81270c7a4efc13f822104e6143c27186c30d8e1b14281810119914efe23981f50dce1b1c362850302024efa24ec6e3011209fc27081f503da540c044808b096612e43ef86e304fe01b4103952704ea152424e84b9096611cc2818dbd14ea3c0c37382c10d8a25cc08085cb0ff620941cc8299056a1f5c1bf552788e61b8c108849d0a0615a453a8bc50dce1b140808232893b11cc13f849d2a4b25344b1851f0f0e548e4108c6f0acd540e371808904fe056ca81854b04ee09d40e1950984421072190c20506420f62a81c15b0dc6022413f808b00da12b4a818c1904e209dc106818d0422143c29f86bf043e542428193d6aa071b8c0ad808900da022c0e09525095a548c00782b72a06191aa91c08900da022c13f86e303825494256815b00e601fc05f821f000e09d44da850f0a7e04eca9192f70561548ea8195230c9d549604481c1011612b40ad86e304fe01b430686bf001e09d415b95030c9a548e1e583bd065147ce107820d034247caa84c4ad02b61b8c13f9509034207bc21e800f04ee0b9c19483bd0c955426256815b1832070400782b708862144404864f2a0717245d3832ea9d311e493152779e7203ec66b4f3982d205b40208f38a38b13fc81687e50fc22b9456f8cad190e4714a64898a83f32b9456f87fd190e4ecc91794c917c603fc0fc522f8fca52fa445c9910ffa04b40b5804304ad07e60fc888b02d205b40db80410252435e03e8bd891171b540dd8521245e222c56d8ae515be2b6478187fd195a321c6308169241a15949d9812909da13e46c28d6f14524f141a2801706f21f2486b871f24e71f94410488b8a421b5474794a50d1649cc64393b324ee159c5398c611572222c49187e517c653263e4946b8ef6208a445d3b3111637643e48822a4ef49cc64393b3112e208c41087c924ed49ce2908a79241a159427684f914a148be290816d19c6389c65a8479090a13b456f8a4f1d1e5294886c68b157107e636a81bb221a394c0fc8ae50a4232b48ec5041914222743bd904098fb4d8463e51cb825a01bc0b24db787c64b2c00780d5071d132e15882b51eb636da0fcc1f921d6132a8a0c16902da01ec9e244cb87c61504265904b92aa49a2265c1b703f245042654c2182a618dca35800e902f1e1c0448cb08997132c25a8bd12096394c29b88cd129e1b3c61044cb83fe412c747867b244d08e625a81fe83f32b943fe8169025a04a40db816d00f62f645078ac5144e1bc40938ad918c22b7c6438adb1e0607e43e687bd0f921f3c38f823910421f7c3f28b8284730f8c40b876f0e9a12d44b081ff0afe1b54287892283f3207c411874b03f21c6c398837f06f2132c1a241f98e3e1e8c0fbc37906f610a415641b784720a2c9b081f7036e088c0fc87cd0a16450456d8ae5178a3c0c62f87fd046608dc1bf918902d2084c2178021025a32f28a0c50b16061f3437d94a50dfe1a2c71a904902d24f1412180170466438e5fe837ea0931f344de8e6318be2c7ca33882284473e6c65a8e6315be2c7ca5286ff0d162ae4a5c87c50f72445ca5f8be283f3088c1f784b303f2088c1f7945aa05f3ec42ff859924e53bb637594e884470fbc11c828b03ee12cc111902f205a2b943fe904884470ad411c828b036e07dc9b0872705660fbc2599027001e35441588f5b056a0fbc2bf8971225603547a641f99af20cca0dbc1f904720a2c0fb84b3036e07fc36a90eb22822b943fe8169024e088c17982b1056a36de40482e485e70fbc199422387de3a7c7ad41ff929e2cc20dbc1f907de08e414581f7096606dc7cd894f196a15fc56f8cf1205a0ac482841f984720a2c9b081f703f2540c1f141f984720a2c9b081f7096607fc56d8ae515be2b645e28f0317da1ff46438c611f3605b40b481f9204e01b4094812d06620ccc68c822305321b540968129276650141798eed0f92438c3c3807f1b6d438e3e494050daa049c0488011002a003c7af8237045e1814282824121ae316c3ef864b0d5e3b2286bc8170ede248c832c71f10be35ba776c823103e0de43bd874b0a7b0d14262ca2d0e3d0bce3e7861f104600643c3809084471a5411180910f9e006430f41ff84720a2c0ff86fa84473ba434a867b18825154a6441ff83ee08e414581ff0d164d84a5284b30daa07e48718e63163e54020ffc2390dfe0a2a0fcc4b31f36438a0fbc23905164d8425981f703f206ec1f181ff0daa1f34581850b0df601b456d89c9066507fe0fc81bb07c607dc11c84b312c229c42bf8f5b109a22cc8e5922f21ad07e60fb823905164d8425989550a7a3bb44658b311f3626f478181ff109a23f435784c503f21a9417990fd20c907fe4658955096633c4a2595091af207fc6518deb10ea21dc425841d0e4e088ca90c7af09d5512e465944aaa13232ca84909918b21ad436488770f9e10742758335065e0a641bc55099196458e35788fe9ddb255411c828b26c207dc2598b31180b3e6c4de8e63178a3c0c62f8b1f1cd514f64aa84b3166214f44aa81f704720a2c9b08f9b137a398c5e28f0318be2c7c6028e6b1a39301645e88cb0f9a263628588ec8a7b255411c828b26c2) (ReplayFast.packedGroup 6 0x1fa436a8961096e0a1c33d86f515be321ca9f8bcb06620ccc89c8bcb056643bc0c0810f001e51540328c18aa7f1e2c410553d8f16316aa9dc987021e3cc2936c417179649b29ffc417083212dc143909712c24ffaa9cc68515713f361bf8fcd0c3d3cce2808f32a9c322eca7051bf861a108c8df546f821651bc11b89f9178a2aac5fd8c8714ea187c30d837f06f6207c41185650ad21cf43d4842309a21d2c28c8bb0a8df042ca3784130a32159453a8a79178a3c0c5f68c8704660dfc1bd861f0c36207c10987a30e7a4f3ca9bc5ff154a445aa37c10b28de2abc5f689fd14722c5ca02837f06f6207c411842f0f461cc43a58bb0a8df042c30f861b0cba008ca3785650ad2144c2128d6f254e1234a9a837f1e062c5c40f88230f421cbc3a5871ea8df29d453b8a79178a3c0c50e8c87280a0dfc1bd88232a6a1ea4181830f0ee60c34a375535804610bc39e91beaa6732b4557553187ce3beaa96c4b516612fce5f9823713f22f145558adb0c3e195437b4bf38cb219745f9550399323112a0ec475277f145c2af419d846e08cc10d83d313d6067452b524194ea2b6c2b486ff08e64902979c64b024e3bfc3f187e7222e1c7c5528d6f0bfe0b3c979530f929223ea984d2411a7949268708d849ad702247d68d6b0bc9475623b8d84a2bf02342b38a7705e6319c6c381e70cea1792776c349022630b26abc28127dd329e14d8ca699530b3c23d8ca91fed329e243916f194e0c6a39fcc5d104519ae46685370cd511c64a4924885e71e2c046869714ee29e46338a1d1b0e321c0f3831b06322084411804f0e6e1e5ca8942e99aa61bf2103c2b105e507ee044827f011601b40fd8211040e12cc646952d04421ad435f841d0386083460c86a3031a069c01c80310f0e18ac08082e90f96208c58b8bc5261e08d2174c9670b01099e21191d4840f07ec23895030dc6022413f806d040e1cfc13386c72612088420e81c3283a3062133c5030112540c23881fb0e7e1b8c13f82e90d8a180438986e70c961914351815704ce17244b986c10ece251a174c21101121f2c08082e904661a8c4fc87871aad1cfe371827f00c2270c35f81010a064bec5d5873f12ad0ba613f86b50e1d081e0fd808901161284a8441fbaa061b8c044827f011601cc03f81fb040e11cc25984b90f0e0ba4776812704ea143c2a785670fd2549a7c9cc8710413bb6044808b277e12ca103c207011209fc036915f041d081ea8181fb08e21b8c044827f011601cc03f806d0d461e1c17481c3038207d420e8f9304ea049c83882072a563bb43f48821162e3c0c5f68a3f0c8a17243b58331065e0fbc14c80ff23bb142c3e6837e947f17e43008101147d3bb64ad88d91b55081e10388d9128e3bb43b48331065e102415942078a3e081a7c9c7870dc6143c2a78c8d09c61fa44108b210ffa32b461f856524421b1c27d86c323ba1802174c27304e2143c2a78c8d024e081e3f4882116421ff465681690aca488407682e883f70224045952d08e207ec1038f930d4554b613f896f096632348e6c3fd0b093e4e03086e3011209fc4e181012a0601cc03f8503239a2abc7c981271992143c28f89570e261acc6d54f9384e209d4326864b0382143c2e485f919921d2430d812b0de21f42103c0610202540c371808904fe01cc03f806d040e083c6e482c1038211cc4b194bb277e29d4093812b25f62fb432686f10bf2172430d87490fa107ee03081010dc6022413f808b22be12cc0f681fb04e609c4160850f024e3e4c4b15529820205a28afc0892a061b8c13f915f13861b1c984941da0ce1c4c4a681a70fd254a28afc0890dc609fc8af81ef034e09cc13880390062143c64681270a0633240809428a2bf01b404484710dc609fc045820d0382069c01b870f0d6219148af85c8a61f142c2d5c3ef0af9127696f8a7488e301b4044808b093a16aca8186e304fe11c410882210d6a1afc20e81c3183208340c681a70d46002401c8037006238c4987862b0202191c38981270fbe50744b791350f0e20841ca8b170f5e2f141c8850b0469507628182311fae05a2238c06d0112022c24e85ab2a061b8c13f8471041a09cc13886a30a1e153c64681270a065074664871302021b12238c06d0112127413f8471041e069c045808904fe01b410780370382070ca81930f05f60cba987c765065d11c60368089093a070471881c3083a022c2d595030dc61a8c23886c50d621acc382864720e209a4441930f05f654b42e5952f85760cbaa96d52107294c3e08087df011601b43b287fb065e1e1c3e5829905662084285930e9c631d8c2e4447181121a8c0e1841d038201b4045849d0b56540c371827f08e2003ca9686c30c7a1c4c71882750a6a25cc2e587fb104a0aec1cc552d811209fc37186a30fbe540c045806d0f5a138c46c8275024e1c4ca0e896f0afa1e1c1ca83ef10421d9407f850b0f9a2c5c4e4832ea83b147c4b992f7104a46ba238c1510c1a11c413a45ab81121274371827f0d8e50740e1841d261216aca95c9671b454c266f9895f0e2116ae044941d0386107413f86e313861b1c3ef95030442234c98486c30c02182c31e85ab1c621c841ca541d811209fc371806d093a270c36387df2a06306410686a320ce5074a949070a83b0224833806d04fe127410686a318321b8c4e186c70fbe)) (q (ReplayFast.packedGroup 6 0x5574aa380eb220a046404b85f10bea16242d186ab10123174404852f007e2374500928504a621ac0f28c6724e921ae109852f044e064c60986f92a922b94435845aa50b347ca154a01807e2802855c77317492376404803f0fbe2374500c1af1402280e5e28adb0df128068c093ea91bb14bc01f80611406094c50087cd11b9280e23d84870426085471c92910102063c01390aa940311ec2438a031402321c5208c6710360c4418381e3250a0eac0c781352425557633d85f5012e4414aa34fc38ee63f0aaadc6012aba556c32485c3220a18baaaec6af2622556e87780a3022e16942f886410c6e3a5aaacc95519e236faaabc7e30fce2ec2aaac57b21fe065a655c1ab1955552637c8adb15ca2f1471d823320fa552281fc105207d554e14e810521c641f2aa8c253044e0792aa6cab9222d55261098e391c6e06440f2540789fe142c4a78902a55329041d5527d9ade2d5a62ec293080a062246ec96111fd2156a038d430c02501caa680ad01d6441408881190b863d7486a86470fbe1b3c37686b90dd645342f88ecd0b12168c40488552aa2018427f913f12f249f453a83a111fd215603087df0f1221543de8c5d10352156030878924fa0a1c526954911fe15dc480883311ba21545598c19083e06a429786f915b62b6456e8bc518c24d4ca02892325523612aa4c7cd0a165522aa8c3fb149949f6297806109fe44fc4bc8a7514e623fc5e28c5f18c2408493e554f8c5a18d42f95407aa9a180435786b50c96191c2e191050c5a16942d1800f1012501c074554d815a43bc2d285f121de169408b954b8c6e18b28c1c50b162e2c7c62f8c732312408437c918317c5552629786d50fd250c437c55478c0243268648d42a80f18b42d180611d2e191c87e87af0ec60e529fbcc19240611ac1945245a48a1bfa887c3df029a06025a0c7cb0da6027c5e580ad130e43bc6228b21163e32b463986ff0d12194c5a0850f0a3a0f7c1a48c7704092d062b393f70ac91cae36790fd17a504de88786d508de148409b87cb0f761f1c39590eb19ce1f945728ad913161c7c6568c6116a6298c2b29317084213bc24c844d118a247a09bd547029a443c2379503026e501c69c954d1682441209bc6d50a421e2c64c90eb19ce1f843f28ae515be04dc6318cad11f24c5c549871f0e6e1cd48d0831700a61782a81c4b907ca2f2c5f590272209456e3b88be28b3b31142e1859ca21f551c237814d0daa55248878c7b0fbe540c8ad954d07be042caa5554da80e180432586af175d443eaa4846f2a8e03ac2908c7b0fbe552c8828119221e13fc3c58cc50ac9552e63d87e50fc214848758adb15ca2b7c5f68cad190e187c98b88230e5e1c7aaa4c46f2a8e148425c83e517962fac8758ae5195a159427f91a5821e04548d24b9787ca03ac882811905ce13fc1948b970ac9551e3f48c7b2a7a11baaa0c3f1186304640c28c3121dd54f63f4872aa8470fc40c2472b8daa148487590ed19ce2b9456c953d0e5632b4630844b0aca248c49084ef09f6508aa9ec6d50a422b9456f8ad9132232b46438c6104a615942b388211246248426d84210e561134a11c74d0f322ec298bd24d0ace50bc2779316a80f453499b85c10b461c9a9ffc2d3059e21c29fbc4f109fa4c5a7bec475059e159c7be8314a6831e54393526d903e208499987b924d94c5e23a8d6ea4db1dcc38f4fdf8ca61a2437a4f37826a0b4469b446f82860fa4200846f12aa1fa41fa89610f9a25b463dc6d5193515660758127030511be0a1840107ea11bc3e685590286100463d86d507f60fa423783f50f9a1f3c7ef87e921da1e2c0568f37058e44b662081a69ffb1b543f4953c9fbf1fa429786a30d4a1b2436a878b10422c546308ffd27d531ee0a1840107ea11bc3e687cf096e0a1ca11446f896e0a1c2378c7b1196160468e8cf098f73f7c0a184010cf631ec1f486d50fd20ba26d4c41310d636a27efc143080212dc1438c7b08de0fa4a8c86d50fd2207c58a8c611fbe4ac27cbc933261d31ee23785598d461b1c7cb446f896e15643528ca3096e15643528287015a08342378b5903911566896814307f610043c58c7b10462c7c63985590cf612dc143926d0de944b60a183fb08021e2c63d8823162a31842ac83e9050e12dc651912d24db1b547d7512d90b23ebc29787e9124531ee3518559096e0a1c6518f9908de0a1c7cc8c7b034e00240e44c7b850e31ea79bc4b7050e1a94056820e8ab3050c20083fb07ea0a1c79b80ad225a142c2ac512d8d464fda79bc4b7050e44b43518f36a25b050c20083fb07ea12dc143850b0ab21a9479bc20f186711046f545598f16208c58b8b1f18be31cc47886ff106644b20a1c4b7050e161c25b82870afa255479b81432a824ffc20b8419096e0a1c2ac8305030230cc1439541082e12dc4aa84190ab225b436a81430df62b7c643882326821e2c9364f37828655049ff8417083212dc1438bcb015a261c79b878b280e25b44aa86d51915050e25b828702864c5a79bcf37028625bc2c34f378f9a1f2c2be85871e6e15644aa5541896e0a1caa0857ca68312dc1439340aa8312dc143954126831a949a055458f9a1f2c08c838eaa83501c4aa93191eb625b4aa086d50fd2326664c953eaa83501c7ad9541096e0a1c5e5820d08ce0724aa1c065066155064b689552632) (q (ReplayFast.packedGroup 6 0x2c647818c61127a462c2fe47ab92da48aa2fece4b0a1601843e68c5f0a5e1a6c50291891c6a2ae455194c10bfa1eac8c94e4b8a16085419b92b88bc7384c1de876302964352062c1191c260ef4405880f0e921f7c42a8061018a19ec34d86910d0a532c2f1828d12da43422f1c51f21a6140c53a8a7314f2317c6308c8710364f543e28a6514ce323c5918b2f123a31242078870818b432408c8e13077a202c40787490fbe215403080c51c96147ca6590d314e629dc53c8c9518c2361c643881b27aa1f145f18a912302178c2c49428a30344d42df866d0ce6248a89ac053009a0ec2062c1191c260ef4405880f0e921f7c093814b21de18f40089135018a1b2c31740c58a5e0184869850314ea29cc53c8bc51a3e325464383af10364f543e2871f2882084c0628232a26b18f487781191c260fd4146818b005e18b2869c51f187d432608c83bd0eca2154036808d07e20cb40c282b321dd392e1fa828d030d384e03087df10aa1a5c1de880b18b61d8c36786d50296434a2b6c3b1075e0b4c2b64d7187f6062c882910702311c0642a80610fbe04646b88a7914f6321c6398821103e1e2c3e68e132a7a1c02709c85518ee528ca814d7189fe44fc2b28521102135060a683df0309320e171883d93261c7a3f7c31906360b4c217802126e91d0696a86d888a3024c34b80950f1600fc006806d091a316c410915f16422c6471d8d8703ce07a46b88c830cea092c22891f68e0311c442590fc8ab731bc40d44a980ae017432343bd89520ef430087df10aa01842ad809500ae01743c590d50c8e1a5c3678c5a8ab712a41de86010fbe215403091051c6218bc36286af0d2e191c37f90ef15be0284643953e89530ef43008855013e261c04990ef022238c486443bd8c022154030855b022e441408c90ef007e1d0425487ef2332435436f86c50b66019c03483bd07d21c041ca43bd85121c3c351867b09fe30d42b284ff2a921f7c0308a7514ee29e45e28d87127a321c40d81970f7a18a42c48da70b5e178c3918b9f072a2d6c5de88a107ca0ef4725865f107a217c04293f504ed1fbe2ad87410952045c877811902224414300885500c21fbc27f8d411c261bb49858695026d384e2ad811910aa180408b9105022243bc3a084a90fde13fc323806700d2384c5908cad0aca148413d8c349c271f7c030881f10421f3436495489a8301843ef83951e2a551c3ca8a790cfa1a246438e3518af438441047ef80c21f7c52683fb07d254fc1ca87230b5e18a435786c90d6a50ac96944a9822e43bc08c91050c021f7c42a90fd10221bac32380670fde315c14384a90d4e11bc2a1827698af018462b8a79190e207c41087cd0f0e3b6262bc4ff0aca44fc287827b04ed1fbe882811721de1804375864700d2019c40881190fbe215403082890d8a4f4489a87cd18ad1d062ad811721de046488286010fbe2154030918121aa1b7c362806700d235043a090fd1022315c3e68629129a1fba62bc4ff01d6315c53a8a791e06321c1bf881b05321e1c3c5832d02fa422262bc4ff0aca44fc2878c568e83156c08c806123023504882811721de435403486c501d618043ef88552a921d0440d8b1716423c0c6568e129a831b1436f8855051a1c3c356896d1a81384e27f8565256a3c541bd850f07ca0cd41e747418ab6460442a8601022e1b1488290ef21aa01a4aa485b3023201843e686290b12369c2d78723072a5574046874112be259c34d84ff256a384c2f1474190aa045c30086c50c5216bc3a08902aa930184314878b1b4e16bc1968723072a0f928c0c55b022e43bc08c91050c021f7c42a80610d2e4a148c086ed0c8e16cc03495492a8e18a42c48da72ab61e2caaec3e50659556e4108a9b0bb9552630087df023221540308697250a03ac87e86290e82501caad87cd2a91556e4658900a3031f7c2ad811910aa1a5c882811721de4a1401f80eb0c024c2caa390fd0dd6191c2d98069230155268608787169d460631485891b4e1d04a03869700c24604046953f0bbe2a6e54d8b1ea3031a5c030832d065e0fec239851d0aca339453a8a770da62f146c39181173a11c2aa3c0610fbe0e5494287018e461c02985c85500c218043ef8c7718b64a143c5862907ca0b9c985455b8c021f7c42a80610c5e1b24362855b029643bc0a681472a921a5c37f8adf190e54fc36292852a8d5526a15953f2856207c3e6954787e2214aa15cb21163e32b4639902d08de326628e8c3e8ab706140c1885500c2180431786c50d921f7ca158d23050e32641f8855b0f9a44da64cc7df0f1632644108c77086b2c8428e8434a857215403086971abe215434b81850c020fc4317928580c21b2493ac6ff0f9a354a42ad55b0c0221542e185c10c864414317901d0c5946ae17d846508d609e280ec6b50b4a168c00787270f5e03a2785c48d256a319663481e898bb2c8c4234bdf9656211a46ec7890926319440d486b8f4e231a42ac86b21de2152435c0a320392156300955b10aa191c36786df0dda1abc35c86eb10d602bc2f885f50b461aac40480af0bea17c450080eb11ba0462500c183030a0a4c1fd48dd80c219ec2d280af0fbe441446e83fb096a2f7c19987af05323d7c48095450a163c2a46ec03f0a5e44fc27f91ab27d521ae30086470dd61ae435786ed0dbe1b3caad885500c2) (ReplayFast.packedGroup 6 0xa0434b82ed0f0e0ef41fd85af0d92439c312910505de4452312c06b018a35c41408287140218ec31745af80d60fec01785af21de051c23282fb0ed219ac5e88ebd08391196232846d128916be01785ae8bfb018442a87870d2e35722d7c1850bfa1932176c17710aa01ac0628d71050e1a5c140806107f600bc25a85af06660cc41668b0f0c4a280409390ef05760adc39382ed0ed2107438488b310ae19ac36a87e90a5e3ad437e470992aa258436a87e90f9a0ba2312c287005e21540758117220a05bc7af80690c92189438486a9116d1c2603093ab08e2501c3844b0f97d60b9c88245af80d612d40628d7107f600bc30385af220a05bc58786488e131f345a745af8c0e01ac42a80c51ae20a1c140806107f628045f590ef028e16bc01d862c8b5f1c9425a869721520ca417d8465164a0ef63f485ae82ef01ac06283fb1861031603583fb005e2154030806d17962eb404a81410c0a1c2432486cf0b661724390876b0ece03149159288818b1a5c3c3931f1ca501ae42a806100d6395c0bb8ec317962eb40888709217e0f941de80c49d8705dc0358e57005e21540308e13077a052c55f40c58d9e03143774e5782320fc485f4e13829a0f940c44763829614740a6425f929a1b2c389417782ee05f6017811721de42820bbc177175a181472b4177805e180497e806b030618dc72b406b805e0184035897b0ec614840be847304be049c877814d02de05cc0bb87e90ace29cc64a83b1059a384c31b832d0d8a00ec3154e138c024bf25dbc69b2325097e035802f214105f60358bb704be384c017910502fa0cc4034909e9c2701ac708425f80d61b7c12f4d9d8efa456a5dbc06b12f61d8c2908061024e43bc0a6817302ee1fa419982b3227e29cc64a8ef68ec701ac3b1816f1c212e5e2e489358ed60cb23b1c06b0dc200bc9884709805e05045db425f805e05cc5db8bac80d7097c035802f0526052c5c1463d8f9a322212fc06b00c200bc42a8bcb04f6097c1de8beb029a0f94882910305ce143c2a68ec3095a3afc49a892f172e1f3447d43bda27e29e453d8c8718e64f7486f86ff0d1238d455c90e11042208c3e4911684bf2f2caa0406b80c221540358bcb04f61b541de81191a821fa412f8450877b09ec36a8451238a097e3c38e1280d700bc42a806100d6097c325864d0c0a2eb486883bd17d60f9476185fd80d244121dec7e9018a1b4427f8f1514f229ec6438c73276620849d8870084bf215434b8061029643bc0a6817302ee4f0c36a80c522f63392035c8550d2e018436786fd15ca2b644c889a118c201ac093814b21de05349e18d9d04ae00443f48c5b12420ba41d883af0f320334a83406b8d9e215434b802f00c201ac86880c517d60f9488282e71bfa0a4c12f40c58d2e1bf43f4851f0c7a316a035c8550d9e1bf456f88f9005e01b40bc8bad0c0a19242d985df0b121abc315402f90aa01843ef83bd0e921c84407880b0eca1d843b180c50f0e1df43c585fd005e01ac8cc8bcb02fe2eb434b898f0d9e1bf45728ad9195a318438492890a3e0ba42b2856712421e6421084cf08ee2ec2944c4b506560ac435488b71946215c4b04709877a215403080c50f1646645e585fd0f0e1d843b2870924571aa4944519980d6215403080c50f161e1c1de876521a21c241fd8e4b896a0cc2384c5fd10aa01841de880b018a1e1c017880f08a21a5c28f863d0dfa1b446ad93b121be1c068708e348c7b2b9456f8cad190e46dc2b2856721be13b423b924888a304dc13d406b805e215403085fd018a1e2c3c383bd0eca202c407814b02e605dc29786d5066211cc67384b4805f1c2431e8709233217f442a8061018a1e2c3c383bd0ec21d943ef8ffb251211440178061077a203c42a85fd018a1df43c387630eca202c3a480eb220a1c040bd84ff00d63c540e08a7514f61a5c6ad8bc518e6437c7368e4aa3ef4dfc5f1445180c2061c0c4845122091c268cc885500c217f4062878b0f0e0ef43b087651016203c9158ffb0e1247dc944c3fb096a3b4c45b51f78d9e47da915c85500c217f4062878b077a202c915880ea333215403085fd018a1e2c1de880b101e466435787092457052c87786d5022e31c485f83f123ef13fc98e519990aa01842fe80c50f161e1c1de87630eca18f40179105012a35c403587010d520702725cbe314b74dfc37e463da1de18f408b862e8bfb0ef43b185fd21aa1b148778117005d1c2642a8061018a1e2c1de8763131e191c5d68625030517f6725885500c203143c58787077a1d8439085fd0e121c1c6518a5b116117f61de87630bf9434608c94229c97215403080c50f0e0ef43b186cb12be3efc2fed0d510aa0184062878b077a1d94877863d02de05cc0bb862b00760cb2062ce4b0d8a17f40628e4b051200ba2fec3bd0ec617f4725c0c5077a1d8c3b28e4b0296413c868910502f64dba868c0c51c96052c1de87631a46261c864c6ed131d392e03087df077a031442a880b0daa04dc709c69518b531c61fd90be8b5f1b5462d402f877a1c8442a86310c5e18f40c1802f0b5d178e3e6850118e2206a062c3bd0ec6202c40787df00c2384c06285e30a3e13fc2b28a79190e206c3e694cb0bfb435408b90ee8bc7031470983bd1016203c3ef8855051a178c3d585fd12ce4a222fec0610a161f3440d8b17162a)))) (q (q (ReplayFast.packedGroup 6 0xfc460590252306043c8d9846f238a0a24228816f04160cc28d2c7cb2856208a105c00f23ae12e403291a50415475e28e84b90cf634f4281894915520cc403490fd1eb947168c19025021e003c25c8bcb07e24714aa18f3ca38b12e474f51b3a04a460c087800f09722f2c1f8827b038230648d2d455066531be69b882118de46662b38565084211242778ccea30740945e583f121de06128bdc8331bd5409625c8bcb07e245e2228c4510511302e25c8bcb07e245e41f88bcb097245ec1448451204a302c007810f0692460c2a68205101a0ad46165183856212e45e583f1066545ee25c8bcb07e245ec0c09179181545ee25c83f12349456e2be8e9f1919446614685869c331f1c70c4a598b161a440c98a58a22b1f7c9618deea20f258414690d18d8e3efa856d0ad217f258472350ad909a42b26abcf531aae42b67ad8c7b1919355e4b090ad0502355c2c08221148942b64258f53005e1f3c63d814d1012042c8758adb17da186c84fc5f90c9531ee01787cf0fd231ea826c6d51f113ff60a6880907d237f27c4c7e929624ac27a9c6eb1dee3c04426884b19e216a2788c529059e4aa41774ef78dd6252401787cf1dee3e243ef88cb103e3164590850f195d3bde465802f0dd63d4c7cb89490f9e36fc3ef88110216395c27f881f2482052c77b8b211e062fb47888237195a0dfc7db861f256a15a42b284472a693e264a490449ea7213442585a91cae153a2d4d0fd129225146fd85a89e23042c27f8ef70466084472b827b04ea143c2a784b126113bde5e292409d9716342c5954c97fb3edc5fe94049d87233462c4ebda1fa411275ac949114a411272bc7cf09fe51ba02ac13500aa0b4488c4c3180ea04d40d582d113292e86aa9857b0b3d2e462828b67832208da22dc52908f606b422d49a79f1a167a42ac29b1f110bbe294847b035a0b3c4d3406b929219ac52288b4805f2154017806b02fa0bbc08b90ef05e62e446358b67174211bc36786fd15be23e404680610f1630c25d0cb670d9e21540be82f3172231ac177806b00c20464882803f022e43bc088878b0e7e316c37e87bd0f922b9456e8e3b17421baa689c08d09263154a89831897431e2c635863d1ffa1f941f4898b0e3e29345948993011a329c2498a0110920bfa5c8c06110aa01ac0be82f317421bac5b3c2ef005e045c8779310969f29dc53d8d8718e6179437e85b31d950bce177811721de00bc55f42ef90aa01840be806b0f1600bc5b382ef02964c0c3b3869705e60a040c383e900c22d3c367864d0b6642b25a7ca8b18b616cc3f48f108ecf027c69142f38f1612348af82f30ece2a2c37e85b315ca4b8c71d8c63195a07a40f38319256a10ac33a804f1c291d9e24686cf0c9a16cc2f28a9d1c76318c65681e903ce0c6495a842b0ce213246ee42f3891a147c28886ef0c9a16cc58785e5153a38ec6318cad03d2079c18c92b5085619c46ee42ef8ece2d3c179817d05de01840358b6710aa1a2434b809f1cae29e453d8c8718e64ccc5c84b4f85e605f4177806b16ce004400588550902123423a8b4f0ece4f743448ab9149e08549e9476785e605f41778b6700162d3c37f42f380d60bbc179848f0ecd0bce5b382ef10aa00bc0be800900c201ac5d08d131d6a0bcc04f8ce91caf159c2b4851d1cad0bce0be86d30d9e018403588550f1600bc046848d05e6159c3b1824b0c9a079c2d991d713c13ad642a802f02fa2d9c00482ef00c201ac5d08d130f161cfc62d86fd0f2e2b9456f8e3b18c623e475a808d091a2c3c2f381e706321cd433a81ab2a253ad642a806102fa0bbc0178b67001201ac5d08d130dfa2b94656809f0ece123c8ab85691caf13fc6a0476780c22154035817d05de2e845b38009005e1d9a689c6950ecf25243b34ba18a421b545d08ce50d2a1a5c09b4ba1891e123409b42ef96ce002442a806102fa01ac63582ef1a263ff40a683e9174206126b8c84d08e1344e42a8b67001200bc4a787678dd61804465864517a61d9c2e442ef90aa05f41778c6b8d2a1a5c23742ef98d60bbc58f8c730dfe05f2177c06110aa01ac3c58d1307ea0bbc0c34c6b80d62154030878b02fa0a1c34b808d0dfe2b7c47c91b30bcd30c62f285b31eb92e863648ba096cf43bc0178b66972301840be806b10aa1e2c281902d0dfe4c8c33e8d2315722cac5c88d410f9a208c58b8b2118be32b447885690902211a5c8d117285620825a7c06b00c221543c5817d15be321c4118ae5195a1f342819323130e348c64c8d40961f1a5c0468a8ba63e1bf2500c691032607a231dc6e126211896246808d256a1a140d78c6a82fb05f470845af8fc61ee440d42efa1de0fd48aa818a85db21241578a11165905de3f287e117490316370825e80d701ac1fd80c5051a395c63891072209031603583fb005e03140bb82ed029a2fac587811702223d4c391904c85db0bb40bb806b018a35c4177806110aa1e1c14082870f9a16bc86042ef85de018442a806b018a35c414382810d2e0bb43c383bd0d920fec87383308bfb2cd45c78b910cb638d22d7c7e70d2e1e1c1de873f10461b4c58c8b1f1b0e24f463993b114a62ae45458b2f222e47845c742ef80c2215403580c51ae20a1c140869705da1e1c0bb83bd0bfa1f8c3f385af129e0bba2d7c7cd2306208a177c06110aa01ac0628d71050e) (ReplayFast.packedGroup 6 0x7f44c3810f012601b447a8203201205d4332930902fa4cc47208b4f1fe2058427d802f1ade238c58f8c730df61bfc344937f26222524a09854e9c83147c4a48ee5109a10740e1821f1c814cc62818b4f0a1e147c988c6ef04ea039478b91c59c62191a0bec20b00ce01b4056898703fa050c08788f5040640240ba8665261202fc351908d238a4914281953f0a3e2c8458a8cad18c2158423a84811ade36145538ad702fa4c44991c8bf0bfd4c46490891d0cde1b6a984c4ef0a222d3a922c9530dd21c525a7c78b0aca29e4643953f10461f7c3f491c5005e2d3c3e591e18cf63cf64a494e08ccb050c0338987021e23d4056820b0f1602fc036851d1fe20a8479e84ef042a159453a8a7714f22f1450e8d87190e54fc41187e30fce00bc3e38f6f1316041c2c794fb0bc2179c3328e34854314743c58481285e29dc53c8a1d190e00bc18c831b11c60b4415086f09fe311d41678f8f9eea159a79ec14300ce261c08788f50a3a02b4105878b017e01b46b78d85149e00bc79e88e38f1654fc411917b0fce238a79eca291642268479e813505a22c1a79ecb191b0e2c5c5f68cd7020e163c2f085e70cca539a52ac6a30e29050e1fa81432135080e0fe841904060fd40a18ff08407019c4c3834d098e043c47a80ad04161e2c1018475090235bc52a838f02ea3cf456f8c872a7e208c3f187e711c600ba79ec6fb1e7a1b4c9224f3d843a478252ac20b040611d426384811b0a019c4c3810f11ea02b404f8f8f0b5e2c846568c991a0e16bc5908cad193208741a6810f01d217e40be854914a905f62d78b1717da05f43c587cb29fe3cf28e2c6a30fd24c222d7c78b0b5e4ccca9f87e71315080e0338987021e23d4056820b00da080a52ac6e904e923d61ef813e84070d34101914d0ad2159c281850f0a3e23d2101c78b14ee287418d8299072107f60338987021e02b410584731bae12dc10181fd03e24c4499183f902ea295499891c5043a138472086cf19cd4cc64af8df694ab12dc2818473005e1f2c52a8c44a647019c4c38dd7069a043c1c7531f9a0e38fa988c34d021e0f7c1c7530b8b06277c102406780ce4aa295cc51f19cd4aa61fc820b293e426c179d06312d1019e03382f30d460a24954802f0f964b549858a79190e4ae440d87e923ad4ae601792a90f96019c10582f325aa4c2c53c8c87188a0a2435192b9184a170c8058d2303064f3401c90eea61712dc28186a308e6158464c851f2613254c1604a5594aa2c82981c7cb18894b561ef8289232a3aa67548188a5731e2c7dd52a985e60a247c742f380ce12dc6eb847305e64c0c08a900b25724aa468381c109c21b3c673850f044238fa954d2b9096e375c2588137119a252423993090ace339c53d86cf18e64bf495492d50a994ae625b8dd708e609ec2288949119a4ae4984c8cd1292143c28e92fd068e1aec275530380ce0bcc8e28d22a5fb4e6462c44e9917a13a42718c2f12414b5642588fb119a13a4271851f185e339a8e2c4b71bae11cc09b8949119a471495cc56714f631cc80992a9929223ec453872b0df5471628e83df1fdd45ee3dd90dca29b14742b342f380ce12dc1058dd7098e11cc281856914ea29e453d8c5f190e31cc37d859d11861d9c3e582f28ecf16749998823103e23b43b9890d0e2f231c4c58b528b3b1ee48a2881e80cf082c3b3846f00ce1c5c09b917b1292140c2ce92b911862c8458f8cad18e630fc2b486ff0df6144c28c84810cae4712461c46f2572230c565d14d1045230e999878b0ee6536c5f18a7b159631cc37f86fb0cae1b4c34e459d8ece1c5c033820b08de04dc8bd89490f72230c40f87e30b3a402c6a048c38f72140c58b8b21163e317c6568c7311e223b461f856911861bfa944c7b90a0632244118b1716422c7c62f8cad18e623c44768c3f0ad2230e37d86571186146424091c58da629428bdc0670e2e1d9c105846f026e4714944917b194637ac43a92a8a2f745ec95cd14d0a0623c45b18b5f195a321ca6d877310454aa641985030f2a1ee439388f10e862d8c5b089fd195a31cc61f8c9907be0e4c0758233048a1bea944c67b0d4a1e2c920d14d191147163b3871700ce082c09b8ee51096232c8e2922b994621d449c8726a38b19ec35288a50f161cac62d87df185124e64658ca329c20d3c7a886b10d6a1edc49c84ea98531bac5e9471780ce1d9c1059063293d019e144871705121a8c107818d18521d9c237820b1f1e019c8e291d792a62b528e2c5031c5a29d453c8bc5190e50840c583df0fd2206c8a6c7cb005d019e3c59337229a00e403381a70393105c0e447678ece1a8c8e28c289e7b140c3f4851f0f96311458b8b2118be2684656912511da158446084750902361480d8a291a6e0eac06483429dab2c5c62f88f110663b523b3c7671a0e09ec79e86ef238a083460c82710cf60634108922b2661471613d87671a0e07048e2800e9e7b1d9c683827b23ae3cf40e081c3001e1074087821d069a478630680e8a3af1d9c683827b0832105c8eb800f23e6070433d8c190dda0634969827704224784915c0eb179f2f3c11751e184f64f8c0c0855507e9475e3b38d0704f647160878182a36725ac7f95183834230623b3c1150ecd409611b82310186086a6becd7d1add302e89b856484172f2c25c820b07e246ba105c4b91796)) (q (ReplayFast.packedGroup 6 0x20847329092a36b022c34a8cba96f704043e58b7a924f249c15091b49a1f1f7c6875093824e05a40b5807d00e21e2441090ed163e31cc37f8663265d0bd629a827d070215f425b84b30f12088484b82f50fd2208459087fd0c6e09d4093929902d1326e08090e48c6f1e241504381870218dc4694ac792c22a62546cd931cca54fa31bc38107ee0f7431b87e911b118de11083810a6a09f431b933904ea049c1fb84e7117a0f741f784c713ee370454687c50f720e445638ae516421bfca9f867b20e200b46204ac78ffa26840b5816900e201f40768e6f158a0eb45138342951b0c2440f8b1716422c7c62f87fd18c631cc47688e702d6364c0b486ff0a12195c038807d01da198c4be8cd714122b1c6c2869d059e11f43c48835055e0c524fbc1010f962a340b443098df643b45588ae515be1dcc3bf807100fa0c243fe89a1190e05a41d6881f01da537a31bc6b907010e0e3e58c9a87030f741f783f7044214d4275838307020d348498577044214d413e86370d5e09d41399339024e003c4fb878b0116364c65d8e630d2a2c7ca8a895493ef049c6cd89f70cf607bc37f803d29de2b924fbc20f007217da31bc2210a6a09f4a7d878b0f12366c35289f7041e003c01c85f30dda09d431b86c2a9f709f415082752672049c00794fb020205a47318b1f1042208c3f487cb129d53ee09386310b4a433401c808b041e19ec65d50938a6a0884275834d07020e0c1fb8a9907de1e2413e858107ba0a84a32827504e64ce4410812703e207b40079093164200f4a77c7fd2a521692a32c7df0fd236fa3ebc1010f9632c44118c8900e201f458b8b210d1651923e6c7d70f9a0182a70c11b05f951965e28bed0ffa519430d80cb02d1536e04586950f1a1bfc56f88f90bca2b7449e88a10ce62b946319035063203b407c838ca12709f42c08a9908e612cc045903529b603fc84954db81161a543c686ff197640d45728adf01fe318c64383f706320e94a9f54c3880e0992a5dc429149d466e8cd8344a39b25bc8e652978a162f147818bed046a2e8c8c591dd8c364a5c74e50a38dc6526c14584b3041e0634a308dc920ce1c5438787cd12b625b4362850b21461e1c81d8b1716322f147818bed18be24f411a91dd0c3e186c892918904ce033ca58c025294717fc505c2ad14162a82a4dc28b096608340e081c3041e00dc57a832f0666170417d83e2a6034c0410d546189660fbc8ad54558a160dfaa25c7df0fd21192993c6990dfe2b7c6438ae518c61e240438493264e20841d28318a88303fc80a8dcea87f09943e787e9193540be07f9405046e40bc4de8f0306fe215414e92a6a05f4d1407f8237280a3eb40b49477011601c4953943f252221545448fcd146e167c55687190e3640bc30d50c5a80a431411b4fdd85163f729f9c2cd27e5203e40581bb101d010e0f281e9008606fa1b2c36506ce187aa1ec3370a220ebaa17c84b1bd550ae169877706312dae28284810ad22dac42a542987da34aa24ec49d0ad1509e1fc9010a84703c45eb54139a56038607083f28ec31d8469583f7282613ec908541380ce1d84a09808b00c229e465a93f0a827421c0538760a80f022c05353f58dfe2b943fe93f1820205b29e9c6ff02d61a24987d2351c6924c66798931261d3d8665a95288ec30fcc5f3908707e612e49e98ca30ec23d8476bc32b066611b476b53d3a10e4f4c1f9806703763fcc28f867b0d461bfc5728cad0aca10842b353d387e650f29e8c34707154f3668c841ca787194434881bf03cd2d9e1e18c2d01d62d9a828c4b920a14eae27e841f0a1e15342a586d50df62b6c5728c5f195a50642b1538d985a0d1c78e4d138f1a344a9bac22528c104961178193046610ac52841218242002c09249978f12265a80ed01d0c9519a655786689beb37d44b1536f89f24e32988c1512621456e13e915aa50b4a143625353909a53ba985c41b2615457e3c5915e993f327ca4d523d84f648f2998c27b27e146be1f991ae9843018c6104455810a1152989c94928952a5e28e8a96a61352ec4b752e3882e509a914c3832451428e851896e95f70fbc57d518f87fe463a395c6d50e55408e2859022a5bb1fa48a852d387ba516a82fc96120bd038607083e0a5531e24a6152898a564d4a15fc3e9057d45662909158a37f1404701514f8d2a453a8d9c3f7236544f6142952aa25f1cc48df466b929e19aa0ded319037944566e693129df3151477c4bc992b62f227f8c00925a53af61fe913c9d37256c74d4e6190224b72720c81125c527de13e89f698ff0f7489741b9819a06e25b9d3611cc12d3e4b58b72806f00dca2a4b4183621c7a47ac4fd18fd238e2c687850bcd019e03392a8918714fc604466586920812228c33518590a8636790ed0fd21bba105c2cd04071fa488a41fd909a37aa0bec1c31f3105ce13b8205079e070c4ef41438dda09c2033c14300ce02b4105878b130e05f4144827b02e611440bf81fd0692080c94488c3163e00bc6398b410df5080e4a48ee510962134406854d040907f60be828904f6019c056820b0f1607f48d2802e83fb082c033806d015a1e2c0a1817d051209ec28e8ff1130e02fc150845102e6024c4a48ee5109607f43678ebd21fa21d42e4864c83fb1bec5728adf195a321c017856511c613bc6b7417d8286019c056820b0f16) (q (ReplayFast.packedGroup 6 0x7bc0f8827d0e1e07c44b7895b0c2225b409384190cf61a843c3882116422c643fe8d8703ea07ec0b385e701d6162431841f5820207ec0b341ef8b0207d438841ed83da14d413e827303e21b140a5810104d607bc2c081f5058107be36286c7024e09f44b7895b03de1f2c308806d29f109ae0f8853504fa09cc362814b02021b1c093857d1bf212cc25b896f12b61e243e5861110422c5c5908bed0ffa187c0b3858901162af20f7c5770e0a083a0f6c53504fa09cc0f8841903da07bc0f5857d0b0244f44b7895b12da09ac36287cb034e1acc005803909d60cd415f83f51a12142c08591ce857f1f2c308812703e2040440f90a316421ff40b3808b097909ae0f8853504fa09cc0f7870e83e314d413e82f504d610042be82c303e208740a58a4c84d70bd429a82bf04d6019c5638a990a161f343f4881f162e3c0c62f88ed117a13a419a93a089d30dec085802e872f14d413e8b9884d70afc29a82f504fa24b41cb83fb07ea1e2469b882109d22c5c33d869517da09ac8798f9f229f052c13b4f9f815a07047cf8c4102161f3c30f8589157943ce34a80ad0cf6083c10681c11f3e00e48a74f9f9a0e003c10e827484d70bd415f892d1a6e13a434a80ad072e19ec20c827d1f3e15dc107820d04d6060c01881a69f3f24b446991629a6f14d43f4894f119a1bbca3244e985ea0e5c1fd8789125a14d413e882116322c7c49e8c7309d2253c466858108e6228442c8c590d9e1be2274c78910422c7c63986fd044230ba1cbc92d057e14d417a84c704fa43cc2be87e908e612cc3c48821162e2c8458a8b19163e2f147818c63134231846c3893d18e63e7c9b188a31142217c1cb8319062a005c8fd84311a6e293c064804117b10e5e19a853504fa0afc17a90f30fd20e5c27493a09f3f3e7c1d591fb26c71a5446d51fb914243fe48b86f49f3f0b4c1678f9f149e2a444fb88a110ba1bd49bf802f11b6162c5c74f9f82963e7c4518695015a060407591fb20160a6c28283749f3f10b42198431063601b40c080eb06ea045480581c1263e084411a492d85ea052c49649d38676231a496c53505ea131c13e892d07f60fd43c4850b0f9a2b2c58b8b1f178a3c0c62f8c731f3e0cd4272837b04ea041436789d30de93e7e29a82f5125a0fd43e6850b07f61e245658b1718be23b445e93a09df31f9c3af492d857e14d417a84c704fa15f46fc8473096625c43c48acb162e2c845e28f0318be318c496954521fe142c810918b1df223c4476918926d20cec41c88bd00da406c2758181062a08440758f9f046943fe1c7900b022a0704110931e9df3142c8c5837b26d203ac0368180925b0cd42728e3f03e207040c0900b01d6142c3e6837a857f14d417a827d02920fa415f857d1bf212cc25b89710f123be44c38d3301d624b419a83470a161f346d1c37b21fe208a496c535083609f483f83cf125a277c0e0827693a71f344788839231219fc52b89d313d640920f8c09f03e24c7a54cc95515312b1e29a8ac6870309941f1850b0f9a18f437f90a913922b6a17ac2f5070201841108535083209f407f9363096653fca818ac71b46253c3f4933910421e1c058912d0cf64a1437688d31a2944b6896820ea6732c843fe9338aa0703fc2858b0300da540c58b8b1f178a31cc11b86ff031a19ec10755038f9a03fc40f87e90dde09d40938169137a41245e28f0318be39aaa7fc5351bc153ee3ef94aea6c714d4110827d26c60bd41c080ff00c209f4093815b02d2101c4de8e63178a3c0c62f8b1f29f6425c8248e6aa9f70bd41c080610a6a1fa440f88210f9a1e2456354efa46a3612a6fc7cd0a0e3ed460dcc1b11e1519e5f68c5f0c3e239c41a859ea87f406c18c4c0d853a27021c0c2f50206088429a827d181a1f3c1c08265158e4cbc0b4812704ea1b3ca1f86eea65f32d47318adf163e1bfca5c89f78cfe44321c0c2f5181a040c1108535083209f41c08bf30d9e09d4093816913ee26f43ef861118be55648f1c8bd20452fce28587cf0df62fcc56d8adf178a3c0c62f8c87046e0dfc2178d9e87030bd46068103044214d413e8381209205a409382750d9e478c37787e90705478e259853504fa3782824ccb515be4122606c53504fa4cbc60682f50a6a09f48f18ac70a6a25942c0847307fa536c0d2532f8a6a09f417a810304424cbc99cc169024e4d8a997ccb515be1bec36791b5a0e209d2606cc0d09660ff42be50938f9a142c4de89bf196a2f147818c5f127a2b7c11b837b06fe519c98a91890dfe099c01089d2981b0bd43e6850b0206088429a84c704fa0e0425b896b0b0a0fac7e58c0d137a2f147818bed046e08cc7da837f0c3e0a7432e819f188e086a606c16d02d2049c60682751a1f18fc4134bf18f9a142c4de8cb5178a3c0c62f8adf046e0dfc47886ff053a19fc80f43818f9a142c08183811f6a0dfc14e8bf1137a32d45e28adf046e274c37f4bf18a16040c3e6837f053e0a741bd816d02d201c40458127019209d437886cf15121bec5f9859f17e10e0651b8bfb1cc627ec6398b5f28ee08dc37f88f10866274a17ac53504fa0e042be8df908e612cc25b82f529b6085a493c6b904e90bd629a827d070215f425b8df905ea25c425987890442249c13a853504fa0e042be82211bf212cc25b878905ea25c44939339024e2dec6e091b51a1e) (ReplayFast.packedGroup 6 0x503c77f41eb80560fd484d40dd9092226201cc02f005705d44b28265129e1fa44b082bf03da363413e802b0386070420e80390ae2037421e844103d608244108789065e07bc17d876b0aee1d9436489010d72405a104c02b03da070c20e80dd03820684007821f088210f40c68175007215c420f81a912ca253c4b0827d041207bc07f933884132c5c5e28b19017e0994a619289041204041178237099a0f4a104c21f0d92044c1c8890101be249a06ec0dd057e05d401c896504ca253c3f4896103da363413e8209041e19ec872940d0aee1e241f7420980da262464d85c481bb0afc0158175007215c40e181ed083a07044b2894f12c2363413e80dd088623dc47986ed04da445410482a1843e09d2136c2650fd219ec353826d0aee1bfc1f78adf0f123e4a136c26d04c23452136c27501ae1afc00782698b4a18a206ec2bf005605d401c8571038607b420e81c112ca253c13e8387006610fc2bb800f0d92087c06a8ec904e900e60ba8961057e00e458f8c73205a0372131c0f92469037606e87fd04c601b494c816c84c7098c0ba896504ca0afc4a787e90056070c13e81ed1b1a15f428780dd0c6e00e458f8c73083a2584a3086ff0d1619fc71a8abd0d39098e15082bf02ea2594132894f0fd200ac0e1827d03da36342be850f01ba18dc131826904da10744b080ff0b8a15dc36486c30cfe2af6036867b0d16083c71a843d246a01f4a2142a182ea259413282bf129e1fa401581c304fa07b46c6857d04da10740e089610f124aa4058915b05f60ccc3b2876b087a405c107867b0d7500e601581c304fa07b46c6857d04da07040ba896504ca253c3f4803912c1037601581c304fa07b46c6857d04da07040ba896504ca253c3f48961164200e6410881f0f121e1c95480b122b60bec3e787650ed6405a015c17512ca09944a787e912c207b46c6827d0056143c6468571054200e40938637164220843c380dc8c6f1ff44d08169075e03ac07f925c81bb1e2406e42a1857e05d40158571191a2594132896103da363413e82a10c6e03760588e01183100e60158c8d03da363413e82710072371c22080dc93131e243c380b081bb09c436086b5120100e615f8175005632344b081ed1b1a09f436086b5043e1a9c6cd8c1908822402015c27d0dda09dc13980dd042205d44b082bf03da363435f86b520e200ac33d86a71b3630640c68031007218ac0808bce85431e1c150417583da363413e81750b0124b66e3820d031a01b411b88fd9fae05b22bbc2650f9e14d21cbc6c10d7209ca0bacc8d02ea11041cb89028a6b040417a4397991a05d42208ece85eb1fa440f8b1716422c7c5f687fd18e6187c0b681690dfe1bec00c86550da24c3a0bacc8d1fe605d415f82f50d921acc68e853f0a8607b46c6827d0a6a083c60c867b0d4e070413486ff15be321c47e83f7072e15da47ec7e90d7620843c4908a8a6b04040f6806d02da40d465a80b11b362b7c0a886ff0d1619fc71a869d072f0fdc090828285eb0afc0f68d8d04fa0bd4131821f1b8e30646cd86a7076d0bd615f8ff302ea09f429f854303da363429a8dc7041e09b4134806d076e0e5c34a8ee90d1619fc6cd8e350d3a01841fb812105e91a763f487890b8a208407c8b21246a487229ac2bf04fa32340f68d8d0cf60e5c29a8c19038209a434e86a718a11a7633d82bf1fe605d413e853f0a861a9434e87e90d86422c3c48d5c919f370487246c38fd21aec30086c30c96191c46788fc8d771f3c6b1469d80c20fdc09082f50aef06940074397857e3fcc0ba827d0a7e150c03683b7072e02c46cd857700c20fdc09086ed02a20bd22bbc7e90f124a642e243b798a232321cbc39700c2040481a43978a8614fc3f4878718b620842e286d116422c6407f810101da03e43fe8d87127a422c601938b237217921adc16d196a2b7c37d86ff0da2294c56489890d3905d60f68d8d04fa0d6c2c041718d9e1aec35b86af1c7e4c7c0b88175183200e431587cf05d10d6e0f68d8d076e10042a187e9057e323428783f507f609f41cb86c90d6a1abc35887cf02163fc440f8b1716423c0c5f689a11f6e187c1ad85770e0b09a48c18d068aef0fd420087cf0a860edc3f4881f162e2fb430d861f162a318459089a1191a107c2878271035215dc382879506761e941d783ab1ed623f4323470588021fa41fa87cf103e2c844d08b190a1e0fec8568647251216cc5278d6f16de2a9432985ff0b2e16540658efe8aef47144cd435b815a261c0ba817b1c32163c05f80e9066a0d6c1d587951cdd0e5e0f68d8d076e32341fa827d0aee1c144c3817502f6087c17a826d0d720e5c6e34705841e1104481457783da36341db84010a861fa415f8c8d07ea0fec13e867b0e0a02b4352878910422c5c58f8bed18e614d42bb81c104d2098c0c180eb220a1f3c30d86f50bf23b4436186470f5a23f62e083948aef30642bb81a11a0d14d613686b90a691c1620083f50d4e42b22bbcc1904e2110481c42bf8dc609f44b382be8a6b30641cbc44111f90bd630680e91f021b0a0f9cd7903e6087c13842c38d4202c4a4d42bf8d8e1c4a135c1ed1b1a32fa0fac347261507c628587cd23160834107818303520634075928910aa0f4c11a41ed83e21b8c1cb822103d907be25985aa83db07c4371814b03e209f429a827303da))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x9f40f68d8d236600e4015820f1bd601b4419806102061f34285816d03d7382c4de417592d609aa09ec67b0d462cfc35241118d464e8a01cc1ed1b1a09f40f78039022210044b585848223044415f8039005607bc03387cd1a8e2a62088c1ef00ce0afc24b8175007200ac28587cd03da363413e8b17162a0e847818bed18be3184056918b041a070c20e841f23e6087c09e8581153209d44b687e90d9e1adc104919f11e2195c274833501d203ac088837f0c3e2f6c01281ea892f00e40f68d8d04fa0fec2be43a183de019c15f802b0f9a142c58b8f03231600e40f68d8d04fa160454c896d07420824042807924650e863c58b2118c62c5c62f81ef00ce0afc015850b0f9a25b44aa912511e20824344867d14a6328455c8a611646410ca0c8497089248fc42342bf807207b46c6827d057d05d601c802b03de019c0f68d8d04fa19ec351817512d6255410482bf87d215f2104c50b0f9a1fa440f8b17163e2fb462f8c7311e21bd4368802f04c2042c2198d270c3d05d61358039805607bc03381ed1b1a150c646853f083e0e8401c8deb0d4a08243e687e9103e05d4017403980560afc2a181ef0a7e019c3e6896b0ae21fa401c43a18056150c0f7853f00ce142c3e6883311e208245af87e9295d0afe0f781ed1b1a14fc2a180670056142c3e682bf12da0e1e3f48ed5103d09860859296807300e401741ef805e00ac13082090f9607bc0f68d8d04fa16042be897107f60fd41f4878915962c5c58c8b1f1e062fb462f8c730a16042c8c4902320423edc5d1885506fe187c80d829d118e2d445418a5715c6167c52385b50cde3be2130c1ef03da363413e857d041200ac01787cb07f60fd41f4826112b634243f48b1716422c5458c8bc51e06317c4d08c610216142c8c58fb7231221541bf829d070e4a242958db5138a01245eb438787a64a9c11a426183da36340f78cbe83e3271494441ef84fa07b46c68c8d04c207bc1d0818883df0e1c13e81ed1b1a3234130853f0412150c287802b07f60fd401787e922722c6449e8b1518c22c5c62f8f03178a1f343c481ef02161b34285918903e255545d1837f1bb619ec8c9829d0da250ec94b438784fa07b46c68c8d04c214fc10485430fd200ac29281890dc615c41fd83f50e261c543c487cd0d8a1ad4350881b15762c5c58c81a918be4a241c345258a7e08242a187e9005609f403680ad17962624a9f8b1716422c6462f8c631e4a0e842b883f51f821b141c3c50b0f9a0e1ca1a43a1841226245e5806d0a7e150c3f4802b015a54fc5908c631e4a2c5c62f8b19209e426c3e594350a160e1e72f885b05a616d43af4261827a261c38242098412150c29f8261057f07b46c6896f08024462104c1ed1b1a1004104426d97960ccc01b8c1884c309f401582610f9a51ea130c26104fa51ea130c061080245ac01cc0391fe507ae085850b178a317c478884716462cac4f38d990436067c11a41758216142c58b8f0317da317c5d1918b0c36187c70d88f10b1607aa01cc10b0056142c0f680390386107420f817512d6207c58b8f0317da317c1bf8ba32316186c30f88f10e7a196c0f5c84716462a7c2ff417583da00e40e1841d083e070413e81750d9e2bb40568987029633fc06d91c51da105d60f68d8d005625c4a0d810b0d9a142c37a8adb15b23c0c5f68c5f18c20dfc30f91892042376c012852b254e4a5a01cc1ed1b1a09f42be810b0056142c0f68d8d0a1e323420f803912d6207c58b8bc51e062fb462f837f0c3e23c414c873d1066196c2218847031a2c8c11a817193ce3a7201cc02b03da363413e8971283600e437a8adb074250c201cc6cf15da261c0a5827101ae33fa015c1ed1b1a09f415f817512ca25844a782650fd200ac01c81eb0f9e207c58f8c7303de098460c820d02e219ec64685710e0a06840c0812301ae1bd4367857284c309b415f817512ca09944a787e903d600e43e7881f162a318459089a1162e2fb4781802b12c207b40e1841d0216107c7db861b04c215c4220838716a22d4c20a8aa310be24743d285fe870f0cbc1c391fd123911060658dae870f0cbc49086d129ce236a197c7a5118909860f580390056042c15f817512ca09944a787e90f9e207c58b8bed0c3e186c7818fb703da070c20e81a904da258458f8c731632363413e857d07f64a24130821f185e0cba130c41f03521fa43e7881f16324a246c28a4f0f1217e40e081ef163e31cc49e8b211342003c8f980110cf61bd43678c2f26fe09842c590190b2a4bcc42d8647131617043ca839484db0afc0ba896512c2253c132802b007207ac0f787e90f9e207c58f8c73163224f458b8bed1e0607b46c6827d0a1e1494295826d02e215f41fd8789070d05c615f817512ca25844a78265005600e40f581ef0fd207b46c6827d02e215f21c3c1c3083a042c42a91f30c3e293c33d90ff0dea40649bf4171841a19ec0b8914e84db05d44a7896504ca14ac292850f057e2584015803903d607bc3f487cf103e2c7c6398b1717da3c0c13e813d04da0fec1c38182865f042c42a832e870f03ac06b8855185e0cbe30f8d6f0dea19549e5426d83da47c2104c27d0af907be3f487cf103e2c646c38b211342318c03680ad130e2f2c4c4927b1e4a1a5405f85e70bca238c2c7858b03de14945278d6f17b216dc32941efa26a) (ReplayFast.packedGroup 6 0x363413e8c08858705d40f68d8d04fa1fa446142bf807203e407680ff005605d413386ff15be321c99981ed1b1a09f4410881f0ee61ee438f86f100e232ec09788c284cf05d401c802b04fa0afc133908b070e01b46bc80bf01620b0c86c896d0fd2149421e86ff19762b9456f812f0ffa321c0b6881f01f21ee4228cbd91b3910f601c8175057e09f4133908b070e01b405882c321b225b401585250fd21a2421e816d196a398c56f8b1f0df6207c9bf87b91b3910f613e826721160b0c4b68387016219f4344817500720afc03690d90fd203ac07c930f02d626ec21e8c9508a114963f490ed104217143688b21163e03e43fe8c7327a50b0e01c8387016201b40ba802b13120b0c774852a85870b0c075852488a30fbc2878c8d075e0ac4228452584ce10f47428c8c858705d415f826707de3a6c3f483871af202fc036803900560b0c3c38821162e2c8458a8b1917da1ff46308d870a4a18ac70d843d0f96187c287858f0b561bc456b443d84ce10f22d5c58b0f0e1fa46ed86db0cc616ac2f2462b8dc607cc13e8bc2870f5184133c2bf03e607b46c6827d04ce083c0c6803901fe00ac28587cd02ea08dc4fc8cb517f6321c0b48d4f06f5099e01c802b0a161f340ba82bf03da36340368b0304ce25b41c3826709d3150c54c4267807202c40ba802b00da2c0c07f850b0f9a0afc0f9827d1312208c58b8b2116323c0c62f87fd127a0dfc5d18167024e1b8c133854312b609dc82e91e31105099e371850b0f9a317c8c4826709d22f0a15fc1ed1b1a09f4103c53f1bc107ce0ba802b057e00e433d81f30f12081c35086ff19122b9456f87cb0f8a1ee43fe8c8710421f7c315807d00e218dc0768acf02d118de3ef86f117b21c7c88b922f0dde292a315c7df159e32ea2dbc00717b226d488b813a840f05d415f81f30f1200ac01c867b011614ac10387cd0ae703fc658452b8dfe322481a8ae515be1f143dc80ed01f21ff464388f91afe208429585e4840f07cc01c808b02ea0afc3c4802b0cf616dc09385730d8a081c58290710c0254fc08d862b163216246c391208b6f07b46c6827d118607cc01c808b02ea0afc3c4802b0cf616dc3e58101152a15cc2c78823025e04ac58b8b210de22f645f68c5f18c62a9c30d8f250bfe0f1c8d645b7a1aa2c142d9953f153617922d5c7e9020215cc70d858f0b1648d46ed866d1c6915ce3e581011a01081e0f68d8d04fa230a0f9c20704fa07b46c68de1040e00e433d8175005607cc35086ff15b62b9456f8f030ffa321c21e87cd0a1603fc89c837b073e05a20f9c2bf0d4e09f40f99461057e05d43c3802b007219ec3e6850b01fe208c58b8b2116322f147818c5f0ffa361c1bf918b231214942b88ac519ae27ac4e68e9d1cfa08d22b8c07f004a179a103c17500560afc01c867b0a86323429f841f0fd2081c3e6850b01fe207c58b8b1f1e0631cc1bf82990dfe1a84274905d0ae207b46c6827d066607ce3718d7902a207ca103cc8d0a860afc0ba802b03da363413e908b07de0ac44b886e3040e35e40f980df01aa30b215fc0390cf605d401586a30d4a1bfc56d8adf178a3c0c62f8c87057e150c646853f0fd239ac40f953f10421f2c15883ef1d0a42a40898d788a571d546bd443d83da363413e85aa870303b493042bf82ea00ac351867b00721bfc56f8c8715b6317c7818bc50d4a07bc07f8b031cd604f4036838083df09f40f68d8d02ea16ac2be8a990f1654541ee41a1804a03ec1bf417580c207b46c6827d03de0fdc2c3896f007205d408082bf0afa323429f81a1087a01b481a80a6887b083c33d86ff15ca1ff4a03816c8343068421e838b0726036408f42bf83da363413e81ef07ee00e4030857d191a14fc29d8e850562547c1c580d906c2057c392909c83df07b46c6827d03de14fc1f5857c83df07b46c6827d03de150c4ac858083df07bc15f90468a4b04bca2b44e9820640ec3e68f0317da462c1bf8ba30c3e52c430d42bf80720184081802b0f9a05d40f68d8d04fa142c8498fcb02d205b4097806d08662b6c37f867b057d10ce5e28bed18be08dc30f918911e210cc6ac4497a8664a3a15fc061041e08340e18121083a06848f99071050507be015803900c205d415f81ef0cfe1a2c0818e3517e209860b49477246907be015803900c205d415f81ef04c21bfc56d8ae50ffa2fb49ad433f838610720f7c69503dd0afe130896f0581098601c8061020600ac3e681750d9a0cfc130883929bd098635080610cf6040c3e68b850f1a2a542c5858f0dc60afc54e8aaf0bca186c2d985f904c2059c1d0c1270c8d09863c687cd00c226f44df8a1d1e4a4a9c130433f80c2040c3e686cd0cf60cfc3fe8a391f6a389403e807102d20e840958783061e1ddc378935506f10e8637f816915ba48d449e93bb1b090cfe33d826b95ca1bfa0f7c1030f9a1b343c6808b152a163c0f789bd1436059c792927b29dd07be08187cd01161e3454a858f0b1a1b347818bed1f6a186c0f782bf15ca09ac37a42bf8ffa318c0b38f2529dd09ae2c5808b0f1a1b449bf8c11149e04bc792921b02cd07be081812b067217ec0b3901b137632d464a8adf07520eb448c86f482eb018401c827d2366040c0ba813d03dd08265f68c5f0c36386c47387a5067d07be4b583fd1b4905d60ba8c8d12d607b46c68c3312d6)) (q (ReplayFast.packedGroup 6 0x1cac37b46a7909648aa31bc6fb0dfe4ccc3e5881f0da6445c55c86550c3d18ae7898f3c833312dc015803926c201447cd8cb515be26ec64a8d1f137a2fb47818bc503da06ec09881b7180a101c0cc87cf0c36187c42a857f0a1e14dc678884d0b5618ac11782130d3a18dc8f086f68d3b0cec3f183ae8c6f17fc7d08aa50b2a165c88b8efe8c57089c12a86d31a4d16ae7818bc5046e0dfc0c6829908850666015803926c201440db8407180a12dc0f681bb033215fa244d05f0376234c1ee8f5b249510f60b4816d00fa4f1219fc28b1eb90b0ea52929d0dfd0a2e2e188ce84fb01449db93b303ae2f8c13e81f300fa099e133816c84fb01447704267996a2b7c87541f3825a04a45ec41efa59e43a20f6c1bb00a24d844a7822312a9075e3b9927283ab216433541bd8d2a1e1c644419b80e2415a0cccd7119e1059e6fe80df07a100e6015803900a206da01cc28b00721a840b3895b15a9059e01581bb00720a2c63e816712da259c0cc802b18fa1f2ca00419980a21e243508cb1104601b403e8071162e2c8458c8bc50ffa24f40b48129033217d44cc81d4833325f45408bd917da10cc30f83c708fa217c44d901911c2519a0b3c02b007206ec63e92ef00a241740b38b750332208c6588b17178a2fb44ed41998f12447a0b3c7cb0f9e259c9774039805600e40dd816712ce3f7497783eb0f160144045905d02eb1f3c65841678056014401c808b0516059c3c5816d196244cc4de89bf0f961f143dc87e5178a287449e87ab13161c7c0cd8175046e08cc0968129042a1bc40108199062e0c6c2248d84833713dc28488e51b0a11f442f889a82eb1e2c045805119621ee43e291330fca262c0b689bd18be2f1411b8233042a084c0cd81750a5a4a6a0cdc6d7121a4a4a0bac78b0116014465887c50f7244cc3f28a6514121c7c0b689bb18c2347c3e6825702ea066c0cc92ae82eb1e2c0458d73009e1bc20b3c02b007206ec030931903ae4bba01cc95b05161b8438a895b0072545a05bc6c711fd00e64ad905d011600ac01c8e77137e361c351867b2716162c50e878d1e4a398c58f89bd178a0a2c98184890a161f34817403992b64174045802b25de2044081816d1cc62c7c0de87cf188900ae13e81ed1b1a02dc015854312b61602015c0b702ea00e413381f3005607b46c6827d02ce1fa40f7806d011601f4038833f001602fc3788aa724da1b8c58b8bed27d21f2c080861b0c3e41c42c485f90bfe192c3ca8d65072907be0ba8167005602dc01c81f304fa07bc5e181010fd21f2c0be881e82cf02dc0f981ed1b1a09f429f82bf00da059c60442bf867e053c10f93a482cf00ac3e68167057e05d405b826710461e244b6911e857f00e407f817d9c4a2c820b3c53f02ea00ac01c826703da363413e808b0f1605f420e8c090f9a142c07f8823162e2c845e28f0318be1ff41bf81670532049c0f78275042223c411a88331c4507be37180b784ce05d401c81ed1b1a09f415f80b701fe10f40f78695153215f41ad83dc83df07bc005907104fa10f416186ef054207ba1c3c7df1d2d0b0e21e81ef007202dc07c80ed020203fc075826702ea00ac0f68d8d04fa0b0c604800d0016181483884e90d9e0e1a274c3090df604bc56f86f1190e49b221ec1ef007202dc08080eb02ea099c2a1853f06b60034005860520e21bb41c3c98f0b8218bc80e862c86b7022c3c5852483df05d413381f3007207b46c6827d067e01b46cd878b03de150c292853e83df00e405b80ff057e09f40f68d8d03e60cfc6cd869504ce05d43c5806d153215f429283dc82fb09f40f68d8d03e6105c0be40b7807200ac0ba826703e607b46c6827d070e2c0c0b68e63163e02dc05f833f1b361e2c81a91330586150c0f7433f841a47cc19f40b7857e00ac01c838702da32d456f86fb0cc626f45e2835b09ee142405b843d00022694117435b857e05d4015803904ce0e1c0b68cb515be1bec3318e63163e4ccc4df8a1d137a317c5e282370466167432c843d0ca638d455c841109b627444c58b2b11d639f43b99061189102de01c817504ce0e1c0b68e63163e26f45e282bf005607cc0f68d8d04fa13dc284843d045e063432c820f1b8e32f40e08011016e003c2d5882106b61e2427445ab82ea00ac01c8267070e05b465a8adf0df61b3c58187df0586150c54c87890fae044c3028e96887b0afc0ba802b0072099c1c3816d196a2b7c37d86631cc62c7c9998b0303da363410d89eb13e2349452b868b24da0b0c88b9324870f00e4015826703e607b46c6827d00da01f4038820d041e070c0c6841d23e602fc56289eb070e05a44de8bc5046e08bc27b821a870f00e4133807100fa09f403681f303da363410681c3083a47cc05f86f1041e06340158175070e08dc4fc89fb190e2d84999859d0b6e320438f4387824e00e4133807d00e209f403681f303da363410681c3083a47cc05f8ac513d62f645158007136a087c107818d005605d428584f7078e086c376813b045e09d416789f313f2143c2a18c95190e0b0c40f83ab0f720d0a15fc0390056099c0f981ed1b1a09f437f8adb15ca2f143fe82bf02da05a4036807d00e2083c0c68237045e13dc0638e20857f00ac0ba803904ce1bfc56f8c87266603b407c82bf070e445c5ec8071025e32ea1c3c03901fe0afc161854303da) (ReplayFast.packedGroup 6 0x27c0c48a4d030e01b405680db234a4c0c4ad86e1163227d43238d871d05027e015803908de0ef43c48599011e0a1c87781470282027c8b980310966363429b8df912b64b840db45938dc25442259c03921de027c047828725c6164a1dec02b00720a1c25983fb179631c40c490ef028e0ef227ac7cd11ce23c427a88c68b371e945d24599807250222c9ccf10af912de43288a0827f04fc96a810f130d11f63bd8818877b00cc01893f6811f00e4143808f1796384c01c808f17960fec259826d005e1f2c01582870a5e1fa440f8b21134231c40c4812721de0ec40198af0811f00e4a04802b007211bc3c4826d005e1f2c4118b171e062fb462f83bd011e14bc3c487e91e6e1f2c4118b1518c2281458c893d1642268458b8c5f17da321c25b859311ce23c451a89090a0e1a3c44d847d0fa5164e41a88371c6a15b40998c1119ae042430f44b78a5e1e243f48f370f96208c58a8c61140a2c646c38b1718be4ac48cf892110b6217c72f8507060a36143e98133151e335c3478593171d0ef601c83e9005e09b4143813f01d6408c28588c12889023e01787cb0f1214bc3f4881b162e2c847818c631342042c7da8fb9060a04d4099808f07560de41679290811f00bc7818fb5077a001c90989ad011e3c921decf03053a5152182c7cb0f121fa440d8b2113422c5c1d783b11b6a1a74168901b2426166430442a58fd200bc3e581890a16049c4cb426d84da00ac01c846f060a10043c482a5096e1fa41fa852f005e419c3e786d5103e3e2479b8b1716422c5458f885d10b63c0c4d08c6118e6248464b8e35077a04cc6d743bd8f9e0ef466b87a7021241621dec7cf077a0cdc267837b07560ddc08492a2877b1e244628b51158a2b8c52b883b0b362aca182c26d054a1b0c25b802b007211bc14385872632259c3f487890daa43b2136c6c300720a1c1fd857d00560ef4182803917960fec361828704da119c1998037240601947f443bd80720fec361896722310c1601c84b700560a94237936118d61e1c1de42a580720a945e583e90d860a1c898802a854b00ac01c83e90d860a1c2be8f5b0a720a94056830503110a963618039050e0fa42be85391eb6143c0159403263211bc3c484b712ce1b5463582a50dfa2b6c5728ad917da2644630953b060a060407581191d0e386438287e51d151c165f189b9221e402c01f8139035233ba09cc25304ae084c09c42a58072500c4b3802b18d60a9498c46db945a2d5a361c039281212cc25b802b007211bc36d87050f121b0c01c8967268d1c1601580390deb4c64a0846db80561b6c9b086c68db712cc25b802b007211bc3c486c70d871b54315802e8d6f217c48f947d12451a9e42c8c58896f12dc01c8287212e4f64333c039080200ac23783fb0f120fa41fa81b70d1619fc017810b0f9e2ff44118b1716422ae452b8653178a3c0c5f689a11542511c42a861b0bfe293c19d87e3059e14a41d5462b8f9e322a25bc8cb0cf600e4143909708020fd41fd894f016e00ac01c82a588de07b63c481b7805e06663e78c88827b2034989403983da0a944b084b7033200ac01c936100a206dc09e862b15be321c333827d07ba518a333c199005601440db81ed096e0a9409e8961285e150437585a88c57258487586fb0a821b3ca1785a8854b07b425b8199005600e49b08051036e0e1c87586fb0dfe15044aa86cf0da631dc6df88bd054a2d8c99284618f9a2632152c0510ffa27f40b4843d04860a9471a438780a22b6c5728adf17da1ff4643816902da4ccc096812900fa07cc378926d067e1f2c30d88230f4221f219fcadf190e014457287fd02d204a4096816d00fa1bc493687df0116049c30086490c96170c0f7827d0dd507be6e092c483db0664015803926c201440db878923a2088c411882103da1f143dc87df0f9a1f2c19f8ae50ffa318c0b4816d00fa07cc5078be3245e07ba19fc6fb0dfe3b1c33d8b591b81088e5908b1f0ffa31cc21e82c283db00ac01c8051036e4d848e8878910421f7c0f686fb15ca1ff40b4812704460e1c0fc833e870f00ac01c8051036e4d840f686fb15ca1ff41118169024e1e2441087df1705088e015805100724d840db81ed0df62b943fe816902da01f40f981270f1220843ef88230f2e06643e787c707ba2f8c9178541129e08147f6857e83db00ac01c936100a206dc0cc86cf0daa15044a7878910421f7c2304199805600e49b08051036e3e6c65a8e6315be2c7c0cc82230f1240b4a5286fb0dfe0b0c41188210d9e19ec34587970fbe1f9ca80898b0f8e0a2c76386450c9a188c6e685f2833300ac01c936100a23e6c7318b1f196a2b7c0dd81b7033218ac0f6841f1ae21bec37f86d3070e38d452985af23510e1e0288f9b196a2b7c37d86cf0dfe398c58f89bb192a26f45f68bc5026219643448237045e28fc27b824505b61f7c1c3864b0c8a018c6e042dba4da0ec41678d6e83db066425b802b00724d840288f9b1cc62c7c65a8adf137632544de8bc503da06ec09881b719e21a9c37d86ff266604f436786d3225210742638667104249b440f8773145a1ee44c58e351c7a1964284822f1b0a084c12282da8ccf1f7c33394648d4f00ac0dd905f0c57066425b802b00724d840288f9b1cc62c7c65a8adf137a2fb40f681bb036e18dc3158ee5119a212c353867b114a))) (q (q (ReplayFast.packedGroup 6 0x2ff407b8a33146e3c0c5fd8a1d13f62ab46398b1716be4d1431b828d050e124c3c487f726d2206c03a941e850f25b45c085390dc1051e3c4882281ef050400686f5005e00ac14382fb01ee1e240a340f781ee4eb435d42fb8282003437a87cd0a16462c015802f2aa60a1c5ec813502163ed45fe828d05f61fa4297830512da14e439542fb851a003437a802b12b61b845c084930f12334465542878dea00340a0802f0056142c08587cd06fe0a7c5d18be317fa3ed45278b55222e1dcc08587cd17fa206c58b8b2118be116c8118869118d03de14380f7146e2fec6398b5f0dfe4eb417d40f78fce1f8c07b8b5f16c2321c63993b70dfe0a969d68be281ef1f9c3f182870f9e0bec55293ad0dfe322456d877f17da262c5a98b2909ea0a94423865b0c3e185407b85fe854b104415242fb8fc61f3c5aa911709ea4edc41f8739162e2c7c5f68c730c3e185437d80f71f410a9614d850711da274c1bb42878fd21b541c141438a76071a006c3fb015e050c877802f028206241408039051a003414384b51c96429c5d38d1905323d7ca27802f02821f3c08585f70cf60a9428586ff15b62b9451c8bc506fa50149e78e0e854b3d4c4b08fd8850f00e43e7810b00561a6437f8adb17da187c2c492c6801b00bc0a083fb015e050c8778189050200e40c2812301b60034146802b050e1a6435d87df0fd24a52143c4b51c96429c7af81b7116e22cc33d8708836f11b43b482fa828702bc1fd8141005600240d28143007600cc6388beb030a0a0414685f70be219ec2e086430c821aac725870905f631ec23241478d3206da0a1c009015e0fec0a1828d218e384c01a92ff0b8217c20a1c02b07f602bc853814317d600d401592c7214d050e0048142828300bc01583f50ebe0a041468039050e0a942bc86db030a43bc0a381410566050e97f85c10d5652b20a0c3f50af200ac017875f051a0a0401c8287054a1b6c0c281410d321bfc56e893d15be321c0a184930f122b2c451894f10660e3c7a788fa8db71a6437f8adf190e2b946318e3b00da02bc72884930f1202fc644917b285607a43e3818f1edd15e61fa875f051a0a1c01581790af10a961fa875f051a0a04143802b0d321bfc5728e3b054a35042bccd9120150a9634c806d015e394424980bf18aa400c0f3428787ea1d7c14382a502f239441a483f5071d0a96143814d07ea1d7c1408039051a00bc6a080eb022a402c2e185f11e5216247ae881121d62b6c5f6861f0f962584554428787ea00bc2bc8287015e164c19982b321de3ca43828184850f15e41fa875f050200e4146802f0056050c4aa82870f961d9439486db0cf6322437f86eb0ee62b6c56f8bc518be321c8bd881f13161f7c152476587ea1d7c1408039051a00bc0a182870f9625542bc802b21fa1d9433d8c890dfe1bac3b9877f15b62b7c5e28c5f190e45ec4c582a58fae22cc42c82a5042a13dc11881930822367a3ebc833114a239c45e8bd28ecb00bc1fa8955164a37ac678843f1f160e4c382c5c320151b6e2bc83f50ebe0a0401c8593028625545928deb109e33c22c9c0af056a0cca2bcc3f50ebe0a0401c856b0af212d452284ab0286164c14386db0e0a0d3472885f50bee170c9c44705871e0e2c0bc8f048db73f4c43a8727069e52541c7459391521bac46c8c58854b2d4c56d8ae518be116c6c2850926e10a1e4aa8f83050e14dc466857f0d5e4bf2143cf83129e492c67886b31a39050e017802b0fd2050c140828d0a5e1b541c1859321da1bec3b98ae515be2b644c88c8718c216648bd92b112422d4c59a88c50826085443881af04a5050e3f4802f0056431c3af80eb0f9e0a1c35d881f0d1a2c5c58f8c731e061bec87588551f6e4dfc0a58143149d0a1e143802f0ebe1f3c86380eb0fd200ac395896712da142c2498789207e206c58b8b2116323c0c631893d1746462c7b292ab00da0a92143c7e900561b3c14385930dbd0a1e017875f218e03ac14386cf0a721c1488345398d9e1fa41c186de850f1b3c3f485390a160a1c1c1896c850f1f3c36686cf0fd21e244b8955510361b8ca7882868a7300ac4b3859312c11296863814d03123944051809701b6036429c86db0fbe129410145398a720f3c22f85848db7431c0a681891ca2036406d80970db637bc252c4a50c911b6e863814d0312394406c80970d9e1d7c4ef83cf0dbe1b6c015475fa18e402408a8e5121951cae5c0871309261e2466886c71036142c58b8b191e0624f45d191928e0b1c146fc41438056111414090c70312394404b80d7038e050a382c02b0fd21b6e1c1859321591b0e04686bf0c8e199e2e181c68c131dcc3bf871e809f1234340868d1c6a2ae42cc8b211c7632b42b385690a2e1444527842b08520784189804f229a378a2ccc81f104245ec3e387731315164e3c4910888df148c5f043bd890e4152047c4b512da446201cd3191a5500ae0158039011e1bd2143c52f256224846ed885b10be22fc41b898b29be3612136c93d2325027e36d8344811f09b42cc850b0f9a023c015803908de00bc08583bd0f12027c1f485411022053410283351b45027e1de8599007200bc085826d0a161f340478287013e199c4ad859326062c5c7818bed18be3edc8c58ba30c36408c46384b38bfe2a945aa409f805600e4237826d077a1e24017808f050e) (ReplayFast.packedGroup 6 0x398c58f89bd17da1f2c99988230c36207c3b982a485970b2c34c813d096a116c34b868d0d02050401780f70f9e3d4c8758adf190e10fe55c898085971a6409e8a45093e12ac25a847308b61a5c3468681191a0a040a0802f029610fc08587cf04ca3d4c3f4881f193a2c5c59086cf185e2f145f68c6309c23284108822f0c3e1b0c540818f134d0966a388e63163e13a20bac10302e901ae4b08f8500d508863f48264827b0b2c22d86990cf6088409e825912c20b1c2528deb275e1bb46ab425988b6088409e82cb087e0964017443f88b61f3434b868d0d021a6421f814b0a16042c5f986cf0a722c5c40f87df0c9617e430d8aaf155628e45af8fb51b3d14e60858f0317da187c8e98ba0887f1f3404381031f5a32c44de8e630ee61dfc5f68b1f0c360c2640f82a58f420a9209ec45b027a0884165869701ee09660438b02827b096411086990cf62584163942f1eb604f41f4857e827b1a6409e845b275e0b2a09ecf5b0279096611082cb08b61a6433d825912c20b1c1848195080e401a184c67b0d320b2c110825912c2328c42c845b1ea641343e7802e84b3116c34b80f70aee13a2110c2cb08b61a5c34c8641061208844aa896104b224dc0a0425988b6098c140422186120b2c22d86410d2e1a3434086990cf60504043843f0fd20654131942f29c609645e082211c6a20ec29c42598e4e096441fc83b1c69096637685390516181c12c8646907716643ebc10102f910fe165867b0d321a0434686970c820c240a080871bd6328c43b8291087e213c20e84c70ca6294c71a89f1159a1b7437d8ab115b604bc0959235178a304c10d80f9045d10fe184845b0596190433d869919461a5c0a08291094a150c43a8deb0e4e1e540438857087e1bbc46a93ad28ca36fc3d7839101d617143b2c77329e51296a1784a489d34ccc9d69117103e20843dc887c8613116c3208697061213a40ca814089d30c24165845b0c821a6433d89552a32328c6f5858710ea0fd4a3881310b0226ec731850f19e2325458f884f26661c9c9d68795222e4cd45f143098d320c244aa9416861319ec34c84e90c820b2c22d86970282098e3f4868d0d02021c184937f1c6a1d0c59087fd02da098c0b544e992c20b1c62943098fd20c2437d812b15ca13a43fe80f902d91d0e40f933303ae1ee45f146418d2e050433d8699264a1c24165845b0d2e1a3434080870c821d0c0f7c6010bea17dc2e185a3101207ba320c2cb010e116c33d86990e121a3434086410e871f2c080816d196226f465a87730efe317c56f8c8f11ce23b437d850926fe2f7a320c67b0d321c24165845b0c821c8e36a8721870e1bea320c6970e420b2c33d86410b4617bc2e18f1f1bd919061ee872710123544320472185961a5c33d8721259220242e087231eb91cae4048ef08e4743342f7470987ba2584a31464182b641fa283cdcd071d0bd61f78593015e0cc45d382e70e4e402c7a642cb8cf61a6416582f5069b0fbc4aa8b2519461504678887505623b5a17ac34d05960fbc34b864106660ac40a0845b06620f040ca850705ea3584382cdc1071d0d3616583ef0d2e190419982b10282116c19883c10a0e0ad4159867b1d8210741a6834f05ea2fe21e0c2b505660ac47ad880909960f046db450785960fbc34c867b12c215fc2838f5b0daa02f2320c2cb0d2e05041f786990cf619044b085870522141a320c45b0d2e0b2c0a08b79015219040a984cb25a5190634b819520e20bd430290c90bd61396089862c85eb04043e582f486d306dc45b42cb8d2e1a6422d867b05960da432084e500da2c0a37ac90d11cd1b6e391880902a6183c32744e58cf61a64165836907c61392320c3e3015e13961998331174e34642728637887e1d0c42b44e5916e37ac409895486d3139422d82cb0f9a1a5c34c868d0d0200341b489550fd2207c59087fd1c6a187629d80ef01f615e691a84f599ae01bc0b5436988b61f3434686810d3219ec6f5883309ea4b5c3f4881f1c6a2c5c5908c5f0ffa268447888e7122214ec07d8369246a0eba29dc16d02d201ec91a44f59bd620cc3e686fb0a16336a272c45b05961a5c34c868d0d0219ec29d89551bd620cc006857721be4eb471a8b5509ca26f462f84f48aef1a343408b211c6a1ff4272453b832a0032272cf9b21b6004c07794a685971a6422d867b244e0b2c1fd8359032a0a44a8c4359a44e0b2c1fd8961285e538c25285770a720d644b082c7285e538c64693a117821c9c3648f5086b3139407183588a731bb43648d14894b0b1c646896129c6328c43a8f3d0e4e0884a90931288b71a644b5845b094a34aa283c2c7191a15fa22dc6970d3225aca0884b50a0e116ca0945078d3225ac5be896b1551129634c896b28220fdc1fe867b08b61196a178b7c88b701840819015196a2b7c4de8bed0d2e19ec3e686fb0c3e186c36785890bf206942fb84a901650c160398b0a85f73ce46c2428787e60ad475940f78282003437a802b005e042c3e6850b01ee0bec1438b17178a3c0c5f68c5f280a4d141bd918920464f3c3d3861d068a2e845438a2a85f703dc0a683e90282003437a802f02160bec5f986cf0daa31dc3268f5512aa17042e1846505f10bee1f4800d005e0a344b68b81094a1b82143c1410f9a051c00640f782821f34006850b005600bc37a95530216)) (q (ReplayFast.packedGroup 6 0x214c877443f92920c2655485a8854b4ad42b283f1015e1d8c0c2417b8cf61a5c09e80570d1a1a0418480eb02f61f3c152843f09fe395c0a5846314ea2b6c58b92b50df6207c39186cf0fbe00d46ff864a88c72f147818bed20fa0dfc30f873d138110fe34b82a50cf60c9e04b8f22854b0a9402b817b0f9e0c24075868d0d023eb40ba8643093905ee33d86990d2e04f402b83090d1a05ec231867b0d321a5c09e8057061200a4346817b0b86003c06a80db0b82085c21f85f70b120c9c1ff81890526266c255c5cb10061d1497f43278d2e19ec34c813d00ae0c2419387cd01d60a946d6816c887f1a5c34c821712a219ec09e8057061200a4346817b0b86003c06d83270a0203ac03680af1c4e2adc301417b864e140401485f50bde01b42c4817b042e02bc5bc80bf0d8505ee03680eb1156209c695880302f6147c713432792ba166c2fa8aeb104e0c9c0bd840310050c2621f8057027a1a5c34686810d3219ec2ba87cf061216243218723091a12ac3114723815e17da382c47724c5190e3e786970d1a1a0434c8fad020605d44de8e630e5e3c0c58f881f275a328471a874b16022a044c587930b3e1e8c82c430980ae15d43e7843f0d1a1a041848fad020605d424ec9bd1cc63c0c5f68b1f0c32207c9d68a570e961e845f18aa10e622e2a184c43f0aea0c2402b813d0d2e1a3434086990cf602bc24e8beb090611dc3218b21163e32b463987051dee3c542768a508e0b140478a8eb90c81190e3e7881f0fbe1fa477b85011b3e2d8c5af8cad15563ae430a85f922a50c2602b87cf027a1a343408699091a12ac18486239dee2ae44c08b21195a15a42b384ed09f2146c52743098f9e3eb40818175137a398c3b9877f17da2c7c18486188aeb10fc02b813d0d2e1a6433d86230bea17bc2c486430e0a12342ba8aaf02161c8a2bac0290ffa32b47d6856721de34ac2ba83ec8e471a5c34c867b0bde162402b8b1115521a5c33d8f8b00ad1c162fa85ef0b12190c0578fad020626f45f68b11064f2bac5be8327285d1b0e7d689bd17da040c4ff861f0c2e1b3c3e185f91f42452a321c95d042e1f340578fad020636b2311c6970d3200a421f813d0d1a1a042e1800f08c625444ae82170a02183430188251006190c78a8a791c6a32d430e80af0309180e09e85010f9a1a5c014868d0d02188c30188ed090611dc3e9462396c62d846568c731e2a0dbc37d46038a023ccc2b486cf14f2192c65a812702d643ba231c67b0d321a5c2cd813d0c0637ac23188b08c0714043e6883311e222ac4138b632636200a231c6990d2e1704231459b8b8222ac5be942f256e33ca2bac51d0a3e3c62274c10922c1118e23188131155138653a8a7917da32d430c833d02d110fe34b843f0b8601b433d85f4887f01b434b868d0d020a9421f802921de003c0c280bf07fe01d40408bd6887f1a5c0ef806d00ae04f434686810d3219ec24e84ab1dee10fc5908cad147510fe3e7843e89571f3c09e868d0d323ccc28092b514ea29e462f8c871b3e127e2088766893b1f3c5f585f70b120d3c77b85010ad229d453c8bed18be321c30a88f111da2e5440f872d0e96166a1a7c51f0fd244dc2b342a583be076c02b82a502790cf60658bd6854b040c27f849c80af04f4017805709fe03fc15281db03be1272152c13d09fe494c0b681dd215d098e017806121fa24dc40441f58a3e548a05ec5ef295a41c437686470c42188c6a140578d2e19ec0fa80570b4600bc6e086230b8617d46e684a90c921b3c37690fd017a202202bc69703ea16942d1813d005e19ec6a1862104c61c9c2e085f5067a015c5bc8151101e3b1c836928d156105460a890c884c707d434b8d430c42169413185c3001e0d4435986b51eda190c074426383ea188434b85a50b4604f4017867b0bea01b402b8b7904c61b3c3768ab10262202483642638b4a168c0178061202e180c36d90fd032a41c202bc48d016612a402b86cf0dda1924673852121f907d634b867b0bde170c6e08dec827b1a5c34c867b08b604f425a84ab148a0b2c11082a509d2098c4aa8cf103ea0964377849f09ce0d3c62c95590e46229c2d187470bde0e1431a862c893f098c22d8699027a12d416584e903ea09643778697044212ac4aa82a5148a127c33d86c30aea1c1439185a30bde170c27047238e4e21d47e944e189c217ba382c80511ae3db2270cdc1038e552c27046c38d3204f425a82cb054a098c0fa845b09d20964043868d0d020e3c075816d196a2b7c320d2d70df507d634c813d0956098c6788955054a088425a82cb148a1a5c33d83dd068e3f1c14881f502aa1c122bbc42d108d07d61a383dd18fe07d42bb912a84c713a415282210d3204f425a82cb08b61a5c33d82630e46291425a834707ba0e3c1c58dc1023605546f88c7f0aef168c034805b0be514e61c794e1071513a634c8961027a291411088d31c9d0a961108699027a12d41658087148a12ac22d93af1606255467888cd1db211c4453866b18b220342038df905221bba110c699027a12d4165808708b61a34340867b054a0882252c7a9181a0de2110c961096a04040b68cb515be29142558221094a33c446686eb25f91296080816d196a2b7c875883f04c908863ef806b21d60882035c961148a23349cc806a854b1a6409e84b508b60b2c043810102da) (q (ReplayFast.packedGroup 6 0x3e8413a402d8c9e013c04380570d1a1a043b3877f0ee602cc01687d7103d00b633d86990d2e013c0bf864f01be04f420587df005a00ea164ca0f16562f8c15788470f3e0c4c473844f29322d8a01dc6970b8205fc0bd813d0d320e446a88349068e1c9c00785a70e8e212c427849f09e213f420e8445284900b62e0802d0bee00ec3a2800f05fa0b246f887270c1e054c20b8deb116e192c409892881671eec5d2402d805a02ca3b3c04f010e04f4246864f00ae1a3434083510542208c3dd87670b322e923b3ca211cc64fc21a8c04f010e04f42468b21064e1ff4631816b04b3012c18c40df8d2e17040bd867b04b217dc036876716f2037c1a887df009e193c0bd805701d603640b68e431cc62c7c40f87bb0f8e1f2c7a588090eb643f206fc6970b8219ec12c85f70ece037c5bc806d009e05ec02b83511077036c92c8e42904f03ac1a8c38f07260d44a674507869237bc18f838a81bf1a5c5bc817b01be141a3b3c04f02fe05ec0598f1f22a9190e09e868d0d024eb496b8519149d127e02b864f0f9604f434c868d256a29d453c8a7b18be321c6398d9f093e1bea12cc6970b82193c0bf804f02f61a6433d88270c861c9c3b3803b05fa0b240078df1082e183c1a88deb116e0be440990fd125222ec4958f9504b20f423b3c6970b82190c393817f02f60e2c1a8800f006a0e4a321c04f010e193c0bf817b0d2e015c34686810e521d142d3800f1c6a0e2c1a487670c861eec4c548278d2e17ac2e0817f02f6015c413883b056616c241dc69702f605fc413872725fe3b12413c2b50b4e4bfca2d800e8c9f05fc0bd86970cf60384152864f0d8717d4255c5f70b8212ac415464f8d2e1a640bd941312ba0384797804f027a015c03693870a3e396a21fc6cf0daa452a0bfc17b0d2e19ec2e1817f054a4d720bfc6970b8600fc027817b0cf61a6402b868d0d0205fc04e85f30b12183421f87bb22f62c5c5f6864e8c1b0f6c0ac82e706620cb45df82b5068e118e4048dee887f10fc33d86970d3205fc2e1809d0be61624027803f0012015c346868108c61b0c3e3875b0c191ebe5df8f3c8eb704f402780570d1a1a049bf87e90a3e38d45aa8be3104a2084a918b21162a120c23b8cad0f5e318452785650eb6133c48e48258a3e1d443a687af16e22474462880f899e13642b2897f07551ebe3fe89a10a760ec407e92348d87162401f80090c9e2fb458b8d470c19118e02786990d2e015c34686810f96193c5f68aab16be2c5c40f86c30fd2118a361c81f10461f9c396950c88c7239c47884cf275a523221fc67b0d2e1a640bf85c3013a17cc2c4813d009e00fc004817b00ae1a3434086fb15b62b9456f8ad917da32b46438c61087e118c30687cb0c9f187c07e94228c1b252455485b088c71c143f4851f103e20842b38565124624843e384830e9a133c5d8443f87b60564173833108e62efc673850f0b0505fe09e804f007e1a6402b868d0d021234043832702fe10fc2318ae50df60a8430687cb1292075c8fb460d854242ac411443f854200fc3dd881f0f421f843cf89490c1a1bec329864f155e32b421f85668c9f180c30d80fd0de105fe02b804f010e05fc721460d95b62b945f68c5f0ffa186c47688e728ee03c427e897d18b9118e15087fd18c605b4a3b859901e235ea0bfc057027a013c01f8327010e1234346868102fe29d453c8bed196a180ca3b8bd682ff1b3c02b86990d2e04f4027803f064e021c24685c30d1a1a0495a85670a1e10fc5578ae502fe0564301846318ee43ac306446385421b0c3d787cb09921b3c246880f10421dcc231851b1022193a407c6cf0fbe2464327c64f0d622d723d7c81f104624643b98b0c8d87143c36787bb103e1f7c48c860d9e7636fa301c2a101e205b44df8a1d0b322e943dd85fb0c3516663b983190eae20820bfc057064e05fa2bac7730fce2082231c08713161c7c4eb8d850de206fc21594771102078221fc2a10ffa318c0b5816d28ee030412680070de226d409d8fc322f61c7a193c04f010e015c346868116421ff40b5816d28ee4f6a027c67b0d2e0c9c0bd86970cf6118c02782a5842e504a027c13d0cf61a6434b817b08c61234805804f1a8215d45908cad054a140c21f45758cf61a5c0bd84632016013c6a0817f00ad0a863e393b482ff16643e386c2809f1a5c09e817b0cf6118c24680a31ca243bc4078603009e1834325404f827a19ec34b817b08c612344078603014643bc728806d0aea05fc027851d0541013e3ef813d091a015c2b38a77143a013a150c50f0541180e3678ce72572147437745758fbe203c34b80a321de3944036817b201619ec34c846300ae15d436788250f5e039c32385c10e4e0e5430187cb0ecd15d64078697027a05ec805867b08c6123402b86fb19ce43b45728adf0efe318c6568c87054a45ec2ba482582f60e3a407c6971ca205ec24e4805840a37bc326876b25991276805849c8ecf4eb409e848d00ae1b0c5908c63195a013c2b383a3222e0c6439883128d87208c3bf8598887f159c8a6843f0a3e1bba321c13d091a16647868fc28c472134425854f0b51166602b868d0d024eb471a91170b3110fe2b3850f0a3e10fa301c84b1e0117be377843e8aeb13240368e51093a3f0c28b871f09f635ba24ec3df1e61118e80583f1015e2fac2fa81850b82) (ReplayFast.packedGroup 6 0x11cc4348761114a254428f91af00da396a452c8530842109c21188690902107c43e48818566003a43ec15b1006499a434c7cd0206306c1bf48538846109c2108425083e11cc015848b090e214c6468869005a21f41fe896b0b0a0a040808bc690fb00ac01687cb19b921a6646896d050a368484591cd07c60fec3e6810306fe3c0c58b8d4712da0a147d748538056121c2458421084a107c239886912da214c7ad83e30b0a0a34080823713f62d8443e87cb283121f61f1896d1fa1214e015848b10d2121c42983fb011d21a6434802a90a71084212885290d300b49b087cb0dfe2f34a0c48538262040411b8f6113f1213e3e6837e907f1f34081882786fe3f240b448258d464fa23f8d4e9009e1f5e2b285690a2a12146b74455850a30ea084c10908a91d9e5e2821b04651d6e4908753123d1c9623a85668deb00a44d946db8f9a1404081816900821a645578ae51622186c37d86ff0caa0064331833c8d33010451c8cad06fe0dec2b485650846005c06492548d2f4fc4030468d824e05a40a6468181065172327cfef0c05190e66695308c1f137c3db400980120acc49a92fe8c0710745df94728be72574a1443518e0a41cc1a845ef81fa51e22bbc2e7013a0cc227ac48308ee35ba24fc39129ae35ba1c8c47724150d7e5248a6d0a610c4e95f8b20859303ac805803f223507ae2a682e483bf402c57382e7070a0f3a0edc80d02f7471c81b40df8f8a0d7a02bc1911891013e27884fd1add00b609e868d0d021a6402b804f0c9e00b43e580df275a2cac71a8313104607ac0bd89bd18be239c16488ec82f71a6434b813d00ae013c327802d0f960c4c40f88230e96037c9d686810d1a38d40f58ca115022c4c580817b01661fc438d87a10f26076c2468087093e51dc50d84f109fa077a189c6810d1a38d406f8057009e2c8458f87fd18e61bec96b914101fa03c49e284f483d72c4c5aa87cb1046207c3a5879f0fe22f8c46380b30e5a13c40f542c9885a345a0edcbed0c3618540ed8bed18be185439c88e683b703f42cf40df80ae00b432786990d1a1a0406f82c90fca2e941648057005a193c09e868d0d020c4c55c81da86bf2b6c56f8c5f190e239c396882286271f2c53a8a7914f6317c6438c7310461bec39686f48593193c02b802d0f9604f43468383103e4dfc5908cad03b71c141a8817f89e251fa06fc7cb0e361f8445f8383103e4dfc58b8b2b18be239c2bb9124805b04f432786990d2e015c9d68b0105920c4c1af8b21005a1c7438d87bb0f26208a016c13d0cf61a6434b8057009e193c9d682c90d021a3471a817b02fe0c4c1af8b210722076c1a88a79196a0f6c01680df0fca262c39485ef08320d1c301800f16f20acc2f980351859180e3ef83db0016491c1019141174e209a2f7c3db177e169c20e8d1906622de405483490405169e7ed84179db61c9a06fc13d0d321a5c02b804f0c9e4eb416486810d1a38d40bd817f06260d7c590839103b60d4453c8cb507b62dc4016881f10421f1c5f187490e9a169c2638515177e248c20b86cf0daa1c9c404815b0db6499c5bc80de8b4f04f434c869700ae4eb45aa82c902f6013c0bf864f0d021a3471a831306be2dc45908821103e1f1c5f1874d09761d241c881db06a229e465a8a75178a0f6c52788c5083e246c48e86d50a1e056c1728809082e0ad45df8b670b0512ee209851b1ca90e465aa87e922f6207c41087c7104a2f8a0edc13d00ae013c9d682c906be2b940b0870514ea29e40808bc5196a43ac0b681691a96076c063822e86bf32b4382816106a31c142b292390ad10c9e1ed8b9b10110c4e16486810d1a38d49d6813d009e193c02b848d010e0d443dd87e1103e2c8419387fd18c632b464f8705256a159c025851529760c4a1a8c2c90d021a3471a93ad0c9e015c3b2835103ae0a844c542c98cf61a6434b813d00ae013c32793ad0d021a3471a82c90722015c027867b0d321a5c09e864f005a4eb4340868d1c6a0d7c25d8101052e05fc688894907aa450465a8adf0df61b3c2d388bb285e15342d445a78d3204f456f86fb14f20b242398bbf0ad2159c26384fb0c8512ee4a48cf30e4e43f44648c2886bf2524392880b10ea328c458835f08be213425d8391174d105e2f783db056a169c199800f00da209c0b642f9882e0be476d45ef856a28f22bcc2e507b635443db8def09c64f321c8cb0116aa02cc65a8e6314f22c7c1c887e9103e20843e3917b104a1e4a1c8c39108e6120c23b93df1e790e462b385690a2e0582164d3ad009e021c09e848d00ae040472192bb19c613bc27d81610a36190a0efc2c9149d037e20c82b11e4102ce29d80fd01e215e201dc51f16b900b634c802d0076077c0bd80df07b604f40598a7b0ace45342b4850f0a3e140c2f742fd8c463c02059c057009e040434686811cc614ec71a403b8c9e015c05987bb009e0404721816d196a29e401d40b382f6037c01683db009e193c02b868d0d0204040b68cb1137a398c5f68b1f0c3e207c397954c80771b3c0bd80df005a0f6c34b86990b8204f4327867b00ae1f1c3e5875b12923c0442586230e4e45342398938805b037c09e804f0c9e05fc33d869700ae1a34340848d010e102c01680eb1e3e05b467185f7052e390c4de8e630a1e162401a86cf17da2c7c007861f0c2e180c0a980d70f76))))) (q (q (q (ReplayFast.packedGroup 6 0x157a3a2c503187e1f2c71545ef8f9a042c5e28f0318be08dc119837f11e2197c74e8c471cf914ee4b18c38873709fc351830b8dc60f5a143c4d7019a0f4a10fc04f00c2040c0b4816d1f36049c036830b050e022c246848f0d4a087a143c28700c2040c0b4812b02da01047cd839b24ee27b437f8adb15ca2f1465684ff0466479c2b2439b86160a1c030810302d204ac0b68041024e3e6c02786ff15b62b945f68cad073611dc241853b1b0a14442768564873701b4030821f01221a9400c8479090a187c30b87c31a7e17fc78a8aa109da1052185c28700c2040c0b4812b02da0104027895d12961bfc248848f08f2121456d8ae517da32b478a936f09da02446c280191546187c30b87c30bfd0a1e027830b15ca32b414391c912950a1e0278061020605b47cd802d0cf601b40b48127050e087e10f8d0f0be90a1e030810302d204ac0b680410cfa0a1a185c02d00c2040c0b4812b02da010402786fb061625744a5848f08f21214816868b01224dfc00b8a4f09da0cdc9f28f1486171b3c016867b00c2040c0b6806d02d204ac0938f9b009e0c2c10fc0290bea17dc4d985c10b36170c5be8745043e46ac5cf430b8cc60184081816d02d20104143c68924ee38d2027c06102061f342808377009e0a1c7e585ef02d205b4020839b0dfe1d8443488f1002e0c2c5af80911556175c30f47618cf611cc41988951bd517be28087cd137a32d47818c5f14f22b7c7dc88f10aca1bfc37d8657088e48ea143c045050e14043e685ef137a32d462f8a7915be23c478a86ff112a25422f7c0450f9a0a1c2808fcb009e040c7d681690db604bc4a8848f07361bfc81688950122005c434439b95b62b947818cad07360dea143c04502061f341bb802b08b60a1c4b589590dfe11fc3668ae51b0a1ff430e4287808a00ac22d899d288101160228473050e011401693f4854b4de4199428780da021c8d7404f805a0ddc23b86ff15ca1ff46568853149e361429d80fd0bde48d40378cba808b00ac027848f07e611e4152804506ee11cc14386ff15ca1ff46568853149e17640589438850f00ac24783f308e619ec34a8ee928a20cca027c2a5008a00ac1bb847311b22b9437f86fb0cf6198c1438475009e14442ae8d6f119e26f45e28101046e1964329404f88e60114152802b11b22b9437f867b050e1bec3318377009e13c44298a7514f22f1465a94770202269411b404f805611cc02282a511b22b9437f867b050e11d41bb88cf196a29e42b2802b0dfe1bec1bb84750cc6013a143c3f3050e1d84651832b013206da46cc02b06ee1ff46568853119e145c61f48cf9b0a333ca3b9235193d214e278926a8ec30fcc1438332854b00ac28182a48bb3300c2f7846d82d205b40958304854b00ac28f804506ee159453a8a7314f62fb462f8c9518c231cc37f86fb0cc6236415287d30d12504a152c67b08e623ac4678833112a52d2022c02b06ee01142ec87610dfe1bec331846d0a3e25d42b28a7514e62fb462f8c9518c2236442982a50d124dfc3e98b2b1891236633184130892113446788bf121a0ec41d5812b025e4a1c1a18a2714ae2b1432a80fd0c2d233e47588ed123a195c39987bf23f1214e24c8a6114a6292432b921688db1bfc37d86630d9e11cc4a8848f08f21a2c774889507e60cc419982b1056a153c3f988530aca29d462f88eb117a251c329846d1af9214e2888d6f25cd1d86015837715ca1ff465685650a22145c28f8d8512a2123ca9483f308e6049c09592350dde303c00880fd1e7202c4676863906661704a67404f805613c40278ce10ca6297c34482a509311766281802a808b0ddc831851d037604c44a884790bb213c40278a4f1b0a28a43b08ae50ffa26840b5816901fa03c45ec8045160d1d8637f94a52659176609884731d7229e465a816b00da46ba1bbc421084e108c4298483090a22941bb88690bb206ec75c8a7518be23c43e589510ec1176621084270846214c2ec837710d2229424084850906109423983db11ae0d24467876112a21b5437d8adb178a50841c748cf88e6214c24184810842109c211837710d2235c0a988ce91af0f6c813921491ab45e400748cf8842109c21188530bb20ddc4348481083e1f2ca0c93ab16be53ec172484f87b6409c42781531af1213e1ed8333056640a21bbc853114a176424084850906108c21080670f9a50645b18b5f16c228e46568c8718e63ae41f283770df61b5479743779d721f3440f93ab06ee15943ef83350ec608122ecc8a510a612142418421109e176403387cb28dd23263f483e5185517662ec884f90a61214240918f084610842128101046e27e45fd884f090a1204458c969180d229642984850906229445888c38d4625a416048b190a6120c2ec848500ce1f2c211842102160dfc5fd8b5f2831176608087cb0bb222c44de45d990a61f2c2408485084e10842ec881f162e22c662f94188f2702640e0820c8bb31f2c47894690e961f2c4788b5f1556187c30d872f0f42299c57f87930bb205b2452c853090212142418423084e108445287cb11e22d8c5af8b610ffa28e45558c8718e622c441186ff020205a40b6861f0c36032c2ed804100320242458cd2100cd229642984850906108c2138421114a019c3e688f116c628e41bf810b00cd229642984850902120c21184270842) (ReplayFast.packedGroup 6 0x49a206fc0df1975103e92f9266833b15a453d8c730dfe1bec331802d14f2321c65a8a7518be2f140ce82310466196407c810100c2167452b8cd3203e2d4420888eb1222231a0cec663048a134c0ce822501da269c81283d3122227ac475884114ad06760b480c7033907be2b48a7b18e61bfc37d866314f2321c65a8a7518be2f14207841303de146c4d289a702d208dc0b680c70082288a4d3c101044a0184812859d13d627c452b8b570cae3e724d2c56914f631cc37f86fb0cc600b453a8bc5134907be209840f0ad229ec63986ff0df6198c0168a75178a07bc4d2c231046619643a1c0f919a507be53c8cb503de03b4225c0c702d107be53d8c730df61bfc331802d14f2321c53a8c5f178a086c4f589ed13e2349452b8a2916ae196432b823711e223ac08080ff0f32231c0308343121a1f143a181ee847708dc080806101da03fc11d8413088e11d423b8c3f14f229ec6438c730b3a1bfc37d8663204a27ac4f689f114ae28a45ab8657068623c447587c5118e07be0f78ae2847708dc0808061046203b407f80f90476104424084832832109c93c87b90f8a23ac5148cd713160d0c01f902513e22d5c46381ef0a3e40da0f7c0610fca30fc5398a7914f632546438c7310421bfc87087510cf602c41d581ee84770f4c26984db187e23ac53d8c730dfe1bec44a86570cc632845918c4881bf08ec06f802b0a061bfc56d8ae515be2f1462f8cad190e08dc11880f900a203b42b2856909a6111c93c9235089612141e9444b8056140c118823700a203b42698447089629b408080610b3a14c44d28ccf1ade4ccc0eb871e934b11cc281823701fe04040288127083e120493388fd90d22022225c9e9043508ee633914881bf078c06f8249140608ea06fc1e3009207a422588fd01f204040768bd9158a01840038b2b078e27ac37f89d515b62b7c0df8bc518be321c3288231204a104426d88eb1892037c449899b8b6e208247ec1e303d2112c47e822f046e031c27b850907a508ee028823b045d266637589979db216a24c6c7c70f9e0aba4c4c51d19d525fe16880750631251e0438a7c91ef095412781af0db119ae246802d22bd17363f487df005623dc484806b0dc207b404380510262058c4de89bf17da361c335894712721f2c30d861f0bf216242e6869f0c9619142e1815d259217da2e6c9090fbe1fa447b806b03da0144335802b010e04c40b189bd178a26fc6338d87128e24e448d8bed0f96187c4dd87e70fc61e2c70d871f222e25fc2e68981a2de3fdc6b7497f9862179434291a292a3192c32285b300c630c4972815c92731fa4370802b1e9224e450b49478cd600ac3ef87e911ee242403581ed010e01440988163137e287463389bb1a3e1f9c3f184930f1239d462a831906360e8c168874123223ab2335c02b0fbe1fa447b890900d607b404380510262058c4df8d870dc219ac365870d127242ec465860117a611a432285c110fd24e633d80870fd21b843ef878b0bca227e2d990168cd724243ef87e911ee01ac0f6805100561f8c44f878b0cd622a63638b5c913f23dc03587e90dc2227c34f83b4913f23dc484806b0fbe1fa40f680511152216401580870262058c4df893d143a319c249878918aa0c6c49c867b22de07a444f81930e763a5249cc7e912531b841da48a98fd21b843ef90448cd7021c0988163137e361c633869b092631549cf88e31956544a0f6c6e1051a1c5438986c7005603dc35986b10d5a2f4c325864510ea3e8a035c909005604f4494802f00d603dc3e5878b191101ae494802b027a1fa4035850f0cd607b47a9466b925200bc015813d1212050437f808d0f161f9c3f18ae515be264463188f90d02238c2f28f6f222e00140998a9120a616fa035c92911ee1fa43ef893912a23d4c4a383f50cd615fc454806a92a32b7c47c8c8715ca318c71d8929005e00ac09e89090fc6124c3c482a1033232ac6898140928f3d4c52283f50afd24e60158935827a1bfa495c8cd2495247e3f486eb123d24a6015813d1212021c7a3490991ee1fa42a186ef28ca242446549278fd21bbc2a1891f91965192484c02b11ee1fa42a182db050a04f414086ef28ca22f437f80df1212445a47bc02b0fd2256c4a78955027a1e24993924085b71fa437787df28ca25141cb8d110d7a546a02bc5752666207c3dc8be30f9620843c4802b010e24244b692e9032a01440988e77137a26ec5e28c5f192a4ccc2ba881f0f72262c410878911ee246c02b85091ade14a416d405792362ca45a98e3d046e19444638056923713dc10a8232921300ac043813d0dfe32ec572812b025e1ff45ec80f911c9240688b81f3025604bc2db48f7a66615d438f87e324d923ce281884b16425454479484b995a484442548f38a062b945908b630dfe1bec2ce85752666198c4c58be315a2239465a8a7919321b72472c16902da04ac09790d690971ff4656816902da5074429812b025e4e0a307c8cb091e2524472887510ee23cc425884d0e4e1074375860b0c1e36fa479c48f08e625246f548e5929230a2470cadf11f22b946568c631c761e2c246915f011a07a495a8319085613241d18dd091b302343c5848d1e164ad453b8c67143a361c0f3934f0bce1794010865d0b4219d48e9486987b60ad4199832b29aa016c6e0476189f6064424181e518d2)) (q (ReplayFast.packedGroup 6 0xdfa112c0c901820dea0e2c6a312a6332a061c825011601843c580c30dfe32ec6448ae515be1f143fe8c8711f235fc0b6882101da03e42db40c38116018408b878b0a06030c2b48cb303de29dc4f980ed01f2067450e86f104b23302061c1170d1219f40e2808b08ea12040618ae50c81030e28187fd13fa32b411d816d187e08940614407943a361c9ab8317004a178211dc7fd13fa05b43a18230838b018408b89770116071406f86ff15ca1ff4656816d003636f20e2c061022e1e2c33e8689038a1f34280882324a22c820e2c061022e1e2c11d88330a0607142b481ef033a29d4a918ce718be243447541c58cfa07143e28a32847719f40458061022e1e2c11d85031b7a32cc0f78a3314ee27cc07680f9033a1f1450e8a110de24d5c0258cc0847719ec030811712ee11cc6f541c58d1219f424084750fa625dc3c5850314661ee40e2882122662c5c00d823a838b1f944e8871f165249346268c48822f00bc0e2802b022e104c4b386cb0dbe281a114cb47168a29846398e52838b0714209805123a10716017811700c20994209853312ce0a144568543038a101c6fc41c5850a259c365802b120608a447f8581087637041cb81c5098122b6030802b0826124c34d8117011a1e2c3f48f0f2a7e2c8458c8c631b0e24f4893857111463e34218865b230d229e8c288488a67045c03082650056104c34d89091abd104e209802e8913229c761441380c2104c08b89610912101c299892708a9122608b89610a661b2c5848c5111fe12241428c8d0dc61c4445685808a67018420981170a66249e49b905e8a6700ac09e8413022e258403089271abd104e209802e888714cc7ad8a45109a110a209c11700c20994015808d0f1601440b689bf1b0e104c49cc6cb127219ec2f386011bbd24e6365896120b5171e2a08c1c8827018408b826500560234028816d1cc62c7c4b082911f8e09f43758541132d0cfe07d81f2822f00bc19f802b082600ac19f84930d36018408b808d0f16173451e89af151a208478789e1168603b400e812f163207a40f388a30de2361c6138a891ec50cfe017833f12da018408b802b0b8e51c44df8e631b0e2c7c49c953e8b8f0cfc08cc2850f55045e017802b0232045c209c06109261a6c3c580511d12205c4d7939f137e1ee43e2875718ce361c49e8be3231a449c4518a871ec50466017811700c200ac046878b00a23a244de89bf1cc62f146338d87163e04647fb916f082617922b9c6e11022405a209c05100c232c42e293330f721d544c5891b1b0904660158117067e01440308e891cc62c7c046878b0cf61a14348805100c217144b694d900c24ccc0bb4117867e0a1429f857307d205242098d8f220a046408b805900b6393498f85c7079d15ce015857309261a6c030853f067e0a140468a3d13c2079c0d483b8947b124c34d808d0f1632d46438a1f11f23a246c98d7f10424ccc18d8571148d0ee637183b88ae70cfc1428a170f9a25b4015808d00c24d443c58572867f00ac030813d147e29f419f8a3d005d29f60178061011a1e2c2954a618ffa38eca54433f867e00ba526c8c11b090cfe0158a3f00c204f43c5863d067e25541488fc6867f018419f8e8e94970b3c7d24a3f947e0184017802b027a02343c580df0dfe063c65d8c8915ca2b7c3e287fd11f205b46bf8a4781da16da51fc061005604f46af4a3d826217345464a358f0e4f1c590882294071f7c308864a906b140c2488dbd14ea29e462f8c8711e2462441a8e351c6627445014a338a061e2c045882319622c5c59080f9178a317c65688ed11e24ad492b88c1203e34948124a298ab64ad2513d1371c59285e4b68fc694071dbc40d4413850a05241f48186868b1f34287854b0aca107c53a8bc51e06317c4f48233046e0dec20980cd068927ce53c8c8714ee287453a8c5f0b3a4ccc2cc871e93d31f345e28f0304660a1c1bd49e789221e1c66349df8b4620221a2c7cd06f623b447887a70cbe52cc1a248ef9f5223ba4edc47b05aa0c624ebc62d0c0a1f7c0308821163e31cc37f867b005a366caa749d59a861a944ea86070c0a41e24eac6af1d2d274e9d9922f29921c7a4e8c7e10fca262a4e6c8750b9127164e28d7910220f6c28349c5902207ac158841907b63c724e0c31f1bdd26d63e3877d19112696016810b09fe1bdc56d8ae5178a38ec9a294051d2524466df88cd116f375c79e48578ad208dc2128a228caf09ec9f745af93f62d845278bc515b61bfc37d85af0cc62b4c36e45afa6fe244432b88ea818708dc11880c309a60f4a251c4470a062f1425184d30461128e2818bc5046e08c406183d2884f326486985030ad2128c2d78427084a215c62f823b11e21f34033485780c22b6c58b86ff0d1219f455c8857298d16be03085030ad2214c8698c99187e145c2518a4f1b0a333c56985af163e31cc37f86fb0cfa1b72251c6e904fe254c25148578a0601842b48853187e145c527842716aa215c3be8d9d222e1ee44d2881e90af19ec281856910a630fc28b8a4f09021094241841f08e6326486991bd0162209489685f704f6168c4d3823b10ae26f445b816910ea03fc4d6423b8a062f1462f823a935b18046b086ef188217dc6e09071203a350a4d3c6010bee4be496d49a58a062c5c5908c5f195a23c4475885321a61ee4463484192c2) (q (ReplayFast.packedGroup 6 0x2240b080c10df64ec49bf440b8a0622b42ae842100c200741d187e90816114427784ff199e11242268481103e2c8458a89a118c20eac48e87a7118a43845a944818ee21df43f4848107560ec4064879d098a0d0a240cd3b14851146030840b0a0622b400e83a30fd21574210867d0bb61a242778ccf08921134228881f16421ff4601816b246205b2228c7e908a22dc448e87990e0111463fe89a1180605ac0b683ab025603e43ce84508817140c4568061003a0e8c3f48821163e31cc37f80610a0622b400e83a30fd2208458a8c61164232b44d0855d08421a2427784ff18de4664667812b0756113448e89230f4e4dfc5158342874713fc834411781321832061c7b90dfe1f846a940c195ca2b7c3fe88f902d605b46bf85e70182007c5ec401d805e0e8c00e81170186014490043a3874600ba1d2c6cb129a365a1d1c01d022e030c24780610f16022c2038b211042208c3cb805102da338c4df85190a26287418d859908521cdc5d8401d803a00ba1c6d2130759012e045878b074a15a200ec061022e012c205808b003a030c247878b071a0e8c1d286e30d964764287851f129a03146fd934311fe240c46686130a720e4c0898360871b012c00e81170186123c030878b071a09fc0fa80c4874b29dc53c8a1d196a321c18c8d93074a20821c6c1170186123ca6d404b822e0184061804b071a1a6c71489e70e6a23621c6c04b0116007408b80c3091e01843c584810d2a48042b48a7714f229ec50e8d87196a31cc18d83190bca0e346c9404b8096045c04580c3091e149c8dd8ce28a4f012c08b852701861a6c045848f00c21e2c264814709f613fc6c28a151c2203ac6e0939f135e00fc3ab82e28a4f022c00e80610f16012c24044cd929a332a240c27f0d96018430086e3018a280c2e280eb0c5d012e06186950116045c24780610f16012c53b8a7914f628746c38cb518e60c6c18c85e51b2605b41c6c6fd0ae219b4060838c8097030c08b80610f16123c04586951c8a051c26484fb149229b4298804b16322c7c49e8c7323f5051e227845306324db4450404b8f16208c4108e4501162464a7485330e850076017811701860184240808b091e1e2c9008e0314ee29e450e8cb5190e0c6c18c8d93028e4ccc2cc801d0096030429344818a06045a238ce8d0fb9030e061802e84b3549c2b2423b8a9a203460e40c38186022c08b823b04b204c428e8cc084b308ec12c80c304aa045c0458051278108ee12c80c30116018408b878b080e2c8441087df00a205b465a8a7904761fa428e84710dd6159c75a860e8477018408b80c3011609643c58407164201440b68cb514f220843ef823b0d96257c48188ff090214842b386df19f61c32240c84d0a9a4d4a203c7fd00a205b211dc2590186022c03081170f162084411805102da26ec4df8cb51a3e318450e8a7915be08ec12acd710a9a266211dc2d501161e2c29086d51d1e159c33e86890902101c12a812d04762ae42678b37189d101e2668a5085ab146439242598186022c03081170f1609640288503278217146588e27257632cc3e687b90f8a144c24082d50d460d6e4a994d885ab022c3c58d851ade28344c587570eaa101c4df8add1b2609347ef867d15150966045878b0a3211d42b38ce314ee29e450e8cb5190e0c6c18c8d9310464ccc2cc801d05aa04a429340c3805e018408b80c30cd60d6c12c88e12576243607594ca86b7045c06180610cd61e2c1ad88ad29961fa4075913291c3018408b80c30cd60964365895f1e8a20249a6466b811a12343c5850325764ad407680f914ee29e450e8cb5190e0c646c98821266623820fac7e903e90e8e046848d0f1600b43358d5f074e0e8c4cf816a91c3012c2db4825805a1e2c56f88e11f25030e01780c3104a1cf41adc06106b622b66b8854f13312096061873d0186096239ec6cb0223257c13f811084b3104c0458061022e1e2c12c873d104632c45908b19163e03b43fe8cad1b0e31cc45688248e7b018408b808b0f16104c39e882501da4a7c2e28cb30a36145448c84810e851cf603081170f161cf44108b2116322c7c3fe8cad1b0e31cc456cd7f24ae1a249bf86fa8e7b018408b890d0f16022c45687e10fca14cc28a873c921b022c3c58481242229dc53c8a1d196a0c640258d928a673614527853313a11cf6000808b00c2045c3c58cc10aca012c0268a77143a361c18b85e10bca1cf432a8d4c915b146c23a82d51eea1592412c08b0f161904412882122662c8407c91a6904b145428d808b0f1624643a18c9124211d0e3f28d85151e46844e846419982389c09dc13b01f226da12cc061022e1e2c209825910462c8458f8cad18e6322437d867d0d124dfc32981610a364c5a12cc11709f613bc030808b0f16104c12c800501da05b42e289bf143a08ec28d847519c508ee3f28d85142a08ec4e844138aa2266212cc08b0f160964209851b08ea0b547c74413800213ec277878b02c2361429989d1183e20842098d5a8a67022c3c587350e6e104c2f38a9d0ffa318c6c9804b062d104e045868926fe1bec5588ae50096539212cc2590a3611d467185672a4603e453b87e10fca2f6450e8be30e6e0c6a12cc4fb09de05846c289b917b2285409d80f902d617144df87e513a2287411dc2e30e6e0c5a061c0c3005d04165ec9291020a) (ReplayFast.packedGroup 6 0x1a543c38bd90de246f45498a7714f229ec6c38c8718e6179441086fd0eaa19b42df41558f0e0554076812b199205a428b8511196a398c53c8b1f237a15a44108823152212146b7852682ab01cc3c3807f060a1bc48de8a9314f2321c41085271045006e04c801b018205549f6851f0aca33047138a7b025e04ac07c8c7319ae1bec36893e11c69055604c801b01824fb4030851f04b215942ed8ce88133030404c86951d6202640aa80ff206a01843c3853300fe01cc03080c10d2a081c81645a18d2a01843c38a9d168e2e7445088990b421214453420781fe2b9456f87fd190e05a4a64844b0b6d055604c80610f0e006c00e83db040e15440aa85d30b8a1f7c8e38dc10b4d174e00d8099040e00741ed80eb0b4f34142c1c81102b607aa0aac551003a0f6c03685a71b820b9c0aa858308ae0cc22d3c3db1a0a3fbc8ed841c840f00741ed806112f2056c2e987df24ce0ac477690371c8e35e41738ebe8133006c06084130132169c07f82068b4f00b40448e891966389c4de8cb508ee120c28a8bc515be293c7368a5a840f007425180eb040d128e25788690b4d026600d841300c2030400e809901fe05dc929816d1c4e111c4de8e630a2a2f147818b1f199e4ecc211842506ea08b40bdc0cd13dd05de07f807300fe05dc0bd84a31b3a4ecc3de85ae894703fc225830482f703fc0bd84a3104616be3ee8b2082f705ec41044a38f7a1f2407f87e50e3e1bc4225c6ff15b62b945e287fd089608ca0bbc67d0d12176c0bd882110461f240bb417b81fe2c5c5908bc5195a15a42b284470a2a333c2128236813300741ed817b013235e46e0814f06923bb47f78bd482f70f6c25c84811b823414327401b80c2030400d817b094630fc4298569084e145c2418089005a16bc6c28cbb269648d2251ca7514f229ec62f8cb5190e31cc2ce8c030dfe128c0b5816d025603e45ec87919b3a531a251c07f0bb6208ca6388210f8a0c1448080ed02d1006e3c386950dfe2054644852b15b62b9456f87c500e601fc5e287fd195a321c61f856910421214251801b02d208cc0edc0c70b6d05ee3c8855100c2030400e879d07b6076c01686ff15ca1ff474480eb29ba05ea0edc3db0aa212e443481da8f3b2c0c07f87cd00e61e742ed86ff15b62b7c42bcbc518be321c309c23711ea184a3cec7cd01fe2c0c31e8823162e2c845e287fd195a08cc0b480c710ad1e4603080c112ee1e7446c8791084e096453a8a7b18be31cc89286ff0df63674470c68926fd23663c386950dfe32245728adf0f8a32b464387f1245e030a3c8c061018225dc3c8879d811200b437f80df15ca1ff46568e89003615a23c8c01d097201840ad88d9160621a43ce880901321e4493348d980c2030400e806d0f3a03fc3e687dd15ca2c8437f85db10451f763fe869902d11e760ad88691012499c30687919b82497a3a1ccb51cc629e458f82c7103e4ecc41087c90ee21c7a39bc3db06611c966c38cb5190e35fc4cd816a8e033c543f491368c272d2c47840c381861c7a216c69b092231942b442598a3e1fa412c401f9042171458c801f1b290e8e27a871e858f15942b4851509e9081e0ad832724cd030601780c10746081c36582c6840f0304015842d0d3601843c383a3050a022400e850b09ee422c4ad82070fd21714410822b01da03e459087fd1c76300c0f48bd92981081e103934917a231fc0aa814f1b82003c1598f76885b030408c83a3818200ac044806107461e1c21682650a4a131429cc0ff24dd13164a785430056022400e83ef0afe129c625926f01d62e6a216c06107461e1c060802b027a022429543a3818200ac09e801d0746068e0d180ff0817267474441a392c200ac1f792691e5a32340d18c9287471bfc65b808901be08ac74442c792ce42ca12fc6a9058d046e3e687e91ac5030603083a30f0e13fc28180c10d96102c08d84910d3607d44a68903106639c45de822b168e1ff4744411b8dc61b2c030827f0c021b9c12f862f0c5219ec3f4811b0b1241c46d8955a881701841d184ff003a40dc21683db081e02242488612874713fc28180c10d96257c48186cb2996180408d8790818314e404483a30d2a01843c3840b0e0213140b080c120591c0629c808909fe0e8c2058061003a40dc1ed840f0c2703ac88e8ce30fbe143c8e3453989f613bc1d1869500c21e1c205842d098a14e40b044c58a2e33aa216c4ff003a056c81b84c507b60b9c25684570a96160a215c42b085a39c2250c42d1145115e25084ad08390e8e205801d0a0613bc27d84ff115a115c81b840f007e03ac1d18089005a184c7448161137e32d44ec8c6715be4f0c52d445780c2147c3f485672a4629cc53c877d0ee232546308c87103e11c43ce87990756248448e86d108ae346a207c15b081d184e016851b19d5102e2058479092201843c3842108e613bc0b084c50a7335bc54881bd0a4e14ce4109083163d149e3f384510e6a1ccc81686950f0e2b7c56e88f9127a2e745c786731131131627f801d210112061ed902688a31f8c3f3871e881715742108061003a140c456840b011211dc01684510efa1dc424087e909de058427a8d850e3e13143ce82e9103e4dfc58f8c732761131650a8d2f025e48d417080f9075634b40b6448188e6056c27f88691012169c933440f864e103a228c02d08ee)))) (q (q (ReplayFast.packedGroup 6 0xea430382cd09520ca2236c247003a12d4030801b032a00ac85482a5039618ec81e815c8857006c123802b011239dc65a8adf12690e9600e8247206e0fbc9a48159099631fc7934247848e00ba1adc3f11a0a3fbc20e8d1908e612445e58330868344dc89f42638efa43841a08d85042a230426e939a848f006c12381310a3a4bdc00d824704c60144417426380c2006c123819504c61e1c28180511f3626fc65a8e631b0e24f456f8b1f1042208c3f187e708e21cd439983a50f0e1a54a528b8f22ba24fa123c42b04c6006c2c1835b16421ff465693c7241203ec077824686b701841318787104620843cb87df0856532400d8583067e0d6c58687550ea611b453b8a79195a361c49e8cb50b4e05b4346807f21422e7480c85a08b4f014400d446d80c2098c3c388210856532441187970036160c19f8b0d0eaa1f7c1ad920d241215942b4850f0a261214527846d278e2b948168c1c88db2a1400d80fb01de0c1423690da867f148419f458389fe10aa2accd8514f24832240c1f302d110ae03082630f0e006c028848102d7022434d8491223a05b40b58cb319c626fc54e8b470856319c2f288a118aa1d548ac4481803a109c81b4463895a487a213c2e707b605642408457068e3d2c231435b80c2098c3c3801b06b614043e68a35104603ec0778b210ffa32b4904824799ae01cc86d416b89221ff471d8cad02d6079c12391d886b7140c00e83db00c2098c3c3801b084e20441ad85590aca143c8818dc10d8a01449e38a3516421f143dc8821175e18c43178b0d0c0a1d248fa45599022006c53c8cb500a21a34850435b8a06109c408801d07b6098c8a185650a1e440c6e0835a884f01841318787003614842b28a79196a321c41193d50f8a1494028816d199204a4182435b90220f6c81b839302b20ac40f542638036098c030819527da098c281842684c70d6c13182548a5707cc29244a383e605aa131c26300c2006c29084a3067f15942d38a790f921ef4643833f0a4b2f8c6ce9272894713fc131c01d09461494044852b04c640da295c35b003600744348ed90a421562131c159003a0b9c1ed801b04c637bc3068d51068e0174393841d10f21db21adc35b011214ac030801b0b0614043e685a712a61b84408863b0c02049c0ac864519822734773435b8a561a8c29580610036160c28087cd06b6169e290856514f2321c9d988231b3a0cfe2d393c1067e33022d3c07f060a07cc0778cc8893f127c28985648b07149429585830036149429080890a060144713458380360a3c3ec455987b611cc5df8ce3068e3d0229cc4af1d560ccc5d382b90e4d14ae030852b0a021e72299c35306aa4c1c393409f8f4e027a295c01b0a4a00b4028840a8a4f32dc7444525803a41a2244cba71bdd10b625c884f13890e064f6801f9652007a07cc94909122efa00dc01b005d03b63e6943d0ab23ee206fc4531b0a29244c58a6d10b614c2062c839090a2ef201dc479277d006e03080df003600ec142801d07021e1c076882102761fa406240ed807600ac1c0869b00c21e1c06f808900360a1400e8b2116321ff46c3893d18063a2489385e501da03e407f86f121162a244ad8f63113221748dc413b850a208441187e902750e0601d801b0231037e01d802b003a006c060869b00c21e1c14280de8277256c3e6908a81bf14fc132802b0112056c06f8b2116321ff46c38e891afe05ac076813a81bf208441187df0f9a2bea060c3e30a7e12d44b68da08077006c060806100761e1c06f8259070225342098a9d1642208441187e30fce46740448491224e494c39a847088271ff4656815523790e063c3838114f2214c9108569237a12140aa8d6f1cc62c7c20940df80c200ec3c380c1003a037c044869b092210b49298569196606441ed8a7714f203ac0768c671b0e32d468281e70bca35fc32085830cea385206fc01b01be018401d878704fe1b2c03086e302b6031437386010cf6191c50185b31bbe556a06fc06100761e1c06080df01121a6c4f38491085a1f142b48cb3031e29dc53c80ed0e49037e06f811088db488c4df41118c02398206fc0610076006c4b9827f14fd00ee060801b01be109c3658111011200ec4868e26884f01841c08a7910a615942b484270a2e120c27a8d85149e05547318b1f08261df487084512939104e41088230f8a11421c0ccb5190e0554a638d9d0f7243720aacc03070211b206fc0610036030406f815501fe494c0b68e27088e26f47318f03163e068c3e687c90826145439e8743090613164e88d848347111c40f882306f60dfc3d184d1084649220aac01d07b6037c060815b081e03ac6e08cb31c4e0b9c239850f11fa37f206fc01b011237cc9f440998b5e207a00dc01b0056022406f853900c2006c04c80df02aa00ac044813d0f0e14ac2624155805602243c3852481bf018404c801b005604f40608155115a022437f80df19762b6c56f818f025e04ac62f8c8717b216743c8415580c2026400d802b011204f400e81550efa1dc40d180df018632ec0c7812f040f04ac37841558132018400d802b0112149204cc01b0056022409e806104ca02643c3852a8133007400d8061005602241328b0326920f8c25a88690e55007e7d4902480370304030809900361e1c34a8155197604bc095820701f2007c1d38e26840f) (ReplayFast.packedGroup 6 0x147c371870d12be30fc53a8f030a060d8405e85c108de10246a180ff0f9a0dfc14c92ff015217ac77e446f8036542c6a1438d80c2007428f838d1a860e1c07592f709fe04bc0958e270e02096403e87bd17b21d921c6c061003a147c0dd8361070e10241b4802d09fe34f21b4c01b003a1a9405884b920a231041988f5f06d10e1e00e81bb06c237046a143618036358205ac4b50699009e0c78026803b007436280b5003a006c4b6950e85eb318468f8b351b0a08544608253035e313a13ec52d1b0902d600e801b135602d401742558a021f3460540b58036007434f80b50d96541205ac25500c202d429085010f9a159453a8a791e06317c65a82f504fa03ac1bf857b053a0d843b9830f02c607cc8928be286c31f3429085010aca29d4781837f053a15ec53c8c87196a2f142f193d50fca1c7c5f181f302c601c49a286f085eb02d400d801d0d3e0bd4058828f26f90bd600d801d1f76277c852427d803a384212ac01b003a542c708401d803a00ba0e4c4b505e9007603081c9016a0074015829104fa258412a93af16ed09f603081c9016a014400e802b027a1f3458186ff0a1622bc0368adb07c6272485341c9816a0074015829100a204f4030801b07ba3f1c4b086ff070e2b9425a93490ffa392c195806d16f20ac40b283491eb6513200ec02f016a0074016805103b209541068473091a09f40e441d9805a140c0ec86fe84fb00b429086d51ee63a3c10684f909da2b9423b8d85149e1ff4445914101f64702106c5210daa33920e4c3db003615dc81b411385aa15949089206803b018405a801d00a213fc14a81c9102209543e68b0303aa01b430081130e4201c436786d30c9633f44de868c8227006c3528112839302d414a801d09fe014400d86a500c214849e0856500da29e4643827d022712e458d820d225a170c0e4401d80361a9400e83611a72044c83c43618036479400e435d8dd2254c38640fb80f603ec0b6424797d21bfa0eac015002e438c11b4111891a00b404392b503d208ac0b640b58036056c05a869f2142202436280bd0c6a444205ac0b503aa044205ac061016a099412387cd005604f43ef8d6283ab018405a8265048e1f34015813d03aa0e341744247848e006c40485a308de37b2123c0b500560d8409e802f00361bfc57287fd02da03ac99040b580c2056c00d80b5048e0e941ae828b805a49d2123c15b0036091c9598808848f056c00d8247051633b2123c01b048e11be6b08dc0848f02d4016840f091a08a66748dbc816b0444030802f02b6006c05a8229074a091c0b68e63163e207c3e6835d8d9218041ae446da2222022215d24d0c110e960ea8110871b18041b74361805e01b4043840f0c1a3702123c229016a00bc030815b0036180412386c906bb4444404835c848f14043e68098845302d407f802e83ab018430086ed140502d600d86a5003a34e440485a3017a41e431a84e4803b006c96789d48037091c01581d50d3601843c383a504521b2c1b0801d003600bc04481311cee26ec4df8e63192a319c6c38b1f22fa449c2f28589016a11bc40e87c90f7a18a43188605023a00447fc825f9ade1c7c2dc875d071902d60308247005600bc04481d50d361e1c00d801d1cee26fc6c385e50b66449c2c48229074a02d437086cb06c21f7c32686450c0a05748858630845301840ea8787016a091c015801b027a0d8400e802f011204c477990bd1f5639dc3e487bd0fce1b4c4df91171316361c49e81ff952217f20eac247074a417c05ac01b003a06ec017401d805e007412381d5074a259c05a8541184623345e881fe816b0e940ea86cb00c2091c015896706c2006c0288e89137e361c05a91270b121a6c04487870bca16cc633917d1cc62c7c49e89bb1a3e53242e28f2b0fbe1494481863120da20cc885800f11320044489891503e6221a05ac1d5003a091c1d2802b0036014474489bf1b0e1b2c04483e3127218041b08247005601843178629221600d46d380b5215107560308247005604f41b08089074a006c00e825f0f0e07e44a78811166211cc5e8822903aa22820fcc1f91d1d097e1d28247005600741f1884104be3d6a1d2c3a5005d05160a28188874b0d843e682470056006c030808908e204c41d287871de50e961d2842b048e256c030801b005611c41b087cd0f56142c236856f011239dc4de86e11cc62c7c62f881f28ca22f4476446d86c2006c123802b011239dc4de8f0300a20dfc14c86e112b6006c1238051003a12d4030802b011239dc7318b1f1962207c3ef832b289611b2215c42b08e30e940308361048e00ac00d87cd003a11c40288817048e15044ad801d07c620443708573220627344a244718a820f8c015813d0c7a1e1c82543a580c2006c123836100561f3400e83a500a2205a1d2c3a503760f8c01580890f9a12d44b680510a1649a40b68cb11eb626f4731877d0ee2107c7818b1f06fe4ecc14c8a6506560ccc50482e7055a004405a43a5805602243e6813d1d1e1b5431e8ae515be32e4174877d0ffa321c094812d0fc2496c2924361805e0e94215836100360144030819508561b84123802b011239dc4df8d870f0e1a6c88e85e50fbe227a1b0c06100360e940ca86e1048e00ac0448e7713763254098801d07de12d4825850f0a6e33c4158839307163704089833506c2)) (q (ReplayFast.packedGroup 6 0x2ccc030409b82524642030c01d00361b142378d4280a31dbc3bd898a803b03fc030809b017a00743c4802f00a200b4249826b010e00b43fe8c6314c2405418d83730e7d014601780ff00c2026c05e801d0f1200ac24780ef15ca2c845a394a5276e208441187bd023a014408c84ff161a15a43a98a79114232d4345843d1c690476030801d013602f43c480ef164220849db80ff22ae114453c8cb51f36004c0cd8e7681df007405e848f01fe026c3fe8cad05aa39142b4851309f2101c5278d8500fa01c45ec80ef087903fe0178061013602f408e802d003a1e2431e849301fe021c4d7925300d6099208ec061013602f400e87890056123c08e84ff0ad229e465a8c87276e208488b802f01fe239208ec01d017a00ac247806101361e2427f856914f2321c1d28820817b00bc08e80bd081200b4028899d1f35102605e811d0262026c015851d25ed054688890fc823b018405e809b003a047401681f900a20a440a88207071b124427f856918ea29d453c86d3178a32d473691411c69081e1f1909482a3026c030801d24ea1f34285863d048e1dbc3bd879f16190476015809b017a007402884ff052a04640a8820701aa1a3408e8cb5006229e456f85691e26372a103c8111705054630088110036026c030801d0dd6192c80b868d0ae6308208cc061013600740fc85210cfe1a2ca508a79190e2ae49d994c9245e2f8a05ec02f02a20464103802d017a026c07f838d024e41d21c6c6ef0036026c0308f170c8e1f7c27290fc840f026c07f8061003a0e345728adf0ffa321c07d816902da274c0208206871b007472993b10da20e321acc01b06b1046605e8e6102a200b4376815b0036026c030864b0c8e280c2728808817b046405e438d80c2026c00e8e352a02399430e41198232054601784d50b46137404d801b0162007430081510c4e15dc3ef85a082a3180404d85a309aa442c03084dd0056102400d80b1071a1bbc0a88f17006741c401992fe8b47135426e809b003602c400e86010c5e15dc3ef90fd0b46168677592848b073de49af92fe8aef026c07f8061003a4b6c0b48573a0921b2226ac4dd00c2026c015801b0a3e1fa412a84d50c0215cc07584ff29424bdc7138a7b024e0104095809118e62afc00886fd0d9215dc21f457389aa018426e87e901361804942862e89ab018426e87e9013600ac28f8255003602c42b992f7024e2afc26a86c90aef18fc85b457380c213743f4809b0056147c12a90e48adf53a43eb4531802e0dfa26ec0610136006c058801d02b6137455f88090b4617c477584e5a4ea4a2a26ec7df157d1356766801c88e300b42488ce488a746c46b743a18ede1dec38f4369891e39142b48453099214c44398ac314dd0d864fb8be2813b12142b4409b80c2007400d802f013a1e241b080eb1b82170c238809b0c020da43ef85f5104219ec5908c5b0ffa1b3c1d0816886d3006c2e1836925a111c61b080eb003a0274178802e86d3006c2e1802f02b23d721b0c01d00c202743c4801b06d211c487e85a313ad027600d84d506c2370404e85c309ba2e1c87e44dd8036170c5d4436189aa006c1b08b2721f90d8626a860106c1135600d802f00c2007426a8dc1013a170c0ac84dd0c8e139435786ab0dda00ac35c897922da23fa272c01b26bd137600d8f1a82b305640dd815689ab0da4238c601003600bc317862d0b4a168c40481bb0dda41c432385c10b8640721b4c6010036493a1b0c01b0dd63a5a08cc6ab003902f600d86070c0a2de45fc401d8232006c4d5801d005d015e4aa84b50b01007600e80bd0232417a00ec061003a02f4015813d00ae1f3437f92750a162b6c3f38bc51e06317c26a4057803a02f4015813d0232015c098829121b2021c65d405780c202f4015813d003a1bfc56f8c8706c201ac02b4361817a04642a1835d87de412a05ec02f06ba1b2405e801d02230144088435d817a007408c8d4316ba03ac088c503105d02f600d8119017a1a7c362835c817b0464456801b017a044427286a48223046445680bd0f9a13fc1b48061003a006c07f8b0311e601b418789a7104d02f61b480bd005a1bfc57287fd1c7632b408840bd80360d846e086a5023202f42e089ad09ba366a1b4c119115a0074030836108e210241b484e581fe0762238c1190dde0d8400d8dc10c024d9c74b438da16a43f20a8c01b0b82202c80b411b815e309208cc02f08e200ac08d801d00c21fa40dd8119027a1bfc56f8c870d924a1402b836107de37040a890a7071a0acc838415180362de40a884dd8c0a3a8a1c6c01d00c21fa423881bb0232046c015813d0dfe2b7c64392850d92015c1b08dc107de006c30090a70c5a0acc00786ed071a0542238c02f003a06ec030851f02361fa423882550d9111c600d811b06c237046f685a50c421bb4838800f131e0e362e0901c8237046c01743878ea20eaa08dc01d00c206ec1c6802b0232046c9d78386823700740dd801b070e03fc3768d43023605a4093846f8c020d6632590b70c8d046e00e81bb00c20e3408c802b005a0e1c08d84b5003632d456f86fd06b2180431485a50bd210fa1c6c01b071a1a7c00e851f037601843f486e70dc61c344af8c3f0a0629d453c8f03196a11c4043846f01fe2e8c2f187cd02c61d941bf918b025e49fa238c01d03760e3400d869f00c2) (q (ReplayFast.packedGroup 6 0x137600d8cc9080e389c2b2812b025e1f1c3dd807f060a29e437884511b3a3e4a26ac01b0f960f3453c8569114a333c237c40923a90f361e6801a8813006c0598e63163e208c8bd90e0880f006c2b28a79079b32d464385d9104645ec6ce43b38036053c02487870766145c288840709f60f32203c01b02021e1c2098b21104620843e384511ade107c24281fb19650ece00d814f0f0e012417d84fb09de0ecc23c83cdaa4a35bc7318b1f104620843e384508767006c3c385672a4629e465a8c870bb253b217dc01b02021e1c2098e2719922c8403f882310421f1c480414f8092053c4b182fb118642341d9851f1a7d0ece4b18c0708da32d453c84ff0abe11cc1d987071e7e52da1d9c96308c90e9636388cb183a4f9c3f94357803604047b34345aa72293a17dc14f12c6012460384ff06a60bec287851f181e307217dc46d0922342a134c0891c2d070e7b481c284131b1c356871083872e6c1c783930e4e1ecc444414f803601240a78969180e040c3e685011f96070c7d689bd178a3c0c5f68233174647720e1c969011237cc160414f803601240e181030a02053c13f820912ae303c5dc85ef0d6226f496d81688413006c0e1814f0a0201242f78a7521a5070e1f980c10036012428f8e5b1a0a07ea074d497003503064ab8c068093103c074802b011201241328b03003601243e7802b0206205c0604049838601244b283e31fa1070e4018b4e8093006c3e6802b0112040c34d82690dfe2b6c5728adf17da1ff471d88f91622186c0b2858f0196070c02680490bca079c3ba88930411070e00d861b019635da0bbc2851b49053e00d8491020614047b340e9803603a41f3814f074a103c0e182fb056e05dc2a889490dde232c6df87df101a490c35d42fb838603a41f3814f081e0e6c15bc01b09fe1f3c08193c9162e2c8478187fd195a05a42b2856906f608942688447090a0bea0e1c01b01d20f9c20787cf0a02070c0de879c8387006c207850101d20f9c3e781030386143c2a8854b083e0adc72d83450fba19445908b631b3d070e0a7827f081e140407483e7074a0adc35181c3057f1b8c0ad82748387006c081827f125a070c1089509046610644fc8edf057d0ade00d840f01d20f9c0a793c90f0e2c5c5e28f0318be006c28087cf02062dec11b918902ea0104112801511ea32f20a7c40f01d20f9c2368e63163e0ada074c14f06ae103c1d983cd01d205dc2a840e98036103c0a78357074a1f3c08180e90fbe207c58b8b211e061ff47d6806d06660a6427f837e81d3103c074814f06ae0ecc1e68177129235120bbc01b09fe1f3c08181771c863eb47138e63123253d21e6c01b081e1e1c34a81988767053c1ab80e9080e0e6c1e6840f07662042203c14f06ae0e94074840f0aa2152c1d981fd8d46257c0fe43cd8036103c3e7810307364f243c38b171e0641ac27f8be504090ece00d87cf02064f243c38b2102ea13fc3ee43a58036103c25c93c9164232b427f83b286af03a421c814f081e0d5c40183a4813b13e404e43a5a04e152c818815b040a37f468c853308390d5e20780e9029e0d4c25c847309fe1a54757435384fe14ea15dc5511196308a0a7c40f08da398c58f814f056f32d453c89bd1e06022427f81a380361f3c0818e27034615a20a7c80301d2103c2368cb515be2f9c77d89630d361bfa074c0e90036103c28087cd0206053c3ef881f162e2c8478187fd195a0dfc14c83b30575053e00d840f06aa14043e68103056e0d4c0a7833305320dfc7818a7509ca006c14c8501024e20fa0a7c06d1af2053c26a4355803614043e68103011211b47b38e27137a398c7818b1f03450d4e00d840f0a02040c239846f1ece151425c82052792049c73342b78036103c28087cd02060cd41bd8a371e06398c53a8b1708da4f2425c902706aa0e9468c8ba7063e0d4c20e82b706ae14e21d2c40700350d5600d84b905770e9419940e98036103c28087cd02060d5415d8d1905ce102414c831d06fe28dc7818e63155a29d423684dd199a0f3415c9307083a087407485f90c35137626e82b720ee13966aa820489bb152c8cb82048813200c00d840f020614041aa8409083211bc199806d02b61356102850f1c4d11be2398f6708ad10262a5815b04090aee204846f199a0aec15c9077244911be1e88def0a960adc83b440986560cb4239806d19650d5600d840f0a021f34081833506f628dc7818e6314ea102468c82e7174e11b41a98457083a0d5419982b9056e1c9c1abc357001d0d561d2801a86a70d541a9872707664c1a236c01b01123eb2204c01b081e1f340818501066a0dec51b8e631e0629d41d9840786620e960368fac86e70ac415a82b320ee2024933435987b6341443e426b80361a6c2c68c011ba62862134c96f050a2dda128c2b50e8d05f6771801a828b1e2424781f481df01d40408bd8817b207c04c817c815339440a2406190b64192017cdc317a20f6c198832b01520ac42e8401d98aa278c7b2401b803600bc05e801d0dbe1b146a180ef221601820cdc76f1af50566156876f25d5006e00d801d0d8a1b7c6a1860106b209a483840bd803a180436280bc82a31a1c55c411d842a084c8cd411984a2246412740ff89de13ec52440ef8c020074362802f003637042e190d50c8a05640a840bd803611b400e90a480c3) (ReplayFast.packedGroup 6 0x3d2c271838b0e4e1edc15986390c661c1a2f7c52107b611cc22e85670aae29e41a38cb50d1a37bc18e838a86430f6c08091030642105c0b388810651105e1ed8ba701aa2e3420b40d59a320f6c20e80d51fdd0c861ed84730ace29e465a868d05ca37f410282b108760d246a88e591a0903561ed841d05ca0d1c06a838b0566047a04cc10109fe02641908531929a1b8460e850f25ee049c1e8d0050c960f2e2e091ec8643174427f81010a424f043ee92f729422c84096812914ea274c78185310de102662e887df102202649e042bd88e615a453a8a791e0632d41bd868d066a0c820dbc1b70573259c36390b2836f06dc1f1896716ee0af47ad856b07a20f2c40482b906550f460db896716ee0af42b583d107c617bc7698e468bdf3d6c4b38ba707921b1c47f890310a21c9c36f87b10c950af60db896707c615fc5e886c70579139e0b38f56816f233405b43d1836e0f8c4b3802f078315fc5e883471e96139c4048f7707820f42017cf5b05620f8c1c583bf078a00ba273c3e30afe2f441a3836387160acc18e8f43023d095e53883e30a822cc45e88347119a3d2c4068fe506c506de0158967020206540988f9b137a26ec4df8e631e06347c49e8b1f0e7e06dc27385d1299252e47db8823103e1144569876f13162ca448f850f19e2107c6b781ad08fe095c36c86510d0e219471744e792ce0bae1f78d0507260e3c678888909ce3d620dbc1950e66048459983ef12ce1b840db8b7901b2036c7a590fd0c9506de84783ef039615fc5e888cd18b236fc0db82eb21f9072e1f78cf10ad63a7a0afc1cb02bd006e2f7801a89c3138400d47b9a9ee006a3d9c9b500350dde1bb801a8f57229400d479d934a006a3cbce4300350116022801a85430a8400d40b38166006a36dc6db00351d163a2801a8f23263400d478f919e006a3b6c83b00351d76588801a8213042400d4751993a006a340c681003505d60ba801a89d313a400d436586ca006a35dc6bb003506660cc801a8e9f238c00d47439c32006a39fd17b00350986130801a8e7b3b2c00d473594b2006a219c433003518ae315801a8e67547c00d41218242006a395d30300351c965c9801a8e432dec00d45358a6a006a388ce5700350e0e1c1801a8e0f3ca400d42198432006a380d4e7003519a6334801a8d973f3400d46c9a6d6006a362cd6b00351ae6a43801a8d57521400d464fa8ee006a320ce1b003518fe64f801a8c7747a400d46359cb6006a318d3fb003518bea92801a8c5b41ac00d4629a792006a313cfb3003518867d3801a8c3f3ed400d461b9f5a006a30cc9ff0035185e54a801a8c2b40ec00d411f823e006a091c1230035181e79a801a8c0b3a0400d46019d0e006a0afc15f003517f6706801a8bf736ec00d45f18fee006a080c1010035040e081801a8b17162c00d40f581ea006a078c0f1003516562ca801a8b1b163400d45eb8bf6006a083c107003503f607e801a8b1f163c00d45978b2e006a085c10b003517a63ea801a8bb71f1c00d45d98f7e006a2ebc7c30035174e3dd801a8ba31f3c00d45bf8c2a006a2dcc617003516c630c801a8b5f187c00d45ad8c36006a2d3cc11003516962d6801a8b472e5400d45a18b62006a212c7cb0035074600d8049024210940e8446f803604841f98be7003604841f98ccd1e960d241e1815f2451109600d804902420fcc21280c100360124075850308de048428f8e5b00da07ee0fd84ad856212b419944258036012409083f32a3e056c401887d0dc61934158864b01b6057c5cb440b8036397c3df87d117c635bc460936511d508861f99267040a12b41a488d6843f1a3c41b8c0111ce227445f80608277213485f40498036053c01580490442040420540498036053c142802b01120124080821f1d12398c58f813b0f0e25b484587cf103e1fa42a182da8277006c14281750276259c845421f829e0a141fe896f1b4905c60c882ad02e228220a7c01b0092053c10f83cd13f22db453c8adf020240b437f86fb005a1a2436784090a0613ec27782fd884a159c667844d05fa14ce00d87e926fe24745aa85350f762312212c503205a147c17e44098aca15a411b85170a22109466743cd803632d464383cd0bb245ec3e391171b3a208210fc01b029e0404024853309fe104c204821f137a32d45e28a7915be08dc11985650dfe1094269802d1b01102600d84ff020215a49298a7514f229ec039807f17da32d4639840902d114ce00d814f009216842818533205a2b943fe8cad244254922d0c14f0092104c29c85328aef1fec2e582b51dae305a29cc01b020201140f78569033a32cc53a8a7b199201cc03f8bed18e61022209c41315ca40b2299c3f317363dfa26ac43106fd11be2488f668813006c37f867d0d12175c19e86168767006c6c28a0d06fe0dec19d83b30bce1a042c682ac8767006c398912f0f1e163c3a785de829f006c024814f076604042bb85170a22071428184fb073636146b780890a7210220e2c5110a2e147c23781c509aa1b1a237c01b0a22145c0808e891cc62c7c00d80891ece45ec24184f508de36143e385328aef006c08083b3029e012426e850309f613bc2a2839a8ae7006c08084fb09de151600d808919c611dc27a846f1b0a14e63e387bb0a67114487085c489bb006c08084dc89cb006c40e8e1908a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38d465a826081f700bc07080fb0a3e391453c8c870572029c2018ea485731e24a8a40fb81c206ec15c40e1805e038407d8399074e123c080856926f632ca1d3c80309fe4e021ccc02f01c204040edc02b027a22ba07dc1010f120bc4015848f01f60e640b6864f02d201c41d3856914ea29e45e28c8704660a840ed8820874f0404178802b073205b403881690c9e123c3c484fb09de0e9c0b08d8517b2032c20b89d10bb60a84268d3f90b59105e41090ed2a462c5c58c891726fe2fb449e90190b710e9e247878929d2146c42f8a7715d20a8c49e867f0d16176c74a889a87331e2465a8e6314f22b7c58f8e450df6246441040e181c2200ca5b42ff87d614fc9ca40e1805e040407080fb04f2040495d84fb09de123c3c48087135e338c65887e50fc2146c2ed8bb081f7123c3c485210546391467195230bb6174c53c807d0fca32d42408be281c31e24080802b12ce09942498087135e05d40b68cb10fca1f841ee89bf0bb6299c5328c67143a284c504831b05320e2c1c98349023e391c00888330f22522417f402f805e52ac01783a7082e03ec26883f30a3e4dcc7bd8101057a00a483880e10ff6172c3fa86ed056a46bc2c183992386115a268c51f020213fc98e94a125ee389c3688a7502561342070c3a701f63dec017802920e2105c28f810119da170c007882b017e038427f931d29424bdc71386d114ea134609790b925bd03ee01780fb12c634fa21dc337043503ee1d38417020200bc0dd8353296e172c3948963180e13fc28f91d914f232d453a8cc91c4e187407d812b093627b45078f03178a08dc0c882ad06ea0cdc3b34417805e0f664b28dce874f00bc74c437397363d2c1a4811e86c31bec57287dd0c310c8e4b19084843b1cb442440998afe1b1c873402f82020264017821d06c20c8c53a8a7914f62f1465a8c73046e08cc0b681690dfe0054063812f005a0242191c3730ba6176c191810103f2488419085650a2236146b7898b08a21dbc4108b1716422f143fe8233106205a21b9c10103f24cbc0b68169025604bc1b98a7514f22f145f68c87046e16bca5c802317b10dce8de856517b20e9c00c87b886c30c8c08081f906c2176c2e983730a2e11e46758ce70cfe1a2c96b4373820207e427784fb064605846c28d6f15a6262c228876f104243b458f8c730dfe19fc36e4361820207e4997816d02d204ac09783612442145c53a937317da024400c85ae86c313bc27d81611ade2f6400c85af0f722fb42288b1728d50c8e08081f91f3620bc65a8e6309f613bc53c8adf163e453490686ff1ade225c319421d820207e43f4851f0a6a176c2e9821d09f613bc0308323244211e45398ceb19ce31843458532864701846c28d6f13162d5c9178e691629087628f82591a7a1dbc1b041f9805604f493786ff00f601bc5728adf0ffa321c0b4873f02561bc45ec863303371dbc3bd8be2817b08741b9832c805f02f40178101033613fc2e8816705f207e453a42f989fe0c842b2856908f20d7c26984d117fe08ca0cdc10101320af41ed819b270a202215ec06d24de02c20cdc3db017a056c017809901ce066c93380b10bdd059e27f85d102ce07e65e28f0317da08cc1bd85ad036f135c9e7416794ea2c5c2b789d2817b00bc04c871107b602f4408819b016203542f7854c81ab0f6c88180d502ce003c15984e683370f6c080802d26e61bfc2878ae522061ff406a868d1bf902f608086d521d61484673879715b62b949b9847917da2644656888b01361594048816100322a942d785b90ba617fa017c099005604f413283e3052242540fc83e3005e15f45e883471e9620241f1857d22062f4406a8dc2813304040db8099017a0be43ef82bd129a43f4160872909220c8c1e18a79196a321c0b681690e7e208403d806f0256066a1e1d2210642159c2888d84864702cc7318b1f0e7e53aa190c48509f615a217cc6e3057a253460e82c10a1e476453c8cb502d2049c97d83cb0c990af63f4851f057a29e465a8c8702da05a439f922f103e04ac09785db17c62f64363807b25e90b0635082c0857b476413cc6a10d8e1b9a10ec3db1a320b9c5d383c303421c9c1c587ad05f20acc20e800f043a514a073c3db238e03541b984e681ab0f6c06a80e70562516c5bc40e7974e0f6c06a841705f20ac4682843b07160d2472c40bd81321b8c05e83db01ce202415a81a1065a2de41a48f4a83430f6c27140e787b6056c933864b0c9a0ac42e0840f1db6036c3938b7906423aaa05ec1b7017a204429840bd8ba206dc27f810101ce1f7c05e40e78ba206dc27f80990dc6056c080864b0bf21b1c073850f0a964bdca508e27083e1a6453a8aaf16423c0c2d894c913a60dfc0d088d081cf1b8c0ad864d0b86170432582bd0c7209e41ec80e70f6a2de4007952f0e4d09e62fc86e302b60c8c68c82790dce17dc24885890ad254cc2d842798d42071c35f82788c73081407387b516f2003c9828726813306dc08080991f3620bc65a8e6309f613bc53c8b1f241a0e8639f8d6f074218ce41088230bb611422f7c2b10792118a190c8511cb102660db810101320f6c190880910220ad42908eef065a138e1e18f4a86430f6c0808321183a143c2a68eef05620cb41e4c3db077e0e2a190c1010a423bbc290832107b604042f787371a322e9c1e483bf0aae) (ReplayFast.packedGroup 6 0xaf496341db8202019402282bd07fa20ac2e582b50ff6200c1cc92fe82f70a148454065833a01140d3817b00c9069e0dd8c7c82f700ac0b1896f050a1b8c85986b10d6a05c40d2907082e3192c138864722fe199a0b1c10303b5019602283f71a56085c4b7404582c63a640b1802900ca01140ce81bb20e205c423984910d4209fc05889b3041e069c0908419050505c628f81bb005e1f3428081030ac229d45e28f0318be0dfc00d907d046e08cc810817082c7058c247802f00ca1f342808103033a46fc53a8a77178a3c0c62f8a1d06fe13a41bd829f02f608cc9a29405262a14f408e877700e20b6418c417b84664c5426b817a82c700bc032819d03760be2097d3590b5d01960ce86db270e1b9c0149071008a1b8c2558491180e0fcc01785030202067428f90d314ea29cc53b8a79178a317c6308c67196a08cc2f88211025e19ec385827104ea37d4233855500da071c20c806520f504be080802f046e064c9a5802926be003c05f86c300da058c097923517b2125c7f38d2918251b0e9af83f30d8512ae1f986a101622bd49af84aa8dcf029c9c346db83764e1a022c19d005e011428087cd0dce18fe36d861a808b06740178975210e06740178975008a147c2b38ce714f229ec3688cb518e6301c96c864f1c6a48d431f419d805e067401587670e721e0c5b98c7d010e124c3e6850b020204c44a389bd137e2f147818c5f18ce08cc5d1846123123154a48478380560a145e485430dd21ad4359827504e6250402fc05f1a211d9e0ce802b005e040409e93610dfe2b6c5e28bed18be1ce428587cd20fa1d742309021046639b4268859f09b6033c980473992b224ea04fc7cd178a3c0c62f934512360dec230809f10d506760ce873792ae34fa17cc7cd0a0604048df8a7514f22f14781801b196a08cc2748fcf246a27b474e422592ae37120cec02f0a0604040ce87cd009e1b9c0b4816d03aa089417c93c52411089602087cd0a0629d453d8bc51e06317c6398237044a1bfc47a8a22833b00bc2818101033a20bc400938083df064471c419d805e4e1c281804503de15a40ce8a7b19ce31cc37f92d90cfe4b5a373c9bd196a317c53c8adf11e215a444a86fe809f1f342808103009e15a453a8a7917da32d42d681690bf2303c96d46df89fa533236ec0090b411b661bf83750bae0cdc6ec8e548d33143c29091c68d17252c6e24639805a079a10ecb2d0ca62174450821d11391876a52910d0dfd17be2e884ed299217ba30cd4b90bb6098488b94be8bdf555c40f40bd87b602f4933453394f614c663984e3805a1bfa270c0cb1a95134637f8bef0b5906861ed880903420cc21c6ca7b18e6529453c8c870daa0ae464b8ab885e313440168491041a0bc440891410d1a0e340f5841f299a33aa268c02d1339004e28e91d914f232d46438f9b1cee004c078806f09361bc4a5c82610ede18ca1e8c1271a6a1b841e844a38a42476453c8cb5190e0ae424d84a2857348bc15c436984c2207a176c521092247646718a7900f632d46438169245e07cc15cc2611046207c3bd8db284c3176c2e98be284af1e0c3e040fb8fde07a2070c195129e07e4075810305d5037e19c81f680fb253c12b402f805e03ec271848f00fa088c57286ff0cfe1a2c06f85692442381a06fc101057229e203ec02f01c203ec271848f00fa252c080908709fe15a453a8a7914f62f1465a8c73046605a437f86fb0cfe1a2c12192d680fb138c017878900fa088c59082a1104215d406f4223891e04043fe8cad04c20f0a06fc48f02021f8c88b898b11ca31b41e1407d805e1e2407d84e3091e03840808223058601f403882ed02d20da438c80df1436288450e8a1f17da31cc58c8a7716861bfc41083210cfe1a2c3a9833d113616e442491850b3d037e080802f01c203ec2718223091e1e24161807d00e20bb40b483690e3a1c6427088212a462c8458c8cad127a15a419084ef06be037c22784d106291386080802f01c203ec2718223091e1e24161807d00e20bb40b483690e320bc43ab87530b6e0c5406380cb09a22cf45a38bc517da32b411785ad0b720c843c8865d139d1346080802f01c203ec2718223091e1e24161807d00e20bb40b483690e32228444d867f0d1610c44248b2b16522a1c506859f0f220abc27082f886d31e2424783690a622d0c64382a109a220821b4c7890a6613442ed82a119122c8433f83688a671e2441090ed164219bc1b4ccad06d114c63c488a1113619fc34585310bb60a8439c8b1717da16ba298c4d110422c5c19e8bed174a139e2e985ac89a32c342e987a109a2208a176c789091e26f44df8cb51cc62fb450e893d14f22b7c58f860506421bfc2d182a110422c3434587570ea60c54176889a858705b465885c5137e398c2ed85d3143a2c7c2cc8b0c84471e24247810104460a8441188210ba62c343ab84e700fa14cc21e82c315ca318c65685308a67123c4df8cb5143a29e4298c3150ad2483460f44e782da486c2cc44e3820200bc07d82f10055134e0c9869303d113360158087092604043c485cd02da4e7c4df8e6305a6319c50e8b1f103a176c2e885d30fde2f8c0f481518d26054220bc50f18390e9e36384cc81f7038407d43998e660e4a07dc94d2a2d0386017810101c203ec178802b091e147c95c8e4515d21b4453c868b0573)) (q (ReplayFast.packedGroup 6 0x30c05a84250dde01bc13e850303b2076c34f895319621c34036819d1f7509f63ef842512aa150c6df88bd04fa23b40ed946884fb142c1ae406f884a1ee440f8b1716422fb462f87fd0b5a05a40b680cb00f601bc562897d15422a042ff871b0f4a167c32d88e6816b030c21280b500560444281827d02262c845b1881f10464ccc2ce874b1619044e3fe8cad087a044a13ec0b50056140c08880c3084a004c16081db104618b413e8b1683b704643a581da82331e8408c9144858302c435282bd884a4d643dc427d813e271205ac0c3084a02d40438cb102da1dcc3bf89bd1cc62fb458f85ad103e1e845868a970b9902d60618013016a0a3c0ec869f23ad02d60618013016a1c8409880c8816b09f4061842500261d2c05a802d0522134486c87a10a16076a05ac74b12aa1f7c212869f0dc202d4386850b03b61acc3f185411b7d09f600980c3084a1ee440f858916421ff47cd816d00da03240ec8fba81932554a9640c3884a004c06180c90056140c0e3881f10461f943f081db085629d45e28c5f0c25076e13e950d0b5e1cb40ed41c78a06109458b8b21178a2fb462f8cad046e08cc2d688ed1b7a30fc47a80cf09b6111c1e940c9818610940648bed0b5a16bc2fc81c7010e05b465a8e6315be2c7c40f87df0c22138c97841c78b12004c0e38e63163e207c41187e50fc209f20e3c01302d205b4065806d1a9614d47dd40c98186109400989bd162e05a40b6881f1046049c04387df0fca1fa43f08d4b2a1a09f406480c70e6216bc55789fd147208cc1bc850307de071a061c4250026030c01585031c5a057653a885714f1030e21280c317da16bc5e2815d0fca1f8415e808719621cbc3b28a87008a07e215ec589002609f44118cb1163e01b463990eb1f7509f6397950c82bb10940618bed0b5e1624009881f16422c7c3fe8c7302da43ac0368fba82332d7c55585ac8187004c56d90eb0d3e29d44de893702da38b40368087096a25b41f190a70c6e37aa038cba710250116001804480cb1f944e8827d25590116111859e805f054c33240138202004c03880c3005e01142128119239605a40b6812900f6126c56282b915422c5c5f680650e360572032c045002601c408c816d018605a4094849b05722c5c62f8bed239601ec01784250b5a01940388045018604640b6807b02d204a4009849b05722c5c5f6802f084a0a0e7d885ac80cb01942d7411980e2011400980c3005e10944de89bb1cc62f145f68d1f163e207c15c87e1050604a42d680cf023206bc11f8ab885070114017842503f32a940aec5ff0b59004e080801300e2030c022802f03f2256c0ae83d102d105760178045018601c40fc86e1084a26f47318bed163e16b4411881f0bf21e843b7877b03361f7c3258645161a2a942e1815d017e17fa0fcc425005a138c15e926f19122b9403d819b0ffa1202009c0710186011400982ed01e203f425140138202030c022807100262044017842505e21b840fc81270c9617e414191410582085c53a42c1892215a436f91d8850710944de821797da16b20fcc0c3008a01c4009802f084a05a47318b1f1046207c3b7877b05062c32038c10100e1071e29f8dfd20fe2e9c1a48b790a7e41fc1728d51094e2e343934065917e17ac47386f100c901c6061802f00e2011421282c105b20be40b4816d03f2049c03d806f0dc6071c40f87b9162e2c645f68c5f127a16b42fc80cb0c96191c6a5849b0b820e543ca819b042d071e14286e30fbe1fa432683e30a7e0ee42e18dfd1a32071a17cc425137a32d47318bed15be2c7c2d684e3103e17e43718a0285b300bc02280c3058210942a182d902d2049c0fc93a70d6a2f220fcc169005a07e427084d085b3150c21289bd196a398c5f68adf163e16b4271881f0bf20a144ad82db1cc10b0621284910a0615a46598a7514f201ec0378bc517da317c65a8c87046616b42f88169103e033c2db42bd884a00b427184d115be1e84a57428382d226f47318bed163e16b43d0881e8447084c11f42178de2335c54482170b2a181c71a83c708fe3d9210bcbe30b3e216c80c40c3842e0114015802f084a040428180c30a4238b46648a75025a04a421940c3842e00bc022802b00e2030c088850302021a8405884250dc2204411186310c5a427a111c4250ede1dec2fb85890f7216bc5868aab16be451210bc045005601c4058802f01861a8416092f512e617dc0cec101084a16242d787b9155e1f7c35887fd232e3c5a061c19d008a00ac017842519121bfc3b7877b15b62b9456f8c5f195a321c40f80c3042e224c6de40c38dfe2b9465687f10185085e47888e709e213f43cf871f26522c320cec045005e00ac212819d10462c5c5908c5f195a085c44a8dbc842f00ac28188f0833b00ac44b88910339076e70e88f0833b140c66f407180e2021c022802f084a1e240808cb080e30404022802f084a1e244118b1717da01c401581db0b5a0b044b9819c83b710943c48823164232b43fe843d05461b7c701419d8bf200bc022802b084a1e244118b2104463982038c4250f12208c58f8c7316421ff458b8bed19124b64327816d02d216b433f8071067901965448fea808b0674022802b034e00a4838806512de0a1437190b302e31ac435a817080cb011403281db020600ac09e802f0dfe2b6c5f6875d0b12) (q (ReplayFast.packedGroup 6 0x48343fe8a35040e04ba148c013084a040440b42178eaa2c32103c01302d204a479c41d5884a205a0b1c85f14a1017e13a805f04e504ae3639098822708dca9a85ae81ab14241e3901b0bd62f62059c37b279e16b2048c95d282501ee1a48488809f21c448e40138202004a00ac4ff0811004e00980151156004c00a8217012201ec08986a5009e252406a80e70dde188c09580b3126216a2095c6a5129215246eb8dea81cf3e6c4178cb51cc613ec2778a79163e0b5415085750e7e2ec206acb5d10221a9406a854d096222ea06ac6af01671a944a4891080f7024410b804f002600544a4807b0d4a12e43d7942f1bd6328c45d841b10ea1c9c87e86eb0c16188ca8e82951f3101ee10b802d01221bfc57287fd02da05a403d802d0dfe2b9465687fd016604ac24d80d50a22145c6c2816129ad03560168ceb29a6159203dc217012200b437f8ae50ffa05b403d8169002a204406a8d4b0aa2039c27f844a81ab00b437f8ae5195a1c441c881f301aa05842878d3c812300ac10b8113042e00ac09e86ff15ca1ff40278013002a2524048854304ca0d7448f86ba812300ac7cd8291040d01be34f894912510056048804f002a01bc009895d282634ac20192bc810f495c932907280832574020406f842e00540438cb515be01ba043c0910056021c00a86968123024465a8adf009e005400981d512ba138c0b142c1a85e190a0eac04f002a004c4ae869f064606ec17c4091809e0054009895d0122058e35284b908c90246027801502da01b4048816907b2004c4ae802d02c604aca09849b19d20d420b1c04f002a004c065c95d21090246009895d0d3e01062cd85f4802b005419e82f105ca004c02081131cc62c7c0eb82a1196a2b7c53c89bd17da2f1437d86ff02c61b442e9946d0e3e196432a924d262e08bc2dc84ef09f6146c06783d28083005419e82f105ca05a40b6864f0082021c04887e902562f641604091808235dc06380cb012229d453c8a7b178a321c639822f03ae1bec37f865905d9024606585d30bb6031c0488233249a27e438f8c8703ad024606585d30bb6031c27784fb0122157423a8311262e05846c2871f13a20752065c0cb018e16b45578bed13fa2c5c119882309de0c44048c0c70196024453a8a7914f62f145f68c8718e608bc2dc85ad03ae1bec32e82eda6fe0982048c36f0ace15a428d84fb1b0a35bc04885db0ba6274438f860903ab075c8768b17163e4dfc5e28c731b0608ba048c4d10b5a2abc4fe822f0cb24a9a00cc60d07b6235200ac33d05e20b940098015137a32d45e28bed15be1bfc37d802d0da251b432a86590b5e16e411b822f0ba6033c2ff84ef246e086a00ac33d05e20b94027801302d205b4093804100da0d8425c81d505da1fa428f812b0a6a02442ed85d3002a00641c383690ac90e1e53a8a7314f22f145f68c95190e08bc2dc882103720e1ca86436989f613bc0b4812b0a3e159c8cc878f089a0da45578b710b72247425988c486d327f44d0822f07560d0c8918a2a83ab010417885d109fe07543ee8091155e032c2d64361867a0bc40b6816905ca00b437f8ae5195a1c141b083690a3e04ac2b2849b02c10da6016816d00da05a40938d4b089613fc1764361802611cc2b385690a3e13fc1b042c186d22c84656925705820dba1b4c1d706d10dbe2b385690a3605821b1c2a1131627442e9881e86c30f6c2578bbf0a960d1c1b18fee867b004c34f804f12be0b9417c40bd8a9602f217cc6e307690bc6172804f00560bc40898013005604f413287e912c21aec1f7926928163232178c2e5009e004c142869f06150b961728521042e1b5400989370e221e5c875948100da2b9423987fd195a1a342b284ef09f60bb421e82d51b090bb600983db0c1a0684198833301aa2e9c1df82b505620acc1c78727001e036c2bc42e5842e004c49b804f005604f47478ae50ffa2dfc80a82d9908204ee09d8f5a858311d40b0427d83e6058210bc04f0026076e34f895f17ed07662fc85ac834f14041bf4163937a32d47318bed15be2c7c2d785ad0dfe1bec40f88230f4219549bf8764825f13c427e8d84822700b445740c38caa51b2058c02b027a40ca037c02b08b61bfa027c0b1002601bc06185032576044c08880a71186006c02789bd0c7d044e009806f1156004c03780b10186140c95d93870f9a200c08988c306c218fc1b789bd0bf2085a089c01325761a949e0811300da2abc09740c3802625ac4559413034e058c371869f1b9102c6009806f01861a9405881d90f9a1b0a0ecc0c30056140c009806f01621a9401586c30bee16242d786cb155e0a644fe8cad20a210241f340c380de030c0ec87cd002622ac9c38b3b0a66434a0ecc01300de22ac061850300de004c0ec90d30a3e29d47138cc9178a2fb462f807b246a08dc2d7860711e22ca47d441d980260f9c4018fd1270e25a41b0802d06de17e4268419d92d24212061c01300de45d205ac503005a1bfc56d8ae5178a1ff4656934b046e08cc8e581911c72146423b856280df109406180b500de06740158503038e207c411933302321dcc3b2898b16a62c3428188e5109632d45b18a7911da214c463419d884a021c658816d0ee61dfc4de8e6317da2c7c2d6881f267a1e842e68b0c80df02d4212801300de00ac28181c7103e076c411406f8026) (ReplayFast.packedGroup 6 0x2e8c7dc943e80a700ac078849300261a6c0e180fd02061e3404580370c3626fc362939f18ce014c16784d303ce19d46f141c3847a000c0e180f101fa040c01b8353257613ec0e8423d8006070c4b1803705fd070e07e87cd01e2040c009808b0a16186c4de81559e062fb462f837b0b5a118446093ce81fb040407880fd091e004c0458155047a32ca0aac003006e070c078815506a508f628180fc83a3004c34d848f0f1a022c9cf816d04d226fc28a8c671b0e37420e5c70510be241c53b41c380060f8407880fd091e004c045810102da32d453c93091fa103f6078802b01fa055624980130d361e34045803702023a249cf89bf059e0b446338a1d1b0e45f40f3918d06361d3c2f282af0cea451a07ec00307ee00dc142896f1fa903c601b80030026074401b80130092000c4b782850242422a01bc0fd006e05540154037802603c43c6808b006e39dc4df8a1d24f6040c7928d8718ce26f45e2869b09261a044bf8c550bce162c71c823309e6294207ec037002603c40458e77196a29e48ab80fc82ab03c401b801301161e3473b89bf143a123c18c82d1063604c428e8d0d08523c946c389bb1a3e05844ec81551c7253142b841558a3a04c46ea8d75049d03f601b80f10026022c3c68e77137e28746c38c6700561a6c24986810bce1d3c62a81e90636162c2178aee81e300dc001801301e203f4209936081fb03c401b815502063e6c65a8a791d7200dc0dd800312ae373a078c037026206ec0018013047a03ac07880fd0206072c34a9361205a32ec5728cad05ca252c1f981c2847b00dc098801303961a5483a41cb806e06ec001815509fe142c1fe8ef482ab00dc0dd8003018100de0808036813702fc46b40378026072c8e88003047a2e2400981cb02aa00ac8168ae5278e072c36a8003100608f40098155005640b456c8c6115ca26443fe8295006e049c04d8164806f000c0aa802b09fe0f9c01b8d19069637bc1a48af6806f000c0aa802b09fe0f9c21c841d068e3fbc1c587db0e6600dc18f831d2405026e27785210136004c1828b550d6e058211ec01303960554015902d15ca1ff4a2c8cad15b6317c5f68bc50a06246c11982130866176411e82410ac60ddc23c90f11b0a163c55185ff0b71090610985030026516428c824102ca01fc1828e3916aa362a11ec1550056072c00183e703f725d47e841cb82aa00ac0018013025e022c247816d196a29e47029391261200ac4018dc509fe105c2af417794ea15a20b5c0130b16163c0158503149e4a9c0f990b082ab04040aa415f87d647fa0aac12f0926004c3c6869b011205540b6939f137e32d46338a1d1b0e29e47fb917d231a0c6c3a78dd1183e30520aac00318f904be0018e98800f4c6484240038202001c001848f0026022c3c39201196205b467185db0ba626fc73184c9143a2c7c2cc831906361c7c22784291add038642f84ba8007001c00180130f0e0f3453c8321244201cc7318b1f0c6635bc28884ef05f501ce910801302aa18bc8de40038006001c09780130f0e01cc0b68cb10b8a32d473185db0ba61f7c53c8b1f01ba154481a8c1c81bb0c84a74922f13a21c7c6c284ef0add01ce0098007056e0f6c001878700da0224039902d15ca2b7c3fe8c8702d2208409387df095a499a04cc2771196220a039c0130006001c15b8013011201b41ed81fa800701cc00987871962174c2ed85c500062c34003801302da32d453c920d137e24f46c389bd178a1e1c65885db1376171409787550ea61d5c2f085e5203205ac2c786831c0e08cc8788565047a09044ca4003802605b47318b1f137e361c0af82b9245e000400186c880e7004c03f80730132001c06e868f0d0603844de8cb5178a29e4190920d1c72381c2b2822d0a264a9a0b5c3210ad2226c277898281c3004c06e86830d1e081c71a40dd802601fc003816b1642057c3c38821168e2a7407085d30bb6026406e89bd196a2f1453c8321241a2c34009807300fe38e43aa87530bba406445090f1045e13bc95340dd8fbe03842e985db0026001c15b812f0f0e081c3468b29161a07ac3aa8753083e177480c80dc82d7004c3fe8cad278e05a4906827c82bf001c29080e10ba6176c91782b9131607cc0b48cc9196a13ec277855881c3001c0098787146a208c27d84ef16421ff46568207241d026600380130f0e05aa003c12f000e0994009802b01121334024812107de49bc4b38176800f004c015808902da26fc6c391270b1a1e1c34d85e50d02398c58f8c67013213349cf8ff71b72014c64182e30ba6284c40e80070f461e840694099802600ac09782ed0376253c17885d105d60fbc847815f01c2072c04c42f1826206ec00980890d3605b44df8c6722fa361c893858b0b1a1e1c2f28e63163e26ec68f881d1e8e11441788cf708a50bc6336874085db004c015808902da26fc6c391270b1a1e1c34d86811cc62c7c4dd8d1f137a2fb45e2812f07c632c40ba85d300fa149493781f312ce0f042878218852300ac0098f5b0ad60ac468283c902be0ca20eac2b102ff0f24195412f820205fc0098787084a208c09781c682ff040400981d5005504be21280130f0e0a440158823164232b4906812f01e203f41728ef303e64f140bf42e5a41a004c039830519ae05fe0bf9208825f0a4401580130f0e10944118b21195a)))) (q (q (ReplayFast.packedGroup 6 0x4d02058c425006e14840098101187e1d14281863514ea22fc664807f17da0a0a01ec33b03ed00de01b8013007a4ea4015403d800600f40588285211902c601e80b101be04a409880370206004c01580891d7a05b43fe89bd0cd226fc50e89bb192a2f1406985d702561de41698a4b06320c5c14e837106ce0eb43aa8c3121e104ae01b8103002600ac044816d137e319c4de8bc5196a50145c8812a81a7000c01e80b101be04a409880370206004c01580891d7a05b43fe8961137a3c0c33489bb192a3edc096833b06f20a748a88eff075a14a416892910bd6034a096c0370206004c015808902da26f47818fb710aa04c44df8a1d18ce26ec64a8cb5007a000c80d812b0ef2292c18b8ce1053a2c8c4218735025a1d5412f412d805600dc0818013011205b44df8a1d149626f47818fb710aa0d14362412b80260224001871f131635bc4c08b3505de1a1443741299002171a06fc003016200f44b081bb0b2102c6001803d12c200dc00980b108aa530c0e840b1806e174401e80130056022430d8e63163e02c406f878b103a1f7c2e685c681bf000c01e80b1047200dc009802b0112186c7318b1f0e7e00dc009802b0112186c4de8f0302061744001803d016208e45f687430b5e16b42c780bb006e004c015808902e902ee2e887711b3a1c7c5528a1101be17fa058c013006e00ac044861b1cc62c7c2e88c45032a00f400183e305b101265f1871f157235bc3428ff6807b00dc3e68103002600ac044850b009202c475e816d2aa626f44df8bc51e062fb4633823704660dec30f85ad0326033c26b803d26c20f4c10d847b13d618e452b81b3158900f601b81210f9a004c081802b0112142c02480b11d7a05b44de8bed0b5e162405d8bc5046e0634781837f053200f4119821102520a142a186e9236904a601b81030f9a00ac285804901623af4009808902da26f4781837b17da16b43d48bc50466033c4dd9553036e17e43708c0f0bfe25445534049806e142c01587cd0206004c044804902da554c4de89bf0ffa2f147818bed143a19a4119861f06f616b406784d70f5204a41e9821b13d62b8c562877913b504a60dd93ce809302c401b81210006004c0248b4f0376200a058c0370a1600ac3e6810300260224001861b137a398c5e28c5f163e2d32029c02d0026149c7474037820200dc01580b1002500de001896d00a60a1461d83f7020200dc0018053050a285c01580131d12398c58f89bf143a319c4b6808912121e2c40e842500e611cc2c086c7076d01ce2e985db0f16292c7e1897f0fde09840f481e113b21a140df4053805600dc02994711cc62c7c0dd800300e60fdc797407380261734a9f4053800625b41ee8fd1005600dc029848708f611cc001810112da0f7400980890f163a244de89bb137e398c5e28bed1a3e28746c38b1f00e615fc28785410202004c0158089025604b4094812f042a08bc0ee81cf0bca179c129866d0b4d04be0158d8519c24f14534850d269504ae00981010056022407882150432293a078c22f039e093a039c0130f1604043208425123616b42d7881d1b0a35bc2c787a1141a1c7c3ab935680a7000c4b683dd1fa2000c080896d07ba00dc009802b01121e2c74489bf18ce287418d829900a601cc2bf8443031a2ed4384407387ba000c9e88a4480a7004c0808e891cc62c7c3954037800625b41f7805302f606ec7978013000625b401580890202014c0bd813102ca26ec64a89bd178a06ec01b80f106ba143c678841f1926063411b822f04260854039850d089229a45128b0681e3004c0158089020204c40b289bb192a347c4de8bed178a000c1bb8425123616b403981ad0a52112412781b9075100de02983ef00060404009802b011206ec0988165137e319c07880371e5d03c625a896d00560d74678884d192606340f4867b025624cc45a403780260224080813102ca398c58f89bd17da109401b85af0d0a175439e881c80a7000c4b6805280e7338452f849480a7000c7e383ef052249a201bc101002602244de89bf178a319c48d81e91402079c0c881ad035e2942001c0530006004c08090348007004c00180890056014c34a86ff15ca1ff465680728007004c0298695006e03c40018103025e022c3c6920102da123c4d884ed09f226fc671893d028e228448b835e83a30484024400380a603c4009803700060f840e880eb06b2022c3c6848f17ba17ea0e8c0530026474400183e101e200dc0e8843910f9074602980130d2a1bfc57287fd15b62f1407880370006140c119821103a2059409381fb041225d4400855104410826001908683f7140c02980130d2a1bfc5728e3b006e124414b8e090c72143c8f741d1802600dc001808903f615440e841fb800603c402983e103f50746401815b044103c608080f082bf1da443f40fd9d2a228a078c02b0026014c058c0890161014e0788053091e057c07e810300261e34045861b09fe26f44df8cb51e06287453c82571e4a50ac93d83190abe392428885d72035014e01581d10026014c01b82850006255c374820883a300dc009869b02be03c407e81030f1a022c30d850b137a329c9cf82cf13d1057e07880fd0026022c001803700a607444ab828502bd014e07880fd0026022c02981d1891e494a0e1c7cd0a0228c47e28561053629d453b8f03143a) (ReplayFast.packedGroup 6 0x319c50e8b1f00e6292c6b784e4804f00dc05b80130016040433580df004e02c206fc0130f1600dc04581011d1226fc50e934f091a0c646c38c67137a2fb400584fb09de37443428ddd03c2063c3a182af183e282450889db05ae25f438f85eb09cd02de0058003022e230c01b80130016053c08b800304fe12e43519115016e037c185809b806e004c005814f01d6000c21281c7103e046441187df21c2026c9338a630c6a32cc20f84470931045e00188b1006e004c005814f01d602dc013808902da398c58f89bd18be2f1400181030162037e0e284dc804f00dc009808902da398c58f8cb514f2389c7b380df0a2a120c0134103806e000c2128612816f00dc0058003016e039e281839a816f00dc001850312be301c01b84ef09f6004c005814f01d602dc01b8013011205b47318b1f0e7e1514069c5171b0a35bc065d0e10c6502de01b80130016053c001850309f613bc4af846f006e004c005814f01d602240b68e63163e32d453c80b101be009a058c00312be002c15d4027806e004c3828d8513a2207c41085d321c100462e88c448017002c0818011006e034c41740118016009c00881030026022c0b680b7196a2b7c53c89bd17da2f1401b9405268a4f74058855f06d611d43808a4e8163002c08180270026022c0b689bd178a004405880b7046632d456f93dd046e4d14a028f03006e146412286f70d12328432989c71ade39f442a85d726e902c600580270206004c045816d196a29e44df8c67002200dc016848d03ce034c2af824b0f39009e01b800b0206009c3e6850101623c0c5f68c5f06f616b447684d9279d02c600880370016040c4de8a7515b605a42b2824d0df5009e00180cb00161c4401b40118016040c0088f9b196a29e489f80368023045c00580b10206004c045816d1cc62c7c4df8a1d137a3c0c00180e70d46009c01b85d100221e2c40e84ff06f615ec3d187df0c1e2c343ab83188163000c07386a3004e00dc00584b9025213fc058800b006e0cfc009412992be0b02073c003004e00dc0058013011211b44de89bf196a398c7818a1d14f22c7c073848d01a6157c2878521074a00dc08180130ba21e2c206837b0632207419a93f2822f009c001811192be4af2073c0270646034c009800b006e11b47318b1f196a29e44de8f030112068a069c00b016f13fc01b4027806e002c0818501105e02dc00581030026022c0b68cb514f200dc28080e70abe009c4de8bc517da1f3478181a706f6187c23a800b0206246c06940e7816e009c01b85190a26002c0818013011605b44de8f030c3e1f34280837b034e2fb4069c16b06c902de00180b706ee067401b800b0a02040c009833f013e26f453a8207299a30fa05bc003033a00dc00585010206004c19f80b58ad2027c53a4027806e002c28087cd0206000c009808906aa11b44de89bf196a3c0c6c38a79004e04c428e8fb91a1a46dc27a8477091a0ecc34886850ca5009e05a800b0206004c01b846d137a3c0c30f8cb514f21404246855f0a32144c6708b230a1e1f340d3829f06aa02240138c5f178a000c4b48c23117a000c4778236816b002c0018013006e0d540448829004f00dc005850102064f02005c0030016009c1798d3f0006002c01382f30376421a038c5032235009e005800307e63cbc00180270972002c1f980370376200c46b834902a600bc6f78d19174e155c20c838f0716036c15a85790e4d009e080800300160fcc797800b000606ec401802712ba3522013c003001622c405a80368017040401380370016039c01b801301161e2c65885d322661f7c06f816d1cc62c7c03889bf1b0e2c34161875505ba183a038c72b0025009e0138071016e004c7cd89bb192a26f45f68037079a2b7c53c851d0262000c8cc86ff27ba1d0c1d886892a9902de005805300e3009c76e8012804f002c001802700e21a8c4a980b7116d02c63518953117650bc11d4071806e009c005811100a7000c21640278026022406f800b004e00dc0b68cb514f226fc6c38053196217142e980710a3a20bc228856700ff13bc27a4071806e0a3c00980890006002c58687550dc2179433d83d680a700dc009808902da32d453c839101be1dc402985d313161c7c73c849e80a700dc00980530a3a15cc2034053802602240b68e63163e207c3b880df137a2fb458687a10b59009e01b8013011205b47318b1f196a29e42128823103e037c1c8877102da26f462f8bc5006e140c48d8cb30232262c950400b8202002c00982670116002c02981bb002601fc04d801321d62b6c5728adf0c022fb43fe8c870e8614ac0b4400b80160404008c0130f16022c01b85212782338c06f9133084211d44e884ef1b09002e0808027016206ec1ed80370a42000c00980d302da037c4de89bb137e398c5e28bed1a3e361c58f800b0ba6149410c812703e600441b98809022e003c2838070801705b47318b1f000612e41ed881f0fbe235c038800b069200bc101831f0791034e0018027016206ec036807189721a8c4af83db03fa180c1988ca3083601c204dc0030972026c0694027806e1484009808902da4f0467189bd137626fc21084771a3e361c06f8bed178a004c04480370a4213bc0b08d85043228340f982ab0b1e009a06fc0130bb61df465840d387b6004c036830506660cc46ce82b5174e)) (q (ReplayFast.packedGroup 6 0x2b9471d80a92182243c00c809b011a45ba054d3610f160062032c003006e4d842128013005643ac56d8c5f11e20b2c12388c1117e2b7449e8ad918c22b7c6438c730daa46242f88839186e02a43f28065121e050431d81af0f0e11fc1b689a88153109440c8ddb0ede224c2969040806f000c01b83f5219d022e00182c8806f000c14683f5006e052c3718189030e402c02ec05909521afc1384037884a004c015805d006e03dc3f4852f01161e2c046953f1e6e2c5c5908bc518be318c47888ed1496230405480f5020e2f64527837708623c3a054c7b9046608dc2c781ee8117000c02e83f5011d0176212801301ce1e2402e87e910362c5c62f88f111da20e4460808a80bb000c07387890056124c212828d00260fd401c869b011a2fd402d8b65107203ac5b1805d13fa246a01cc003004e043c054900a8027000c015803905960fd400993610502509c081811712d630ea08bc6ff15ba24f427b85090f1a124c7b283bb02c62282081c0030072004c9b08281201d004e001803900560b2c00987e9084a358a01cc00307ea433c0018039022e0fd4146803109ee1424009802b0fd21094073808d2a7e237458c82cf1b0e33845048102822f000c14683f512da30ea081c78b011a1a6c249826b0d020abc787410188fe2bf206ac0f517b100e600183f50072000c009852f09ee142414683f500561fa4212808b011e25b488c945f08e603dc046878b2a7e3c3c79b8b1716420a645f68c63185a292c18c80eb0c8216bc2d6858f01a903de001896d051a43d2045c003084a1fa4297802b01ce124c3c4881b16422c540a08e3b18c21a6c04684d3140a022a073c003051a3fec8008c708163000c07b40a5800602bc19682b50e0d016e001814d030d009e0018e1e8027000c1fa802b00260a0429f857d1bf2009c01b8a4512d60b2c1a384250dfe30ac6a940278006004c14083f50a7e15f401384731bf213dc284802b00b60b2c4b89427205a02343c68ae515ba39d471d893d0c723d94450845914a1016e29f896f084a016a018c0032021009e001814905022f4463f82e7064a402c1c44013800613dc284802b0026009c018803726c20b2c07b809ba1d62b7c47c8ae51c762b6436a808d00a63fdc17a4031800600ac249803126c20b2c87586d50f122b7c4a188f910be05040298d848063000c1fa805d263200c45f391191eb60f1421b838a80bb000c146802b09260fd421287890282053434d808d030e062400e8e752016017404588190fbe3d72045cb211c763fdc528405b80061e24146802b09260fd40a0814d0d3602340c3818901d6402c30b805b0b1237f41e78ffd0fbe0e1440c8747245a2c62013c0270033000c25a814d09962ecc5d68018804f000c013936107ea25c45bb808b1eb615ac1588bb3175a0ca417383bf201630b2045c003004e4d844b886d507ea15fc5e8834711920e0a013c003051a002a009c003005613dc28483f50a1e14b46c280310026009c01b82cb21d62b7c47c80f700a71094046878b0e9e2744860403780060a3450b401380060fd428780310a5a361400981c9011e31ac36a83830f662742018c00326c24c641468df8804f000c01580f70f12124c2848d67011a39d400e8ab88027000c2968d850056004c9b082cb0daa10941c18c890ef62742009c0031ace143c1fa828d16ee15f44b7847317a210941a388c90e4a2c5c58c8c5f127a004c3c3821f16b62ae2009c003015e3aa40c5400b800605347fd4003800600dc009800b0242014c0a74003800600c4009808b004e002c080879702da32d456f86ff011319f434492d6806300c400140538026022c013800b02021e5c0b68cb515be1bfc33e868925ae00c60138013006e022c080816d196a2b7c37f86890cfa29e43cb937f0ca60dbc92b855d262d000e0188003011212e4013800b006e004c029809b0a0614e204dc3f312ba15dc77d4053804e00dc01880130016053c075800301120f344fc8b6d14f22b7c20486ff0df6140c27d84ef0d121b3c17e40318062022402940318162009c00980e70016056c01b814f01121ccc04d803100da35e4052879701b61db4718843e81cf002c0ad83db006e004c0a78089004e140c018806d1af202943b68373101100c6005815b07b6000c04484b9006e004c0a781a124ce324c158846300620f24017811e816300dc009800b029e022400184b911ae03641ed8ebb10f90226013802d00260224080903280971f340d34027804e012c00580031185009e073804b004e00dc27f80b081cf002c0138037002604840a740b78a024ad2025c037004e13fc009846d196a29e40058121256a053a013c00b004e000c4618037016e12340098357004e000c4b48d3f0096009c081800312d2002c17c404b81ce00dc28f84ef09f6009c0818101016e004c74489bf1b0e319c4dd8c61137a2f14246800312d2022c33d8bb500961d3c0f386c7044e1d249f58c51117a234c20e84451b0a04944c586710cee1fac4924103806e02dc24680130202459474440e78006009c06fc969210d012e3638aa91ea21c9a013c027016e012c058c0130116002c001810102da26f47318bc518be2c7c081839a8097009c001800b01ce00da013c037016e004c24680270096009c05b8037091a004c3c5808b0016040474484fb09de26f44df8e6317da) (q (ReplayFast.packedGroup 6 0x2b7c643881f121e43da045c08b003225a40534119815e0462045c08b00ca004a076cc3104262f6206fc1b3015e046c9af8009801209b40fe811e8117006404580de8007000c076428f80060d6a08dc00302350a36001865683db000c0f6428980061c8a006c00300190a1600185f28507000c2c941df8006077a047c003011d04fe001813e8503000c7f1427f8006232209cc003027109f6001875e84f7000c709426f8006463a136c0032015019e001806684d7000ca13426980062b2a133c0032231098e001910e84bf000c6a0425b80061d8a12bc00318e104de0018136849f000ca45424d80063942125c00311b5090600185ce847b000c976423b800648f211cc003266d089e0018ff08443000c9f1421f80064cc210cc00328f5082600190f8840f000c9a341fd800643ba0fdc00322a507de001919483e7000c80441ef80063ffa0f1c00320190776001909a83a3000c7fd41c98006403a0e3c0031da107160018d22837f000c144416f800605ba0a5c003029506ee0018c2e8373000c4bd40938006024a0dbc003130d06ce00183f0834f000c1ef41a380060fea04ac003012902b600180ac815f000c0574179800605e20d0c0030dc90656001827a8317000c3794189800622e20c3c00317d506160018bca8307000c5d6418180060f920bdc00307fd05d6001818282db000c0c3416b80060fd20b4c00305190596001828082c7000c12d415380060fb20a7c0030ffd053600183f88293000c20040ab800602aa0a3c0031d4d05060018ae68263000c1f4412f80060532096c0031a65043e001810e8257000c61540a38006028a050c003014104a600181808243000c0c441158006045208fc00303090466001818a812f000c5d9408b812e109400c80130a06022a08bc8c122ce1f4a081c003175a0d241ef8129079d022e001897b003e0f7c03386e300b603dc806900b0116040a041c8bf11820e8a03bc08300ee2f6204bc003012e045c009801900ce1094290850302060f7c6a0806d175a028405f83490232048458b811f040604a618f8bb2823f109408f88188243000c00c80670026120c281842517da317c89288ed11e2230427a8aa7165a17fc2df858d0b16211a08fc0030032019c009848308ee140c212811f16d2317c89288ed21c2293208fc0030efa1dc400c80670026120c23b85030a42109408f86d7024213d44608215123a23b487d8b63032627f4118412196721c7c438879a823f1dc400985030a42330c13141198006004c281801900ce1484212856314ea29dc53c8bed18be319c643912511da28044608e930d0a33d471a85bf21c216344e88818822f000c009801900ce1094290850301ee040e246878b198a158a07bc0032016043c5d6860c818b000c062801e812f03dc0018d41012e127472840f78006007c00c80c5a01605e434f8f2280b3000c0568d228033016400989750032029e001949e803301640098503084a019400c8695205a1e1c1238adb15be2b7445f88c118be321c49e91930be22064062847909890196212851f0fd2534200cc00300b2004c281801907be019470488da80cb000c00c814907be0164009850f00ca09ec0568d332662043c91e826e80cb145428d84250a06124401686ff048e2b7445f890b127a464c3b7904080b3000c00980590a3e140c032801912f6026c1fc900d201e426c036848f0f1a1a6c2b18de7039629d453b8c5f143a17c4a1587ef0bb218ea04dc78704b10166001809b003205241ef80130a0625ec806900f030e123c075900b0dc6158c02c8de904e1026e0098019000605241ef897b201a061c80586e30117016461a4065800600644bd8013284e007c212900f0a3e1fa424787890ab6158200cc01322da006201cc491005a31e200cc00300320fe466c80030026140c00c83f90a4212442b18a7514e629dc5e28c61127a00e4023878d10561f7c2e58a05056a022c1c940538eea1a6c2f888f10c7638cc44281ad0dae430a023c69b18be3d940808e5f0bb22eda01cc00300320fe4a4f875f270e1c2c0538037800602bc361401f80060f7c01c40198006109400985210032007c1448fff05460fc200fc7870a0612442b18a7514ee317c49e9125176d0066001801312e6006414492ed0d424ff200cc0130a06109429084910ac629d45398a77195a317c68f8c6118ce17c400f876f003238cc3f48a04803f109400985030a4212442b18a77127a3d9441a40198006449421285f123123764478876f0336224471989b90dae06bc52e8c55008e04e2009c003005600dc165801307ea0194140809b187625ac21282470dfe22fc4608adb15be2f1462f8c8711f223c400f88190fd2050400c808d00a61d3c1c0401f80060fd41408c3b12d600ac39680a91b3a4384692801e8153000c0a0409b800600ac01b82cb00ca0a0404d9427205a2b7449e80a901ee04040098adb18be17c40a58ffb09263d94450885b081503de3d594748153000c03282810136509c3c6900e8137000c0328281006e00ac1658013084a25c437f824721162b7445f84930f1209b2032c003006e00ac165801326c243ac2128adb15ca091c5e28c5f1c7622fc47880650162026c3f490c10efa36748708b291f5208c411b8213020e2f6403b81ab03c5026e00180b100ca00ac01b82cb00264d84212824721d6) (ReplayFast.packedGroup 6 0x13ec0df807b04da045407b849123b229dc53c893d190e03443c3869b1042208c45087e10bb60182068c2e70302034203dc12f03020c9c12f8b9b1e9a060c03d872681a3170c05240cf82d2259c5bb40bf837214ea05cc50f000e06040508521016f06e40c0805b057e09ec06b8182814305a49cb40958eea262a029c7cd09d2187c89d85af17b60972012c4d506fe16bc39d865b004a014a045c50f04a9020e0c081b902b60122032c181037e1a840fb91150091014e15692190b3d01260578120808f4d1411b8233254e32f4023813519a9011e19a8153025e200c08e853d040a37bc01f87492599008e33e933a803b00b457c401386f616b4068853c800f004c285801d00460124045801d0092001c00980470046054c0508a7515b602dc04386ff0df623841254049808e008c0a5801d0026142c08580070f9a00ac09e81650292082437f824702da04842498adb15ca2b7445f88c100da18845e28bed18be38ec49e919303ce02fc83e875d0c0e45bc3bb8b40808f0074009850b0f9a011c03280a101062c5c04a881e808f001c0098023003a00ac09e86ff0d762b6c48480a080470074009850b00461b549b0931d0df6028456d401d8026142c08580070f9a011c00e814b03721b8c02480530a3e1b3405c88c3091e158453a8a7314ee3c0c5f68c5f18c2187c8c58ba30b5a46242fc85ff19ea192c55087df03e2105205cc0130f9a042c0038047003a01240a581b90dc6014c366850b256a29d45e28f0317da08cc8c58ba3289216b2029c1531006016c090864b01b61882024c6e30372052c01581491b9205b4090862101b602e42f68646803b011c009850b0216001c3e6801d1c5a148453a8a7316d62f147818bed18be02846309345046e13a45d185af0b5a23c4303865f0bfe33d45508aa50dae272c56084971f52067a00ec0130a16042c00387cd005602c40a4896f041202347e8878d0d36124c5fa8ca9003a2ff472e4047808e019402380230dc6001c00987cd0092028458b8c4500a64bd2050c0130a16042c3e6815480a7004c3e6881f0d62280a024c023000e004c285810b0f9a4ad45b5808314ea146c4f440478046001c009850b02161f3401580470d9a1fa440f87b9162e2c647818bed18be13a430f918b174616b447885ff0cb62a845538ac1082a06c494486b8808f06e40a5853f02624e9c0b6812101ae1882011c0130a161f340118a270a421fa40414023800e004c285810b0f9a00ac058808d188a554c58b8b21163e2f147818bed18be38ec11b9345280a187c2bd85ad11e2449432f8e3719ea012436b88670d0a16d433c40198daa35a437c4007808e001c00c80130046014c045cf1514ea29ec298801a80a73a640118047000e004c085801902ce020c2878053031212e404a819501150256009890f123211845e686fa8117061435d87510cf606ec10787932779014e00987cd005a0a2c48782468047011c0038013021600643e686d5263a1bec56d8bc51e062fb462f8237268a50143ae85ad08c223d40118607279e4c8c505837c808f011c0a586e30372004c029817b031604843108095015e036c8e28f9480a7004c085800700321f34029851f1a8e1fa458b8b210f723c0c5f68c5f195a181c8c5804b174616b42b084232961014e02381b9000e0064009818100b609ec31080d70106143c15f4047800e006400987cd0216011c78a8a75178a3c0c5f68c5f046e4d140258ba30b5a23c447a873b0042528a023c0070a42006400980830116067402381bf030a09ea023c52100261f34248856314ea29dc6568c5f18ce24f402980468117200c0978181015e3f44014818704f6048c3818f068107004c08587cd187e059c0ae4007801a00ac00c80130f9a042c003813d048e1bfc26888bf11822b6c56e8bc517da317c49e8e6d046608dc32088f1019e06442ff8aa11582105457188470eea0402003c1a30056004c0b48257000e1b8c0a581210c42025406b93a7028609c2003c1a3000e433c0158013021600643e6800d0fd2207c3dc8b170b1e16345e28f0317da08dc9a28ba306fe16b40c894a2800f05a412b800d00560064009800704f601b431080950142036c06c80830a1e046c095869b011504ae0d1808e8117004c08587cd0f0e185430b858b1032022c58b8b190dae2f1449e81012189046e09781a3001a1f7c1018649174e1722045c0130f9a2064a788dda810705a412b801304f6188406c806d025e042c0d1800d005600643e6812b079e0814192831f101216144b687870d36185c40c8589162e33e43a340198a16004e009801900ce020c246808b005a08a208bc2b10282497a041c11b029a45ac08d801900264e1c28f806701160a4401686ff15ca32b42b18473235e060c05f848308ee2b6c5e281f301061b4408b811b0032004c9c3851f00ce022c148802d0dfe2b94656856308e646bc0578adb18be053447588331056172c0be82508107046c00c8013270e147c033808b052200b437f8ae5195a158c23991af030602fc057806d090611dc56c8c6115be23e456d8c5f178a07cc127919f12460f4c11881930fa6219c33980830b1a177a0f9c08b0032019c01680130daa1be45728cad0a42046c0a680a705e60a442b18473235e060c14981f28523140c009411b8032019c009808b084a00b428182470dfe))))) (q (q (q (ReplayFast.packedGroup 6 0x2e600280b9006f02bc8d78219040200da06fd1af0236029205cc007000a00f40bd8d2b02fa258a04dc5d10fd21b5409b82e9209a223c1a740638922049a002c00b0fd200f402780050366018c36a808f837e07ba031c00500ce00f400587e90a5e001c047806301361e1c09384ef09f6208423c8b17162a2fb46308a052562248405c85d302b9023e875948121da2b644468ae080c706cc0df8119009209b40318af4800b002c3f4803d000a013e2e88340800b023c01e800b0fd2001c00286d50dae01fc06f848308ee013c4108259162e2c6427781611b0e13d45488ab9165a1a440c9858b0cc22e3c38c8842809f037c23b84830fd214bc00387710efa067408085d30e7e2c5c5908bed195a159427780ff02ba2cbc02741018efa1dc46ce871f157213d40c984ef042a4f5a06fc52f0ace07d453a8a7714f22f146338c870e7e367455c8a0100ee03d4111407f8d3e037a002c08f007a002c3f4852f020211cc0a3807f0ee21df4002802d05d234f42e9817e80ff002c01e808f020211cc0a3847709061fa4297882104b22c8458c84ef02c226446c38d8501ce05b466b86810d2254e2002c007011e257c005803d020211cc0a387e90a5e1dc43be807f10b222cc6518833033a19ec0028920833b2dc45b68cad190e159439f817f89de0e8a002c47702fe04d40739283000905fe23b817f0e7e1c7c4c984f505c2203a0bfcb21190e38ec4c88cad0e6a05b42b290fb02c206bc03b927117b101fe3f4852f12463e245b885d3195a1c7c03f8564828f06cc057828306660acc0a3817d852609f20a3c5a11f75040601e800b0fd214bc2b38a731a3e318407392b1124222f40b681f5007a002c0a3852f0ace29e46438a7718ce023c003874d02021df46a3873f04c2262c59a807717b2063c8c681e10d0a06b4438416d826646420a3c02d0419040605781b312be30947dd90130db9023e01e800b0922049c04787e90a5e476453c8c87020229cc6308a0514ea3c0c5e280070ba2042c27f881b06f61dbc19d898b16a6038486241278f0e07d2047c08f001600f43f4852f23b229cc6308a0514ee319c64a8491024d050e0818e6d1bb1049e05781b3014a0b341d88127026604d4124811f18260794136867b26bd029605781b3065a0acc0fe80a5027f047c067c5c304d900161d780cf0f4e1364000800505bd023e005803d0fd214bc8ec8a79190e29cc6308c951a3e124474580e72562248442f808e8203176c23e40cf87620ebc17087a71079023e00587e9007a14bc0fa873f0ef61c7c4c98a2d05c20ec41d5813309b20d0a01ec0070346310c00587e9007a1b543a880a9000e023c4b084b5005600f409e80ce81cf04d4a5e40cf80161b543f486fd15b2318495888591f21023e01e86d500161fa4015813d0dfa2b6463092b110b614bc5028adf11f204fa01ec1a3011e039c00585d1000e259c0b4802b0fd214bc006881f1cf61e1c58b8b1516322f147818c611b0e24f45028101019e00ac003896702d2003473d81010d02002c0858fb7034614141338d8508e6283445081430e3600f209dc16523bd002e0058e98825b14c458f4113805a174437e82e915ca1f844e88cad0e3e1c1490282c6801f001c6b7821c8017002c007810b0ba20604003812d04ca13fc0b381130cf600b4125818509720654107818d046e27e45558c870b5e17542d1411389fe042c2e886ff1a7a2b6c28d8515178a3c0c5f6811306fd04b6005800f021617440c080070e2243ac015813d001a2b6c56f8add178a2fb4643893d280a1d0c068812d096a25842bf85d10e2200ac09e90eb15be321c56e893d02162b6c5e2940517da1d0c068812d000e04ea096c7871032040426240d182162e42007c00f01a203de07b840e81a303dc0058067000e02f4149826303060d240978181064e270404b40bd830212d442081d51eb5003e007800b02fa034434a8d3d001605f4068902d15be321c3c380bd03a624540968e91030902f6007800b02fa14848758e0915ca32b40b6400f801e045c05e412d8fbe060448a86991d2209b4096400f82fa13ec277800b21d62b646308adf11f2321c0be852100161b540c0812f01a21a543c3817f0fbe1f840ce842704da2e6c7a68727174e37bc1a48347001e115c1598146833b1a5456e893d15be23e424881011d223d940a1417f8f0e2814491885f1032174c0a1413f805604f40068787027e43020bec17d030206740978f5b0996129c0bf419d83021f7c13f802f220604bc6a8818304da132c5cd939d0e4d05f6005800704ca1b5401591130019002e003800b0645033e08590c48173217c6b6400b8016001c06785d10172060409784ff0216159453a8a791e062fb4643837f06f64ecc2d1881f0e620cd43ef87e504fe37bc68c817d033a067e0dc908c833b042c27f85d10aae131c009417d8016042c0038167019d002e0038323001601ee07b807a82db158c239828f021e235a0aeca4f082a2ae45a8858b065e16fa0aac0eb023d002e0058007019e02e40c0811d0922158c53b8a791b0e24f4643922f01a21e1c34d89e71eca04fa068c0af04be09b408a80d08287216c5278061152216345c7413f8ba6098454880e9171d04ae04b8182820713bc27d8060817b056c2a58103017904760df813e8237117c25f400b800e033c05c800b09de) (ReplayFast.packedGroup 6 0x13471c8253039e028c1174043800a00ac046878b000e003c4b0816b05023a3c56f88f90bce162c3a7868115ca38ec8b78ff715b231846438adb17da2f1436a863903d206bc0d585fd0086018411980a381ea38da030c00f000e002c11584cf0c0a1d6c4168c4e808700ac31c81af26ed007e0b5896102d2099c6fb8f871489004e003800f12c2082401580a9002a04f401585d1000a042c003819909a21aec37f87730efe17e43ef806b0fc22b6c57289d1038e09945e28f0317da38ec4c8940501a23614009847b0a5a06b4aa8401582d24342007c015003e0014007851f1c8a29ec639902d14e6318453a8f03178a010c051848f000e4dcc95c92d9032a0164368937f14ae328471a826b01d62d544f589c709fe08cc11b8e9d1cfa175c2f491690db1010e00a8005091e02e4007c0a300c206540218005001e007c00a848f205a2b94656856909fe0862030c00f003e0054002808d0f1a1a542478007205a3a445728adf15ba217471d88f9127a134c8be874f01f9010e0078005002a1e3400f8695037a40b43d985d315ca2b7c6568c8701ba2082007c0a302b601840a9800f015a0654090400f803e00b400a80a30dfe2b7449e8ae5195a38ec002848f26e60dbc19087050a2a276406f80430326003a06fc005002a123c328800e817f2b9471d8adb178a06448be823700da0552030c0150146018402c824b01d6059c0d34061802a007c0028789005a14cc9b98e9119120c8428a85db0ba60182051c01f000a1b5400a848f2572007c00280a320c64af2051c01f002a1484002838d1c890176363820680b717a414f8bdb0b1a2ad200fc007003e02fc00f800712c6029c95e90d1037e001400a939114ee016c27f810b14e6318453a8bc50a424b7450290c480b706b4944401f800a0054247801f00ba016c08584ff0c522c5c5908f0317da32b42b085150ba202ca02ec01f000a0054247812680b7028c0d3815b03721b8c02d81e300ba09b2051c01f000a00542478521024e0a8c2e881a7023a1a6c06f401f800e028c13c80a3037e00143c48015091e14842b38a7514f22f147818c870236007c08584ff0ba215ec1bd881b0fc21f940859405268a14f208dc005028a005205cc78903e9028e0028789002a123c00380a30372046c08584ff0ba215a453a8a7714f22f14781893d190e15ec40d86e30fc21b1c387867b0171046e05181b9002a00143c4848f03ea007a05cc015000a1e2424781431141028e00a80050f12123c9c88a7514ee29e4781893d190e3d94051810b09fe17442bd881b13a24cfc002801527221e240858a7509fe123c53b893d1eca2f140e590c48147001400a939114ee28743c4848f01721f7c3f481a7020201b412680a306320d24105410388222312080c12f04be524c13640df800a1e2400a848f272229dc49e88a10172244c3f08bbb14f2321c6338a731a3e29d45e28521000e0ae415089b913a2040c59480df01ff134c8be884881bf01b403a825f027203ac0e682368173001400a8521007b1e242479522802b00540a48007188500560158015007a04f40028789033102868b78e7301a100f60b4800712ce434200ac00702d600f44b2801526c205942c38df90a7e3294646403d800a1e240158493002a04f437f8add127a228c7b28adf11f22b9471d8007015202343a7916f09a63a5200ac00702d602844b381690b0e00ac002845d1d6e1302005ca6b0a1900160038015020203fc0058007002a05ec002813b0a3e00f4a508a7b18e640b40578241002a03fc003817b000a04ec005851f26e500f600a8005007a065410c403d81fe00b4003801502f6001409d84910872002c28f80b902361b4406f902d15e62b9456e84ef09f638ec49e813710be058400789d9007904de0bd843901be00b4248889d10663dc41288b9b006a169206fc0af01bd046e00a817b22d603fc0168007002a05ec002813b0df22b7449e8ad918c22b9471d800b0a3e00e427d84ef0922248c42f885d02c235bc4ec80430326087207fc007002a03fa070c8c51b5249f2031c73f18ad00f60c98042802b002c3f4803d00c6019c2e8881f162e2c845e28cad00ce00ac085801480c7001c002803d033e002c3f4802d0d7600f4002800700c6001c002803d033e002c28f802d0fd234f437f8ceb09de13ec56f8ad908ee13d46c28c8718c22d5c319873f1a8e231487085db123a1d34a86406382ca2584845403d800a002c3f4803d0056147c03185d1103e32bc59040638366077201ec03d00c6002c28f85d10fd20014003810b09fe528453a8a7314f22f147818c61190e3edc8c5837b032e206c19d876f0336262c6928b5301c236140c8821b0459018e00587e9007a003434d8007000a068c0b28da50d76259a01ec00b007a147c0d9800500c609f49b981b8807b00140a5816503a100160038005007a04064ae80b982f634aa01ec101017200140bd803d0016001c695917112c504060808005030a02e40bd803d0016001c695882b12c61fd43fd85830cf6279205cc00502f645ac08d8067000e001407f86d501721a5437e8ad918c2002c958885f0a5e24845028ae5195a2b6c5f6818502f600f47b891af0e5211cc22b8563098e13ec081879902b9046e0038005020204664ae80a6820300f4080800b0a5e1b542384101800e001407fc17b1d49)) (q (ReplayFast.packedGroup 6 0x28a2019c0330d8e0122041c0010a9a020c96182b306660cb468c84be8107077c09440498002365a019c001002a02440dc86e90066012438a87131fa2020c3c6848f0d6a1acc35681dd0216028c28781c300da0902051c001110609ca041c00103721ba438987150062381435085030f9a042c53a84c30086317c2a788f1106616aa024c001002a02e42478b21195a2c5c62f84250dd206e428185610a1e01240a582768093000428188ed117a220a019c00101221ba40dc80a3120a1c543898049010600040c589050d6a1ab4113818500660482041c0010dd206e42a8815b250101260dc818b009202bc04181570065028e04880150146140406f80e101d318a458b8b21178a3c0c62f8cad0076039e280842502161ee44788fb706f6012ca9a8839050e08d2070c001002a1ba40dc87150e261a84045804281bf000405bc551016d028e04881b9039102466958015014602443c6842510322c846568e048147028c69540dd91e223b441b948e818f000428087cd227e042c53a8bfd178a3c0c62f82371746012c230902111ea008415688c716922822051c015014642140488015084a1e1c40c8b17018e027e0008501013d031e212801501221e1c40c8b21195a2c5c62f8001084a0474281849111da158c45e850f1845024604880c1018e34aa066c0010a02123c28e856114ea3c0c8c584e914e6325462f810b08c240845fe8ba31dfe231c09a8984818f005421a80b88183000400a85031c0629d453c8c870172089404fc10b013d02e62128d30812302440598d2b29fa005205ac0010a021f3428e913f02161d142f18a7517fa1dec3b78f0317461c5a059c001002a0304051cc9914f2321c3924091800200542818019037e1244043810b0169021e00080af0342033c0c34019815e09ea00ac019002a017c0158087012205ac0a48131034602343c587cd103a2c8463183bd14962c5c5e28b19162a042c285801317fa440411990c5149e16d4076409b80023ef2048c001003205a48484087800200640b4895b0d3e2b52030c00103464252011c0010a86008a02fc0010a861ba44ad816900562f24021c0010d6a1acc02f8c58808300042a08023826237e200fc0010d5e21ea00cc00112b605a437087130d8e00040b4895b0dc21c5401586ad000205a44ad86e10e2600ac058814b02e1003e24684ff0216157c53a8a7314ee3c0c68f8a1d00260134046816d01ce003c9554013831e0422007c7850ef235ea002c16502d630ea000c0410026003c00f80670002006400280071e2a29d453d8bc51e0631cc37d86ff0da21a2452b8ca113d6271c0858237046639f41ba83370672086a003c4ff00cd001600980410a3e003c00f80670002006400280070daa010c3f587ed004629d45398a7b18c231cc747867d0d1238d452b8ca114a603a44c58b5116462cbc2f48785053e0b147be88450206313a011c04100861fb43f580010daa0014009800f003e019c00c8eb9229a021c16a84f909da03cc6c2898b00461bf46c4874e808700040098ea100021b5400980410a3e0014007801f00ce006400384f909da010c5398a7b192a3184639892312423a3c33e86891572038459b833b27fe0eaa021c013001e007c03384ed09f2000436a8041000a00648a6808705aa03cc5488d6f0086008c00980410a3e000400c86fd15162b9456c89a118c246043ac892280872ce400086d50026010428f8005001e007c03380190f0a1de4183871f06760eac5218a4118e62db474789230cfa21c2020c0050026003c00f80670032001c142801100822c8465694a100cd0106009800f003e019c08584ff0a2a001400c85d100222c5c7818bed0165007e0008013000a1234016801f0a3e33aa00fc00f000e007c0308284803f003c003801f0231006600780070136006435280ad00810066002801300860004048851f091a159c53d8c7314e6325453a8f03178a00b400780070136257427f810b04661be400c8e6d009a1b449bf86531c6a27c474e85e925ba2f8c2b682d3018e10ec1d5409b8122010c0008013000a0184202809b0495024600280130086003c00382850ba2042c27f80910aca29d453c8bc51e06321c119857b06f64ecc0eb80cd09ae14f2048c00f000e000414280050026010c03085d102162dac28d8515149e361404881990c5624649bf86550f71024600780050efe08e44e885890f71018600085d1000a004c246802d025a075c150881f022624646754043801e001c0338091003f00040028013005a123437f801d19d62b7c27784fb0a36321c6c281d706c50006009800f000a001c0cf8521003e0004021848d22ee023453a8a7714f23c0c6338a1d190e00440888a0109fe042c312804d00c22ae482140618216013400287850ef22e92026c33b0bae0dea021c95f037e3c22000c01f0026001c007819f0a42257c00280a700ce1e2c2469177011a548c0fa8a7714f21f7c3f087e5025e069c6338a1d190e0c6c18c82a1059a1c7c6fe8def1422137c2ab8445190600040d59483055d007e003800f03b5004e0078005000e00ac10480130f16007c00a813d033100564b08014803f004c00782090056001c00f813d000a1e2c0158007001e25840b582810daa2c3c0468e8f15b62b9456f8bc51c76264447c8ff722de1a042f3858b008611cc2bf850f110e) (q (ReplayFast.packedGroup 6 0x18641348823177a22844a685db10b2299c532894517a62cbc59188cd01fe154c03b844502da19bc439401f8002003c24886e100061f7c09781a10c96007c2e884ff1476279c53a85c1013e25348f6401f8002000c3ef812f022e07aa00ac0010d361e1c248856314ee361c49e85dd114216343a98b0d0ba6279a007c03d0002254c00187df084a1b840f68503002a4ad40078a75188a317c34f88f111da20cc45e8dbf08d2007c2a98c3d1bd5007e00080030fbe254c37081ed084a003c622812f0342027c06285c3034e097c402834904990056000895300061f7c0f685030dc2109400a87e70fc6147464c800f0e8a29d445e8f0318be519423488f10aa6131c00f807f02162f6c38b401f8002208c8708b53118d0056000895300061f7c0f686e1025e192c03d809f14ea528428786bd1845003e0008503084a2c5c5908c5f195a23b40868c3e8007000400a800312a6007c00781b90dd2014c0cf9245010a42243e685030cf61a8c34f8cfb010e042caa98043011a0284287855f14ea29dc5e28f0318ce08cc8c58fb703ce28041e981b50362194a007c0010006254c370800f037e2952007c001002a000c029808b0a3a1b8404284ff003e254c246855f14ee319c025806f011a003c50083b5000219ec0f381af0e81012e27f810b091a14742af8a751e0601345398c95178a29dc3e6804b0c3e3ee4274918b046e0a7c73781931dfe38dc09a807117b21aac5f1886d1345022e00089532579021e00081531e5d0216000814d1e5d014e000800312a6014c0df80798d462b52029c015003e014c001803c80a710942818313103d007e001826f0002007c37481b90006254c00a819f029607245d5808b04e9012600088072829007e0008003003e00ce0bd8f2e803f000c00f80150a3a00cc01ec001115100ce00a842529a1007e0008003003e254c3709393025e2044325854d109a3e5c9954027800200645df8547068e233427586b52131007e00a801f084a027c58b881e803f004c0a0800303024e34009812a8033004c0c0812b0665004e00082b3056a0ac4961880d03d5000e0008003002606e437489c3000200540138019003e1e344108b19127a004c37481b90006253406f80e101e5006600080130006253404c40138002007c013878d002a123c001894d003200cc0a6815300ba1a6c046851d002500ce013803d0032007c013878d002a20845908cad091e28ec0d34027800200640bd81b30ba2007c00a8003129a13fc4f3805c8007000401386e90372005400f80190a0600cc247878d0092255c0a681530e2627d43e6810b17ea20e435a86b30146143c2b081c314ea29cc53b806d00f202147818c5f192a24f4001918b11d2228443186aa8093007c00a8019004e00cc2478503084a02e44f38b17164232b42b0850f00921014027c0010dd206e402981b701264c42024c00117da069c08581d91cc100ce281817b030203a40d94027802a00640138181018e06ca00fc001003e253486881b9003e00cc01dc001295500ce0008033002a007c4a6809100321e2401e8049034d00ce00a801902f6060402781b2804b3a4c00b8bd9055a06ac3b0401f8002006400a8025003e06fc35080330dd21c544ab80b9164232b4056848f0a061584287803b080a014e0a581c504ee0704136403b815a069c08582bc806700540128019004f381453c8c87017205340a987cd0199007e0008015004a130c00c85031c0629d453c8bc518be321c05c8957029a054c3e6810b01a2118406688f113d222f40dc8833088a3efc2d5854f003d008600b802103d1009600c817b0366060400a80250d4206cc08580af057a05ea012c10b0a021094248856914ea29e45e28f0318be321c068907d009a012c2f881591035006600080190066255c00a8027091e00943c3894d084a20645908cad18c62c5c62f8f030a0600ec2b088f10a2220e4527805323164a9403c810480a70004019894d12ae109401280150a06279c0474019800200cc4ab8015004e00943c3894d084a20645908e3b0032000437481b902b6154413b81a904ea016c0e0817301c606dc0904027800200cc4ab8015004e00943c3894d084a20645908cad162e317c7818bc5003206e4281803b01ce0722018c10f0475009e0008019016d00960008019037200cc4a68957084a005401885030216009c01280b9162e2c847818bed18be32b47db88f10076014a012c1b90062042c00a8503084a1c9458b8f0317da317c01288f0804f000437481b90aa2056c01382750242035c1264019800200cc4ab894d002a006405a8c9914f2321c05c80b28033000400a8033129a255c21280190f0e206458b8b2116322fb46568d87013e3814370812f03422044325808f0b6617e434d85e50b5a01b407581868033000400a8033129a140c0608019010e06fc04f849102ed0306000803301822532079c001091e1ba41d380010cf6228446586a681c31e1c4108b21195a143c72240df80021e1c4108b19127a2c846568e3b162e2fb4248869b177a2284a919221064215a442c850f0a2231646b78397165a06a40f2819304561d0c424409980021ba40dc855102b6026202dc48f0d361fe2009c10b09fe003c2af8a7514e629dc6568f03192a319c009805b03ce092477f403d802a147401e40918d8e08f2024c5d109fe) (ReplayFast.packedGroup 6 0x18f430b858d102200d436786f715b62b7c5f68c8711f216b440e85e50f42085a01ac00112aa24ac6df4027821601345178a37192a27ec119824504861a72010c01f001a000c005810b0ba200b437f8adb17da16bc56f8c871e0613443a1858f0042437c05d819880430004064801f8e22002e00080030016007c831814e803f000c013802d00161e24249801f00421bfc56e893d114620cc000894f1dc9009e000801f1292029c01080a9000600840b5801f001600b43c5808d004e173401f8ae515be38ec6318c8711f220743a785d301f611cc3548034807f000c00f8021005a1bdc36786a9000205ac4a4809b006a29142b588cd25f900d600089490afe14dc79e4027800205ac2a0812f10223f8492540218006002c246802d0526262437f81a7104a09f200fc003003e4d8401686ff001602c456f8c870e55007e001800b0a060072005c003000200b40d9801f00424d84030894f004e00d437f8adb15be2b745e288f9127a00343c3868100820bac075826d02de00fc025805317b204cc109804f0466148c294800a80a7000c2ed80350f0e00b413080531142218402d4053800201844a7803505d605e4029404f8006176c01686ff15be23e43c3868115ba24f4572899115b62f14829804f00b611fc71c80f080b7000c3c388a111461d6474a858b1739014e00081b308e6340c199404f8002174c2ed878704c2262c0ff404b80062b7449e802d0916128405f40418006007c010803526c200f60de800c806b0004013894f03660d74678884d0562237a013c00100fa02f2010c0010042007c0d980ab0006147401682931a7a1bfc4c4827d09de13ec56f84770f6613d46c28c8708a2018a010c003003e009c248802d05261bfc5728adf195a321c01080350f0e3a4464480150f6620842e98753131500d6000868a804302bc0d981170105007e001801f004200d49b08425037a02c201ac0030a0614747044021804200940008541002606cc0a08f7717a20ccc0178182804b000440840218006007c01685031d61007e0018009005a1bfc5728cad1932000400184b512aa06cc1a6801f116618dc19986a9015d007e00084b512aa06cc43b8875054a49a41588cf08013004c0d981410725000e0008737000200f400187df004200940fd85f90012010400f802b0216012c01a8405049500d600080090042000c00f80410fbe07ec2fc803d0216012c0c281c501b6048c01a84bc80971e1c318403d8002002400180410fbe00840a590050056012c281803c8097033c02c403d8042007c004802b037e07242478041084a31140278b210a1e4c32012c0010012008437481bf0aa2056c13a80030fbe1afc0fd4021801200ac00180210fc614740208425004a14040258053091e158453a8a791e062fb462f8c8709d2462c008810b007a15eca9b4053801200840258041004a031c015404b8002012a020c00100b5009600180210012023c0d98067005610943c4848f0fc638142818a7514ee2f1462f8a1d11e217c441c8451222e284400b82d12036009448d401786320c5400b82ae804300240158021037e014c02e8041013e29d451d8e0508e6019202ec001001200ac02980210c522c5c04f805b929a0172029c0010012012e0df895300f1008600481a7011d005619094cd0acd0026004805f000200240018015003e12443ef81fb0bf2052c80286e9037200842e884ff13ce15a453a8bc517da317c020907d00790106000894d21a100f608585d1231216c4810859f150e445a010c5b30296072401085c304da05d412680e5205500863c4869b011a179454e8d871c76318c58c80731889007e00080030fbe07ec0dc86b1211100560008009002a1244374815b0372154413a8211003e042c27f856914ea2f14119401f8002002437481b90aa2056c13b80030fbe069c6fe846b2771005600086e9037215440ad827500061f7c4a986c11b55003e01082ac801300040018009001e05a44ad85cd0081003e0008009001e1e24249801522ae29dc50e897f14f2321c6338a731a3e000c370803d0a3a1f9c30c8a9115a616f400f808117b203b409988f6803f124c00f40158002000c00780090dc2124c3ef81a1002a143c02180531475010e09781a7005e2c746fe826d0ed6097c2e4824c802b000c0078009025e124c3c487df22ee29dc6338a1d00a6069c00a804309de13ec18d831905321d5c04b938f00b6012a029c00114f2321c53a86e100061f7c097864b0342027c008894d0795005600080030fbe04bc0d085b309261e240d3804306320b346f78349002a012e1268100808701b40468042804b041c06a401f89a64b02004c00100061f7c004895b03d90026000800f0006124400f87e30a3a476453a8a7314ee3c0c5f68d1f127a00242e8810b09fe462c1bd837f073e012c0128bdb054e0aa445188870d0e1a4c3a04025801e007c004851d23b229d478185d1021613fc1bf8fb7231629dc63384910006114488b8a1102a20092025c1f90335002600086e1003e00f4007804b0002232c004404b80021b8400f803d001e14743a288bd0011010e00080030fbe04fc8024009800206cc13e80af0dc2000c3ef80a500861c2c9af80090be9010e0008bd308d2057a01ec001001e14748ec8a79190e29dc49e8c6714e6347c00187e30fce12443ef87870d36)))) (q (q (ReplayFast.packedGroup 6 0x347c62f8005000e00ec0858049280a00143e685f12312187c274837b004601440234007812e18645908cad00fe020c04d400580222b6c5728cad000e00143768bc500ce042c11980410422143c04a4007802a019c0158007050900560408066802300b4002801100c6019c00a805f00e6008401885d1021601c414480690b12063473f85ae802b1bb4033801500e2021c02c806b00ea024c06d8f94802b009c02b8053011e00d2005c0150015027e063800a800f027c0054005801600140034037800a00da023c005008e002a050c321001502762f7800a80b3001402c409ba0e6002a04cc09d0015000e96c8002812f1874001400180022c3200dc00500350256002828c8127001437a409191ea002a033c00500cd023e00092d6811b0014693408b82c2002a044d0630005021e002824a810b001410c4083a442002a040d13f001501fe8de800a80fb3ae4005407ba2ae002a03cd02d000501de0008ef480eb00046074073800a12e2038c0050d4901be000855080db00140db406b880a002a034c005041d019600280ac80c700140ca4061800224ba02fc0050309017600080aa80b719fc00140578d12000a02ac4ef0015014e33e800280a31b4c001404f8a22002a025c4850015012627f800a808b123c00540438a06002a020c565001500fe2b1800a807b159c00540398a3a002a01ac6fb000500ce280800a8063000c000802d004e022437d402d800a000403388ab00571c4400540118002000c0028067025e009c33d802b032a15443778275010e08442e8802d021608cc37d89f90cc62aac64385af0022030a016c001000a06541ea81c1025e1bbc2a88275030a12e40c493bd041d00ae005800500ce1c4404340278dfe000a011c00101b90066001800100161a5447888ed1072231c5a88b53082a006423c84b6803b380c00540198f020252009c005000220040a680130032115c2a3834707264b2c136400f800200140ca855102b608840d3821f006209da006c005030a06540ad81810241002e01580058002003ca1b8003001a001401687890332003c00680a9011a00040018005001a124c00586ef001e05942a1814b04ee06a40168c84800b000c000800f0412002c4aa800502ca008c2a1802d05b61aea007c00f0a0613fc00e801f8002252c0a7401d8006000400e802d0dfe2b7c6438ae5195a003c27d84ef09fe002c377800d091a009c2a888110086390200ec0030002002c377800d091a00b40078503129233ac2878308801f000c00e800d8002002c00681650a86068c019801f001d00ce0008056803f000c005800d02ca0184212803c801f25646d2400d800600b40068491003e003c001800109fe140c27784fb0dfe2b9456f8cad190e3794013c73f078648846b780510c65007e00f84ff001d007e00081810016056c2a880491022471c6fe826d174e2e6c393400f800647ac006c00d09fe0084006801f001d00860008032803f000c085802d0ba21aec69e86ff073a41ba006c0010016052c377800f0366003400f850309de13ec0108003005a1bfc56f8c870e7e009c0698cea804f1cfc23b84f50196361200fc003001e06cc006800b029600b469e86ff0a22145c5728adf195a321c2b4873f08e6120c27a8d850c6643840578333023e0acc00f826c8043000405789490366072408f826d022a058c2a7801f177e03e446688fa803f02bc0d98283066201a4383400f8002000c005802d0aa2056c0c0881101ee0034102810b09fe174419a906f0dfd00360008f2e8017000c006800b20c6000469f400b800600349b0817b001602bc01481fd05260482005c0010006003c369800b001a4d8405585010f9a007c8168e0915b6144c28c8c5f1fe9003e0008003001600349b080ab0a021f34607817b003e124401686f900722b6c572850f0a3a096c7818c5f1c7608142f888f1066a20e4a668a0d0042003c1be40218216002a00fc00111560036001800b005a007c01080030ba206640de878900190086001803f0016008400f85d1005a042c0358bfd004e1bdc5728adf1c76321c40e804106720cec3b2860901de2602013c0030016008401f85d102162ff400f806b006a1b4c013881d162e2c845e28f0317da38ec4d085af0b5a011402580750c4e084c22085290249012e00186d30016042c0168981285a064c32940458006002c06886d302162ff438e871b067617ac2528379009608fc180804e804f000c00086d30016008401f85d102162ff400f806b006a1dcc3bf80270e3e1d945338aa5150e2cbc43780530b5e16b42ff8339008a3c444fc8d6f17f62152029c00b155e2aac4fe82ef01a235ba013c00300421dfc3b986d3001600fc2e8810b17fa007c0358035005a0cec013850500822abc2d785ad0bd6014c025808100ea0c4466b8c1305ee3612029c00300160cec369810b13ba27845e28f0314820de42528303047e013e12283aa8097000c369802d1fee26045278a930ca616ec2cb805517b10106001800b02162ff40168e3b147226841bc8303061a0c3c1d681331d2500fe000800b0ba2042c01f8adb17da16b42fc812f10224a5201fc4e3000500d6010803500061e2c046802d001632a400f85d10216329c035861717fa20742c58a4f163e31cc9ee8ab8806b000c0008021011a1e2c005801f0ba200b409885410216) (ReplayFast.packedGroup 3 0x1e4097815300ca047c012801480272b946568adb18be2f14008800702a6009409780050092042ca02801d046e017c0c380770f9a11840488013002b06947e8812301b6036432580610409004e3e68add127a2b6c62f8bed0eba16b404687a50031004600380130112029a003c0050072001c5728adf195a321c0088083008200f4025805507410046002800715ca32b403d8adf190e004402f8039003e010c01f8473235d004603d809900fa020c019809d00b9001e0028079000e004404b8619164232b403f8083011500460a68037011234aa003c005000e004404f805c8023042c024808114ea3c0c0268bc514e6)) (q (ReplayFast.packedGroup 2 0x1540204007800e000403180850dda052c03a864b000a01e402c80db0052048a003c001000a2b946568adb00c60214024801d00360172000c005000e0094008800100f201940158100800300ac56f8c8715ca00243c482a1104620842e980010eae01146568c630142002c50680168023001c00280110026) (q (ReplayFast.packedGroup 1 0x8cc5e28a75003a0032003c06f004a1bb40d3800f005e01b2001c007000200140048027006a000c02d808e80132b9456f8cad190e028404183a1009e) (ReplayFast.packedGroup 0 0x4001800700c6052c376806f04ea084400280490216))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700027 : (runProg 6 (evenMask 217) (s700027,get4 s700027 0) p700027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1460 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  intro h14 h16 h24 h39 h40 h46 h64 h94 h104 h109 h116 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u25 := Z1254
  have u89 := Z1255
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
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2822,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z610,Z3463,Z610,Z610⟩,Z1247,(R u109 (R u103 Z1899 103) 109)⟩,⟨⟨Z155,(R (R Z3051 u107 107) u121 121),Z155,Z155⟩,⟨Z811,Z3632,Z811,Z811⟩,Z1405,Z2230⟩,⟨⟨(R u14 Z262 14),(R (R Z3209 u94 94) u118 118),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z992,Z3799,Z992,Z992⟩,Z1515,Z2467⟩,⟨⟨Z400,Z3319,Z400,Z400⟩,⟨Z1122,Z3907,Z1122,Z1122⟩,(R Z1655 u94 94),Z2642⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z2865 u24 24) u40 40) u64 64),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u109 Z660 109),Z3514,(R u109 Z660 109),(R u109 Z660 109)⟩,(R u25 Z1289 25),Z1955⟩,⟨⟨Z179,(R Z3077 u64 64),Z179,Z179⟩,⟨Z897,Z3665,Z897,Z897⟩,Z1428,Z2267⟩,⟨⟨(R Z297 u78 78),(R Z3235 u64 64),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1020,Z3832,Z1020,Z1020⟩,Z1563,(R u113 Z2506 113)⟩,⟨⟨Z499,Z3339,Z499,Z499⟩,Z1165,(R Z1737 u33 33),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2965,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z738,Z3540,Z738,Z738⟩,(R u89 Z1324 89),(R u103 Z2021 103)⟩,⟨⟨(R u1 Z195 1),Z3109,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z928,Z3716,Z928,Z928⟩,Z1444,(R u109 (R u105 Z2321 105) 109)⟩,⟨⟨(R u103 Z330 103),Z3260,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1065 u17 17),Z3861,(R Z1065 u17 17),(R Z1065 u17 17)⟩,Z1588,(R u113 Z2556 113)⟩,⟨⟨Z543,Z3395,Z543,Z543⟩,Z1186,(R u103 Z1797 103),Z2743⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3007,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z761,Z3582,Z761,Z761⟩,(R u89 Z1370 89),(R Z2143 u46 46)⟩,⟨⟨(R u65 Z233 65),Z3165,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z960 u17 17),Z3762,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u89 Z1485 89),(R u109 Z2411 109)⟩,⟨⟨Z354,Z3303,Z354,Z354⟩,⟨(R Z1094 u81 81),Z3878,(R Z1094 u81 81),(R Z1094 u81 81)⟩,(R (R Z1628 u24 24) u64 64),(R u113 Z2612 113)⟩,⟨⟨(R Z586 u16 16),Z3436,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1231,(R Z1841 u40 40),Z2789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u103 Z2829 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z614,Z3488,Z614,Z614⟩,Z1251,(R u109 Z1906 109)⟩,⟨⟨Z159,Z3056,Z159,Z159⟩,⟨Z821,Z3641,Z821,Z821⟩,Z1409,Z2234⟩,⟨⟨Z266,Z3223,Z266,Z266⟩,⟨Z999,Z3813,Z999,Z999⟩,(R u14 Z1519 14),Z2477⟩,⟨⟨(R Z404 u104 104),Z3323,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1142 u94 94),Z3914,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1712,Z2646⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z2888 u116 116) u118 118),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u14 Z679 14),Z3522,(R u14 Z679 14),(R u14 Z679 14)⟩,(R u25 Z1293 25),(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z183,Z3088,Z183,Z183⟩,⟨Z902,Z3672,Z902,Z902⟩,Z1432,(R (R Z2271 u106 106) u107 107)⟩,⟨⟨Z302,Z3243,Z302,Z302⟩,⟨Z1036,Z3847,Z1036,Z1036⟩,Z1570,Z2522⟩,⟨⟨Z512,Z3347,Z512,Z512⟩,(R Z1169 u24 24),Z1757,(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2971 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z742,Z3555,Z742,Z742⟩,(R u25 Z1343 25),(R (R u103 Z2026 103) u104 104)⟩,⟨⟨(R u1 Z206 1),Z3133,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z933 u81 81),Z3726,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u25 Z1448 25),(R u109 Z2363 109)⟩,⟨⟨Z334,Z3291,Z334,Z334⟩,⟨Z1071,Z3865,Z1071,Z1071⟩,Z1595,Z2575⟩,⟨⟨(R (R Z564 u73 73) u107 107),Z3413,(R (R Z564 u73 73) u107 107),(R (R Z564 u73 73) u107 107)⟩,Z1191,(R (R Z1815 u97 97) u107 107),Z2747⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3017,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z767,Z3598,Z767,Z767⟩,(R u89 Z1380 89),(R u41 Z2174 41)⟩,⟨⟨Z244,(R Z3180 u64 64),Z244,Z244⟩,⟨Z969,Z3767,Z969,Z969⟩,(R u89 Z1492 89),Z2418⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3307,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1103,Z3882,Z1103,Z1103⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u113 Z2616 113)⟩,⟨⟨(R Z591 u16 16),Z3443,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1235,Z1846,Z2796⟩⟩⟩,⟨⟨⟨⟨Z35,(R u103 Z2833 103),Z35,Z35⟩,⟨Z618,Z3496,Z618,Z618⟩,(R u25 Z1257 25),Z1924⟩,⟨⟨Z165,Z3066,Z165,Z165⟩,⟨(R Z825 u78 78),Z3649,(R Z825 u78 78),(R Z825 u78 78)⟩,Z1413,Z2238⟩,⟨⟨Z277,Z3227,Z277,Z277⟩,⟨Z1009,Z3823,Z1009,Z1009⟩,Z1555,Z2484⟩,⟨⟨(R u14 Z471 14),Z3327,(R u14 Z471 14),(R u14 Z471 14)⟩,(R (R Z1146 u94 94) u118 118),Z1726,Z2651⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z2892 u104 104) u116 116) u118 118),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u14 Z694 14) u16 16) u46 46),Z3528,(R (R (R u14 Z694 14) u16 16) u46 46),(R (R (R u14 Z694 14) u16 16) u46 46)⟩,(R u25 Z1297 25),(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z187,(R Z3099 u116 116),Z187,Z187⟩,⟨Z920,Z3697,Z920,Z920⟩,Z1436,(R u109 (R u105 Z2307 105) 109)⟩,⟨⟨Z308,Z3248,Z308,Z308⟩,⟨(R Z1040 u116 116),Z3853,(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1579,(R u49 Z2526 49)⟩,⟨⟨Z520,Z3373,Z520,Z520⟩,(R Z1173 u24 24),(R (R Z1763 u97 97) u106 106),(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2990,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z746 u16 16),Z3561,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u25 Z1353 25),(R u41 Z2085 41)⟩,⟨⟨(R u1 Z213 1),Z3140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z942,Z3754,Z942,Z942⟩,(R u25 Z1458 25),Z2388⟩,⟨⟨(R u103 Z341 103),Z3295,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1078,Z3869,Z1078,Z1078⟩,Z1599,(R u49 Z2579 49)⟩,⟨⟨Z569,Z3420,Z569,Z569⟩,Z1196,Z1826,Z2751⟩⟩,⟨⟨⟨Z147,(R Z3023 u57 57),Z147,Z147⟩,⟨Z772,Z3613,Z772,Z772⟩,Z1392,(R u41 Z2183 41)⟩,⟨⟨Z251,(R (R Z3184 u46 46) u64 64),Z251,Z251⟩,⟨Z979,Z3774,Z979,Z979⟩,Z1504,(R u103 Z2428 103)⟩,⟨⟨Z382,Z3311,Z382,Z382⟩,⟨Z1113,Z3886,Z1113,Z1113⟩,Z1641,Z2634⟩,⟨⟨Z599,Z3449,Z599,Z599⟩,Z1239,(R (R Z1867 u104 104) u116 116),(R Z2813 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z2861 u40 40) u64 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z632,Z3506,Z632,Z632⟩,(R u89 Z1273 89),(R Z1947 u40 40)⟩,⟨⟨Z175,(R Z3073 u64 64),Z175,Z175⟩,⟨Z883,Z3656,Z883,Z883⟩,Z1418,Z2242⟩,⟨⟨Z289,Z3231,Z289,Z289⟩,⟨(R Z1014 u24 24),Z3828,(R Z1014 u24 24),(R Z1014 u24 24)⟩,Z1559,(R u49 Z2490 49)⟩,⟨⟨(R u14 Z476 14),Z3332,(R u14 Z476 14),(R u14 Z476 14)⟩,Z1160,Z1731,(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2959,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z724,Z3534,Z724,Z724⟩,(R u89 Z1317 89),(R u103 Z2017 103)⟩,⟨⟨Z191,(R Z3103 u116 116),Z191,Z191⟩,⟨Z924,Z3704,Z924,Z924⟩,Z1440,(R u109 (R u105 Z2314 105) 109)⟩,⟨⟨(R Z323 u39 39),Z3255,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1045,Z3857,Z1045,Z1045⟩,Z1584,(R u49 Z2530 49)⟩,⟨⟨Z530,Z3388,Z530,Z530⟩,Z1181,Z1775,Z2736⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2999,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z752,Z3577,Z752,Z752⟩,(R u25 Z1357 25),(R u41 Z2121 41)⟩,⟨⟨(R u65 Z226 65),(R u109 Z3147 109),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z946,Z3758,Z946,Z946⟩,(R u25 Z1465 25),(R (R Z2403 u39 39) u45 45)⟩,⟨⟨(R u103 Z345 103),Z3299,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1089 u81 81),Z3874,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1605,(R u49 Z2589 49)⟩,⟨⟨Z579,Z3428,Z579,Z579⟩,Z1200,Z1834,Z2755⟩⟩,⟨⟨⟨Z151,Z3034,Z151,Z151⟩,⟨Z776,Z3617,Z776,Z776⟩,Z1401,Z2195⟩,⟨⟨(R u14 Z258 14),(R Z3205 u118 118),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z986 u81 81),Z3784,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1511,(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨⟨Z390,Z3315,Z390,Z390⟩,⟨(R Z1118 u24 24),Z3901,(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1651,Z2638⟩,⟨⟨Z604,Z3455,Z604,Z604⟩,Z1243,Z1871,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u103 Z2823 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z611,Z3464,Z611,Z611⟩,Z1248,(R u103 Z1900 103)⟩,⟨⟨Z156,Z3052,Z156,Z156⟩,⟨Z812,Z3635,Z812,Z812⟩,Z1406,Z2231⟩,⟨⟨Z263,(R (R Z3210 u94 94) u118 118),Z263,Z263⟩,⟨Z993,Z3803,Z993,Z993⟩,(R u14 Z1516 14),Z2471⟩,⟨⟨(R Z401 u104 104),Z3320,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1124,Z3908,Z1124,Z1124⟩,(R Z1656 u94 94),Z2643⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z2866 u24 24) u40 40) u64 64),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u109 Z664 109),Z3515,(R u109 Z664 109),(R u109 Z664 109)⟩,(R u25 Z1290 25),Z1957⟩,⟨⟨Z180,(R Z3078 u64 64),Z180,Z180⟩,⟨Z898,Z3666,Z898,Z898⟩,Z1429,Z2268⟩,⟨⟨(R Z298 u78 78),(R Z3236 u64 64),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1021,Z3842,Z1021,Z1021⟩,Z1567,(R u113 Z2507 113)⟩,⟨⟨(R (R (R Z507 u73 73) u78 78) u106 106),Z3340,(R (R (R Z507 u73 73) u78 78) u106 106),(R (R (R Z507 u73 73) u78 78) u106 106)⟩,Z1166,Z1750,(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2968 u57 57),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z739,Z3542,Z739,Z739⟩,(R Z1340 u94 94),(R u103 Z2022 103)⟩,⟨⟨(R u1 Z199 1),Z3114,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z929,Z3722,Z929,Z929⟩,Z1445,(R u109 Z2326 109)⟩,⟨⟨Z331,Z3261,Z331,Z331⟩,⟨(R Z1067 u17 17),Z3862,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1589,(R u113 Z2557 113)⟩,⟨⟨Z544,Z3397,Z544,Z544⟩,Z1187,(R u103 Z1798 103),Z2744⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3008,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z762,Z3585,Z762,Z762⟩,(R u89 Z1371 89),(R u41 Z2171 41)⟩,⟨⟨(R u65 Z237 65),Z3167,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z962 u17 17),Z3763,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u89 Z1486 89),(R u109 Z2412 109)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3304,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1095,Z3879,Z1095,Z1095⟩,(R (R Z1629 u16 16) u64 64),(R u113 Z2613 113)⟩,⟨⟨(R Z587 u16 16),Z3437,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1232,Z1842,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u103 Z2830 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z615,Z3491,Z615,Z615⟩,Z1252,(R u109 (R u103 Z1911 103) 109)⟩,⟨⟨Z160,Z3060,Z160,Z160⟩,⟨Z822,Z3644,Z822,Z822⟩,Z1410,Z2235⟩,⟨⟨(R u14 Z267 14),Z3224,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1003,Z3816,Z1003,Z1003⟩,(R u14 Z1520 14),Z2480⟩,⟨⟨(R Z405 u104 104),Z3324,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1143 u94 94) u118 118),Z3915,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,Z1723,Z2647⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z2889 u104 104) u116 116) u118 118),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u14 Z688 14),Z3524,(R u14 Z688 14),(R u14 Z688 14)⟩,(R u25 Z1294 25),(R Z1972 u104 104)⟩,⟨⟨Z184,Z3090,Z184,Z184⟩,⟨(R Z905 u17 17),Z3675,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1433,(R (R Z2272 u106 106) u107 107)⟩,⟨⟨Z303,Z3244,Z303,Z303⟩,⟨(R Z1037 u116 116),Z3848,(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1571,(R u49 Z2523 49)⟩,⟨⟨Z517,Z3351,Z517,Z517⟩,(R Z1170 u24 24),(R (R Z1759 u97 97) u106 106),Z2705⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2983,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z743,Z3557,Z743,Z743⟩,(R u25 Z1344 25),(R (R u103 Z2027 103) u104 104)⟩,⟨⟨(R u1 Z207 1),(R u109 Z3134 109),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z934 u81 81),Z3730,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u25 Z1452 25),Z2369⟩,⟨⟨(R u103 Z335 103),Z3292,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1072,Z3866,Z1072,Z1072⟩,Z1596,(R u49 Z2576 49)⟩,⟨⟨Z565,Z3415,Z565,Z565⟩,Z1192,Z1818,Z2748⟩⟩,⟨⟨⟨Z139,Z3018,Z139,Z139⟩,⟨Z768,Z3601,Z768,Z768⟩,(R u89 Z1381 89),Z2177⟩,⟨⟨Z247,(R (R Z3181 u46 46) u64 64),Z247,Z247⟩,⟨Z970,Z3769,Z970,Z970⟩,(R Z1497 u94 94),(R u109 (R u103 Z2422 103) 109)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3308,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1104,Z3883,Z1104,Z1104⟩,Z1638,(R u113 Z2617 113)⟩,⟨⟨Z593,Z3445,Z593,Z593⟩,Z1236,Z1848,Z2802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2835,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u14 Z620 14),Z3500,(R u14 Z620 14),(R u14 Z620 14)⟩,(R u25 Z1261 25),Z1943⟩,⟨⟨Z172,Z3067,Z172,Z172⟩,⟨(R Z826 u78 78),Z3651,(R Z826 u78 78),(R Z826 u78 78)⟩,Z1414,Z2239⟩,⟨⟨Z283,Z3228,Z283,Z283⟩,⟨(R Z1010 u24 24),Z3824,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z1556,(R Z2485 u104 104)⟩,⟨⟨(R u14 Z472 14),Z3328,(R u14 Z472 14),(R u14 Z472 14)⟩,(R (R Z1147 u94 94) u118 118),Z1727,Z2652⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2946,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u14 Z695 14) u16 16) u46 46),Z3530,(R (R (R u14 Z695 14) u16 16) u46 46),(R (R (R u14 Z695 14) u16 16) u46 46)⟩,(R u25 Z1298 25),(R u103 Z2014 103)⟩,⟨⟨Z188,(R Z3100 u116 116),Z188,Z188⟩,⟨Z921,Z3699,Z921,Z921⟩,Z1437,(R u109 (R u105 Z2308 105) 109)⟩,⟨⟨Z314,Z3250,Z314,Z314⟩,⟨(R Z1041 u116 116),Z3854,(R Z1041 u116 116),(R Z1041 u116 116)⟩,Z1581,(R u49 Z2527 49)⟩,⟨⟨Z521,Z3375,Z521,Z521⟩,Z1174,Z1765,(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z2995 u106 106) u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z747 u16 16),Z3570,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u25 Z1354 25),(R (R (R u41 (R (R Z2100 u9 9) u33 33) 41) u45 45) u57 57)⟩,⟨⟨Z218,(R u109 Z3141 109),Z218,Z218⟩,⟨Z943,Z3755,Z943,Z943⟩,(R u25 Z1459 25),Z2389⟩,⟨⟨(R u103 Z342 103),Z3296,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1082,Z3870,Z1082,Z1082⟩,Z1600,(R u49 Z2586 49)⟩,⟨⟨Z573,Z3422,Z573,Z573⟩,Z1197,Z1828,Z2752⟩⟩,⟨⟨⟨Z148,(R Z3025 u57 57),Z148,Z148⟩,⟨Z773,Z3614,Z773,Z773⟩,Z1394,(R u41 Z2184 41)⟩,⟨⟨(R u14 Z255 14),Z3185,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z980,Z3776,Z980,Z980⟩,(R u14 Z1508 14),Z2435⟩,⟨⟨Z384,Z3312,Z384,Z384⟩,⟨Z1114,Z3893,Z1114,Z1114⟩,Z1642,Z2635⟩,⟨⟨Z600,Z3451,Z600,Z600⟩,Z1240,(R Z1868 u116 116),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z2862 u24 24) u64 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z644 u9 9) u45 45),Z3509,(R (R Z644 u9 9) u45 45),(R (R Z644 u9 9) u45 45)⟩,(R u89 Z1277 89),(R (R Z1948 u40 40) u46 46)⟩,⟨⟨Z176,(R Z3074 u64 64),Z176,Z176⟩,⟨Z894,Z3658,Z894,Z894⟩,Z1425,Z2243⟩,⟨⟨Z292,(R Z3232 u64 64),Z292,Z292⟩,⟨(R Z1015 u24 24),Z3829,(R Z1015 u24 24),(R Z1015 u24 24)⟩,Z1560,(R u49 Z2491 49)⟩,⟨⟨(R u14 Z477 14),Z3333,(R u14 Z477 14),(R u14 Z477 14)⟩,Z1162,Z1732,(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2960,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z735,Z3536,Z735,Z735⟩,(R u89 Z1318 89),(R u103 Z2018 103)⟩,⟨⟨Z192,(R Z3104 u116 116),Z192,Z192⟩,⟨Z925,Z3706,Z925,Z925⟩,Z1441,(R u109 (R u105 Z2315 105) 109)⟩,⟨⟨(R Z326 u39 39),Z3256,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1046,Z3858,Z1046,Z1046⟩,Z1585,(R u49 Z2531 49)⟩,⟨⟨Z531,Z3392,Z531,Z531⟩,Z1182,(R (R Z1786 u33 33) u39 39),Z2737⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3004,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z757,Z3578,Z757,Z757⟩,Z1366,(R u41 Z2125 41)⟩,⟨⟨(R u65 Z227 65),(R Z3153 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z953,Z3759,Z953,Z953⟩,(R u25 Z1466 25),(R (R Z2404 u39 39) u45 45)⟩,⟨⟨(R u103 Z346 103),Z3300,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1090 u81 81),Z3875,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1606,(R u49 Z2590 49)⟩,⟨⟨Z580,Z3430,Z580,Z580⟩,Z1228,Z1838,Z2757⟩⟩,⟨⟨⟨Z152,(R (R Z3046 u107 107) u121 121),Z152,Z152⟩,⟨Z808,Z3618,Z808,Z808⟩,Z1402,Z2223⟩,⟨⟨Z259,(R (R Z3206 u94 94) u118 118),Z259,Z259⟩,⟨(R Z988 u81 81),Z3787,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u14 Z1512 14),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z391,Z3316,Z391,Z391⟩,⟨(R Z1119 u24 24),Z3902,(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1652,Z2639⟩,⟨⟨Z607,Z3456,Z607,Z607⟩,Z1244,Z1881,(R u103 Z2819 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u103 Z2827 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z612,Z3465,Z612,Z612⟩,Z1249,(R u103 Z1901 103)⟩,⟨⟨Z157,Z3054,Z157,Z157⟩,⟨Z813,Z3637,Z813,Z813⟩,Z1407,Z2232⟩,⟨⟨(R u14 Z264 14),Z3211,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z997,Z3806,Z997,Z997⟩,(R u14 Z1517 14),Z2473⟩,⟨⟨(R Z402 u104 104),Z3321,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1127,Z3910,Z1127,Z1127⟩,Z1657,Z2644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2875,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u14 Z676 14),Z3517,(R u14 Z676 14),(R u14 Z676 14)⟩,(R u25 Z1291 25),Z1959⟩,⟨⟨Z181,Z3081,Z181,Z181⟩,⟨Z899,Z3668,Z899,Z899⟩,Z1430,Z2269⟩,⟨⟨(R Z299 u78 78),Z3237,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1023,Z3843,Z1023,Z1023⟩,Z1568,(R u113 Z2511 113)⟩,⟨⟨(R (R (R Z508 u73 73) u78 78) u106 106),Z3341,(R (R (R Z508 u73 73) u78 78) u106 106),(R (R (R Z508 u73 73) u78 78) u106 106)⟩,Z1167,Z1751,(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2969 u57 57),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z740,Z3543,Z740,Z740⟩,Z1341,(R (R u103 Z2024 103) u104 104)⟩,⟨⟨(R u1 Z200 1),(R (R Z3130 u45 45) u57 57),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z930 u81 81),Z3724,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1446,(R u109 Z2357 109)⟩,⟨⟨Z332,Z3262,Z332,Z332⟩,⟨(R Z1068 u17 17),Z3863,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1593,(R u113 Z2558 113)⟩,⟨⟨Z555,Z3399,Z555,Z555⟩,Z1189,Z1801,Z2745⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3009,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z763,Z3591,Z763,Z763⟩,(R u89 Z1378 89),(R u41 Z2172 41)⟩,⟨⟨(R u65 Z238 65),Z3176,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z967,Z3764,Z967,Z967⟩,(R u89 Z1490 89),(R u103 Z2416 103)⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3305,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1101,Z3880,Z1101,Z1101⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2614 113)⟩,⟨⟨(R Z588 u16 16),Z3439,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1233,(R Z1843 u40 40),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2831,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z616,Z3493,Z616,Z616⟩,Z1253,(R u109 (R u103 Z1912 103) 109)⟩,⟨⟨Z161,Z3061,Z161,Z161⟩,⟨Z823,Z3645,Z823,Z823⟩,Z1411,Z2236⟩,⟨⟨Z270,Z3225,Z270,Z270⟩,⟨Z1004,Z3821,Z1004,Z1004⟩,Z1522,(R Z2482 u104 104)⟩,⟨⟨Z459,Z3325,Z459,Z459⟩,⟨(R Z1144 u118 118),Z3916,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1724,Z2648⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z2890 u104 104) u118 118),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u14 Z692 14) u16 16),Z3525,(R (R u14 Z692 14) u16 16),(R (R u14 Z692 14) u16 16)⟩,(R u25 Z1295 25),(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z185,Z3094,Z185,Z185⟩,⟨(R Z907 u17 17),Z3677,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1434,(R (R Z2273 u106 106) u107 107)⟩,⟨⟨Z305,Z3245,Z305,Z305⟩,⟨(R Z1038 u116 116),Z3849,(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1572,(R u49 Z2524 49)⟩,⟨⟨Z518,Z3352,Z518,Z518⟩,(R Z1171 u24 24),(R (R Z1760 u97 97) u106 106),(R u113 Z2718 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2985,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z744,Z3559,Z744,Z744⟩,(R u25 Z1345 25),(R (R u103 Z2028 103) u104 104)⟩,⟨⟨(R u1 Z211 1),Z3135,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z936,Z3752,Z936,Z936⟩,(R u25 Z1453 25),(R (R Z2381 u78 78) u106 106)⟩,⟨⟨(R u103 Z336 103),Z3293,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1076,Z3867,Z1076,Z1076⟩,Z1597,(R u49 Z2577 49)⟩,⟨⟨Z567,Z3417,Z567,Z567⟩,Z1193,Z1820,Z2749⟩⟩,⟨⟨⟨Z141,Z3019,Z141,Z141⟩,⟨Z769,Z3608,Z769,Z769⟩,(R u89 Z1382 89),(R u41 Z2181 41)⟩,⟨⟨(R u14 Z249 14),(R (R Z3182 u46 46) u64 64),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z971,Z3771,Z971,Z971⟩,Z1502,(R u109 (R u103 Z2423 103) 109)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3309,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1105,Z3884,Z1105,Z1105⟩,Z1639,(R Z2626 u116 116)⟩,⟨⟨Z594,Z3446,Z594,Z594⟩,Z1237,Z1853,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u14 Z621 14),Z3503,(R u14 Z621 14),(R u14 Z621 14)⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R Z1945 u40 40) u46 46)⟩,⟨⟨Z173,Z3068,Z173,Z173⟩,⟨(R Z827 u78 78),Z3653,(R Z827 u78 78),(R Z827 u78 78)⟩,Z1416,Z2240⟩,⟨⟨Z285,Z3229,Z285,Z285⟩,⟨(R Z1011 u24 24),Z3826,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z1557,(R Z2486 u104 104)⟩,⟨⟨Z474,Z3330,Z474,Z474⟩,Z1148,Z1729,Z2681⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2957,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u14 Z696 14) u46 46),Z3531,(R (R u14 Z696 14) u46 46),(R (R u14 Z696 14) u46 46)⟩,Z1314,(R u103 Z2015 103)⟩,⟨⟨Z189,Z3101,Z189,Z189⟩,⟨Z922,Z3701,Z922,Z922⟩,Z1438,(R u109 (R u105 Z2309 105) 109)⟩,⟨⟨Z317,Z3251,Z317,Z317⟩,⟨Z1042,Z3855,Z1042,Z1042⟩,Z1582,(R u49 Z2528 49)⟩,⟨⟨Z522,Z3384,Z522,Z522⟩,Z1177,Z1773,(R u113 Z2726 113)⟩⟩,⟨⟨⟨Z113,(R (R Z2996 u106 106) u121 121),Z113,Z113⟩,⟨(R Z748 u16 16),Z3572,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u25 Z1355 25),(R u41 Z2119 41)⟩,⟨⟨(R u65 Z221 65),(R u109 Z3145 109),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z944,Z3756,Z944,Z944⟩,(R u25 Z1460 25),Z2392⟩,⟨⟨Z343,Z3297,Z343,Z343⟩,⟨Z1083,Z3871,Z1083,Z1083⟩,Z1601,(R u49 Z2587 49)⟩,⟨⟨Z574,Z3424,Z574,Z574⟩,Z1198,Z1832,Z2753⟩⟩,⟨⟨⟨Z149,Z3030,Z149,Z149⟩,⟨Z774,Z3615,Z774,Z774⟩,Z1399,(R u41 Z2185 41)⟩,⟨⟨(R u14 Z256 14),Z3190,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z981,Z3778,Z981,Z981⟩,Z1509,(R (R (R Z2456 u40 40) u46 46) u64 64)⟩,⟨⟨Z385,Z3313,Z385,Z385⟩,⟨(R Z1116 u24 24),Z3896,(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1649,Z2636⟩,⟨⟨Z601,Z3452,Z601,Z601⟩,Z1241,(R (R Z1869 u104 104) u116 116),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z2863 u24 24) u40 40),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z658,Z3510,Z658,Z658⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R Z1949 u46 46)⟩,⟨⟨Z177,(R Z3075 u64 64),Z177,Z177⟩,⟨Z895,Z3660,Z895,Z895⟩,Z1426,Z2247⟩,⟨⟨(R Z294 u78 78),(R Z3233 u64 64),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1017,Z3830,Z1017,Z1017⟩,Z1561,(R u49 Z2495 49)⟩,⟨⟨(R u14 Z478 14),Z3335,(R u14 Z478 14),(R u14 Z478 14)⟩,Z1163,(R Z1733 u33 33),(R u49 Z2688 49)⟩⟩,⟨⟨⟨Z87,Z2962,Z87,Z87⟩,⟨Z736,Z3538,Z736,Z736⟩,(R u89 Z1322 89),(R u103 Z2019 103)⟩,⟨⟨Z193,Z3105,Z193,Z193⟩,⟨Z926,Z3708,Z926,Z926⟩,Z1442,(R u109 (R u105 Z2319 105) 109)⟩,⟨⟨Z328,Z3258,Z328,Z328⟩,⟨Z1056,Z3859,Z1056,Z1056⟩,Z1586,(R u49 Z2532 49)⟩,⟨⟨(R Z536 u9 9),Z3393,(R Z536 u9 9),(R Z536 u9 9)⟩,Z1183,(R (R Z1788 u33 33) u39 39),Z2738⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3005,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z758,Z3579,Z758,Z758⟩,(R u89 Z1368 89),(R u41 Z2126 41)⟩,⟨⟨(R u65 Z231 65),Z3158,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z954,Z3760,Z954,Z954⟩,Z1471,(R (R Z2408 u39 39) u45 45)⟩,⟨⟨Z347,Z3301,Z347,Z347⟩,⟨(R Z1091 u81 81),Z3876,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1607,(R u49 Z2591 49)⟩,⟨⟨Z581,Z3433,Z581,Z581⟩,Z1229,(R Z1839 u40 40),Z2759⟩⟩,⟨⟨⟨Z153,(R (R Z3048 u107 107) u121 121),Z153,Z153⟩,⟨Z809,Z3619,Z809,Z809⟩,Z1403,Z2228⟩,⟨⟨Z260,(R Z3207 u94 94),Z260,Z260⟩,⟨Z989,Z3793,Z989,Z989⟩,Z1513,(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨Z393,Z3317,Z393,Z393⟩,⟨Z1120,Z3903,Z1120,Z1120⟩,(R Z1653 u94 94),Z2640⟩,⟨⟨Z608,Z3458,Z608,Z608⟩,Z1245,(R (R (R Z1893 u33 33) u39 39) u45 45),Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2828,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z613,Z3467,Z613,Z613⟩,Z1250,(R u109 Z1905 109)⟩,⟨⟨Z158,Z3055,Z158,Z158⟩,⟨Z820,Z3639,Z820,Z820⟩,Z1408,Z2233⟩,⟨⟨(R u14 Z265 14),Z3222,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z998,Z3810,Z998,Z998⟩,Z1518,Z2474⟩,⟨⟨(R Z403 u104 104),Z3322,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1133,Z3911,Z1133,Z1133⟩,(R Z1658 u94 94),Z2645⟩⟩,⟨⟨⟨Z61,(R (R (R Z2887 u104 104) u116 116) u118 118),Z61,Z61⟩,⟨(R u14 Z677 14),Z3521,(R u14 Z677 14),(R u14 Z677 14)⟩,(R u25 Z1292 25),Z1968⟩,⟨⟨Z182,Z3082,Z182,Z182⟩,⟨Z901,Z3670,Z901,Z901⟩,Z1431,(R (R Z2270 u106 106) u107 107)⟩,⟨⟨Z300,Z3240,Z300,Z300⟩,⟨Z1032,Z3845,Z1032,Z1032⟩,Z1569,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R (R (R Z510 u73 73) u78 78) u106 106),Z3343,(R (R (R Z510 u73 73) u78 78) u106 106),(R (R (R Z510 u73 73) u78 78) u106 106)⟩,Z1168,Z1754,(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z2970 u57 57),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z741,Z3553,Z741,Z741⟩,(R u25 Z1342 25),(R (R u103 Z2025 103) u104 104)⟩,⟨⟨(R u1 Z205 1),(R (R Z3131 u45 45) u57 57),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R Z932 u81 81),Z3725,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1447,(R u109 Z2358 109)⟩,⟨⟨(R u103 Z333 103),Z3263,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1070,Z3864,Z1070,Z1070⟩,Z1594,(R (R Z2574 u116 116) u118 118)⟩,⟨⟨(R (R Z562 u73 73) u107 107),Z3412,(R (R Z562 u73 73) u107 107),(R (R Z562 u73 73) u107 107)⟩,Z1190,(R u103 Z1810 103),Z2746⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3016,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z764,Z3595,Z764,Z764⟩,(R u89 Z1379 89),(R u41 Z2173 41)⟩,⟨⟨(R u65 Z239 65),(R (R Z3179 u46 46) u64 64),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z968,Z3765,Z968,Z968⟩,(R u89 Z1491 89),(R u103 Z2417 103)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3306,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1102,Z3881,Z1102,Z1102⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R u113 Z2615 113)⟩,⟨⟨(R Z590 u16 16),Z3441,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1234,(R Z1844 u40 40),Z2794⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R u103 Z2832 103),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z617,Z3495,Z617,Z617⟩,(R u25 Z1256 25),(R u103 Z1913 103)⟩,⟨⟨Z163,Z3062,Z163,Z163⟩,⟨(R Z824 u78 78),Z3647,(R Z824 u78 78),(R Z824 u78 78)⟩,Z1412,Z2237⟩,⟨⟨Z276,Z3226,Z276,Z276⟩,⟨Z1005,Z3822,Z1005,Z1005⟩,Z1553,(R Z2483 u104 104)⟩,⟨⟨(R u14 Z470 14),Z3326,(R u14 Z470 14),(R u14 Z470 14)⟩,(R (R Z1145 u94 94) u118 118),Z1725,Z2650⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z2891 u104 104) u116 116),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R u14 Z693 14) u16 16) u46 46),Z3527,(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,(R u25 Z1296 25),(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z186,Z3097,Z186,Z186⟩,⟨(R Z908 u17 17),Z3679,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1435,(R u109 (R u105 Z2303 105) 109)⟩,⟨⟨Z306,Z3247,Z306,Z306⟩,⟨(R Z1039 u116 116),Z3852,(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1573,(R u49 Z2525 49)⟩,⟨⟨Z519,Z3361,Z519,Z519⟩,(R Z1172 u24 24),(R (R Z1762 u97 97) u106 106),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2987,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z745 u16 16),Z3560,(R Z745 u16 16),(R Z745 u16 16)⟩,(R u25 Z1352 25),(R u103 Z2029 103)⟩,⟨⟨(R u1 Z212 1),(R u109 Z3139 109),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z941,Z3753,Z941,Z941⟩,(R u25 Z1454 25),Z2382⟩,⟨⟨Z340,Z3294,Z340,Z340⟩,⟨Z1077,Z3868,Z1077,Z1077⟩,Z1598,(R u49 Z2578 49)⟩,⟨⟨Z568,Z3418,Z568,Z568⟩,Z1195,Z1822,Z2750⟩⟩,⟨⟨⟨Z146,(R Z3020 u57 57),Z146,Z146⟩,⟨Z771,Z3609,Z771,Z771⟩,(R u89 Z1383 89),(R u41 Z2182 41)⟩,⟨⟨Z250,(R Z3183 u46 46),Z250,Z250⟩,⟨Z972,Z3773,Z972,Z972⟩,(R u14 Z1503 14),(R u109 Z2424 109)⟩,⟨⟨Z381,Z3310,Z381,Z381⟩,⟨Z1112,Z3885,Z1112,Z1112⟩,Z1640,Z2633⟩,⟨⟨Z595,Z3447,Z595,Z595⟩,Z1238,(R (R Z1865 u104 104) u116 116),(R Z2808 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2841,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u14 Z626 14),Z3505,(R u14 Z626 14),(R u14 Z626 14)⟩,(R u89 Z1272 89),(R (R Z1946 u40 40) u46 46)⟩,⟨⟨Z174,Z3072,Z174,Z174⟩,⟨(R Z829 u78 78),Z3654,(R Z829 u78 78),(R Z829 u78 78)⟩,Z1417,Z2241⟩,⟨⟨Z286,Z3230,Z286,Z286⟩,⟨(R Z1012 u24 24),Z3827,(R Z1012 u24 24),(R Z1012 u24 24)⟩,Z1558,(R Z2487 u104 104)⟩,⟨⟨Z475,Z3331,Z475,Z475⟩,Z1159,Z1730,(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2958,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u14 Z697 14) u16 16) u46 46),Z3533,(R (R (R u14 Z697 14) u16 16) u46 46),(R (R (R u14 Z697 14) u16 16) u46 46)⟩,(R u89 Z1316 89),(R u103 Z2016 103)⟩,⟨⟨Z190,(R Z3102 u116 116),Z190,Z190⟩,⟨Z923,Z3703,Z923,Z923⟩,Z1439,(R u109 (R u105 Z2313 105) 109)⟩,⟨⟨(R Z322 u39 39),Z3253,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1044,Z3856,Z1044,Z1044⟩,Z1583,(R u49 Z2529 49)⟩,⟨⟨Z529,Z3385,Z529,Z529⟩,Z1180,Z1774,(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2997 u106 106) u121 121),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z749 u16 16),Z3575,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u25 Z1356 25),(R u41 Z2120 41)⟩,⟨⟨(R u65 Z225 65),Z3146,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z945,Z3757,Z945,Z945⟩,(R u25 Z1464 25),Z2401⟩,⟨⟨(R u103 Z344 103),Z3298,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1084,Z3872,Z1084,Z1084⟩,Z1602,(R u49 Z2588 49)⟩,⟨⟨Z575,Z3427,Z575,Z575⟩,Z1199,Z1833,Z2754⟩⟩,⟨⟨⟨Z150,Z3032,Z150,Z150⟩,⟨Z775,Z3616,Z775,Z775⟩,Z1400,(R u41 Z2186 41)⟩,⟨⟨Z257,Z3196,Z257,Z257⟩,⟨(R Z985 u81 81),Z3783,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u14 Z1510 14),(R (R (R Z2457 u16 16) u40 40) u46 46)⟩,⟨⟨Z387,Z3314,Z387,Z387⟩,⟨(R Z1117 u24 24),Z3898,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1650,Z2637⟩,⟨⟨Z602,Z3454,Z602,Z602⟩,Z1242,(R (R Z1870 u104 104) u116 116),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z2864 u24 24) u40 40) u64 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u109 Z659 109),Z3512,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1288,(R (R Z1950 u40 40) u46 46)⟩,⟨⟨Z178,Z3076,Z178,Z178⟩,⟨Z896,Z3661,Z896,Z896⟩,Z1427,Z2266⟩,⟨⟨(R Z295 u78 78),(R Z3234 u64 64),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1018,Z3831,Z1018,Z1018⟩,Z1562,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z483 u9 9),Z3337,(R Z483 u9 9),(R Z483 u9 9)⟩,Z1164,(R Z1736 u33 33),(R u49 Z2692 49)⟩⟩,⟨⟨⟨Z88,Z2963,Z88,Z88⟩,⟨Z737,Z3539,Z737,Z737⟩,(R u89 Z1323 89),(R u103 Z2020 103)⟩,⟨⟨Z194,Z3107,Z194,Z194⟩,⟨Z927,Z3712,Z927,Z927⟩,Z1443,(R u109 (R u105 Z2320 105) 109)⟩,⟨⟨Z329,Z3259,Z329,Z329⟩,⟨Z1058,Z3860,Z1058,Z1058⟩,Z1587,Z2548⟩,⟨⟨(R Z538 u9 9),Z3394,(R Z538 u9 9),(R Z538 u9 9)⟩,Z1185,(R (R Z1791 u33 33) u39 39),Z2742⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3006,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z760,Z3581,Z760,Z760⟩,(R u89 Z1369 89),(R u41 Z2127 41)⟩,⟨⟨(R u65 Z232 65),Z3163,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z955,Z3761,Z955,Z955⟩,(R u89 Z1484 89),(R u109 (R u103 Z2410 103) 109)⟩,⟨⟨Z353,Z3302,Z353,Z353⟩,⟨(R Z1093 u81 81),Z3877,(R Z1093 u81 81),(R Z1093 u81 81)⟩,(R (R Z1627 u16 16) u24 24),Z2600⟩,⟨⟨Z585,Z3434,Z585,Z585⟩,Z1230,(R Z1840 u40 40),Z2787⟩⟩,⟨⟨⟨Z154,(R (R Z3049 u107 107) u121 121),Z154,Z154⟩,⟨Z810,Z3620,Z810,Z810⟩,Z1404,Z2229⟩,⟨⟨(R u14 Z261 14),(R (R Z3208 u94 94) u118 118),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z991,Z3794,Z991,Z991⟩,(R u14 Z1514 14),(R (R (R (R Z2461 u16 16) u40 40) u46 46) u64 64)⟩,⟨⟨Z396,Z3318,Z396,Z396⟩,⟨(R Z1121 u24 24),Z3904,(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R Z1654 u94 94),Z2641⟩,⟨⟨Z609,Z3460,Z609,Z609⟩,Z1246,(R (R (R Z1897 u33 33) u39 39) u45 45),(R u103 Z2821 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700027 ok700027)

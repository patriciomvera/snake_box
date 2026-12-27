import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s697826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16174948529) (lf 57349) (lf 57349)) (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405299277976) (lf 66526426882073)) (node (node (lf 79791760605869319544422404) (lf 1702428286225432634) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3557105701) (lf 3424613) (lf 3557105701) (lf 3557105701)) (lf 175926223028280) (lf 68725987057749)) (node (node (lf 25840603750407) (lf 141303956119745) (lf 25840603750407) (lf 25840603750407)) (lf 164933992267812) (lf 14027399305) (lf 141302345441489)) (node (node (lf 47832447000599) (lf 3490077) (lf 47832447000599) (lf 47832447000599)) (lf 16443154597) (lf 1080987069898653896) (lf 1925227))) (node (node (node (lf 9463472261) (lf 139104933028021) (lf 9463472261) (lf 9463472261)) (node (lf 156136825397274) (lf 3457353) (lf 156136825397274) (lf 156136825397274)) (lf 12550758555) (lf 136903762043081)) (node (node (lf 110512261243017) (lf 14020088513050675347548) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613383) (lf 3539313) (lf 56627600613383) (lf 56627600613383)) (lf 55530505183301) (lf 123709890928845)) (node (node (lf 149534722342920) (lf 3424517) (lf 149534722342920) (lf 149534722342920)) (lf 11142328850567594819598) (lf 128657491845258) (lf 7852630117)) (node (node (lf 963857191877664902) (lf 3309863) (lf 963857191877664902) (lf 963857191877664902)) (lf 12416639127) (lf 7852466261) (lf 1126030764498567338))) (node (node (node (lf 2617434119) (lf 16712130791) (lf 2617434119) (lf 2617434119)) (node (lf 990895282651873420) (lf 3490127) (lf 990895282651873420) (lf 990895282651873420)) (lf 1564735) (lf 9150562459341049888920)) (node (node (lf 13624254603) (lf 17248936127) (lf 13624254603) (lf 13624254603)) (node (lf 31338833158153) (lf 3539321) (lf 31338833158153) (lf 31338833158153)) (lf 5839069255) (lf 1826911)) (node (node (lf 7674638247921714299016) (lf 3522827) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 121509793800333) (lf 7986798663)) (node (node (lf 84628054252196339615170568) (lf 3506477) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953542185) (lf 16443416773) (lf 8389501005))) (node (node (node (lf 22541129293831) (lf 16712130805) (lf 22541129293831) (lf 22541129293831)) (node (lf 10551960982613777367054) (lf 3211615) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12953575607) (lf 14832853147)) (node (node (lf 918820095555379338) (lf 17249050849) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3959808043) (lf 1245208) (lf 3959808043) (lf 3959808043)) (lf 40136939708425) (lf 1008928926708973726)) (node (node (lf 99516339658901) (lf 3326231) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 1504262754990112838) (lf 16712081637)) (node (node (lf 972878684850651272) (lf 3506485) (lf 972878684850651272) (lf 972878684850651272)) (lf 136901614297257) (lf 14564384967) (lf 16040911023)))) (node (node (node (node (lf 1106053) (lf 68727597867093) (lf 1106053) (lf 1106053)) (node (lf 120409073885339) (lf 3522881) (lf 120409073885339) (lf 120409073885339)) (lf 8254906427) (lf 66526426865737)) (node (node (lf 92919001325703) (lf 139105067032763) (lf 92919001325703) (lf 92919001325703)) (node (lf 6778298373) (lf 3424615) (lf 6778298373) (lf 6778298373)) (lf 106115557171377) (lf 68725987057693)) (node (node (lf 87420906365067) (lf 3187075) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 7181279307) (lf 1153045214564942032)) (node (node (lf 10256777044239291973655) (lf 3440927) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 4228325431) (lf 1080987069898621072) (lf 7449960523))) (node (node (node (lf 10000375941) (lf 139104664330421) (lf 10000375941) (lf 10000375941)) (node (lf 103914386186389) (lf 3260747) (lf 103914386186389) (lf 103914386186389)) (lf 106115557187741) (lf 136904298930389)) (node (node (lf 7379454317793767399556) (lf 139105067049149) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 10847144912193109417990) (lf 3309941) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 11953940565910847266820) (lf 123709890863261)) (node (node (lf 18253750280) (lf 3522821) (lf 18253750280) (lf 18253750280)) (lf 8781505959783715651750) (lf 59929625469003) (lf 7852564517)) (node (node (lf 13745439023113) (lf 3424553) (lf 13745439023113) (lf 13745439023113)) (lf 16577454263) (lf 6241820693) (lf 68726792478797))) (node (node (node (lf 9597689991) (lf 16577781943) (lf 9597689991) (lf 9597689991)) (node (lf 17044242358287) (lf 3227987) (lf 17044242358287) (lf 17044242358287)) (lf 35738356211743) (lf 8255152219)) (node (node (lf 11476885643) (lf 16846282943) (lf 11476885643) (lf 11476885643)) (node (lf 1333096278779019272) (lf 3244411) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 47833655336967) (lf 53332690001951)) (node (node (lf 1220629) (lf 3457297) (lf 1220629) (lf 1220629)) (lf 1080969475564880040) (lf 990906280989769868) (lf 2023655)) (node (node (lf 101715094462613) (lf 3440943) (lf 101715094462613) (lf 101715094462613)) (lf 66524279119913) (lf 1761367) (lf 7584211047))) (node (node (node (lf 40134925950983) (lf 16712130745) (lf 40134925950983) (lf 40134925950983)) (node (lf 122606218076303) (lf 3440993) (lf 122606218076303) (lf 122606218076303)) (lf 105015911243935) (lf 16846119115)) (node (node (lf 17043571204107) (lf 17249018049) (lf 17043571204107) (lf 17043571204107)) (node (lf 7181131819) (lf 1425454) (lf 7181131819) (lf 7181131819)) (lf 12101460469257547055112) (lf 1585320401457348696)) (node (node (lf 117110136316053) (lf 3473689) (lf 117110136316053) (lf 117110136316053)) (lf 3557072917) (lf 1504262754990080014) (lf 16711983273)) (node (node (lf 50029859676187) (lf 3211577) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184565) (lf 16577716439) (lf 202317723713644)))) (node (node (node (node (lf 1089541) (lf 68727329169461) (lf 1089541) (lf 1089541)) (node (lf 981871590655615114) (lf 3227973) (lf 981871590655615114) (lf 981871590655615114)) (lf 11585104751532957843482) (lf 53332287234073)) (node (node (lf 92918464454789) (lf 1135045110511911098) (lf 92918464454789) (lf 92918464454789)) (node (lf 125355601207428) (lf 3244399) (lf 125355601207428) (lf 125355601207428)) (lf 869299194305118384) (lf 68725718491165)) (node (node (lf 96217938927759) (lf 3260675) (lf 96217938927759) (lf 96217938927759)) (lf 34637770743823) (lf 7181393995) (lf 876645)) (node (node (lf 100615985504407) (lf 3178789) (lf 100615985504407) (lf 100615985504407)) (lf 4228309015) (lf 185823505596500) (lf 7181262891))) (node (node (node (lf 13221666949) (lf 2023543) (lf 13221666949) (lf 13221666949)) (node (lf 121508719730843) (lf 3391821) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472885) (lf 136903762026649)) (node (node (lf 5033287691) (lf 9445872513900345000124) (lf 5033287691) (lf 5033287691)) (node (lf 1035927981531660455) (lf 3277175) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 112713432342661) (lf 139103053717661)) (node (node (lf 114908697059465) (lf 3424519) (lf 114908697059465) (lf 114908697059465)) (lf 8781505959233624260750) (lf 1495254455082893380) (lf 1876165)) (node (node (lf 48929945346057) (lf 3244331) (lf 48929945346057) (lf 48929945346057)) (lf 9076653869361651826838) (lf 102762974726248130400518164) (lf 62129722662989))) (node (node (node (lf 11208351879) (lf 66528440164409) (lf 11208351879) (lf 11208351879)) (node (lf 52231030431771) (lf 3473749) (lf 52231030431771) (lf 52231030431771)) (lf 11732417495893935570990) (lf 6376087579)) (node (node (lf 112709673787531) (lf 1153058960071049438) (lf 112709673787531) (lf 112709673787531)) (node (lf 12416524455) (lf 3391869) (lf 12416524455) (lf 12416524455)) (lf 6912794631) (lf 12913153249393756520478)) (node (node (lf 29138736029701) (lf 3195157) (lf 29138736029701) (lf 29138736029701)) (lf 450613) (lf 7449698375) (lf 16040911015)) (node (node (lf 119309428007063) (lf 3162419) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023577) (lf 6376054855) (lf 7449927727))) (node (node (node (lf 22541666164741) (lf 17249018041) (lf 22541666164741) (lf 22541666164741)) (node (lf 122608365592719) (lf 3539297) (lf 122608365592719) (lf 122608365592719)) (lf 12819292335) (lf 1810525)) (node (node (lf 25839664226311) (lf 141304224751857) (lf 25839664226311) (lf 25839664226311)) (node (lf 10994736881380318601226) (lf 1835104) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 1477229061188648968) (lf 193520556802136)) (node (node (lf 954862087250813060) (lf 3244315) (lf 954862087250813060) (lf 954862087250813060)) (lf 12685090997) (lf 114912724066449) (lf 16174882985)) (node (node (lf 32437673615371) (lf 3473723) (lf 32437673615371) (lf 32437673615371)) (lf 106115288604825) (lf 16577650839) (lf 24696987756)))) (node (node (node (node (lf 2483200005) (lf 13724918087123332661300) (lf 2483200005) (lf 2483200005)) (node (lf 51129237069845) (lf 3211591) (lf 51129237069845) (lf 51129237069845)) (lf 16845873339) (lf 103972048106303450790821912)) (node (node (lf 110512261111941) (lf 14020088513050675347548) (lf 110512261111941) (lf 110512261111941)) (node (lf 25841275035655) (lf 3441009) (lf 25841275035655) (lf 25841275035655)) (lf 1153027620231119024) (lf 123709890977949)) (node (node (lf 783705509597364358) (lf 3326211) (lf 783705509597364358) (lf 783705509597364358)) (lf 11142112669538808283150) (lf 129207314784459) (lf 1925349)) (node (node (lf 118209782161559) (lf 3326245) (lf 118209782161559) (lf 118209782161559)) (lf 7986405399) (lf 14631485652) (lf 16040943787))) (node (node (node (lf 1543577607) (lf 1684412239321022550) (lf 1543577607) (lf 1543577607)) (node (lf 121508719730829) (lf 3359055) (lf 121508719730829) (lf 121508719730829)) (lf 1135012671898730676) (lf 136903761928345)) (node (node (lf 9814001136677396004875) (lf 17249034463) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 1384489) (lf 3424633) (lf 1384489) (lf 1384489)) (lf 1026937276964864197) (lf 9298167940976811344028)) (node (node (lf 114910844559501) (lf 3260681) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783057) (lf 114912724082829) (lf 1892455)) (node (node (lf 48932092846101) (lf 3375405) (lf 48932092846101) (lf 48932092846101)) (lf 66524816023607) (lf 14564368533) (lf 7584194637))) (node (node (node (lf 13356032135) (lf 13872496543863466033208) (lf 13356032135) (lf 13356032135)) (node (lf 10551816850382935736334) (lf 3211609) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 106115691405471) (lf 104576584825608357357895706)) (node (node (lf 112710479126669) (lf 1153056760510791870) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589993) (lf 3506557) (lf 12416589993) (lf 12416589993)) (lf 126457260597382) (lf 123710025162911)) (node (node (lf 46732801187861) (lf 3326229) (lf 46732801187861) (lf 46732801187861)) (lf 1499317) (lf 7449862215) (lf 16175128745)) (node (node (lf 972861642219094152) (lf 3309875) (lf 972861642219094152) (lf 972861642219094152)) (lf 106115288719529) (lf 5839052823) (lf 16175194343))) (node (node (node (lf 40133852274697) (lf 68727732002875) (lf 40133852274697) (lf 40133852274697)) (node (lf 999903581552459918) (lf 3260771) (lf 999903581552459918) (lf 999903581552459918)) (lf 175926223028280) (lf 68725718605901)) (node (node (lf 3154255887) (lf 141304224686273) (lf 3154255887) (lf 3154255887)) (lf 128655344099466) (lf 14564270277) (lf 141302345490641)) (node (node (lf 30238650343447) (lf 3375389) (lf 30238650343447) (lf 30238650343447)) (lf 12685058213) (lf 132506252353737) (lf 1080990369708572840)) (node (node (lf 10404369013426501156891) (lf 3309887) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7084382990303170461848) (lf 66526963769431) (lf 141303419363505))))) (node (node (node (node (node (lf 90117) (lf 1153054011731607728) (lf 90117) (lf 90117)) (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 53332287332425)) (node (node (lf 84122371432583) (lf 16980599019) (lf 84122371432583) (lf 84122371432583)) (node (lf 2751766533) (lf 3457381) (lf 2751766533) (lf 2751766533)) (lf 21475369016) (lf 53332555767837)) (node (node (lf 2080497671) (lf 141303419248833) (lf 2080497671) (lf 2080497671)) (lf 20133543978) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 30238650327047) (lf 3522845) (lf 30238650327047) (lf 30238650327047)) (lf 16443154581) (lf 1008921229187940496) (lf 7449976939))) (node (node (node (lf 10000343173) (lf 136905641074869) (lf 10000343173) (lf 10000343173)) (node (lf 1279072873654468628) (lf 3490121) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 16845856939) (lf 119311441666201)) (node (node (lf 7379454313395251101828) (lf 1711436585663037532) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 30239724199943) (lf 3178869) (lf 30239724199943) (lf 30239724199943)) (lf 42336097181701) (lf 139103322218709)) (node (node (lf 149534722342920) (lf 3449251) (lf 149534722342920) (lf 149534722342920)) (lf 105015240155307) (lf 1679437) (lf 7315693637)) (node (node (lf 963870386017198214) (lf 3326247) (lf 963870386017198214) (lf 963870386017198214)) (lf 16577405111) (lf 5973385237) (lf 68727060930667))) (node (node (node (lf 4764917767) (lf 16712130775) (lf 4764917767) (lf 4764917767)) (node (lf 8117414155484147122316) (lf 3539279) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356244527) (lf 1794139)) (node (node (lf 10403045515) (lf 16846348511) (lf 10403045515) (lf 10403045515)) (node (lf 10920724715757726105608) (lf 3162491) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6912811079) (lf 6510338139)) (node (node (lf 936845489248256140) (lf 3375377) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030800529) (lf 990906280989769924) (lf 6912794663)) (node (node (lf 10330573028832560988168) (lf 3522861) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 35737953542169) (lf 14295802005) (lf 1957999))) (node (node (node (lf 40133315338247) (lf 136905775554777) (lf 40133315338247) (lf 40133315338247)) (node (lf 87421577519247) (lf 3318163) (lf 87421577519247) (lf 87421577519247)) (lf 106115691307167) (lf 14967070923)) (node (node (lf 918820095354028164) (lf 17249050817) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3154468875) (lf 1277980) (lf 3154468875) (lf 3154468875)) (lf 48933166964745) (lf 1843297)) (node (node (lf 117108525703317) (lf 3375385) (lf 117108525703317) (lf 117108525703317)) (lf 3825639461) (lf 1504253957554880526) (lf 16175112393)) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 16577667287) (lf 1080995317913796782)))) (node (node (node (node (lf 1138821) (lf 68727597867061) (lf 1138821) (lf 1138821)) (node (lf 102815008776331) (lf 3547567) (lf 102815008776331) (lf 102815008776331)) (lf 3959775259) (lf 48933972287513)) (node (node (lf 110511187370119) (lf 16846250203) (lf 110511187370119) (lf 110511187370119)) (node (lf 10773348927599102173188) (lf 3506535) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 141300197728441) (lf 68725718556749)) (node (node (lf 96216999387275) (lf 3195139) (lf 96216999387275) (lf 96216999387275)) (lf 34637770743847) (lf 5167996939) (lf 1153045214564909264)) (node (node (lf 10256777044238889312262) (lf 3473695) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 3825655847) (lf 712789) (lf 7449960491))) (node (node (node (lf 11074117765) (lf 1135043461982748884) (lf 11074117765) (lf 11074117765)) (node (lf 121506572230805) (lf 3293515) (lf 121506572230805) (lf 121506572230805)) (lf 139101174472891) (lf 123709622493337)) (node (node (lf 1138699) (lf 139104664395965) (lf 1138699) (lf 1138699)) (node (lf 100617059377319) (lf 3342709) (lf 100617059377319) (lf 100617059377319)) (lf 11953940565911115702276) (lf 139103322218653)) (node (node (lf 97316511015053) (lf 3547567) (lf 97316511015053) (lf 97316511015053)) (lf 8781442908838841073806) (lf 59929625468997) (lf 6778560549)) (node (node (lf 31337759301653) (lf 3457321) (lf 31337759301653) (lf 31337759301653)) (lf 12282290327) (lf 7852433477) (lf 8389501035))) (node (node (node (lf 10134560903) (lf 16577650871) (lf 10134560903) (lf 10134560903)) (node (lf 34636696870935) (lf 3277139) (lf 34636696870935) (lf 34636696870935)) (lf 35738356146207) (lf 6241869851)) (node (node (lf 13624369291) (lf 16846151871) (lf 13624369291) (lf 13624369291)) (node (lf 1333096278779002888) (lf 3277179) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 56629748359175) (lf 6510338079)) (node (node (lf 15944596496389) (lf 3490065) (lf 15944596496389) (lf 15944596496389)) (lf 1080961229026295952) (lf 990904631520952460) (lf 1892551)) (node (node (lf 119307280507029) (lf 3457327) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119897) (lf 6376071255) (lf 62129856897071))) (node (node (node (lf 13745036271621) (lf 136905775325369) (lf 13745036271621) (lf 13745036271621)) (node (lf 105014031999119) (lf 3473761) (lf 105014031999119) (lf 105014031999119)) (lf 12819325103) (lf 14698504347)) (node (node (lf 25839664226315) (lf 17248952545) (lf 25839664226315) (lf 25839664226315)) (node (lf 7181000715) (lf 1572928) (lf 7181000715) (lf 7181000715)) (lf 1477220814650114056) (lf 1585320401457348696)) (node (node (lf 99516339626117) (lf 3490073) (lf 99516339626117) (lf 99516339626117)) (lf 7852171301) (lf 12322920488879004368910) (lf 15369576617)) (node (node (lf 32437539397643) (lf 3309881) (lf 32437539397643) (lf 32437539397643)) (lf 101716973658265) (lf 14967038103) (lf 202317723713644)))) (node (node (node (node (lf 1409359877) (lf 13724936103172250566740) (lf 1409359877) (lf 1409359877)) (node (lf 981886983818403978) (lf 3260741) (lf 981886983818403978) (lf 981886983818403978)) (lf 12819341499) (lf 66526963769369)) (node (node (lf 110510650499205) (lf 2072701) (lf 110510650499205) (lf 110510650499205)) (node (lf 125356406513796) (lf 3285391) (lf 125356406513796) (lf 125356406513796)) (lf 9445602264933595545776) (lf 105181121517887267174711324)) (node (node (lf 96217938911371) (lf 3285391) (lf 96217938911371) (lf 96217938911371)) (lf 61027123585067) (lf 6107521035) (lf 876647)) (node (node (lf 118208171548823) (lf 3227941) (lf 118208171548823) (lf 118208171548823)) (lf 7986470967) (lf 1761493) (lf 109412288176133265261412394))) (node (node (node (lf 7231862348606289805445) (lf 66528440279127) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103914386137229) (lf 3457357) (lf 103914386137229) (lf 103914386137229)) (lf 139101174472861) (lf 136904298930377)) (node (node (lf 2885902347) (lf 1153060609606779068) (lf 2885902347) (lf 2885902347)) (node (lf 1035923583082487942) (lf 3309943) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 117111478853765) (lf 139103053652125)) (node (node (lf 114910844559503) (lf 3457287) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783081) (lf 1495254456089550922) (lf 1876133)) (node (node (lf 48932092846103) (lf 3260715) (lf 48932092846103) (lf 48932092846103)) (lf 1515577) (lf 14832836821) (lf 7584194661))) (node (node (node (lf 13355835527) (lf 66528305946681) (lf 13355835527) (lf 13355835527)) (node (lf 52228882882575) (lf 3359063) (lf 52228882882575) (lf 52228882882575)) (lf 11732417495893935570974) (lf 8255135819)) (node (node (lf 112710479093899) (lf 1153058960071049406) (lf 112710479093899) (lf 112710479093899)) (node (lf 11342766217) (lf 3416479) (lf 11342766217) (lf 11342766217)) (lf 12027736550504451858438) (lf 15101321435)) (node (node (lf 46730922074117) (lf 3227925) (lf 46730922074117) (lf 46730922074117)) (lf 483381) (lf 7449862219) (lf 16577781927)) (node (node (lf 101715094446217) (lf 3195187) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 7986733143) (lf 13503521126143666995246))) (node (node (node (lf 40133852209157) (lf 9445854497302812229816) (lf 40133852209157) (lf 40133852209157)) (node (lf 855771350710796430) (lf 3162467) (lf 855771350710796430) (lf 855771350710796430)) (lf 12819292319) (lf 53332555817037)) (node (node (lf 1140973575) (lf 141304224751841) (lf 1140973575) (lf 1140973575)) (node (lf 129205167055019) (lf 1966192) (lf 129205167055019) (lf 129205167055019)) (lf 14027399367) (lf 123710025212113)) (node (node (lf 954862087519248516) (lf 3277083) (lf 954862087519248516) (lf 954862087519248516)) (lf 12416622757) (lf 132506252353741) (lf 16711753897)) (node (node (lf 50029859659787) (lf 3506491) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184553) (lf 9076798002144061472918) (lf 17248952559)))) (node (node (node (node (lf 4630683653) (lf 13724936101521842143284) (lf 4630683653) (lf 4630683653)) (node (lf 156132597514260) (lf 3375433) (lf 156132597514260) (lf 156132597514260)) (lf 12819325099) (lf 123709622509769)) (node (node (lf 92919001391241) (lf 1711436586065756268) (lf 92919001391241) (lf 92919001391241)) (node (lf 56628003282983) (lf 3457393) (lf 56628003282983) (lf 56628003282983)) (lf 1153027620096901296) (lf 139103053766861)) (node (node (lf 783713206178758790) (lf 3350935) (lf 783713206178758790) (lf 783713206178758790)) (lf 11142328850567594852390) (lf 120410282221707) (lf 1925351)) (node (node (lf 100615985488007) (lf 3162407) (lf 100615985488007) (lf 100615985488007)) (lf 93696104730989123407757334) (lf 1744981) (lf 16846250187))) (node (node (node (lf 2617319431) (lf 1684412239321022518) (lf 2617319431) (lf 2617319431)) (node (lf 846763051944411276) (lf 3408207) (lf 846763051944411276) (lf 846763051944411276)) (lf 1135012671898730652) (lf 9150593986187843240136)) (node (node (lf 9597722763) (lf 17249034431) (lf 9597722763) (lf 9597722763)) (node (lf 31338833174565) (lf 3449251) (lf 31338833174565) (lf 31338833174565)) (lf 1026937276696404100) (lf 9298167940976811278492)) (node (node (lf 114910844559497) (lf 3358987) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607919) (lf 121509793849541) (lf 7986864231)) (node (node (lf 10330428896601853558792) (lf 3391789) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772715033) (lf 14832804037) (lf 68726792429645))) (node (node (node (lf 7305658333200028598407) (lf 13872496543863466033208) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551960965571011592206) (lf 3293529) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 12953575611) (lf 14967087323)) (node (node (lf 112710479093893) (lf 1126035162746568894) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879653513) (lf 3539325) (lf 11879653513) (lf 11879653513)) (lf 126458200121478) (lf 15101321375)) (node (node (lf 10182981059645284720644) (lf 3211543) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 1532085) (lf 6375923727) (lf 16711999689)) (node (node (lf 972878684850667668) (lf 3326259) (lf 972878684850667668) (lf 972878684850667668)) (lf 106115288719513) (lf 7986667543) (lf 132507192058031))) (node (node (node (lf 40134926016521) (lf 68727731871803) (lf 40134926016521) (lf 40134926016521)) (node (lf 999903581552427150) (lf 3309923) (lf 999903581552427150) (lf 999903581552427150)) (lf 175926223028280) (lf 51133398229021)) (node (node (lf 25840603750411) (lf 141304224555201) (lf 25840603750411) (lf 25840603750411)) (lf 7315218469) (lf 119310502109321) (lf 123709890961617)) (node (node (lf 47830836387863) (lf 3391773) (lf 47830836387863) (lf 47830836387863)) (lf 12685058197) (lf 123709085524113) (lf 1117019166727536808)) (node (node (lf 10404369013426366930954) (lf 3326271) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 9150449853405433594024) (lf 53332287348761) (lf 132507191877809))))) (node (node (node (node (node (lf 90119) (lf 2007157) (lf 90119) (lf 90119)) (node (lf 102814874558603) (lf 3473729) (lf 102814874558603) (lf 102814874558603)) (lf 4228341803) (lf 66526963769429)) (node (node (lf 92918464454791) (lf 16980599003) (lf 92918464454791) (lf 92918464454791)) (node (lf 6778331173) (lf 3539301) (lf 6778331173) (lf 6778331173)) (lf 106115691421873) (lf 68725987057741)) (node (node (lf 3154239495) (lf 9482761497348356702400) (lf 3154239495) (lf 3154239495)) (lf 164933992267812) (lf 1663051) (lf 1013431976714764496)) (node (node (lf 47830836371463) (lf 3359007) (lf 47830836371463) (lf 47830836371463)) (lf 9002857885867424645268) (lf 1080978823225868432) (lf 8255283307))) (node (node (node (lf 11074084997) (lf 139104664461525) (lf 11074084997) (lf 11074084997)) (node (lf 156136825397268) (lf 3539273) (lf 156136825397268) (lf 156136825397268)) (lf 16845856923) (lf 136903762043033)) (node (node (lf 7379454317793297612932) (lf 139105067245789) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 56628540137479) (lf 3228021) (lf 56628540137479) (lf 56628540137479)) (lf 46734143692805) (lf 123709890928797)) (node (node (lf 18253750286) (lf 3482023) (lf 18253750286) (lf 18253750286)) (lf 131403519221903) (lf 51132458688581) (lf 7315693605)) (node (node (lf 963870386419851398) (lf 3375401) (lf 963870386419851398) (lf 963870386419851398)) (lf 12819292327) (lf 6241820741) (lf 62129722712141))) (node (node (node (lf 4765048839) (lf 16712130743) (lf 4765048839) (lf 4765048839)) (node (lf 990895282651824268) (lf 3162451) (lf 990895282651824268) (lf 990895282651824268)) (lf 35738356244511) (lf 6376104027)) (node (node (lf 11476787339) (lf 16846348479) (lf 11476787339) (lf 11476787339)) (node (lf 1333096278779019300) (lf 3187075) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 4899528711) (lf 53332690034719)) (node (node (lf 936845489248256136) (lf 3408145) (lf 936845489248256136) (lf 936845489248256136)) (lf 132504104607889) (lf 8117504253868195217548) (lf 13208400242012120989734)) (node (node (lf 10330573028832560971784) (lf 3359023) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 66524816023605) (lf 16443416725) (lf 7584211051))) (node (node (node (lf 22541666164743) (lf 136905775554745) (lf 22541666164743) (lf 22541666164743)) (node (lf 105014032031895) (lf 3375457) (lf 105014032031895) (lf 105014032031895)) (lf 12953575599) (lf 16846151899)) (node (node (lf 918820095555379332) (lf 17249018097) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7181033515) (lf 1294366) (lf 7181033515) (lf 7181033515)) (lf 48933166948361) (lf 53332690051161)) (node (node (lf 99516071190661) (lf 3408153) (lf 99516071190661) (lf 99516071190661)) (lf 3825639445) (lf 1504262753647902734) (lf 16175112361)) (node (node (lf 17044376608779) (lf 3473719) (lf 17044376608779) (lf 17044376608779)) (lf 106115288703145) (lf 14564384919) (lf 1974385)))) (node (node (node (node (lf 1138823) (lf 66528306045013) (lf 1138823) (lf 1138823)) (node (lf 120407194820747) (lf 3178821) (lf 120407194820747) (lf 120407194820747)) (lf 8254873643) (lf 66526426865689)) (node (node (lf 110512261111943) (lf 16846250171) (lf 110512261111943) (lf 110512261111943)) (node (lf 99517145063557) (lf 3391851) (lf 99517145063557) (lf 99517145063557)) (lf 141300197728433) (lf 51132995575837)) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (lf 25841409253391) (lf 58829979623499) (lf 1153045214430691536)) (node (node (lf 10256777044239291965446) (lf 3490079) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 3825655831) (lf 745557) (lf 8255266891))) (node (node (node (lf 13221601413) (lf 1117027413064843444) (lf 13221601413) (lf 13221601413)) (node (lf 103914386186381) (lf 3342667) (lf 103914386186381) (lf 103914386186381)) (lf 139100906021021) (lf 136903762026697)) (node (node (lf 1812062219) (lf 1153060609606975708) (lf 1812062219) (lf 1812062219)) (node (lf 96218610196615) (lf 3211639) (lf 96218610196615) (lf 96218610196615)) (lf 117111747322053) (lf 139103053717709)) (node (node (lf 114908697059469) (lf 3358983) (lf 114908697059469) (lf 114908697059469)) (lf 8781505959783715651726) (lf 12249124504285601153092) (lf 13134604257418382180388)) (node (node (lf 48929945346069) (lf 3506473) (lf 48929945346069) (lf 48929945346069)) (lf 16577388711) (lf 5704818709) (lf 7315742797))) (node (node (node (lf 11208302727) (lf 1117028512710705334) (lf 11208302727) (lf 11208302727)) (node (lf 52228882915351) (lf 3293523) (lf 52228882915351) (lf 52228882915351)) (lf 34638576082975) (lf 6376087627)) (node (node (lf 13624500363) (lf 16577716415) (lf 13624500363) (lf 13624500363)) (node (lf 11342766245) (lf 3309947) (lf 11342766245) (lf 11342766245)) (lf 6912925767) (lf 6376087583)) (node (node (lf 29139004497941) (lf 3522833) (lf 29139004497941) (lf 29139004497941)) (lf 1080969475564880016) (lf 990906280989720716) (lf 1892519)) (node (node (lf 101715094462601) (lf 3506479) (lf 101715094462601) (lf 101715094462601)) (lf 35737953443865) (lf 5973401671) (lf 7584210991))) (node (node (node (lf 22541129293829) (lf 16712114361) (lf 22541129293829) (lf 22541129293829)) (node (lf 122606218043535) (lf 3490145) (lf 122606218043535) (lf 122606218043535)) (lf 12819325087) (lf 16846119067)) (node (node (lf 1140973579) (lf 17248952513) (lf 1140973579) (lf 1140973579)) (node (lf 32438747488267) (lf 1638472) (lf 32438747488267) (lf 32438747488267)) (lf 12101460469257547055112) (lf 193520556818524)) (node (node (lf 117108525670533) (lf 3522841) (lf 117108525670533) (lf 117108525670533)) (lf 7852171285) (lf 123709085556937) (lf 16712081609)) (node (node (lf 50029725442059) (lf 3359035) (lf 50029725442059) (lf 50029725442059)) (lf 136901614280873) (lf 16577650887) (lf 202317723713644)))) (node (node (node (node (lf 2483101701) (lf 13724936103172250566708) (lf 2483101701) (lf 2483101701)) (node (lf 981886983952621706) (lf 3293509) (lf 981886983952621706) (lf 981886983952621706)) (lf 12685107371) (lf 66526426767385)) (node (node (lf 92919001325701) (lf 68727732084829) (lf 92919001325701) (lf 92919001325701)) (node (lf 1368103) (lf 3375473) (lf 1368103) (lf 1368103)) (lf 1153027620231151800) (lf 123709890977997)) (node (node (lf 96217938911367) (lf 3293443) (lf 96217938911367) (lf 96217938911367)) (lf 61026049810447) (lf 7181262859) (lf 194620672491620)) (node (node (lf 100615582834823) (lf 3260709) (lf 100615582834823) (lf 100615582834823)) (lf 3691307031) (lf 1794261) (lf 16846282987))) (node (node (node (lf 1105927) (lf 66528440279095) (lf 1105927) (lf 1105927)) (node (lf 121506572181645) (lf 3490125) (lf 121506572181645) (lf 121506572181645)) (lf 139100905971869) (lf 123709622395033)) (node (node (lf 5033385995) (lf 1139548161054572732) (lf 5033385995) (lf 5033385995)) (node (lf 1035927981128999046) (lf 3342711) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 125908377247941) (lf 9298167940976811344076)) (node (node (lf 97316510998665) (lf 3522823) (lf 97316510998665) (lf 97316510998665)) (lf 97318524493969) (lf 1495254456089550916) (lf 16443547845)) (node (node (lf 31337759285257) (lf 3309867) (lf 31337759285257) (lf 31337759285257)) (lf 35737953558569) (lf 14564368581) (lf 68727060930637))) (node (node (node (lf 11208417415) (lf 1693419988264583256) (lf 11208417415) (lf 11208417415)) (node (lf 52231030431767) (lf 3408215) (lf 52231030431767) (lf 52231030431767)) (lf 11732412989545260630046) (lf 6107521051)) (node (node (lf 86321394720901) (lf 1153058960070918334) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318121808009) (lf 3441021) (lf 97318121808009) (lf 97318121808009)) (lf 118210990497927) (lf 123710025195679)) (node (node (lf 29139004465157) (lf 3277077) (lf 29139004465157) (lf 29139004465157)) (lf 483383) (lf 6375956495) (lf 16712081639)) (node (node (lf 119309428007061) (lf 3227955) (lf 119309428007061) (lf 119309428007061)) (lf 94300641436780481776877592) (lf 6376054807) (lf 16175194347))) (node (node (node (lf 40134925950981) (lf 2056315) (lf 40134925950981) (lf 40134925950981)) (node (lf 999886538786652302) (lf 3195235) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819226783) (lf 68725987057755)) (node (node (lf 25840603766799) (lf 141304224751809) (lf 25840603766799) (lf 25840603766799)) (node (lf 129204361715851) (lf 2031736) (lf 129204361715851) (lf 129204361715851)) (lf 119311039013061) (lf 123710025179345)) (node (node (lf 1237015) (lf 3293467) (lf 1237015) (lf 1237015)) (lf 12416622741) (lf 123709085556881) (lf 1117024664420122824)) (node (node (lf 50031738740763) (lf 3211583) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184537) (lf 1777753) (lf 16175194321)))) (node (node (node (node (lf 4630814725) (lf 139104933028069) (lf 4630814725) (lf 4630814725)) (node (lf 1279072873654468628) (lf 3408201) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 12819325083) (lf 136904298930391)) (node (node (lf 110511187435657) (lf 1711436586065756252) (lf 110511187435657) (lf 110511187435657)) (node (lf 30239321546759) (lf 3482023) (lf 30239321546759) (lf 30239321546759)) (lf 1613893) (lf 121510733389981)) (node (node (lf 1187857) (lf 3391749) (lf 1187857) (lf 1187857)) (lf 11142328842320922066958) (lf 129206375243915) (lf 15705358564)) (node (node (lf 118208171532423) (lf 3211559) (lf 118208171532423) (lf 118208171532423)) (lf 12819308727) (lf 6241853525) (lf 16846250155))) (node (node (node (lf 4764803079) (lf 1684412239320891446) (lf 4764803079) (lf 4764803079)) (node (lf 990878240020267148) (lf 3440975) (lf 990878240020267148) (lf 990878240020267148)) (lf 1135011022429913244) (lf 8265118743802991411352)) (node (node (lf 10403029131) (lf 17249001663) (lf 10403029131) (lf 10403029131)) (node (lf 22542605918217) (lf 3473785) (lf 22542605918217) (lf 22542605918217)) (lf 1026937276964839556) (lf 9298154428528259072156)) (node (node (lf 792713258540826760) (lf 3391755) (lf 792713258540826760) (lf 792713258540826760)) (lf 132503030849681) (lf 121509793849485) (lf 7449927751)) (node (node (lf 10330573011789929414664) (lf 3440941) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 66524279136297) (lf 16443482325) (lf 8389501029))) (node (node (node (lf 1122313) (lf 1693419988264353848) (lf 1122313) (lf 1122313)) (node (lf 10551960982613777399830) (lf 3391835) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 106115691372719) (lf 14832853195)) (node (node (lf 702640716170477700) (lf 17249050873) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 6789194545579406164104) (lf 3383707) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1646665) (lf 14967070879)) (node (node (lf 10182981059645553156100) (lf 3277079) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 1532087) (lf 7449665551) (lf 16711999657)) (node (node (lf 7969822186296669536392) (lf 3424565) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 103367511432038939215052822) (lf 16175194287))) (node (node (node (lf 40134926082057) (lf 1702428837122228314) (lf 40134926082057) (lf 40134926082057)) (node (lf 8191210140077751713934) (lf 3342691) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 175926223028280) (lf 68725718605853)) (node (node (lf 2080497675) (lf 141303956250849) (lf 2080497675) (lf 2080497675)) (lf 20133003300) (lf 13490495625) (lf 141302345474265)) (node (node (lf 30238247673863) (lf 3440925) (lf 30238247673863) (lf 30238247673863)) (lf 16443220149) (lf 132505178546321) (lf 1117024664419893416)) (node (node (lf 10404369013426501148682) (lf 3350935) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 9150418326558640242840) (lf 66526426882121) (lf 17248952529))))) (node (node (node (node (node (lf 141837671120900) (lf 68727597867109) (lf 141837671120900) (lf 141837671120900)) (node (lf 120407060603019) (lf 3506497) (lf 120407060603019) (lf 120407060603019)) (lf 4228341787) (lf 53332287332377)) (node (node (lf 110510650499207) (lf 16980598971) (lf 110510650499207) (lf 110510650499207)) (node (lf 6778429477) (lf 3359079) (lf 6778429477) (lf 6778429477)) (lf 106115691389105) (lf 53332555702301)) (node (node (lf 3154370575) (lf 3162371) (lf 3154370575) (lf 3154370575)) (lf 20133543972) (lf 6107537483) (lf 1153045214564942040)) (node (node (lf 47832447049751) (lf 3408159) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 1080987069898653840) (lf 8255299691))) (node (node (node (lf 13221568645) (lf 139104664461493) (lf 13221568645) (lf 13221568645)) (node (lf 86322065875085) (lf 3244363) (lf 86322065875085) (lf 86322065875085)) (lf 9224227824150619963546) (lf 123709622493385)) (node (node (lf 7379454317793767399558) (lf 139105067245757) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 10847144912192706764806) (lf 3277173) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 55530236715013) (lf 139103322218701)) (node (node (lf 149534722342920) (lf 3514795) (lf 149534722342920) (lf 149534722342920)) (lf 7010555477762724118670) (lf 59928551710789) (lf 7852564549)) (node (node (lf 1253401) (lf 3408169) (lf 1253401) (lf 1253401)) (lf 12819292311) (lf 7852499029) (lf 7584194667))) (node (node (node (lf 79187223900077411688054791) (lf 16577781975) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1302559) (lf 3195219) (lf 1302559) (lf 1302559)) (lf 35738356211759) (lf 6241869899)) (node (node (lf 13624270987) (lf 16846282975) (lf 13624270987) (lf 13624270987)) (node (lf 1333088032240467976) (lf 3219847) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 56630687899719) (lf 6510338135)) (node (node (lf 936845489248239752) (lf 3440913) (lf 936845489248239752) (lf 936845489248239752)) (lf 864788446912512144) (lf 936861435992506508) (lf 1958119)) (node (node (lf 84122774184073) (lf 3408175) (lf 84122774184073) (lf 84122774184073)) (lf 31339638497305) (lf 9003002018649834291348) (lf 62129856929839))) (node (node (node (lf 40133852209159) (lf 16712130777) (lf 40133852209159) (lf 40133852209159)) (node (lf 122606218076311) (lf 3408225) (lf 122606218076311) (lf 122606218076311)) (lf 12953575583) (lf 14967070875)) (node (node (lf 1171471) (lf 17249018081) (lf 1171471) (lf 1171471)) (node (lf 3959775243) (lf 1376296) (lf 3959775243) (lf 3959775243)) (lf 1477229061188665412) (lf 1585320401457348696)) (node (node (lf 117108257235077) (lf 3424537) (lf 117108257235077) (lf 117108257235077)) (lf 7852204085) (lf 1504262754990112782) (lf 16711983305)) (node (node (lf 32437673631771) (lf 3178809) (lf 32437673631771) (lf 32437673631771)) (lf 106115288703129) (lf 14967038151) (lf 202317723713644)))) (node (node (node (node (lf 9262121092) (lf 66528306044981) (lf 9262121092) (lf 9262121092)) (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (lf 8254873627) (lf 66526963769417)) (node (node (lf 84122371432581) (lf 16846119099) (lf 84122371432581) (lf 84122371432581)) (node (lf 125356406538405) (lf 3539307) (lf 125356406538405) (lf 125356406538405)) (lf 141300197695665) (lf 68725718556701)) (node (node (lf 96216999387271) (lf 3227907) (lf 96216999387271) (lf 96216999387271)) (lf 61026049810471) (lf 50032947060747) (lf 843877)) (node (node (lf 87421443301511) (lf 3522847) (lf 87421443301511) (lf 87421443301511)) (lf 7986421815) (lf 745559) (lf 8255266859))) (node (node (node (lf 11074183301) (lf 1135041811574325428) (lf 11074183301) (lf 11074183301)) (node (lf 121506572230797) (lf 3375437) (lf 121506572230797) (lf 121506572230797)) (lf 106115557138589) (lf 119311307448473)) (node (node (lf 2885804043) (lf 1153060609606975676) (lf 2885804043) (lf 2885804043)) (node (lf 100616656707719) (lf 3252619) (lf 100616656707719) (lf 100616656707719)) (lf 125907840344261) (lf 121510330736797)) (node (node (lf 97316511015049) (lf 3383707) (lf 97316511015049) (lf 97316511015049)) (lf 8781505959783715618958) (lf 1495245658989871172) (lf 2007269)) (node (node (lf 31337759301641) (lf 3522857) (lf 31337759301641) (lf 31337759301641)) (lf 16577388695) (lf 7852433429) (lf 68727060930661))) (node (node (node (lf 10134610055) (lf 2039929) (lf 10134610055) (lf 10134610055)) (node (lf 34636696870927) (lf 3342675) (lf 34636696870927) (lf 34636696870927)) (lf 34638307647519) (lf 8255168603)) (node (node (lf 86321394720907) (lf 16040845503) (lf 86321394720907) (lf 86321394720907)) (node (lf 11879653543) (lf 3342715) (lf 11879653543) (lf 11879653543)) (lf 5839052807) (lf 6376054815)) (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (lf 1080969475564830864) (lf 6375956551) (lf 16577847527)) (node (node (lf 119307280507017) (lf 3522863) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 5973401623) (lf 7449960495))) (node (node (node (lf 40133315338245) (lf 17249018073) (lf 40133315338245) (lf 40133315338245)) (node (lf 122608365592727) (lf 3514795) (lf 122608365592727) (lf 122608365592727)) (lf 105015642808479) (lf 9224371956933029609626)) (node (node (lf 17043571204103) (lf 17248821441) (lf 17043571204103) (lf 17043571204103)) (node (lf 58827831894059) (lf 1671244) (lf 58827831894059) (lf 58827831894059)) (lf 1477229061188665352) (lf 193520556818520)) (node (node (lf 954848893111279748) (lf 3162395) (lf 954848893111279748) (lf 954848893111279748)) (lf 11363716797751741415444) (lf 132505178579145) (lf 16712081577)) (node (node (lf 50031738724379) (lf 3391803) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 14430036119) (lf 24696987758)))) (node (node (node (node (lf 4630585349) (lf 13724936103172250435636) (lf 4630585349) (lf 4630585349)) (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (lf 12685107355) (lf 103972048137830297584173080)) (node (node (lf 110511187370117) (lf 68727329366109) (lf 110511187370117) (lf 110511187370117)) (node (lf 30239724216359) (lf 3408241) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620231151792) (lf 139103322218715)) (node (node (lf 711647915559436422) (lf 3318163) (lf 711647915559436422) (lf 711647915559436422)) (lf 34637770711055) (lf 12175328519691929477130) (lf 1892581)) (node (node (lf 118207768879239) (lf 3309861) (lf 118207768879239) (lf 118207768879239)) (lf 7986405415) (lf 1794263) (lf 16040943819))) (node (node (node (lf 1006706695) (lf 66528440148023) (lf 1006706695) (lf 1006706695)) (node (lf 121508719730837) (lf 3539277) (lf 121508719730837) (lf 121508719730837)) (lf 864795044787683484) (lf 136904298930329)) (node (node (lf 5033517067) (lf 1153060609204125884) (lf 5033517067) (lf 5033517067)) (node (lf 1035927981531652230) (lf 3408249) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 117111747289221) (lf 8265136760400524181660)) (node (node (lf 114908697043081) (lf 3178761) (lf 114908697043081) (lf 114908697043081)) (lf 132503030849705) (lf 121510062301387) (lf 16443547813)) (node (node (lf 48929945329673) (lf 3326251) (lf 48929945329673) (lf 48929945329673)) (lf 35737953558553) (lf 16443449557) (lf 8389533805))) (node (node (node (lf 13355901063) (lf 1693419988264583224) (lf 13355901063) (lf 13355901063)) (node (lf 52231030431759) (lf 3424599) (lf 52231030431759) (lf 52231030431759)) (lf 106115691405487) (lf 8255135771)) (node (node (lf 112709673787525) (lf 1153058959534047422) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653541) (lf 3473789) (lf 11879653541) (lf 11879653541)) (lf 126458200129735) (lf 15101321431)) (node (node (lf 46731190509573) (lf 3293461) (lf 46731190509573) (lf 46731190509573)) (lf 168229171806260) (lf 7449698319) (lf 16175128777)) (node (node (lf 828746454143238280) (lf 3277107) (lf 828746454143238280) (lf 828746454143238280)) (lf 94300641405253634983526424) (lf 7986667591) (lf 132507192090799))) (node (node (node (lf 22541666230281) (lf 68727732002907) (lf 22541666230281) (lf 22541666230281)) (node (lf 999903581552459926) (lf 3228003) (lf 999903581552459926) (lf 999903581552459926)) (lf 1581121) (lf 53332555816989)) (node (node (lf 2080514063) (lf 141304224686305) (lf 2080514063) (lf 2080514063)) (node (lf 102266259726474) (lf 2064508) (lf 102266259726474) (lf 102266259726474)) (lf 14027399365) (lf 141302345490649)) (node (node (lf 17044108140551) (lf 3326235) (lf 17044108140551) (lf 17044108140551)) (lf 16443187381) (lf 132505178579089) (lf 1117024664420122792)) (node (node (lf 10404368998033204142090) (lf 3277119) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 136901614182553) (lf 53332287348809) (lf 16175194289)))) (node (node (node (node (lf 9592613182896179576837) (lf 139104933028053) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 1279072873654468628) (lf 3424585) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 16845889723) (lf 123709622509721)) (node (node (lf 110512261177481) (lf 1711436586065690716) (lf 110512261177481) (lf 110512261177481)) (node (lf 56628540153895) (lf 3506545) (lf 56628540153895) (lf 56628540153895)) (lf 46734412161093) (lf 139103053766813)) (node (node (lf 149534722342920) (lf 3416479) (lf 149534722342920) (lf 149534722342920)) (lf 11142328850567594852366) (lf 128656552321162) (lf 1876069)) (node (node (lf 118209782210711) (lf 3260711) (lf 118209782210711) (lf 118209782210711)) (lf 12416639143) (lf 5973385285) (lf 15772246187))) (node (node (node (lf 4764852231) (lf 1684411688424226870) (lf 4764852231) (lf 4764852231)) (node (lf 990895282651873428) (lf 3457359) (lf 990895282651873428) (lf 990895282651873428)) (lf 1135012671898681500) (lf 9150593986187843240088)) (node (node (lf 11476770955) (lf 17248936159) (lf 11476770955) (lf 11476770955)) (node (lf 31338833174537) (lf 3506553) (lf 31338833174537) (lf 31338833174537)) (lf 1630279) (lf 9298167940976408625308)) (node (node (lf 936828446616682632) (lf 3457291) (lf 936828446616682632) (lf 936828446616682632)) (lf 106114751733905) (lf 121510062301325) (lf 7449927719)) (node (node (lf 10330573028832560988180) (lf 3457325) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 66524279136281) (lf 14832803989) (lf 7315693645))) (node (node (node (lf 13745036271623) (lf 1693419988130136120) (lf 13745036271623) (lf 13745036271623)) (node (lf 10551960982613777399822) (lf 3244381) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 106115691372703) (lf 16846135515)) (node (node (lf 918813498284261508) (lf 17249050865) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1400875) (lf 1179664) (lf 1400875) (lf 1400875)) (lf 48933166964805) (lf 14967038111)) (node (node (lf 86321931657349) (lf 3293463) (lf 86321931657349) (lf 86321931657349)) (lf 12483739828) (lf 7449862159) (lf 15503794345)) (node (node (lf 972878684850667656) (lf 3473717) (lf 972878684850667656) (lf 972878684850667656)) (lf 101717107875993) (lf 14967054551) (lf 16040943791))) (node (node (node (lf 79790579942186610048679940) (lf 1702428837122228282) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1351717) (lf 3391845) (lf 1351717) (lf 1351717)) (lf 21475369022) (lf 53332555767885)) (node (node (lf 3154239499) (lf 141303956250817) (lf 3154239499) (lf 3154239499)) (lf 164933992267812) (lf 14564335817) (lf 141302345474257)) (node (node (lf 47830433718279) (lf 3473693) (lf 47830433718279) (lf 47830433718279)) (lf 12148056213) (lf 132506252353681) (lf 1117024664285675688)) (node (node (lf 87421711769739) (lf 3375425) (lf 87421711769739) (lf 87421711769739)) (lf 9150449853405433495704) (lf 48934106505241) (lf 17248952497))))))
set_option maxRecDepth 524288 in
private def p697826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c5f68359075e2eea656c7cd19571bc4654cbbf0fd9329e3e68ca58fde2efc3784c8b8882235a21fcc8b0106051a21dc43f06b610ea651cac514e51dbe3b78af30f6e3032650c411130e2b4c4f74bb381062eca64ccc9917d9324e6498ae0993f1bc4535892515362bea64ec10d001d0246042809099371da438e4c998b66166264bc4730dbe067c13b4c9591aa235c3a78b04992718940c981da99232a5c3f84c8f86421fb4646c9c515ba2a52645c143028e04245d94bad8eaa2eb2644c4190826234a3ebcaf310062ba43eb8ae692d72afc537896a990f2b34642ca6312e92dbe5b78af28af315e45764c838bea1854385857b15d92eae1b884131755320636b88d508322f3a63fcbbb06fa21ca63ec9ff18f72b744c24c4d925e250a0fdc1fb189a164263cc3b118ef2b9c1558ae898eb1ba45328a69125e248c4c2896714bd31ce3e1856698e30a6418c4c6f90e6229c4694c6d921e001a635c12717af2f5c23c4c6988b611841af4b138eda2c4a633c785110131964878035000d308e61186ee98c710a4217835e92ef246c4bb4a5f82f209841c481c28d27297c3494c61955e292262fc17f038531761e8847c98b71f745bd832898b31d943ac871c98af28e456e8a1a98ab2dec3ee832e98a718443098c4b98962bb2628caf307a20f345af4c4f80fa070a602c7d9180931365248aaf12e1312e3b68af495872b145614c4997be12022bec57d15d91dce3b98ae693a327441ab4c478de22c6c4514c4581ee049a621c95516cf2c84003498d924e263259dc76316752916224818304c11f6e2c8894f158a29123ebc7db0fae2d9a620c1d90742078261fcac513a130f63ed87d70e3925be562896e814302845734c3b958e298261ccbd708fd30de2418c3597b21fc2619c3d10c2630ba618c175038530be3788c2d94da249c5038482985711fc614cbd7024d309e2f885e904ed30963788c23824e30865358c1f953a252260ec1271837120c5ebcbd7129130665f586f0982f11fc60ac92b1411304e032829903863046164896913572a744d54c0f97762bd2606cbf70de124264848a450b212d165368b45113d302e3dc8c098fda2efc3764baf8fb22eba603c8730bbe1d543b088d1180b1f5438e4c038b5e217a600c92714da1bb25ffcadd138910e64498438812302440074bfd94121bb44958a7097f725c455789d48d6b164c2cb86b497f31bb45fbcbbf0fe12fd654e8a9a97e72f4c5344bf184ee09e408681a297df0db44514bed83b6078402581a491cb239457a4beb94da249c503847e97d30f443098be788fa281c5f2c92714da1bc25f1c47d17c31bac5efca0717bb29bc5364bdb95f611fc5ecca9b17af2a745024bd594062f4e55d896697a3280423f4bcf8dae235446c879511212f3655082c9135f24ac4d74bcb8c522eea5e4c61f03b52f1e4928a9b0fe12f1654b8ad195a62b42049c09315d92f0e3f88bc18dce2efe54d8bbd953a29aa58dcb1b15a12eee43985bd0e5e20ba5dcc45f03220f6c13b81db176f196c2d98bb58bbe16625d9c08f001d2ec61d983cf1752075a5d7c7d5175b1d8438e4bab873a0d7a5d4c09b15cd2e9e44e889f0e4220625d2c4c50ac52e8e4b78ac5129d2e8643987470e5e1c725cfc3a3073a23525cec4970936116422f83e906bd2e6e5cd870b0e121a5c3144b9b8daa1b643148b950e192e3e422884310820d7c2cc8b8f0e392e6640f8821103a16641af8b630dae210c23888d896f711ac5bd4b9795fa14840668330970f22145c34b958d461a5c2cc4b938dae2e4642188d4971320745c48b631086234a5c7c37b0e62171a5c6cb8b11aa23442388b6306be20744398371115d2e2e235888711a92e2640f881d0b322d8c5c3c6d311ad2e1621a842d06bd2e0e0ba814903522e060eb8ae096ff1f7c44188d28deb18a437a888511a918a630e862896fb234446c888716f711c41af4b798296053c5914207840e08f25bbc4a3093e2c8e0038b230b2117ce42185f296eb1c2438685df0da618a6314859896e7043c085800e96e30bb407d831e96df01dc03c8b6e96831d943b18b4096df2bb45b6c77115cd2dae3a385490a9a1e5c398871c96bf2d7c5734b6986861d6440187d516cf1d9438e4b658ece1d6c38e4b638fbe1f8438e4b619402120a5afc76f15e92d7657a876d0ede2d025adc28b16b3201c42f4b5786062d564bf89bf953a26fa5a9c8a310be2b445698ab696a300cc007446588ca2ba25a7c6e9169b14d45a5ca6716932b4c5184b4793022d165378ad896871d643ab8b4195ce01f45764b3f90062bca59ecaf30fba200a59dc7570e392ce616f8302966f1b2c3744b3594f61c52599c2e1063d2c3e3448b0f160e29145628aa28ee71dcc5764b318d2a1662597c0f502492cb63908729060d2cae003891712292ca617082fc964f1b2c3774b25961e001c591ca4b16432a4c4884b1f9062234258ec3d907ca0d7a58bc21f162e1bc258dcad314cd2c663eb8ae8962f299c1f6cad312f50f861f683e106bd2c5628c85489627217c57a4b118c36189c2cc4b0f8cee1a0c2c84b0d85fa0c0c392828a96171a2437845db8e760e642ed8b098b22291c4868aad107d2c1e2d3881a960b0ebc0c9884c960717141c1882c9603183c42a4aff8c1e139a57ec0c70a412bee3dc87f095f3217c42a838f107d) (q (ReplayFast.packedGroup 6 0x2b92369c6d315e11bce3798af08dc31b8c12386e08dbb1b74572426d84da2b9236dcaf10db62b9236ccae50db22bc236acae50daa2bc2386c70d15e11c163828af08e071c0c578470b8e162bc235ec893042e148c35e443988ee10e25cdcae515ea2bdc5cd8af086772ba4575833b15e50cce1998aea86732bac56f833915d123a657a88e915d524065758af512022bc21a0caeb15e60d04573434595e62b7c1a28aea83b310d40b0835b0b2a1ac4414823f048a171c05e84b3012e003c10a818f03b136ee42e8db994d22ae655d8ab89b6f235c1d488d09b6b1edc3dc86b395ee1acc5774db38252049403b80f5066509de13b81df04f6030c04b433395ce0ccc5744db18c56187c2cc4daf80f601dc57686358c6a2b8264dc8d711b2220c4208c9a9b5b221c6838495086222a41af8707109618ac2cc4dab80f204a26d4c36902b5369e319863715da01e45704da591062dfc459884319f531be215843106be21146374da381ee0492626cc4d0ad136861f483dd06bd0aae0c882ab07be0ec26cfc3eb02c207826cec8f7172a1c226ccc0e91b3125ae404814f0c1a25aa6cdc97b15a625924b5c1c512d6217a6ccc1e5023e02e44a18add1275273e14d8299122924ae49589ce8a83150406b80d1001e021c26a85029afb1dac6be4d9783b22b826cac7ef1b2704946c8ca9f1b1f29bc4a54d8d9012202c4ed4d238176348a598c6a11661362e3a3874911b5362638c871b0eed361e2b687090e161a5458842739b0201541394d85828e035c64e814493b7276c1ab4d838c261bba6c0c27304f217ac0d14d7f809203140074d7d8ebe1c726bdc0c505f135e6181830705c20b94140828519c935de1e784809aeb33140944d0787b6341a6b9c441089635c61398ae498ab044c105846904f1100662a8ae887ff10041ac83fe9adf24ac4b64d6d83ce07945904d6b82f62442525ca4b0b2109d613a8ae49ad309dc5724d6792061c2a48fc91f03c625ec11040a181422b826b2c17b0c02070a53cc7bb14f1358e24e84f0887f10fc57249258906281449289490251358661c81289abf34fc094467d8cfa07a41104a2394662a7456b4927924e288a6aec85309e12fee1ab8bfb03f9356e225847e9ab315442754d358b2234d44ce4d0187b2340261dc5910da230ec5234d57898613ba6aac7bb1aa7128429a49118b22292c54981771222001a6a8c56918ae13ba6a7c4c3098234bc68d8a3b169214ca6a6c1e903ca2dda6a5c4a11a6614d46a4cb49143934be2b38d2f0ad122c64588af69a8f0f3c241454d8a9a2bba197c32f15d1241e4838006996332c418f40a5801600340524d45801600340514ce795d211a46734497892e2baa6a1c3e307de0d7a6a0c1231a7f24ac4a6446f88de2ba269ec0f91839026604c808d001d0cae1958ae886630cc45744d3b90620ec2487caaf121d29e640388a292271b6c47588d48153244c53c40a7815200240534d39831a34de2c8895b1a6b2b1c52349158e2a24540034d198a4e3462699c61509e1268e57b88831165246e48d89a29a630d5c0c68a3993a62b1c4ad492f8242250c4978a390ad2159c2618d2f8982346a5ebcbd7025134b62838b769a57159c626c123189a28e2694c4df0ac1349e1ab899d158e274a692ca050905076e0ed81e10096348e010800e9a430ecc1e783d115ce2b840f08d1f811202540074d1d83b62b8268dc5070a12338e2c8871519c6292a68cc49d0a4a171c40288a29a2f1b6c46b4d158f9a1faa50fc6c111ad248e07b8121128a251c48f892312f6259c50f8221038613c40f281e902ee05ec5bb4d138e8613ba688c7c1060d343e686843108560d7c58e8d009a1b126c24b8459163929e653c87149a17117c1ee849894ef29dc38a4d09898215a2683c3e706bd341622c820104ed340e283850b16ed340622f849899ff10ac22c849499fb050c0a38109012133ee356869b0b31025e0458097001d245e48b895699f31edc3f84cf780f6049a4edc9db0b22246c52749d793ae0d5a67ac35f170a208445b4cf389560574678ccf11425254e557895299e3244c4aa4cd7824e335c4a34cef8ee2251a590cb2106ad1db6579876d15d933b63ed815c99d7082c2134c9d821232724c7c92b131d2466003891b123133a626284ee921b243450c4ce788de0d7a672c3570e2a275c671ca9314f132c665889c48edf1dbc57a4ce1895613c266fc9251441328e40c871519462a8a590c0071642275a196c32d15d133761d781a299b707fc11e4cd98fde215439d8af88137026c53dc33519a5245648a8a6314f5335e4918a1f09e130fe2258c3e99ab262c51fca9d147d334e088813c99a3227463388a2999f29a43b8cabb143d075e20b81ff04062ecc0f081d7031e064c0c8800f0b320d7c2da837900651db63b8876d15ce0f3c57a4b918882112c5c88ae4999b1f0c3f64cb5800e32d45064ccb81e6049a61fc7dd15d1279e27884ef0b5a131462143d787ae0d5c61f89e69993018c277803f024d331e0938cc598421bb2621cc4302b52e4636f8b9099870d5c48d89da99831f343f74cbf940e263412e4cbd8bbe17ac0ee4baf8b4617e465c46bf8d961bb235dc6bf0b2a1aea401cbaf100532ee201835e99731f6c0ad4cb795ba28e265acac5120d32ce4c2892f14ca1bb2658cadd13fd32be2258bea9777) (ReplayFast.packedGroup 6 0x2bc20e5c1cb15c113e627c8aec89ff13fc57644f589ea2bb2311cae10c462bb2312cae10c4a2bd230fcaf10c3e2b8230dcaf10c362bb2588caed16222bc227dc4fb15d918de57a8af10c6e2b82316caf50c5a2bb2313caf10c4e2bb2319caed15e218cc57a463d8dc6069c26e863c8c7f069c371884f0c7d18ee37184dd109e18ea06ccae315de036456f412d825a2b7a11cc23915c508ce1198ae2845b08b45714235846a2b8a117c22f15c504e609c8ade844f089c57140d595c6035456f412b82562b7a067cae3019e2b7a069caef01a62b8a34bcaf70d2e2bc2279c4f315d91fee3fd8af289ef13dc57645018a022bb22b6caef15e215b4576457b95e22bb42bd8ade8af32bc42bc8af28aff2bcc578857f15bd15f6579857d15bd161e371811d0a461f942c346f78dee2bc2437c86f15e91be637c8af08e031c0457847fd8ffa2bca37ec6fd15e1122e2458aea90e321c457a47f38fe62bca472c8e515e5239e57a88e715e123ce57a8af711e62bc2470caf111c22bda47fcaf515e623fc57548fd95e62bd447e8af091e32bcc57a88f115ed237657a88dd15ed23d657a8af711ea2baa471caeb11c62bda46fcaf311be2bda47ccaf315ee23e457548ed95e623b457548eb95e623ac57848f795e62bc447b8af691f72bac57b88fb15e1240e5758af112062bca477caeb11de2bc23ffc7ff15e52c0e4278b029057224c427882a8c83213c26e81a70c81241642788930fca11dc37189048eeb137442787e50ee9039610b811d0a4603923f1cae916e62b7a1a7c2b9023a1f9423b834e81c3085c291811d01c11de626e87e505721de226bc4dd09ad136626e84d886130c243f287e296c72d8c574482f912620ba147c2b9051d20b6427882c970f2bdc5c38af086530ca45744245848a2b8a5b2caf516ca2bb25c7cb8f15e92246449889097272bd45c98af08427085c1094211848e085c1084b7d95ee2df45744b8d95ea2ba45c68af696ff2ba45bf8af68deb2bd457b86f515e1090e1218ae2847f08fc571423b84762b8a11ec23d15c509061208ae285e70bcc574432386462ba217ac2f515d10bde18482f6916b22d457b48af915e2bda456c8ad15ed0b461688ae685a70b4c57342ad95d20ab457342b585720ad2167c2cf15cd0ade18482b6855f0abc57342b386120ae415942b185720c24158484d909e21320d2c2470349068e0d381a2887b085c449843c96f72dec574443b912611dc10b843a87f3069c23b82b907f10ff642782b9034e0ff21fdc84f057211dc1fd442b95ee10ac5754b8b95ee2e2c574488991122bda104c20915c5083e1078ae488c311845754487890e2baa242c48515d511ae2358ae888b7116c575445795d2115c575445d95d61174574426f84de2b92135c26b15c909c61388ae488eb2b9423a8ae888df11bc572446d88da2b92234cae508d22ba2233caeb08ce2b92232c46515d5118e5758ae508c62ba222fcaeb08be2b9222ccaeb08b22b92257caef095e2bb225ac4b515dd12b657784ad15d912de25b8aee8973137429184b8896712cc57644b195de12c4576487390e62bd20f0c1e115c107760ee8ae083bf077c570449189222baa24cc49915d522de45b8af6916722cc57b449b89362baa24ac49515d5124e2498aea8b0b1f9426e8523023a16122c0c6e30a461f9426e85808efb137442787e505721df22c4c6e3023a1f9426e85888eff0ae442784dd0fca1dfa2c1c6e3023a148c26e8582811b2bb40468ae6813f2bb456f809f15cd04de09b8ade826304c456f41d383a62b820e7c1cf15c102765768adf013a2b82049c09315bd023e56f808f15c10256573809515c104d609a8ade85ab0b5457340a181422bb2042cadf010a2b9a09dc13b15bd029e15c81a7023a1374053434b86121f9408e82b906950d2615c847706121f941a4429185720a423bdc84f09ba0ae43bd43ff857211dc42781a707fd1dde15c884f0fca1dda29dc53b15dd14e629c8aee8a3b1474577451f8a46147a5cbcb9715d1146e28d8aee8a33146457740a3823a137415c80a28343069c12381a081c7085c29180e281bb085c08e80dc81bf148c08e80de822f0474123811682330c2408e8118827b04f456f427984f22b9213ec27d15c909ee13d8ae4827f04fc56f4145828a2b7a25ec523097905ce10b817282e3069c0b8416f842e069c0b744bb89ba12ea310caed0c422bd230ecaf10c3a2bd20cec19d15c9067e0cf8ae483272b940c98ae082370c24123811a869b0c243f28477023a0d321a3c30908ee0ae408e83468287050c56f414182822b7a0a3c14715bd2e7657a8ae5173a2baa06dcaef01b62b8a068caef01a22b7a06bcaef01ae2b7a2b8caed15be15c4577457595de2bc42ba8ade8adf2bcc576856f15dd15ce5778af30ae62bc22bbcaf315be15dc577462995ea18a457845378a6e2bba359c6b315c514f629e8aee8d472bc43518af68d632bdc3588ae28d572b8c57b86ab15e12e5657b8b9515e11bee37d8af08d372bbc34d8af68d2b2bbc34a8af08d5f2bbc3578ae28d5b2bbc3568af68d432bbc3508af08dff1bfc578453f8a7e2bba353caef15e21a9c57b46b7842e148c37186b68d731b8c44982170d711a7e57b869f15c51a76577869d15c51aa65778ae30d522bc235dc893042e1b8c29186ba8daf1b5c57846df8dbe))) (q (ReplayFast.packedGroup 6 0x164c35b46218c4218b42cc4ae3980a36da3bfc3830b8a05c23bec77f0e2e1df2570c4970936115c58e41d995da2b8c57081d915ed2bae6da8ae295cb36cc575427795da2b8413b8ae495e32b846d88af095eb36bc5784ae795ce2bdc64d8af49a1b2bac5788af71b5a2b82577caf51b4e2bc2574caef15d22bd46d28af698df2bdc57a8c6f15d5342e57a8da115d50aae5708ae715d20aac5724b3b95c62b846cf8ae695e72bcc5788d9d15ed2b7e5798b3b15d9150656f8aef0a822bb2683caed1afa2b9a61ecaf3187a2ba2682cae11a862bd2680caf515ca342c5754cff95e62bac6b38af081332bb404c8ae699fb2bac5738af71a1e2b9267dcae315d634145724c5995e631645734c05980a2bca0edc1db15c1244e5788af312262b920d3c1a71b022b92139c1a704e62b92673cce715c933ae6758ae499eb2b9468b8af098ab2ba462a8ae499bb2bac5728d0115cd336e5758ae51a1a2b9a04bcaed012e2b82669caeb15ee33fc5724b3195ca2bbc6c28ade909f2b846838aea8fcb2b8468f8ae689bb2bbc5988af085731f9442782b91b11029615c84dd034e029208ec2b909ba04746a24c9995de2bc46c38aec83af2b845728adf03ae2b8a123cae1048e32625d6caf3175a2bd261fcc3f15e5024656f809115cd2ece56f8bb315c132f665e8ae0993b2b9466d8ae2992f2b7c5738cfd15c9325664b8ae499272bd45718cf515ed2e465c88af49907213c5708c9515c91dbe3b78ae6887f2b8421f8ade9903069c66e409b95c22ba45738adf01362b9253dcae715d22b7c53d8ae497772b7c5748cd315c9224e57a824711262eec5704c7f95ea324c5724c6995de33ec57b4c6395be3274572480395e6200c57a4bed95c2091c5f64b1395da2c4c5794bb995ca2b845dc8aea98b731a45754c5395c6318c5754bcf91262f3c5784c4b912632045784c27984e2b92620cadf19062bc259ecb3d15d1303e6208ae0980f314c5794bf195e6301c57a4bcb91262bd45e58af09793224c6074bb1912631fc57a4ba995c22f245784ba195be069c5f88ae48dc72e8457a46b595e6316c57445238dc6148c44986b4880310045794b9995c22ec456f47e18fc22ba23ecc7d915e51f7e3ef8ae896332c6457947d58faa2bca441c88315ed08a61148ae2846f08dc571422b84562b8a0b5c16b15c505b60b68ae29083210457a420195c60804572420395c6080c5724825904a2bda431c86315e921864308af490cb219457a4827904e2bda40ecaf5103a2bda453c8a715ed22964528af684c7098c572426784ce2b92132c26515c90c9e1938ae8908b211457a419b83362b9221acae3086a2bda410caf510422bda414c82915ed208e4118af4885f2bac2178ae2842b091c10a416782ce2b820afcae102be2b8a0b1cae102c62b8a0b0cae302c22b820b4c16915c105960b28ae0833306645704b0595c22b944278b04831f2b840c78ae4838f071c570419195c2064457243df95ce0f7c570484390862bd25c4caf715ea2bc45c48ae8910b221457b4b8595ea2ba45788b9915ed221e4438af688e711cc572447188e22ba2435c86b15e90f6e57583db15c10fc65708aeb07e22b9a1f1caf507c62b821f3cae107ce2baa1f5cae107d62b9a1f7caf507de2b821fbcaf515ce0fdc57041cd839a2b821f4caf507d22baa1eecaf507ba2baa0e4c1c915c107460e88ae087eb2bd457083f515d52dae5b58aee90cf219c57a476795ea1d9c576475f95da1d7c573475b95da1d6c57a476b95da1dac573475d95ea1d74573486990d22bd2436c86d15e91d86579876115e91d8e579876315d92d065a08af296bb2d74579475595e61d5457a475795e61d5c57647f58fea2bca5a1cb4315e510c657b843115d52dd65718b8515ed10ce57b8ae308662baa454c8a915ed22ae4558af6846308c4571448989122baa216caf7085a2b8a214cae308522baa27ec4fd15d918e65768af50c722b825b6cc4b15e50b361668ae685af0b5c57345038a062bb23b4cae70ed22bd23b9c77315e90b7616e8ae6851b0a3457343e595ce0f9457543d995d60f645734b1d95ce2c7457543e195ea0f845734b6995c22ea456f43f395ea2b9c1f98aea8ecb2bcc3b28ae696bf2d7c579481f95da2db4579475995ce1d6457946a595e62b7c5b48ae68a8f151c577454b8a962bba0cac19515c1135626a8aec832f065c570408795da021c56f408b95da022c570408995c20224573408395c2020c56f4205840a2b8a105c20b15c908361068ae483ff2b8c0ff8ae4864b0c94574426984d22b92085cae902162b7a087cae9021e2b7a084cadf02122b92089cae902262b9208acae9022a2b92086cadf021a2b92088cae515d2044456f463195e21a94571462f95ea207c57b462b95da18bc570447795ea18c4570443795c218ac5784217842e11dc21b47dd95d21f74579413382662b7a16dc2db15cd04be0978ade85b30b64573433595d22b9c19a8ade9003200457947f78fee2bca19bcae915e60cdc573434395e62b9c1a18ade8ff31fe4579433d95d22bcc19e8ade867f2bac56f833f15cd123e2478aea891b1234575469995e21a645714b15962a2bba103c20715c515262a48aee8a87150c57745458a8a2bba5b9caf516ea2bc22f9c5f315e91c1e3838af08e131c2457841d583aa2b8231acaed0c6a) (q (ReplayFast.packedGroup 6 0x1c2c31886991cd31b642cc4e679cc6118462d8c531ccb0fa424d4e638932125c1ee8c529cc3141c28581fa9cbf16b400d815c9cbb1954326825a9cb70b841814d11850234424ecc9d906ad396661086f09caf33145974e0580ba381272ac2031ad1394e62d88451ca3314c24a4e4f8cb6199c11f4e4d82c23472725c5970bbe392646888d9083e2242723c241047e00a40b84e4584120902721c5c517d939060a6814f1031353e6a785689c7f00840714a3191aa210c5d04a2194ce29ac5698a9d1462288427784c309822bda71ec46711ad26ee16589bb15a6269a71dc3bb0591274656289d0970701745c14907958a241a71cc5050cdd38de23388d898c316446308a269c6b2b0c4a74dcf86420b946e74e339a3a05cc011c1df00463472718c6370e1938b622c8e2c9c5f10cc24d4e2d88be0d7a715c5331a3638a614282ca9c4f090411f80290efd38964698e239042316a4d4cabb1351272e54e89ca9c43159c28285489c3f35a41148b809c3b03e40934e1b840208fa70cc3d100f22f5a121c2150485385e1c087370525385622b845d06bd384e232832e88370cac197841b05f138463bf88b69c1f19b410a4d4584f635146b84d238092348a706cb190f3a0ca24fdc9fd13f534de69b818a9c170bcc1944d7f865235fc1974e0980960ec2703c0f70acd381603d80770c72077a701c07b16d938060b181dc9bff1ed43f64dfd88ea0cc26fdc0130b46310a6fcc751056937de03b8df5825237ce6c887ee9be3220c5b24def94c6265a6f6c3cd185d37ae39388a290072394401429f853e0b226f4c6130de1327e3438c9e9bcf31a44564c65955e31926f2c61116d9378e2fa86f09bc301f416587ef13522aec54c4ddf8c2618443b94ddd94d62a6e54e8a9b0fdd376e1838dd993762b4c6484dd794ce375656989ba9ba70f443b94dd18e660a426e7c2e3139d37364788b3e82df170c0b74dcb8bde136a6e4c6d515e1371e2f58b949b8b17d43864dc3832635a26e0c1ff047536fe0c982769b5f30a46bb416b91be05aa65ec0db001d2ef624e8542957f1bbc55ecd5f14e125264a48bbd0ddd29b6505894d024905ae0b58b5e9297252c1838a6f1381282630786130141248e12280bd047d16360ff823e83b318ac0ec416b924636d40b5881f18b21fd430788830b1a36bc4578671100a0ddc1c188290de229c45368a0b14de253455f885f10aa0f4441888d10cb6166465e86df00ba31122c6c60f06c20d645ba837d115a19c43788a6714e229ac5698a0b153a25ec504894d14420894110847f090604a40928dab1992004c20380ad0772093c2c649239b6a05ac1ac85790ae62af41b88b7506f60df462c87f5110622b43388b950de6235c46884410be22ea403c83d10c2a248c63580f908e92af655e8dae9b63206c42d4abd9b6a15e40b58db10de60f4430a8dab12922a7455e87f518b2220c46888af1b7b20c4402885a9b6b2cfc6d9c7d518b136c65ca87f50dae0fac62c888311a222bc2f88383175136be68f88b29b5b1a9c5b58b3e9b4f11fc6d2ca051b432a744a48d9f81f204926cecc1f02491636621858d17f5350e358869f0b312bb6073832c82d705ac352c8df0d4925b633886ea8973033c06a800e82d71ff44b6816b18b20a346c4837707020b72146c37106f20b720b5c57f02d615f44b68b5f0c1e15dc34386f114e2282c504835915da0ecc1e88d43051a0dec23f84410eb231643fa82b711062dfc46b8cbd10990a366a18b5f0afe05ac2be860f0aee1a1c3788a71141628241ac828d001e11fc22084b90eb20ada25cc7dd0fc60cb417a8c58851b350c5af8aed07a20ecc2bf816b0afa183c2bb86870de229b45378abf06b20a340b283850eb2201415b84b910a9350e4b68b5f15da0f441d980551a860dec5c04d4396be0f445cc83831a852bb62bf816b0afa2d7c30785770d0e30ba11aca0b1412120a117c3eb0c5905ae0b580cf01aa003c096835916ea15f42bf896d16be183c3ac8c590ffa1fd411a822f07d605840f0862d05ba17941c0863b0d6222da117c0cf01aa003c1ac8b750c1e08bc57686c10d96220c0ce884d11a108be307822f15db2bb44028d89910622ba11ac35916ea0b3402a82d10c5a08bc5768805116e08d41c2422f8d821b2c13a8883045e22ca316c161170105ae2be896d02d615da25cc8310c5905ae1ac813d09720dd41bf816b05ba1f8c3ac8051056d12e609e835916ea0d6c11d82450cc2030c358821518c60a3401987650971312662486ee92db15fc1ac805d01222da409b8131180e36245ba8b5f07a225b422084811406281c55d8a6f12ce29b40e286f1029219c4122496d87a225b45058a711b061b0436581ff04f125b6504896d090207140a4823b019207fc61f844b065936262bf85770d0e2da46038b5f07a230ba6c3c8c51159361636088d89b032cfc61ec763187935f612c855f04b92bde29a849f15ed359e4bf8a33953a28ca6a2c6670425350e46f88af1a3f220c62c4d178caa2fea687c0ab001d274e56389d306ad28e6262818b14720d5a64dca0717ba1bba57bc5350a66128468d4aed87a2360c6dc885e8c5b0d6446f87dd0d4a207c3b28c590aee15fc5bf88830c1e11d446886cb0dde29b45378abf0c5a20141be8b0310be22cc1e8865b16d232f4370462d915a22bc32d8b750dc2) (ReplayFast.packedGroup 6 0x14411782dd15031ccc1494a7f8c56188c2cc4a7d8bc6166253bc4ad0c56140a53ac65b0d7129ce3db8a6f8252298e6c78a9f0fe129764618d0c94b71c6c72449fd91ca2fc20ebc22d03ad25664fe8958933327f44cc49b793fa26da4b0c9fd12c129365318a4c94af298c52d4a2b94c628aa50aca631429257e531895e94532a4c51449959526265249cca93127126ce54989b2933f2a4c4cf4a55955e29da4f0caaf13c10d5e557835694a72abc6364a11955e2a92507caaf1421264e557899293df2b1c4f749df958e277a003cac7000d282e5638a0e92a32b1c4a849ed958a27b24cdcac5133502e650580b8808f282c023401f9416007a4c1ca0b130528d65378a34948329bc520498194de2602523ca9d148d24d654e8934925b2a744964a4f9576293a4f8cabb13e1177655d85dc92772aec49d4929957624a2485cabb12151e4e56987928e5b2b4c396465995a61962208cad3082124ce5698932923b2b4c48e4a4995ba29224f2cadd13c9250656e8940927f2b7449f493195ba24c2490cadd12411e4e546879294a32a3c3c9474595161d12527ca890e89292654387448e5b29fc3964a4795061cb24f9ca850e5927c6540872c8e2b29f438a49ef94ea1c524f6ca730e29196652e86588bbb295c2ee49e594a617724f1ca550bb916c652885b08b23293c2c849e1949216424efca470b2110464f7841093bb27cc20849d593e210424a0c9ed08210e6e4f2839a927f278c1cd436f93c20dba49ec9df06dd24ee4ee836e86af27541ab40b9928202e249ac93f017124ce49e80b8926324ec05c4047926a011a496c933008d24a64988046924324b4023401f9252007a48ec91d003d242e490801e800f242c0034ce18fa2338277ecefd08cd34364708d0c92f71eec4bd4ae791ba2b9a75ec6cb1d792ba646e8ae898df23746374f3b91ba22b2724c5971c913c4607b8f10970b23745c24b8d91ba2e325f8c84317e1361e46e88b2979f165c5e74c4b8b2e312a45ec8bd1b0d2e2646e8b889e732cdc2bf46f591ba1bd20ebc22903ad3b167628efe9c97178c72545418a7e15026e2c60f1b892ebe3098bae9883184c6204b9987a22e625b8c44d16e13cde1e7885e9e0b238c7824f0191c63c0277cc3331df12b861998ae09cf30ce473c4e67920239e26fdc8e91ccd06de0db8dfa9737237c6da446f91e62e6a155c46f05552dce4738b72970f23845c34b158d362c523ebc3370fad3cd60678c9c9727239c5c94da9803236a20b7c03102dd32062f88c809e67118c1964f31887e03445d94f2f8402370e36f8dc287b73cb462983db08be1262796c497093611644274e378d8238da795c115001d32f60698cbc9e53058c0af84ba9e4f058c2cc4f258d123b2a791c6af0d3a1662790c15f04793c7e122824102be07fc0074f1d8292091278dc2971a713c6632d85989dfb110462d825f02c23bf278bc2970591392636b88471c913c5651385169e270a5c18c4f118d96308a787c88711613c362dc85989223359448881c29e170b844ec4d7b9af60cba784c28105953c1e0bd86c904c13c1677a8eff0862316a781c18504c13c0677384310856316c58e84989dc33b847734eff892e1264215884e9dfb078c11f4efb8b92166277cce8915c20f64629490f800e243c5644ef7886210ac1af4ef58936125c1f38c5a9dbf0f6c76f4ef3943a13c2778c5f50c1e1c2a6e5c5031b96365a777c3a318a53bb638687091dd71b4c5884a238bea184c38649858442097c63d897892f7128453c8a230a69259624b849906e210f41ae83fc92c725944b18ad315ba25ec4c28ee982960892773c49b092e0f9462d4ee58a6a35242784ee38d96360a770cc5307b23b7e23084989dbb1c2c31886990dae166276dc1c3038a05e40bb814d02962c82681c5331a0614d276cc49f09e13b5e0bc8d8c9dab126c5c0837b02e53b4e76780d701a21f8c768cbb302893b3e0a3814302162eca670c7cf0e2a29cc5628a0d19c13b362e1823c9d97183c764ce590251108e2328ea711a60cbc062842305f1259e4b38abb13113b1e0f08b81051a179415681a488af3a2442784570852125a762c45d08ae213c1af843109353b0e384870d1d831b4c5784eb781ee1b2c75b4eb381ee1b2c7594ebf84be078c11d4ebd8d1233166628da29d77105417c4eb98c1e1bc275bc60f18453ad62ca863a9d671a14758c6ed1d5f3084092490d8e2a134c4868a749d5b0a6c6724eab85360a5c6724e8989363a2424c4ea98d0a1bc2753c4650651284e5498a129d4b02f410a494d941625345974cb5996a12a2751c07702513a8621482149cd31b547344e9f90ea227a526ca4d0b213a76299850b0a12245274dc3bf1d3305e40e14e9782be08ea74ac23b0a4619841234def81ce0cba4abcdef12ad3a4e29985350a12142c25084a312293a4639582ca9d1f118c24c4e8d87da25124bac1fd05e225d453189b49d1727d42284e8988ba314a743cd1d17da3a162f888729d0701dc08f4e81946e270e50589c29cff014415a4e7d860639ee6ea89449cf3398c22b845d1a16314c24d4e77850a26ea73ac29b059139ce0a381450176038c004811a9ce3012408d49bb93760c1a6e7cdcf063d27164bc8963044209340e14985930a271412f831f0642079417289ce9cdf39ac31486991cdb1b543844e6b8e1a)))) (q (q (ReplayFast.packedGroup 6 0x281460f8b2e9fa7175c41f4fd1937e28125f0cbe109053f3e598808701263d4c6318142933f267c26e861d0db21c2a4cfc70d0e121b54314495d831a0aa44cf895c9f9b1f0c18f4fcb88420be2798cf31166129660a786830449186652c86189f931a9c7e14fc7828e050c7e2c0930fc53e267c481de9f8722b445985430b823f061be882c9f7f03f47dec1e504bd3eee335823c9f5f1a9c7d74fb9810605126d6c8f71b593ede0a5807303893ed6404868f11453ea67d48b3e9f67206c2558a1515513ec60f28b789f5f22b47b085429f5b0f2c7d5c14d038937366e68fa996322eb27d3cd630a993e9663b82dc9f4730547c34fa18012002c08d4caf995e1bba7cccc151ab513b602184ec9bd32ecc0a34be996ce1a0433a8a4a92c70b8c18145778aee2fa47c588eb11be258c7cc80d90d1237a24b1cbe912c615dc4018f9901b2035c7a980871f16237c34481450fc6013c6ad86cb1402281c1f68bdd044a1bac0a485f50c26365a7cfc283060d3e762258f07149602a47c8c2e50f9e0c7a7c0c15d037d30be7c8885c97d33e042bb8be9185e23ac7cdc6db0e1130be2bb8f811f3203447c18be901b21a246174f8391be2cfc60287d50e621cbc2a188ad110a14825f4c9631f3203647a980d10aee200c5f48f8311d61a2446f4f998aee3e042a4854d0286031c562814689fb15dc27e8ade9f2f12ac0c68961142d3e566388319052e34da27ec087012613f4007851d0a8d3e366618ab5107d3e1e2258d769f0315dc7c386711f023e2c4758de98aee258c401881f1a8e281c6f48f53010e2cc26f4cbdd0aee37a421f4f8192c63e1c3388577100630bc47586db0d52137459f8b311f0a1c2c2f28c050faa1d943988d47014a28047c083ed0a8e348c11081e304e930be2bb880312c63e343078c2e9f1b0f441e78b6916613e1e7c3881f0aee3e1c7c588eb1f1a1b2c4b186711006351c5038bdd0dd6184c04e81469f27351c4ff8bff18f62804568844b04be07a40f38a4b13c22b24440889f113a1ef46c680a9052e1f4419047878f0e227a7c8c07d03860b241ca829b107d3e1e7c6867112c615dc4018f8711d63ae45388c151a8e356c7c7c1470286042c0484f879f1a15dc59f8c050faa1cc47c34f8d8ce2258c2bb880301b203447a9803517d23e2c47586cb1f1623ac40f83cf1a8e28045018a0707da26a45ee8221044a1bac0f481e50bf2184c302859112b224646d4801305953e2e59f87d515bd2fa601a8f8311d6237c365860f0dd6299c5388a6b07da375460a8cdf044208940f281e71a8e02145f48d5b0fba043c156832f0656100420d844105be0d841f5878108fa0b741dc827f13ae0c145b387bd0026355c0544be997d2052c0a6844916413e0e59f87c30fba30fc60287d518b2041c38f83cf08f227fc5018bff1352373c03a8f7d85060b2a4b1c577100623b47be8b3f0f861f7460287d518b22b7c397873112c62dac6e2854301b2035c0688f530a42165c2ca86690cc622b47c18bb31da23b0c027863b1daa3e266cb83e702e53e0e38f8b4107a6190438186891f05258e2bb88ed167e301439887d512c63e1e2a3865d15fa050a4b1c67111da15dc7be8b3f0faa2b7c40180d901a23d4c4b18bb31da23c140278f850d96183c3748a6707da08940a48d970b661ae42cb863a9f0b137436b89c58c3e1c2a4b1c0d911da15dc7be8b3f0faa31643ee8671180a1c7c0838adf0f86200c5a083d30c2a3e0c35389650882316c79e8361052e0a6c4b189c517fe0c7c17082e519c9258e4c2896303ca079c76d4f83820e1b2c3748c7514e229ac4d7892b1ade337c16581c509e20a0c140814f1b9e12ac2268f7f9426275a7bec8ed08ce125c24c83710aee2cc47988803167e30143ea8c5915be1cc41fe80a506ba0e847be8f811efe151a7c0c65d0a413dfe06c8d23087a35c434d82129efb2dac2a18d230a4219ac6b84f7b8f6e1fb27bcc8ef1dc13dde36b8f758da616627b9c8ef1d853dc648c8a2d0a2d3dbe52a84d114a53db62328b63065d3dae4a18c1f196e29ac2b186ef097e17d42814f699d861c2438686d70b6a19027b3c4ad1622166436b87029a6701e46994f6580a2013c1d84f639dee211447186e318dd38260268e08958b01245624f618c5e207425d4f5f8f961f1c59a4f5d910e22ca7adc8e308ca31dc77b84929c2f385c01582dc9eb31a0c33b85908e671ccc16e4f578012003406e4f559bba360a7a9c0d701a2003a409ca4d15522764409893d850205341e3893d1ea326ac1654f4f8fd635e47a6c9c315413d2e44285989e93220c5454e1785ba1ccc70b8293086222da00fc14b0506007a7a3c8f50866398c459849b083e342a1d4c49b093210ac1d4835e9e8b097c13081e503ce05e45904f4391c610c421588a91b6e0d7a724c8f51c9222cc7a0c8871a153cfe02e81469e7b0c8416489a913913a866ee86ec9c9323d42498e23116d39162d48a4c9a1b16ac2554c6d8d5a2a125f8c7a70f8e1fb256ec197032a16646298e4506bd0816629824504820584102835e95a70914750823c958f242426389ec958b009c0074abb8126003a557c61119552a966c88126953b140c3a387310eed27c64f88a989527052c08f8a8f9d1a0892546c9010c521c2a545c7690eba1c72544c4b10a992a1e2cc8a85895a1532541c009009e) (q (ReplayFast.packedGroup 6 0x40462bb8eef0c1e03e40928c1f14d62c2c47c8f9701f204944a3860f00f2307c5358b0b157226a45e98d831d961914363868319fa29341e98ab3185d3f7e405903a97d313042628be89ddf15dc7778fdf20213bbe3078577202201ec81883db1dde360c5388a6b135e35bc66f89489ddf118c47687dd205e125c7778e36a06315dc808807b0c1e03e4093894717a626a43b889492061297e07381208a7f15dc29f8a5f208b01ec586c3cf1249297e2bb860f0a7e297c81e8eaf208a018c037904714ce29c46ea8c151a7e120c23f8125078a0ee40768b671656275c4cb84051619411e37786f10d1211d482150458aee183c29f8a5f207a04a46b08f25183e110453586ef2087237c81f503d81f2049460f8a0514d6120c23f86ef0de20f141dc84430d8e402e6618f5894bf15dc307853f1d5e32f401a8a5f00f20f4476581291ac2251c60f8bd314d607140e18d830b520e4432286c71a713abe36580f71d5e1bba52fc60f031e297c08a8cf300f60f3c0948bd7183e11045358def84f61b043774cf3822a063c04482ad045e100252fc60f1bde03e40448125183e281453586ef0d82402a29fc5770a7e297c679903d11f21f742328499092e3bdc1cf83a316fe108a820d03d11f240fc6c18a711a7e36aa81fc6c10fba347c46b503d80f2183c3448eb914ce29c453583ed15a234fc66f8a5904423ba40908d5701e603b448c84ef0982164432b889d113e201c3d587149fd701e4751894717a626a43b8894894bf15dc29f80790c1e03e409489451286251c60f8dd518f62f4c3b88a6b19e63eb47928feb0d96297c3748f010d060f4c7db8e169fd715dc29f80790252251c5e9860f19e63eb460f8a6b0ee226a44a28dd51fd60f4c27781c503860b247db84c1098a053c14b8e171a72407636186e89fd715dc29f807919e63c9480a4e178cee13bc27884c11eb224246618a0d1fd6396a679c5770a7e01e409489470ee226a45e9860f202225261e984f1038a0b2c74885ad00360a04679453f8c1e15dc4a4853f00f6385c7928f111f2d114669b825b04c2079c2284e17997a3c44231818f203914fe4a487f30a7e183c2bb83f1207a1b2c81f87fd1fc61ba434487dd08ca3d6c70b8d23065d2e0e5c18260a07f1ff422b503d87e225243f987fd1d1d25263078577129201ec788903180f640c281dc3c910bd25262bb860f20761b2c4a48b2e964b15a418e84c105c62c9281dc3f1205d40e617e903785ca02a281accfb109d40ce0c7800ea03b04546b88201045a213c24843db91da0f6a7d3c07b1f4d3e5e47c8cc99dfe3cb422f8ef68fe740742bb807b1992183c094894717a626a43b884ef09e21fcc1e982cb05923a440e281c3050601042d683950bb23e5a3f9d01d0aee01ec3f98cc9206323b47828f2507b540be4768467093140b6538902b9a7e3872814c17300120462813c7ab166940966eb86f0a0473754183502183fe1f9280fc6810cea164280ec7f31b69406e2dc863a9b6b23b46da501994e2405e69f8d9ea02b23e467e501385ca0c72808c8ed1dc1403e3938d0c9b4b337c27747f38fe615dc6f78da4a01b12ac803ca13149537be1e7807b0c1e04a47658bd7128e307c223844313521dc453582cb09de13c437782810ba2169432289da9b6701ec3078fa69b4b1fcc1e7857700f6332423a87dd1a8e280c50289a9183e0b2409382951bdd1fce2bb8db31992183c3f98b9b200e017403c806300de40245388eb90dde1a243608cbd1b4a402e0c7847f090611041d98a8304f5402660a8d3f1fe604940758b2aa00f183c0948ecb128e307c33a86810ee2281453584ef1fe61bbc2e88a4c8fe715dc6d98cc90c1e1f5c3f98b9b08ea3f9465e86891e4a1bc4031806f14ce29c41f68c151a7e0884112847f09063ffc203836507722c827f2c2ad022a0cba6d9cdb31fc94016100835ea00709ec20e82749fef0ecc2414fa781f23e9a7f2c57719922cfc3ac876518b23fdc7f288dea0031e6c58188b49fff03b40924fe58c1e3f947d380e71ffd3f9623a860f00ba01e47ff80e7024a307c5028a6b09063ae437783b30ce21a2436085490f363f9458288da9fff11d4196832f05ea0bcc3cf82d1059a0ab463b800f0a8e15241af8031096e20ac1c2843b04623c8c36f82789ffb130c2734ff78aee237c7fb8ffc9f4f049c7d38c249ffb183c0948ecb1f4f251c33887711f4d3fde031806f1fee03ac1718e7d024a1ef44a28c1f1baa281417e847f0906111c22183c51ff7275c7fcc99505153fde3078b2b16ce3fcc5038bdd1d721bbc33a86811fe939f60758e7c9feb1b1c5254e7d85c639f40924ff388fe120c1c484431fe30f144ec4fef800e26727f6cb5910be2cd450a8d0c9fd71c8c2554fe982c20d7a7f3c4c119c53f965c0862d02be058c14984bb05ba151c156851d001d3f7e03d8eb6999333243078fde9fc729c47f0cd3f1b453f7e2bb88ed167e1f7460280f50d961d94398807b024e250c60f8cb714d631cc37485050ce2150a7eec0e7024933262bb8fd70fba2cfc66488de9fb7281c7eccbdd164d33263078fdb08fe120c2228449078a275c4ec8cc91d721bbc33a86810d922932664ca7114d634fc66f8cc91fb13f6e3078a03140a281c3b88c1f17ba332475c86ef0cea1a043648a4b1fb304a40378b6701d204927ebcd5b1fab) (ReplayFast.packedGroup 6 0x42fc78d86c7217b407c85d90bca17f3ffc094806100da246285ecf1b0d86164285dc6050de142e660d8124874b003417a80bb06560cb41d282b4a16f19c485acc2d0dd9037606e8483124a00445028a0700c2307c5ee81250dda1bbc07686830cee42ce2fc8b22a163360c53890af982a42b61e8848280a30cb40288328a157101c11050a9879a08d2853c3cd214b01dc49250a3885e0f9c0b083849ed7150c282851d012e3dac09250a18766217284fc9af14e13ac63388eb0a13b064c0ef509b85c62d9a84cc9d7099a02a284bc29b212b0b8c18e50939986407a848c2cb05920a144e7508f92560bf415e8318a11b02a459a8a4b03e62caa845c9d1129e056a844c5f9210f181452550858c0a17e45d785910502416448c4c0198020bf2841c28305022c82600cc011381420640387bd1145328e3448303060e089445182e506d61ca42d78ca2a0ff27840ab8a52a0fb0c8483dc9cb131541ce30286ea9e371bb437785f9203d054e14181531e360b0a834c6891d6141960c782b6a0af29647748b22a05f184c7644d3d888611fa3aad065048914de1e68924880310042bb906900f634f43aa88f110061f745d6907320ae220c83a80f7024e307c5358fab115a19c429b8c690dd21e844fe861105e634127d5c82110c22dec5bf4e7f997a3c7a574c6b31f551d5673f85f7080234f4574857720d201ec82b875501ee049c6638c1f203e281423f8483088a11248174755880241a469e87dd20ae2eb473f86030bee18442fa8ae90aee01ec23a87550dba1b7c2cc8d750f0201ec33886890cea407c0b18a4b149a246c514907b024e250c4a38c1f196e26a43b88a0520ee13ac2418563093a0ecc28285170a9602ac0ed507b81ce03cc076832d065e246417a82f300223414007804d03c1415e36086cb08ea1d5273fcd3d0aee41a403d8f1108ea10043aa8e0d8d822afa3aac755175a23943ee88d911ae21143ce8e0d1cfe0cb2817c3c119852ba669e9069080215dc47f902f08ca2eb45bf905715d141de26184c5166a0a1416582c707160aa2817c07b175a1e046fd86890252251460f83ed1baa29ac112822120ee1ba430885f70c060fd4817867d03ca079c4f089091362253c17890799b520bf283bc8ff0fba1d545d684650d821b2c71b88d7108a1e7470682b500a23cca83ac6dd0dbe31a42cc862f115941ce5d687f51d7a220c468884318d141c6459906f91062eb2836cce91a7128e63018f0b0caa07d451c8562a0d7256c0c54f0b9a6e29347858c709f572dd445b4ebd975a1fd444188d110c222b2724c3c71f5534f62bb906900f6100472480f9024e307c5028d3d1d7a417e6b0892520be111c22183c10d0619dc66185910bee1b1c6114ebd90061acc4728bad0fea220c45988ad16ea21846ad847311a534f603d80f9024e307c5028d3d08fe0f041da844319863af46118cc70bee407a75ec6c70d86407c2c88603184939262bb906900f6100447f80f9100637ec75e86111e22308c61286710d12392477b88450fea38da75ecdfb07ea40bc75e8f04a0d310045af5067888e4172832cc7f1e45418e3f2800f02be0782830c4c51241417e07c8127183e29ac502894507da249423f84470886417611286ed0de2168c1b285cb0d86276a271c6cb0ad22c9427186e8a0b7318428b505985c60bf282bc8451ded41561dc9053888e1202827c6df04f54136236847306bd3f4e42e8fd309dd3fbe7f782a8a0870b2c4d48946a07f266450b44018c1e15dc7578400a04f0ee4777c449090133ce241847f078a0ee429fc44513ad10062bb8eef080201e41e8853f160a1fcc0938cf3185a360a679c60f0ab608d451284ee960b0f4469e453f80f2409a200c5771dde183c826853f0fe62c1403d806300de05ac67390430dde29c460a812502d615dc07380ed16ce120c1e283b90802275c63b8cba960b15dc777904d0a7e1fcc09447fd879e08d23f9c60f128e307c55c8a6b0dde1b0423a88df0fba40fc46c83cf1062217229fd04d0aee3bbc29f87f3204e017403d806300de183c58286ef0ffa3ae2582ca6714e2375460a8d3f08fe120c09283c5077203b45b38b2b13ae265c202830305fa1ef414547fd8d1233cc33886c10d8e11d43ee901f123202ac007815f048a08f410084390eb208bc58287fd11b1409e3078ecb0252358433a8681128a251c60f8dd50ee228145358d5709061bbc1e283b90d8e407c5268cc3080a0c0c3de9026a09b15dc777853f0c1e40f482886b3209e01ec81e80f9024a307c53586ef0d82412c0ff820120994146307905100c601bc82986f12013402453850538cea03e40929009183e29c450286ef0d8e4122828c0f91846309409386450d8e307c5029048a09f03e43078c25184619143638127183e281482486710d82412c0ff8201209a0f3c69e504d82d61f941af847307be064413d8a830231412e1208b7508e606446b450498d0229347f9503b83c22e042f281a49ddf3bbc2bb90318c1e3aba808c6830cee3d6469b891903ca096a777c5771dde183c808903100f240ec09483d3128e2f4c4d48771038a070c7db82cb0592355c27884ef029e0a140228395208f0aa42558a151341410663b832ea077404423185771dde41048184da59b4a29aa818d01108c615dc3f9903100f60fc43fe8498a0633bbc7cb8f250aed))) (q (q (ReplayFast.packedGroup 6 0x2eb4441907511ad3d5e03b8f109c2f22cc45b8887110a2084317835f0b322114706c6df11b134ee3088e4907a613c427781c51f6e0b2474884c1029e12ac14b8e17141a1ba4361890885ef014c17b86b321f610cc45b88050d5a10041a080f91c190bde3568401068203e4741894715722f4c03b805321f63d5c3fb8adf0eae1d8c5b6888305660f4c30982f7115a22cc0e188051dee122442d848502ea34ea706ce83128e2ae45b683d30c26217a356c05308020d0487d80f90d5a01ec091894318f6404470686b3086622cc443884f092a119c3658efc9c1b03e403d8123183e29ac4a18c7b128a37544a38f57220a24ec70650118802404483884851dee211481c906f115940e6453881d180a234a808c3f5080231a4312884310e61fdc4528e2492771b2c3b889a90c1e13c42778d570dd2130426286710d0619dc7ac9011116e201449d8d371e2f0ef478b493b84c2096c227840703ca08646619083079224ea808c6770d06292c77b83871af240443918283207138362338e0d04f644740c883f5222d383623386df0dba31a488a8cd3092a3bdc0c88e0d1ae1447613d8279190602f4336911b884a084a88cc88315bd1ab62b78053080243ec3fb8adf0ec62db444182f71f8622b445980c10a322c0c2448a7f03b50bde356853d0f4202fc17b835b085620b445751179dee125288ac4891eba213a886c4ab141a3ade48484c9120d383605e821280a710041a090fb00a601ec75b86111e2201ec3088ea3128e2f4c233910d197a3fac7069113092a08b4629819b1ad1444e1d98d0b038605d467d510d9d46307c535861116153ade200834100a601ec87d80f9024625144a18c1f07da37545ff8cb714d6443475b83f5221e034c3658123128631ec7888cc70bea19c40ed823322233bf424a510f8d961a2433e87ab044a1ba42fb86030b22292c4ac8a291b5240d418387bd0151443688883f5221a3d5c0c78467221d443603d80f90246307c535894507da32f43448221044a119c0f18149220a09e436086e90bea4432888c07b01f2048c4a38ab90ee226a43078f251aae13bc65e84c1031e119c88783b3109e0b24165885d08060a5c1408f8ca21f1254119822d1702348c6b8510d83b604740f051078dbe166213bca7f0a3209da029c05316d93dae36e82031caa013c13c40538ade10041a0805301ea1b2c5978eaf128a250c60f85f90c2618145ff8cb714d61bb43388675149629345148adf0f023dac24e9035166a43ce40387bd21e540d63e8829b0ace0c7405b851684ef13e453f869d0a85054e6cb8c0f0349014e2008341220e32f401a80f9024a251c60f8bd3135229ac029861300ee0f4c6c186f1038a070c36386c30d02407c69c815312b20d440ae4053a20e32f42b7818f0116119c884805314ee442c2cc8a7f0dbe40d413b510b8dba3952884c27b1ae21b741138a7f1b2d441e7ab868901f241a409286c1128a119c1f6822103c609e4882c0bb0231440e55c885ca20337543d540dd879e037424189250156281c030806d17ba246437686ef0bf23d62614cc291a8d43fe404860910bd43f66738d70875b0eb415a50fb8ffe100287cc07b1ac143a687489d8a10b05d412c430d85fa0c3416250578442078c11280350d821b2c361905704ea09e400182e302ea063c220908506320bf415e81c2a1ef08940a4810701fe415c37585f50c2643d60c78d96a0af08840f180350d821b1c361827520ae063a879c2850e5943c60378b66a1df08bc82650ed8c1e3b2c378806f20111eae17287ab060543ae14283069707299c53883ed131e2e0c11250e985c62caa847c9c3211d439e35388b6a1cb1b6c7c28708a1c735b410d50e180f6249286dc0571b2d434628c8adea193080c11e4fc98ca208827d7c077103d0bb600382ed13a53e0e0b18d9704ce08f2736c74d056929863548af114c2080c0898115001e32f47904a618d521bdc578820304ea072c0c78949997a08f2368ce6d15e115de66e8c5319b514566ea89c6880310042b988eb167a10044758573100615dc4a490d1167e1f0c60280f90e3e1d94092807b079e25144a1894717fe32dc4d482cb05920a0c1408299052e0a6c6e7844b08860c2c84189d31986298438a851518e61594499865109821b426d6c245047a105c21c417d923205f46614c39987204926cecd9d1409252686884010ae6240c4a486a71b5a2cfc3a38faf1f921dec7c1873121913f262b98c590eca3f227d7c6a70ae62eb43ca87971f5e00b42a14949880215cc6da84010ae6200c8688577120601ec86d80f7024e2cfc4a18c05196e1cc44a490df0a861c0c28286c118e5437e26e86d70e15252620089030ae615dc40190db167e3014398871f21a201ec07b8127128e1dc44d48bd3128632dc5ff87dd0f8617d486f8f730a860f4c4a48fb70a0a070c6e7825518e5437e2fa86a91f0a0f4c7db896521bb11046e750db8db6119c38486a912ca3e1286cca150955435e38290cd0db2058c86a8a771b2e1d2c0c784daa1ab022c04b90d3997a32727e4c7950f2e3f22868c4010ae63e2c20088eaa19f294c5228356a19b39a438250cb86ba10e2864c0c10a85431e31a870c9f1317ac2f38f890962140a862cc990db21b5426e8b110e1910062bb84010ade3e2c47688df1006430e40f90c19a8e28145038c1f17ba) (ReplayFast.packedGroup 6 0x151c6e5865d0b7e1ae28b3c6cb22ce45948b486b914fe043425885bf1b95458e3319162a2d71f44054516998c645928b3c6cb0d1219742a384b118c630cc8b2c09d027d458e33488d08d5b1ab48ad515f967641346b4515b8ade014c20088ed068a03e48ad8c6d0fee2b7c3b18883162a16648b0844108ce121424386cb116622bc33881251286307c63d8a6b04c21ba40ba8b6d0bea2c0c3098d1ca2b72db4200834501f20d04476856f00a61fdc56f876322b641a48af85490a9a14743cd8519095a16648b0846708b6121410a8240a2c3235c2f488d2a2bf03e4758515d852e0b128adc6c10d96119c71b88d7111a222c3cd85490a8e19c42dd84b10d721664415829110960d7c851861300ee30928acc5990976064c0139056a2af19c46ba5155840234128a9c10505320c8228dc5490a3615328a8c12f20ae318a8a7c28505894536073914d012604fa8a6c0e7020e04fc02e8087013a003c1e681c52297052479a5149827e15342588c629f8322b47e088b28a2705340a58cc313b216442898b2aa28f213c24a514594da290a8a1c161085e09128a0d0bf1e3544fe25f8568a27b018c0788126a26b064c5d981ff04e92aee0438abaa1eb18446f6505782be365a7ddc18f047a347412284171a092f863388be08a37146c5d9813f18c612dc0188fbb0b31146e79a851b1e4d3b5e631818f04e936fe0ce827a94b70b2c16482992105215e3118dbe80a7215c89a84010fee014c2b990fb225a44ec82b833d068603641e78a5b1a8e137450089ff14063b0c3848dc507da375463d8bd313522ae403e86c10db6070c42f87ab21ea44dc6b2867d1dad415e87d80530ae6100489a912d10ae411482b8336a27744b435390f70e1a3da42ca85b70a8622b4060879b0a41215e029857321f6215c8965139898217fc277513783ce113412f4857a26a10041a0834506761fdc029857321f6215a725c7ab19c319f4671485790ae1a9c52d84dc90af01ec07c8123128e1dc44d490f71d86215c2cd861507a613c41658285003a338252dca5b0dae1dec38587191c9544d6029857321f62ef65de8c990dae13725d2c18b0a2e2e92899c4c3189944c60168f609417282c255512f81522ac2896cb7309ba1b5c895c61d0e1544a60f28f70a23f01bc59550f79d861c2438686d70c8143d608380ff061a4394141807d2121415e07c8d9d1ab6120c1e890e49f872cac5668b3511023bae403889a977b3264775870c961f1a9c384870d1622199433188ad1f861cd42a1485782461c2438689470d8217d43b88d2b09e214145de42b185020f24165408b81e203ac5b34053a1f610040298345067a04d404582b1175a2db444188bd0d8241d4225810708fe27fc5038c7b17ba098437786ed02ea17d4308867110ad22f65d6888308021fdc46b88d11086218463488bc90af077c43688ac8a831a6c44288ac85ef0d6410b42b181161004029834501b23d4c09a834302560cf43448b6d05621bb45338a7107da30541108d5b08fe120c0f18d73079a063a158c6c10d960ac43788a6714e20fb460a822108fe078c2208278856317d4308818f04ea09ec0ef841d1a09022e2008053068a03641a190fb079e120c5008a03140e375455c8bdd0fee022c307885d10be20c45968eb90dde1b0436586c711b241341b08b0e811710043fb808b00a60d1406c8343079e120c5038bdd14062ae47a9813502560cf487d8adf0eae1d8c44182b105ee22b4459880506fa215c10b883119110bde3388c6905ee1502158c6c10d96234457182b1109a13543f9c19d00b503763388b0f115a22dc1b0911e81171004029834501b20d0c7a9813502560cf41e7848314020fb43448225029237543d58a0717ba280c5e989ff17fe43dc82b86eb0bea17e430986051f2643d2029d0fb00a6037404587f30d6643e65d6904f91063eac45647f3811603740698cbd0802014c19d833716da01ec87c90a7124a11041c483b307821fcc191c18f022a413c19147f381ee1b2c7578445198e17dc8494323831e04547b58d710b32089c23b81da81171004029833b066e411402990fb06461fcc06e86b308020cec65e833715be220c4598b750466429c0ca808b04ee365a3f9c40106760cdc2b7807b0c1e04a475787f28a7b01ec3078abe86471004029833b21820cda06ec40100a643ec06e87dd22522eb44418fab115a14f463487a110860c8c5bf512980a60374200833b066e44545b640dd8802014c19d833721f6411406e90c10d821b2c23a87dd222f446446b511580f604a460f8a6b128a0fb434490f9124a1bc437682210712101c1e085f70c0619444ed40538802014c88a9117197a0d1c5af80f9024a307c5358a050c1e3abc37786c108fe120c22083b307a202240c78d69044e2e02893c4770b31208e42188450b32208c1af5125831e2e02891c88f0cca0d7c42288d8a23b11045c888d70dba166288bd11500a6445c88e8b5ea24322b440e88211166085c644841510821e8438e511f910e085a88ec60f2079445e029834708011ab63568400a22b10043568052a0df22144594feb84c205dc7a246ad868e207a17bc5f50dd5014e87d84010682014c35682f70c2241bc35984331fd641c2837c6ad05ee1844200834101f23a0c60f8a6b128e1dc44d48bd3128a375403b805321f634ec7ab84670fee)) (q (ReplayFast.packedGroup 6 0x21144348e508a433c8c42184b50d9619c40938943183e31ec53586e90bea18441fa8bb1179212540b084411d7d12d62338e0c81bb009c20088010fee1ffc0b780530ad61acc2a4854d0e6203741a1877b0e361d248b185210016032c76684ba81bb009c2b580dd08021fdc3ff816f00a61ae425a83368ad70374200880102de014c3de833d0ad60d0a3dec0dd02de100435c9051066d1ae658980dd880220040b7805306820d146d9833a804f100440087f70ffe05bc0298027068a0cf41a180dd175a1e0435c88bd11062c543609075020e112c37085c910861ef449d86710dd2180c5d2847913fe280c63d89a904be07a40f28a4d0b222e9c03a806912312e9622583b507822e940f48984974b293456689d910fa0b840f38ca1226d24ee45988ad1912208410b47bd8896041c5388a6b182a263c51f847904c244dc12f83b507820f344eb89d303d20794514895b17491ae606e8bad0f021004013834506860cf440087f70ffe05bc029868921ea1ef42fa85f70c061ae42a4854d0f3614745d9893b0906281c5ee86ed0d821b2c46888d710d204fc13581de92771a241d983b5078224ec52686c30dda29c460a8d5b08fe44742e181e08d731e043de86030bee17d434490f50d72120c85b8a0114061b0c1f68dd5135229342c88a4b12b22e9c03a806916ce0b8c83c8224974f0b24165829b050a2cd235cc3b3076a0f0449d8a4d0c861ae42dd85bf0a8e14745d981e092771a2455489d9088611fc50083ed15a22e9c20782208f7b1a243788a6714e229ac6ea8ad1182a337c241847f076a0f0422189d913ae1ef403a80690582416459547bd89e213bc26180a90f7a37aa06ec401004e0d141a187ff02de183c1e784831402280c6ea8ab910be24ec59680dc93fb16bc1b68cb892771004013834506860cf4400816f00a615aa013c40110021fdc3ff8053004e24ec6458b5f117a2eb44418b1520ea0d1c7d588af0dc245844fe837116f5322e013816f0802183c645903d066d322e0138b13a08a05ba49dc02702de100449d911516bd24ee3078b0b14e230546a38b13066d009e0b7840110021ffc0298341067601ec0948945128e307c6ea8bd313521dc4535802712761844278849d0a9a19c437486c11a7622f249dc02702de10041a0807b0252307c53589470ee2250c63d89451baa0cec40087f70ffe014c808860f09e212742a68c8b01f224ea58fcd6d13b212945264a758036310a013c16f08020d0419d8d6302de10041a0807b025225141f68689044a05247928c1f14d6251c3b88943196e2ffc6ea833b1002014c1fa8a750a9a03e424e910f09e217d40f08d1d004e063c0514a75880205bc1a0807b1e4a0fd40948947135225141f68689044a326c0a48bad0442307c5358943196e2ffc6ea833b10021fdc3ff805301f229d4887859b0b6616ec23381e11a3a151c08e818f0a0a1e6c00788d700221b0437485630bee131458f50ed838a070c0a7906ca013052c5b340dd8c1e120c5018a0715722f7442f86ef1d72201436380dc960b11b468248478d8619dc3744735888e0a5c19044b5868e40c425a8079160912d63599009209643b40ff8203096a220c6db8276896b1acc290854b096a1c7442388490b32170457444b58e6a12d4574884b0b31402607c860f0d82308c377806f00c64022876c8d92096099482681ff07d61f9431650738866450c62d906b94a222ca7e0c1911ded322e2338c690dbe45847a18a51910e451a2b7c6df22a215ba44ac875191519762ac84e68ad70f3c3078d470cba15ac5018c150d8e1b0c33886810ee22ae452685490a9a217c5ac8505093a225c44a84f109ce01d4261855917d22cd41718a509f3b01ec7c9c0f9024e307c5028d5a9c7b413446c453b8d8e1b0c29d4d6381f201ec30886891849326e140836505952c7e65c81ed188529d607c807b024e307c5358943196e2ffc4a28dd507da1ae453a910f0cbe38f2589c6891e4a018c87646ad8ee2358a32ecc9b1a8d15be89a813e8ad7351c5ef8eb88a77180c52644fd8886276227cc18f1ad112b64048af882df014c200856f02de0cec19b833d0fba1ffc5b68adf218231b44418b150b324584220847501ee30e213bcb75116505be2b780530802456c356834302de237c63687f709fa2db456f87630eda220c7e0888318da2c542cc84ad22c21acc2418a03157209dc3098be110ba1b0458f4277890627fc5ff8c7b088217243118277020e1b2c12f826117c207a430285030a761e8416f8f94895b179c2f688d084ef188c8b48193209a05946cb416f88021ab41a1915b0ade014c3ff87f709fa2db456f87570ec61db43c082770a921534282851d0f36146425684b109f2003c2cc882b052217248b0844108f627fc5018a0718f62ffc65b8bd315722f740b7865d0c2645345898b5910ba202441888d10d821b7c37586751f3a1f443a0856a8cbb065c6cb81df02c20e741fd416f887619748b4904d07fe05bc1c2465d8d12041c36590731f2509de3c086710cba30cc79185c90ce209dc09f80e722a2112c3658f8717c228044ff8a030c0a2b4463d8bff1352097c13081751b2e077c0b083fb070e0e748b08875113a202c78581f503e6296c4e9803920d545460c991508cbb19c4619867122ce2f842fa85f90c0a19740838f928cbb45948b4810d0962) (ReplayFast.packedGroup 6 0x1dc2fa8ea3128e2f4c0e183d30de93d0689c8a4d1343268483b43a983463bdc21984310856118c13d8d690226084c33683a89c230ccc66e43a991f6118c67a88d5173e0c941d441a388c6068c7088f4117fa09ea7a0d10f0db5384688786db0016068c7068e11221e118c47d827b1ad20c94666ccf5170e446a0d1ce0d1c22443c23188fb092a0ccc7a083a1199a002400586db228e0ff40d18c8106b6165c109915104f1451e0c981d121db2e543834ccda21e1b6c887846311f612541d08e111c1a0ccc7a08339228e00340898c5504f2213c06480770346179438386a70f7204a48768d8f06622a7c66651478742003c08a818f033a09e41fe8b9506b60ddc109866d11613846887846311f612547a08e0d06661aac8a38e1107420ff41bb88b69c23443c355846311f612548a3914d03fe3844007811522b31b6c13d4e11a21e1aac2318e0d06660ce47a088fb092a451c7088245229a080c06d86db0e0e1c242c28b109c23453410186ab06ea0ff41d183a11c2205b4734859904f6454619286b8a29b1aac71388b6a28f118c4278201047e44760af81c9222b2ff46b8510f9c1a0ccc19c8f410b52118c471910f0ce241aa887ce0d06660ce47a085a908c6238c24a884f110e441c3608ea10dda1f243e28a7114d634fc5fa90bf21ca1c52883c8d719060c9413d4de383c22f746f150fb93062a8287ac0bd0052003a817c05d03bd3c9652f827a8b530f4c30980771d4634ec8178e4b1e4a251c2ea8645072a010469c8bd30b5207126fbcdf71c961f0c71b50ed852a34ea872c7b30fe1437e34186070de1429636082789f971ee43f54f419f963d0485250d18f4e1faa698c395008234c2852c463208723d424a503d87ea1252808c77916c621044694fcb88c623d4457886d09293f0e6c78a9f0fd53eee2f485f104f53e9e36e91069f3b20744574f2b87a63c92794c05f00d62caa792c0770c2604a4766c1c31d7f2f4c4a34e4b80ee184c55f4e0d88c6238c24b4deb81923f2a69dc3d300ee34ec1644db98d8e1ba26d9c8fb092d358e68588f5092534ee4d68d8f02513286338870c993301ec2784c8b8b6618ea633c441065930be3028b2298533a8c40f4bfd82263caa5d8c0bb220a002406f4ba598a608dc5dc4b1380ee40ba4e2c06d0506410c091496b8dce36e45ac45738ae627624a0cf1714b515ce50a84a88a430af418e440185ca1c52029cc530921009e013857300a623f489642ed879a0b2a06ec61d0e1617a42f58d1d17960e0c4394053804e15cc029852121f6271487d840101ba0d0c2908345079e0cf401385730ce21a9c35484dd0d2a172436b8d470ade28044ff8a0300fa18541f68bd313522ae44b58e4905923c5c6178ee905322ab455a891913a6277c17681ed088621ec4a0456f95e21c2a0b7c16f0c4e1c32290c0270ae643ec2b780530a9214842a6456fa1f6100406e834506860f3c19e80270ae619c435386a909ba1a842e4816f0896356c0838a0113fe0fb46ea8ad117fe42047c28ee91b9e1f443e787150ade019448c8a9383ca08822b7c96b1c9505be7348c9881bb009c2b9816f21f603747b4856e938b3da42a640dd81ba207a49dc7ab1cb60c0c1718fc2917b39ac3ffc7090c4e39a206ec0dd004e15cc87d816f214e431a2b7c0270ae605bc029854c8a4343447b344bb809e003a0b7c0dd080205bc07b84bb066e146e2258c38897705bc07b802709ba172406e86a90d4e19c46a38a01140a307c7418c2900c201b425bcad107da19f4110822503ce07944fe8b2b114622745668c6682df43ec06e802709ba15cc200811b07a2120c5028c1f02de0cdc07c811f00f2207a0b7c0dd004e15cc26e90fb02360f44852411b8db2271206ec0270ae6014c2008341067603747b9807701f2153424e811b0c2a335a08dc0270ae6240c5de40dd88020cec1a08027120615cc33886a70d52137434a85c90dae03e45de807b024625144a383ed1baa26a43d58f1701ba088486f81e703ca2bc41e98a5a81bb01ec07c8123128e26a478b877117a625141f690e51de20f4c54990ed044207b4848402780a610040b78801004e03745af8bad0ec21e0429084b7067a1ffc2a4854d0a3a127408d861100fa0f342788a250ee226bc6b78a69174e0b2416581c3038a257c48b8299052e0a0c140815d0b1616a459b818c823715345d9851b027e3e8408d84bb009e11dc2e18d968a37146c312856e8fff100425b833d0a4203745af8027100205bc02986711e4643d4312856f0ad71b2c29bcbfd1ab512de29080dd175a2d7c20088010ffe014c2b585490f3612dc45683471f5512de06e8bad08022004029856b0a9214743cd85190a0a15343ff87f716be05bc03d85210f021d8401388bd0a6e12dc36580f71e22049c66385f70c06250c4a38675203e32dc4d48a4d123641dc2b144b788ea4584469859910ce12da45ec54d1f4e3e742fa861122b212de25b85c31f76003a2b5c0dd16be05bc03d85210ec22eb4013840110021fdc3ff80530ce23c8c357869d108615ac35c87bd8d9603dc66346b988ea38322b5cfa71f3a17d430886df22b223443cd85468a4303743b08bad16be009c20088010fee1ffc0b78053068a0cec03d80f90ad61484359456b8a92153428c879b0a3a12742b58127128e1dc427886111e522b4a2b5c46711a6))))) (q (q (q (ReplayFast.packedGroup 6 0x29c459587c312564252812c3b30406463c013918b0f823f6c81282fea323009c3e08fdb05fe26e44e08bff17ba0c6c18c855f0dcd463e19e8111177612e40c7862d21f9463601386710d0e1a148c090390b32462e10186dd2097412c874c4b901aa3b5a7edc2e121d1305e40e88ac83e307c433883b300ba01f403a8069076a0f0403d83cf182e460481c85990c8630fc7ec8fdb004e1a1433f918b01a623c4838518b804e460481c85990c8630fc36586ef14e229ac60a8a3f08fe112c222833d13b204f45958a4d01ce142c8c4c4c10ac53f667ec8a9e9fb71fbc3f891891fb611fa0f8c3b300ba01f403a8069076a0f3c1e0807b182e460481c85990c860b040f8918b14e229ac60a8bf50fde1fc423f91898f0611144eb90e50f9202a2104c35f0412462261fc5f7187d462e8ba8c3f0de146263f8918704821edc5ba518795f603628c1cf230f6a1a7a81cc16308ee0782649c8dd19262dd47ae4c3f8bea180c0ef81e10b2205840af8919198602ac201800f032a0d7a103c40b01662c820f8c027182e01741d98207187e1b143648251207227640f8847f16ce281c5258bdd0c061bc281ccb2b149a02d4301849f0de22d2c2974c3f804e1bb45338a7114d62d2460a8a3f08fe111412789d9165602d429784e10ac5081e8c082070c5a2e040ef81630bea16643788a71131e2394365888f0fba2dec891886711a5223e2258277820e097a103d18102ea239413b81e10bea11dc378859914e2263c103903b00120154365825d0882112c61f8e10840f0d741d38845032a12e4103865f0cb62352103c23d040e383c33388d484ef23948c0816302c2072c13b83a7108a21cc8c190391a8641c213bd18102c61664321816111ca0d7c201888f19862b3c13b8027175a1e0444087c1060e227c8c2c9bf15ad460e4398761105d09de6a18276a30318940ef81e122ff065c0cc916e8f0b1e1443e51758d9217dc3744c179ada305c8ba917f230611144ec821f07da299c8c051839ada2f428c0c6f10dda172c3628a4ca2ff35b43018b16a2eb305c6b6917522fb299c1f68220a2f7156412e51758de21bb42e586030d8a32e260bc6830cee45d465c815b0d9217dc4a786ef13a229c42228c16a2eb19dc3418d6d22f611144ec8a4d0d9217dc377917514cd45ee6b6917988fe45de500917587da086a8b9c981140d2f4610f83ed17a145c639e84e6a2df05840af916d86be003c20180ab16412f0e3388aeb178544d65d9810901b245b48268161193a3c8c36f9134a2db07fc13c8d710dbe071c7918c9ca2cb19142d28590a2c715d44708bbd1b7f43dc5b94d738dbe36fa412c8df1eb914e62c681da861b237c60288b7116620947a540d39a862dd4216822d046610cc1868d730a72303c68e81db00ba348c0ba83a703220eac1d780bf01a604a44a18c1f1b1e31ec5028a9f22c6459446f916d0662236407a844b0d8209828b6cc3f01ee459e3658260a2cb1ee46ad87ed0f860cc28b1c8e11d861c1c36080f704c2112c19883270fba0d3c2c280a08a732dd4216822d046610cc6a1830d1ae610d429c83a703220ebc2fa8eaf1fa9456e69f8c1502520494679806300de45460748b669fab2bc447086d31bef221446a4539970237dc31b8af1086e18d447086d3110a43dc3378db70a7203043cb851e9bef348c6fb805d0bea3c426fbd04d1ae135ce1d9839f07460e841ef839d1ae6039c85c4d739ae237dc6b98fd508f137de6fb80bf05f21e64197834f220f237c5bf4df786620c9c1a787dc861b2dd41c38433046608b421680cf01aa12e406c8bb3032a365c5c083b31a0a0e7c1d183df073a37dc1869107229b1fbc88ac2351541441e3f18e11067a2c6475d8326861b17d401a91151ae635c423d8a0113fe280c6ea8bff13522ae488380fb10be0c34596828321060b8418d83030f5a273a88ac0e718c6441e22585f508f628044ff8a03140e37545ff89a917ba0c7c19082e105c60a6c6bc87bf1b9e441c5938634a20f01d452d4df78bea1f0c6fb8e1111be234c46c88850d822bc4883812b025a2cfa883cd73189138463f1833d065d37de3e187cd0f721f8c1988afb05be2df654b863f9baa0c0a2d4c8d322c2213229ec0e70753364c3f841a388ca0ccc24940cd91c6068c2198ef70856118c06683a9109e06440ef80231a3a446c02e8149025225141f6821b03c644521d4c0cd0752068c231853d06660ce424485a91ec61f7c637453d8752068c77b853d08c6384424c8d01074637da29ec4630222446c1cf83a1065e0c9c6b887991bd503360d18ef7075203342ca859708c61b7444288d5108a18fc8838f0489eb13d42a440cd8752068c21984311dee10ac231853d0742067c0c883ab075e16642cd85b30b6a446c70881750bea01dc7518b7f128a251c60f8d8f1baa2f4c4d4877114d62a7c0e183d30c423d045be80cd04da0cc2066c0cd05f13d0627787c30fd6211c3d38f40819b0b7c05f80cd06061ee42a5511b88c6443e19c84988a7b068c2198ef70856118c88781a3086610ac231853d04f635a408982128a7b068c77b8e11075217d4360853d00ee2afa29ec5df0b321b0453f853d08ed0ea636d83a8a21f044419c8d710932084c1cf80c9064d41de31788728753068c77b88fb1c22118c1d481750742067c0c883af09322e5419c87070e12) (q (ReplayFast.packedGroup 6 0x1748b7911b231e15fc1a2849904d605128c7c07500d201f421b8af10c6e01ec87b8fdb0aea1f343dc87eb152e375417f516f80f601f4034807500ba45bc87b85750f721fc4550892b231b45fc19c918788ca12628bfcfdb020e1f3418e4ec586723b1287bd0f70d2e45e63db8ddaa2df15fc1a28499028a0e9c027903a99771a2c591482f80fa01ec0f882c100ba0ecc0f0882f02ca059c65d908f06720d1478c8c8f0ae93c663868f190e15423e24d849908260e9c1af4cbb83e223ba417c07d00f607c402e83b303c220bc0c9818f18c6003c65d81691cd21664106846704f132ee0c7800f032238b41af820b171b1b6c13c482f80fa01ec0f8805d076607841608b8d105e0d841e4890119761c3438585bf1e3317ac78c4cbb920215fc2ba8c5b09320ce4647c7cd0f7232ec3f54b8d80fa01ec0f8805d0766078415f82c1070e0e241de8901171a0d7c61f842b0826126419c83450f6e041c3e68c8e987f316c24a4b8d920205840b4837b070645bc24d8c3f06721edc65d8d14905f01f403d81f100ba0ecc0f082bf058201a403a8b8d02d20dec84785990bd623bc385849b0afe20bc2ba508f80f601a403a916d0d2e1a5432d88ef0e16126c24a857f067211043da8d15020e3f6c8478aa0971b01f403d81f100ba0ecc0f082bf058201a403a8b8d02c645fc2cc91718d3245b63698beb91de1c1a5c6c3b303c205246b681730b7e2e347b9857f0aea1a443da830716aa088a5c6c8fb0e1a15fc2ba8f05105f0ce40838fdb0f9a1ee41838515063907c615f807b00d201d403e805d07660ed41e783c103e218dc0ef81e1029220bc5c681670b7e05a42e28de317d645b447988730e0e230c456516d96e645c42ba4beb8322063c8b64211801e08440c74b8d80fa017431b81e1029201ec0ef806900ea45bc5c6837b0706059461f8beb11ce45e28c0c1930b3145e643985f10b3219843338706987f18dc47988730e9217c43bc8599110a3e725f5cc3f22de1a443da87f1152e2a841f68ad11256409444f8e69031e318c00782790156110459589d9081a2fac23a516f8c6e009c2bf88fd1bc6371c385865b0d792e3603e805d0c6e07840a4807b03be01a403a8c3f22de2e348b8c6910f6a409465fd0fb0fe12e366b681750c6e23cc5c68b2b13b2100c222835f03322e54383847f0d8232fa5c6c0fd171a17ac7ba4b8d91e605d43838671172a08742f8897910e631ec452825917222e328b7c6371cd2064c0c8835f08062764595850b21ea43b647990eca1eb1a443da87f10a66433651a8a9ea04b35b410f4dc78c6e23cc7188dc70e1530fe2ba8c3ea04743340c984dc987f239c7c28b72905f01f403d83b303e201741e7863700ea01a41da83c1230240e42cc86991bc60b0461f80d9105e461a6f1c57f11fa1c3261fc637187e1a642ba87050cc6152261fc7b91a1d20be54b8dd5040d1976439872f105d08263698706840f1ee418341f187820f3c1da82c100f601a403a807d00ba0ecc0f8865d040e460481c85990406082461f8b81031e12e411e91831a1f2bec65dd023152d30fe02e807d00ea01a48c090390b32080c03d816102be32ec6318d7119ce16041a4814484130ecc02e807d00ea01a41da83c1040e0f3c8c090390b32190c61f81f10406197403d8f2301b208f40b0815f041132ee0c8818f22dd26e636e904d04f1082610182090de230044dc8681231508265388a6b182a2fd423f820908822c5e0c8910a9373190c5258b670156003c36e8ed6840f19740f883c1076a0b04034807500fa26e434386830cee081c58b4c018bee1b1c3774b17962e3f6c60089d913a6245c4fa815b04360fb4500845508fd30061738405188645e258bc2fd162e26f46ea821b0ee22a5c65c815b0fde1fc487285f7129e25543c18ac7142612ac27342078cee1a0c343820705fa26f46ea877114022a5c23f87ef0fe24394203878313b2275c50a8a4d015212ac2fb9170962f25fc4df82fc937307c41e083b500d201d403e805d076626e458b83ed14ce1bb437886510bea17dc3018cbb03be07845258165031e343c5b34b1780ea01a41da83c113720b0403e805d07662c5a5f5c7cd06352c5e103822505fa05246f189c0937319740f883cf00fa01741d989b9032608844bf83ed17ea280453387ef0fe22bec23f86ed0de21f0c3db8c6908821b042fa88dd1c2e235c46c88851106221c4538b8e93732e040ef81490bea2c5a32ec1f107820f3c1da82bf058201ec034807500fa01741d9918d204a19744dc8beb03c61bc42fa81e102922f424dcc1e307820ed41d9917d0de217d40ef81e1031e098c87a813d13720cf232ec05d00fa01d4034807b05820afc1da83cf078207c481283b3231a300432e453b8dda14ec378505d87da2d24112852f093e056a600c44113720cf408887dd04f20cb436082df180126e67ed844305fa27044c08bdd20b9197602e807d00ea01a403d82c1057e0ed41e783c103e240941d9918d231e3f6c17e89b9137a27045ff877113022f7418c831b044a08840568c43036e16b432e86e8a31f0cf408887dd08ea35c41978191031e39b284acb8103be16e43128598997717d42fb860303be29340c88cbb13b140961d9918d230240e42cc8643040630fc8c790250d3e197c32d919104061104221827911ca1bc44ec80e711ae) (ReplayFast.packedGroup 6 0x13bc0338d2c9b77007c5a080270d0a0d145ae8eb914d6337c51f8a650c2633841d984c317d2355c27381af13ca34b43e891869a5b15a42b080fd1a592d762be8f8a9683007c309873916ba1b2c6dd88310e761d0476288830e3a2b7c5a0872f09de22dc3b8867114d21ba2762c6cb116619c43748a6b147e15a408384650fba234a6ddcdbb068a3c026ddc01f0d960f4c670437786ee316c24b4ce18c2636ec6c14b5d803e009c2198ef7070e1a1c30986cb0dd2299c53283ed14b23ba4110822503ce07a40a68cc31ada16440bb84d11066279200fc345004e2db43658ed519c2007c2618f050c222d746d286e8803f009c1a28ed511fe2db47a286cb19c23c0c76286e914d6423c5f4801ea11f0d146708f049d8b1b2c2fb86030c223f047628441020e1eb43df8985015207a45254f039e8a009c1a28ed511fe2db478185f50bee18447e08e8502922bdc6b382249e0733847a28027068a3b5436588ff0dd2299c5358b4919be3c0c5ae83f51f823b142208f47820e2e0a781cb6d004e33a47494d0f894213c23ddc78117591ea63dd87a90e2933861a288ff16da1b2c0138ed51e8a343c3088b5d0dd229ac66f8be91aae299c5a483ed1d263c0c0138b6d22723382781c3ed14b133863dd87a919c1343e36583f51f82126c376841308821b2c5338a7107da2d244c7846106be1f041b08221044a19f429a84a3093e343c65c81031e053d161a28dfa9c7321d471c4ed58ce21a143438f469d1313040bd89e497d3337c592c06719d1007e5af834511fe2db430886cb004e1a1c3748a6b14e22c9403e8e890946007a592ced50d960d1447f8b6d0d0e2c9437485f50c223f047428149044a2fa44bf4e8587ea126c68e81e10096423c1d381a506fa3a12592c34511fe2db43438a6714d60fb45a48cdf1e8a0fd4110822521ee128c5928534a1ef05240f481e509361a1c5b38d0f06c205648478a4b1702130402e907d8bee13ba687c1e516ce25546b6815b070e343a7a2ca71131e35bc53383ed0d961a1c03e86111c923edc0e18f45049309241104ed58d960d1447f8b6d0d0e11047e086111daa1ba27e0c3f509313b565388d6f14ce0fb4343807d0c22070c12582209d131b2c34383b314662fa453383ed0936088411284e303ca0d941c383bb1886343e77b858b0f82340a5f4ca330d0e45d43748d030c222c963e08f0493d7041c6e744e384422fa4112445381ea049a13ac523191507c60f8827508a623b2270c0ff16cd114e13a81f1058245e4471441d98d222da1e4c4951f8209ea13ac07b03e20ecc20e8ed5067213841608c8f08a611040f8807b0766107476a833909c21f3415f827501ce323213ac1f10766107476a8453090a110403d833909c21f3403a806905820f244f5917900fa0afc02e813f01ae3d4c068827502ea063c365810720fa098213ac3b31702077c2dc817306b60d841c188b70ce231a434d86250bbe084c1de82750d96041c6b6898488a70b04270807b03e20ecc20e8ed522f20ce403e805d092a3bdc6478453027e20bc0ca8f5288a7039c16084e100f607c41d9841d1daa45e424a8ef706721f343f781f100f60ecc20e8ed5067213843e689eb07920afc034807515422a5454f892b196e2f74190831d05c60b842718b2b13f20e1c22949eb80f607c41d9841d1daa0ce427082bf058201744f580d9027e039c3e687ef152e2a846ea892b0642110487b849493d7343c270441f86be107c459441d80f607c41d98b25083a0ce4744441d964a0ecc03d81f100fa27ac27083c9058210728cac161228607842f28d429d2b119c62d81611d2a450a8c9c3671145343e3dc82c11a1d10762c080d919822a5c6ea8f3f08661acc24a824122860e9c20e835e964b01ec0f8807d13d613841e482bf058201a403a91791d8a0ecc6608aa1152a24ac65b8b2503223bdc8c8c46709292c963e686cb020e2c947504be986ca35b24f5c4e1079201f403d81f100ba0ecc0ef85f513d60ce45f491910929352629a8d4909cd46466608a9f17ba2c9c2334fd99bba2c9a5f4c07b0766017403e81f1079213844f5813303be17d45c0848506f62fa477b835f0f6e105c3f88fd91ae12fa602e83b300fa01ec0f884e113d61214099833917d2375454b8cc097d30d7403e81f1076601740ef85f5170216e41e482c100ea2fa28c7cbc50fe12fa63e6837b0fde2a5454f8cb717ba2fa40b98b27001635125f4c43304521edc6b882ff0d96041c171856917d21b9a8c6c685114543de2198f3f8f6e0c1a4f5cb81093627ac24c4c8d864232343f744e1879201f403d81f1058201a403a805d0766009c1a2849b093213845c089eb86f6316a4dec6850dcd13861d9849b00ba05d4847836106f610c421781e10d121f042fa8307137a270451a85330a6a340c749850b09c21b1c59585dd13d60e3c41983d49dab01f403d84990936017479f8145105e423c1d3826b009e0dec81d482f9702077c2dc837b005205cc11943c980fa01ec0f882bf058201741d9882f1702077c2dc8637077a0f2447790f70afe0d1479f849b00523b5411950f780fa017403d8b8103be23bc034807521ee15d43dc87f1152e2a846ea892b231a446c8b7cfdb05fd43de03e88ef15e218dc2dc90f6905f01f40f882bf05820ecc4178637077a0f24477807d086e072c578863700f6))) (q (ReplayFast.packedGroup 6 0x132c3938af8a3970d9424151c9928e1dc42774efd88ce11943e686cb08ca316c1b0846708821fbc6ee8ea1191a2a842fc8671052e0a644c78efd1da23d628e3c5ad003632e28e2c3cf079a18da8e1c7a70f8a1faa875c7b321d5391659a80a913ae079c696825f04361b343678e44a3831b6c383501196c61de480891bf0e36221c197832902160be28dfc74d0ef1413e46e904f1515448646e912085ef0d7417b4fe789863f9a6eecddd0ddd46f606b857115112fce308807d07a607145f986eea37746ec00d8225043619dc0f38b1ea37735b411086830cee40328dcc5d30e76338a8c0c27904f6080c8c051b78bf21b9a147c00b051e03840194c879102321c8d151b586063f4424151b38d0a1f0429a51b19d1a08828d7c3cd090546b61a09014a357098c11d4e519caa07440c88e509cb3396475151a9862211fa8d3c343192d46965268acca347258c72d81fca34332140fe519fa33e1c1434c8598a33f18c4382519d8d3243228b3c1fd0952426e5078970982f23c460b508f8d0e19c46dd8244a0e7002425c8f20a0e3057c0058009176612e481d824504760d7433082149f9b12e409f4faf9aae3f4a674c06919d1335e66b88de9f0301c47c04cd78d96009c342818319ae2392752c1e71d33293456688809cc3344459688189caf420c1834de5a1ee049266bc6ed0ffa29c25f4c06d0251060e00f80f703052dbe685849a8307060c762824c8307060c762801f16de23b4365833b08ae048460f8a6b1b0637943774b6f83060cec762801f00ee23b422b449380ee114a0c1cec5003e009c249818316de180c24f8cd700f609325b7c0270926060c33f801f16de181c36586e914e234fc7d7812097072ae46de4b6f804e19fc4768ec5003e2cbc4a28c1f169229ac378867f0bea167c30285350f82395a249c6c909262dbc8ba908e96df007c4a68a7089271724476801f004e19c43428dbb17d222cc45b8125110a220c4a3859917a618bc4148c5b15be01e46b283b307a60d042494183803e2e0c5b786cb0306308c00f4d3787763a625c1c027003e3b144768183165e250c63d8c1f14d61b2c5c14be99d8a23b401386710d0a36ec459882520e641ac4428c5b02c23a9411f4b838dd219c43428dbb1dfa41aa0c1cec50306093647683411dc1060e0c18be9003e301c5978c1f14d6251c4d4894317fe31ec1268d3708822e0a69bc8ed004e1b2c37686710d0a36ec8354b8384be09643628f0b1a6e00e41584183803e3b14597894317fe31ec1268387089e314c12f825917061b140c1838d072a292c18c89c521352fa6013801f180e3b1459789471352250c63d89451692375412685f511da395c5af86850f82344472d853316da01ec5f4844f052e09641c682c897d3330c4e9859113d2143c1ea8a5a849b17d41268c0711da3b1400f80271bf62fa44a28dd51692395c34287c11cb614cc0fdc0b50caa07ea72bc3f50866465c24a8c739c4621ca126c24d03c623b4762801f004e184c5978943183e31ec5ff8cb714d641c477a8e57109e121c20191671f9a221c41282511a8645847308c72a2cf009c34286bea0e336ec35f4e5791da12542209166849b3b1400f824d049641c472b519b892a46660b08c5a9f9b3c1421988ed109e121c4438825084e350c16f8fcd22c1465e42288431a86324a838c8ed004e19c434286731b7604942c89179128625845ff8319072a01040c5861320e145e6059840b03f5454614287bf060143de07791508c33277c30c508f8dd217e45b64f4793660bc27a2c6871ae93c0e25184f086ff0dfc0b94ee7996e15a276ac65b0d6d3b464b0818b1986079c12c4ec5803e03dc0138687024a307c53586be9c731b143764d2d83ce0882601c36519712fa6597833a97070d044768ee696871f040134b4183c638e23fac147028a12ee0f081df017600a425d47419016217a1bbc1450286021c25c42778286033c768401f868a009c47687f5003e19c434286871c5e0ddc45b401f8fea2d044768345003e2d7430786cb0e82009c3748a7114d6263c66f8be9168644e427884a30942127c24b846504ee041c84687cf1a592d0e476834516ba01f47734277888209dc23247f59682007c1a288ed16ba183c36580271b761ba45358be919be29c46b78a6716920fb43fa8741170612641d98b43180536ee342868708652d0e476807d16860f6458e84190b51300e30784f1180610cc6a4c7c11d25300e6b28d4d04412e0e307844108c2316c2328ef718a60dc408387c10d0a3b8c5c18a20968323b41a2801f16ba183c3658741004e3c1476f8ef516821a143e08c5307e21b9c24c8a2108823d1c23247f58fea007c1a288ed16ba1b2c3a080271b6a2cfc3e187dd180a041c38f8b4107a601f46014d2d947e337c76c8d2e9807183c6c18a7114d629a46b78a3f157207146018d2e9683183c1a280271e0a1a143e086e714ce28845a480691d251d065a0801f068a009c696874110663c144768edf16ba1a1477a87c10c1e314c3738a671a920fb456884a3044a19f44fe88a29a5b2d0400f8345004e3c144768edf16ba1a1477a87c10c1e314c3738a6714ca0fb45a48ad1044a088433e853511463ed41b681e5094627f462184c7030a27925a0c8ed0d96007c5a080270d0a0d145ae8eb914d6337c51f86131b761cec3a0883309ce) (q (ReplayFast.packedGroup 6 0x9c5fa8cdf0fd613c486c8f5e9ea30f1c7a88e48a5671fc45df86eea55f23444588f9d8bbe31a260cc88708b6234a5f0cbe7004e23745f088731a164814443842b08b63e7446987470e392f9e46e884510863bdc20e4be191ba0fcc4398843151631a495844139086184401388dd18322f9c43992af07c22a2c20992b10d822f825f3c6111832009c5f392af89062f9603e86111717280c5028a070ee22fd45ee84ef0fde15643774413908623744438b8b11aa2e4420984811162281c3388be497cf23749578a8b08824ac43388be69833210c46e83b3079a21cc9578a8b08824ac43388c18a563220c45652af91ba177c42188d911aa1e5454552ad8b2e165431e52ab99521bba954c87311863cea71ec6db1c794a9e3ee8b7b170d1d363a682dca54b4a8c94d8af10b3207840ef816703220844105835ea5474a6c101922ca54332fc110529f92060fc4716929d86821262916caf1245a166294dc1930c3e077a94cd261047d2f663f78bd909014a5e397882aa06707840ef816520654016673827b04f2064480250f1824a04a401b90f0987b060c61e52958c8e195410e51299cba44a412d5293824a04a403590f6a52323a424c528f91a61194753832f018a1e7417c528d80f229ba945c3331e014a1e5aa8306a50b1edc5315281965e307c6c78a6b153e49c493a86f10c0a47e652691f8a4fb1a0c33b927aa30f0bc44db8714a2631bbc37686050cee292a893c88511ae196c45950858d121bb2834c7b719461f2c3f64edf8c4a449a721cef7115d16261f8918701ea4214474927d03062cbc60f8d8f14d62a7c94086c1250a16248988599244a390c62d8873092a211477b906918a5390e2cc83f11c86171476f82db03c144c61f885eb03be345416d87b71e01390e72185988b13196c33186650f9a3dec47487730fd616243dc88ad0a8644c42a452858d8217d43774e23892a388c458528191d20fc4942862508ee16649408f05110a4a1c2428ef7108a2352943c88511d212549438c5aa50b23a41f892811e0a2a2c44192852513316c2429287904222ba942c8e9250712548f68ef6a50333e40c1527da4fa461a93fc7b91a29224e31b8b950b7e224a842d187210a49f647783f1165e25141f68dd5169249f40138341049a207c78084990d221f0462d8307044a14d46aa8361003216b44abc28b12ae056a93ed18723de2cba888c885170e1214459418b91de45b438386c10dae15a47038599098a130c260859b166a3f9c4af8e5d0caa062a842d18701ea0fc40c18b2f1286307c6c78c7b14d62a7c93a908524f61b1493886ed11c619c433b84332221421685d83f10ce21a0c340843311c612542208c5b02c2248c11f87e503c64214316527b949a49e63f887b324ef3d7c3f752758bf21b2437752718cea38e2504c5f51412077c15bc2dd00aa1d3415b4d4181ce3502936c1831205461e19983f124da060c48191869d8f0d641bd8ec6a4db49b46ea8a97066633e4782526d86660fc42328f0109321edc477830724e209fc93682dd0d1231dc156903b24271fc40a49212a4e71edc7f04abf80ba282455f4fe18fe23f84550527180ba29ba937c33308ba31dc59c8326a4db0ccc0298c77060e09fc16e526b8f6a10cc83752698b0a2002933c8ef1dba1c32149c33307e22cec70a805305263e92932c5030e6212f261ec9031879498e280870aa4c31a643188598a4bf14c429985a50951495614287bf060d44ce03d9132987b15e461e9254a4bb0a74490525b8506128c48552598b5612a292bd25308f20ed44ec525586762cfa929c3c108f149462fa84e8a49f10cc3e08d78a49b183c5af524b8d1a053c10e524989421efc29852478c1613c2922c3c308f1490e3058ed8a48307cc32586551656128c297523f83e624c291ecb2b136948ee5bc8013010148e634887c1113d48de3488224a46b0a5c187908305f948ce0138d970a06057c3b184bca4631ecc3f4522f9e4e054a916c16303c148ae5528cc0a45301dc3b95227829e05344ed522586b205a45f6494d929a2a82911c7b7244324dc6ad521f88fe28145fa8f7aa43b10cc459521b86960b6a90ccaa50fd9485e3f690cd0a6948563a584da9a4f349c1535213a1f60892908ccbd0481448e47991231709085621080c90429483e4958a4287030e0441650018e324002335c66b042948362f583b09ecf15343698f669fdf13142618fee9eeb2e4c7ba88d4a40f1fbc3e49206a417239c896520988821f7c194520788fe47642418445089202a41e089d6a40b1c6438d8778a4071f2448a52018786120a49bcbd90fd9222644485988103241c49b8080a3ff15342a484b1001e147468351fd8fde009a8fdc4450892275a8fcc7ef0fe21ebc7af51f793022b6444e51f599be262a686c809200e34328f9c6cf098235428f8c9b313ad47be6c78a9f198147b642288d511b21e543714bbd8ada2ef28f5c07b188947a627584ef0b3e12aa8f3c6330ada24041fa870d09ba1a5406e4a478b42167c52351e594c6049a8f1c2a1015147863e6831e9ea33d444b451df8d122fe28eec881113d3c567b78f14a3b71e8c3f3439184be0e4412d47878f061e1a8ecc7af0fe1475e8df83b0a3ab0f0424151d38dde1bb42fb8f58a3a31a2475051cf953628120c5c25f0722062a8e6ca4b149a284c5b38ab30956) (ReplayFast.packedGroup 6 0x26140f281e903ce1ee43e68d7b052e0c844e389cd07da2d244c682250a6a09842d682069af71f343dc8c9517fe454c8418c8e9967041c3658687089e112c76287b90f9a325465b85691966173426686e91bae35e2659c59119860a046474c95952a345263ac1070d961a1c659826097bf041c36586870496081c19087d10f9a060c2e78285083b1efc20e83068b9f02a438a8a4b030e173c66186e917be494a103c687138e27345ff83ed1baa2f744ff82250dd2173c0d68591149a256492b8da9040e3b125f3c6730a0e14ca5f0c2e517b6483c18c4bdb8a121f3c2b3431186260c442b34b8f8bee36e21c5c44708f20e2c19048a985320c7238bc3b520a51ab6073810704f118f6112822103fa2fec4b8815913c110764e08dd513022f74500847f20ce120a209c7cd13d50e7642288dd1c8606842208bdb17590dd603c91c90251068646e841d0342210c4628de683431c5c20e84410342009c454888506ea18a43108edf0c7a2a2c5f2848086eb10744548887110a1c5c46e887307660e745d58d0507c22d941af807d06ea439c20e844103421844209848118d2166450186ad0b8d22a620e88dd115221cc5d588ae91531c5c5b281a111ba150445686291dbe104c6344717883a068446e8883256222bc2a08c690d4e210c5d588730c42104c76f441d804e237420e88a9171e1c5c5b2888325622dfc46a867113571f343608ea08e2f237420e88a910e626ac68281a1171e0ecc01386110e2d2e3e46e81a1083a22a443983b3135634141f086a7256222b445b837106be0e7c46e86a716ca01f4574802717c22e3c71e4be1918e1c1a5c7c0f7069e31ac2258b1f9af60ca2574c57522592b1e30892b29357237420e88a910e60ecc44388d50d82221c0d088dd115a42dc35348a991ba210c63492b10a8222dc4568887171d107643381a111ba22a463a88850c52188476f8413083922a646e88a9256217d40d080271e7622143148edf0c7a1c5e2418a05140e2fd45ee87ef0dde1f0c6c2463d879a2a2a10cc6d30c51068646e8be70342220c95888af08563bdc6858461115221ca0d0cbe711ba2f845748ef708c222a445688851dbe23745f38ae916ca2f8477b8461151622a445688850c52009c1c384330bea01f40d08317019a08645fa89ab19be13c458f8b630c7a1c7c89c8ce914ce0fb48dd463d80fa1b2c7a086830dd1086601380cd0bea10cc5458b6500fa18a477b8461070e10ac685897f0c7a05d40bd83b1237e1c7c52c821902963ba410d867703ce204a10cca5902ee05ec03e8317070e08646b689ad0442249c33b900d09e118f646e842b1dee10cc685846116ca2a2c31e8a6b131625a44bf807d0bea06f40a7814b004e03342fa843315162d9403e8629062e237477b8461070e1c5c19c90110e3e2b1c50684ab09e21dc454c91c3108e3f9a563c9d11a5a19dc26089088e2f009c03e8317025225144a38d8f1baa26a43b88a9f21d613c47a084ab11b2283436089d10dd2079c33b825b01d23ada31ec5f500fa13bc5128d3f1b56443a10cc38702ea05dc1d88d6d052a0b240d5821a834323745f38ae90856342c5b28a8b00fa3bdc2308be11152009c1c384330bea0c5c0d082190002000c141814b0e2e25fc4b48ee914b2086c0de867717f634e417085d905fa13bc49389c084334ab403e80270bea08645fa8cdf09de13c426191c31a2a33a43d98b35142a2cac25580ab0b36084c64a863c8433009c23085f514d6086437486c111b2242e3a3830884330e1c2fa802712161c7439c87cd04321ecc7a7490b870e1c7c10cc6770d06009c03e8219142a293425584f1144a286c65b890b165603fc4eac7cd09821b1c2b4490b80fa0a64264817f020a011a10cc6770d06009c03e831713b23d7c17082190fd62a5c54c8dd50ee2258c277910d09e108660138f5f0cee1a0c03e87a7166a0a6c10c84ab09e21dc454c87ee8433009c3d3807d141a285c56384ef144a24ac18e80ff020a24620d0c5f511ba2a2c0138b6500fa0c5c4568875070e0684341867712163d4438f8f9d0432276417081e7089a27527cec02719be436427784f10f4e12ac5638a0c9ea3009c956871d237e1d1c1d888d90bca1b82756c44d13b108664c589690cee1a0c526817b0d9206f410c825b020203ec595490b862e0a0c0a5871712fe25a410d81bd03ce05ec8054717937e26ac875830705fa0b1c3d382e11d5906862fa8a8b16ca01f418b838703420a0c0a58ee912fa25fc1f6890b137e299c25384a505fa1ba48ba82e10d8a204a18bc2811ea1068646e8a8b16ca009c38b807d070e17d438e91bf0e8e0ec446c81750bca068436080350dd235b418b471796ca4ab446e8717163f23642ef86e08e2f1c5c1848026862f29c44c7825d062e096a454cc691152177c46a4ae997c217d45f3802711ba3e745748d0b0ed2150445b8b650c523b7c33886b318d201f42e484950882119c2328c5b06c22c7a84fc2970776304469b4317862e113407d825721061ba484f82c697c32f845b24ae98e3a2ba43ae4f9d910e116c63ac8b11f3a2352574c5f50e3a2f9c01388dd16ca1d1c95788850c523b7c03e92b50b92177c25a88d9088211842328c5b06c222dc5748671163f1b2c3e681070dd231d46a88a7114d613144c78cdf04be44dc27881e9163d4ad646e841ca1b3)))) (q (q (ReplayFast.packedGroup 6 0x2f343f4500d8f1e2202805c299139e246443b85909ff723a462d88d69f3b2a5c3f44c1382ee304a7c8d12f107d3e3614282fe9ec30a0c9438ee89d4b07a47524f51949a3d7a7a0ca4d15653cee6618aaa9d8b238c77b88b69d2b07a433b82208dd717ec37544ad966a02a45268ab109593a1e3f48a9715422b444958e85a102373a721c8871a0938f65b188d298e718947914c57914e234a5e4c3350ef32da409e42b3a39e356a102c78116c9007e474801e832b407c2c886030dcd007e00f8345040a1edc3d387b30f720ce41fa81a1104218bc62d84951dee10cc45388ab108a041c3e68f7511a6235436582b30dc617d431c8edf0c86198c5e481951ea6152c24e8f610ef2004462b8fe68567007c1a282050f720fd43db81a11042316c24a862f1dee211445388d3067222ac19f871b0f2e0acc0ca8f531c7a152262bc683083d1de62738c570ad1107e36586e914ce29ac1f68a3f044215a42b381e51e29081600f8339068a0cfc1fa8205083e18e476f8779240a2f22159c3f5092a10c477b8433108a0ec41598009010605cc5c04bc9910a4a2424a8ef7108a0ec4469875106111de676f88850c720fd49029289110a125477b8387075e234c3e183090e723d3a20fc20507ea107c0118d1d0ef210c477b843302e618bc42288728ef3007c19f834507ea107c0ef809d040a125462d8821240a0e7643988c50739107e10283f51792107c77b8c73092a208443988c51161107e1fa801f068a0ce41028779083e0cfc1d78199074e065443984950c5e16641038f531ec62c5471ed2050ae1371e083826098e73bdc1af845b09292f265e48ef7092a316c77b8495104221cc46288ae97930ebc1d388731156125220fc20507ea10cc24a841f1a8617c4639441f87ea08142198495074e007c20f8161228604d40f04779840a007c1fa86370bd204ec0ef87790be20ebc5ca8ef70e0e233424a4779803e0ce4102833f068a1de42f48d15152e2d241fa86370276077c0f0857510e6481439785c50e3a1ce45e48599172a45b25e4c5c90bd62bdc33887068bd318dc1fa8dc70e1a1c2c35586a3172a17a47198add904221ca3bcc63707ea02742bd8dc703bd08161fa82050ef218e42098de717920fd431c809d03be104c6f385f1075e0694027800d00122b742bd91e701c604fa6f3c8730b8a19725e4c01f068a379c1fa82051ca51de600f83450ef21fc454f8bdd179217d45934d858f220b8c28b4bc9803e0d143bc87f1153e2f7454b8ad1040a0fd46c28e3d10e62f2440285c50b82078409d8135231a153271ec3f50d9638f26c2c3f51b0a19744228e5317da390c7194e3da10a394a6c2c593108619723bcc205003e0fd431b877915ba164c32e85f10bd2077c09d870a95bb18dc00f83f524c21c3409d813903be40e432e8add075e06923bcc637040a007c1fa8d851c7a197471983af1c661de4721c1730012069271ec3f5040a18dc6c2801f068a0cfc19c859b11261c1c38686c10aea041c3e68d15191e1a4454a8285196e353a6c2c5930cba17c4719477983c234745f6813b0b263c62102c01f068a0cfc1fa835906c2081424a837d06f610bc2098d850c6e3a1a209c3f50c7202740f0420586c20d6400f8345067e0fd42428413027604d404e8bb30ef2361474a82050d5e1a7476f8e3c9b0b1a246c24e3d86b6166490288430dc6224443988d1070617ac68e477987ea18dc386870b0dae196c91285988827007c19c8441068a0cfc1fa8e3d0c6e077c0f0816907063c64439857b0aea1d243bc8c8f1a2a1c7c1418aa11256104a71ec01f068a0fd471e816103c217d43f88a9f17ba2cdc338868501b2450a71ec01f068a379e3f88a9f17ba375e36590849b0b1fc454b8a9f15a22f7445186f124e245d440285f50c0621cc52687490ef22aa438f8818803f0fd46c28f05003e23a46eb4ddb8bea4aca6ebcb431f82126c1bd842f1d0a17d431b8db98d12303200fc01f0afe200a5a1c7b7168520be24881371b7220ba4dec5f5137936e60298195097136164748d84977f1fb45df90849b0b316c7e04d7b860e3a0429a4ce582c605848269180997f0a5c14d8f8c9967206c5268aa898eb1a1485a4bdf97be32fc1124be1889233925efcbdf17c22d246484be18a6a16b400d8c3508fe120c222836521160f342e78dda97bf0d44224847f140227fc50283ed1baa2d2463d8bf504420c1c29a85330fda079400c85ad0aa6155c7f58b4f948a310a2e7c01b06d21cac7fd441d8d0e1072103c1070d961a1c103844b089a3b143dc87cd192a32dc2b385071966107620e822512fe0fb45198a670a6a167c374441d8b4616b45a7420798ea1a1c3658107130a07a40f38be1040e3e443438be11b0a1b2c083898503ca079c5ef829921060a6c6bd818303d210742e74be197be0a6414d8d851af61a1c3658107130a07940f3858b1b7208944bc897f07da32dc4df8a6717b635e491a86e90f7e15a4301890c97bf36146bd81830d0e1b2c083898503d2079c5f08bdf1b7208944bc897f07da2ffc4df8a010642494c3e889d71af21efc0544db983061b2c34381590b4616b40ab86e91ada29c453580430072305466f84e91f0e2db26c2cd7b03061a1c3658107130a07a40f382970e2e2f8450089ff140e0fb463d8bdd044a098437485a317bd35ee34386cb020e) (q (ReplayFast.packedGroup 6 0x314c73f4beb9e7e1b6c5f54b418f821a4491c8223168214ca137c8fb1dee1c1c13784949e7f0fc494d8b9522ce1bfc2bc8f430f9a03e47bd8a9715424a4c6ea8d3f1e7e00540915293a2ce1bfc7a180f90af21f341f881df253607842df85990cc2190c73484dd172a1f0493086710292063c54b8aa107da37545a48d3f1256088c79f89630a6a048c8d1872b010225c401d899306420a2c220836104f205cc0058118a2cf0fc494d81e10b7e16643218e6909ba2e543e092610ce2052467f870b1202489454b83ed1baa2d2456882231e7e0c0c29a85331f6a29e405a840b003a459a84dd09b03f93d0e231833307e2126276ac06b025136861a580cc905320a47164d17886612525dcc45f06ba06446b4866119351bae6d0897e8d6f2ee435b8c6908663bdc215819925260e1c3388f430f86345c3ee87f701f23e5c0928c07128a250c60f83ed17fe29ac110822514b2211c375814d149a27641708407063d345e06687b91cfa1fb454b83ed1baa2d241108225060e396c29983691a2d2ee635b8c6908663bdc215819925260e1c3388bb9019a1ee46cf8e7d128a0fb46ea8b49044208941838e5b17ce0da45fd4bb9833210cc77b842b25261adc6348ed50b7e1b0498f8bb91b3e3a8c19d8f96977310cc77b842b252619c44a28c1f07da29ac11086e903c6301c5dc531f9b6a160c40f46b788663bdc21581992526164c2cb86b7004e033498f86c101f23ac298fc19f0b2e117c64d531d90962352949c45f0d2e1a8c5ca8e69033e326e6b4827b0186084a0ccc43108563bdc219929319361a5c35181991729326e98e84332526162477b83870ce24c6c6968221044a2a4c74a9321128e307c4d48a6b0de2168c5268c9b02aa276264dd31f00c2326c8455321824a04a4077806d263f24646b681590b214c7621992930b123bdc1c386710b92162c5ca8c6903061ee498c931b92fe307c6d153199a5a08946d189451baa0c1c967828321154a4e77b8387086619c498d85c9172a4c642fd86c91a5a0894374814d14e2275c69f9292a6373bdc1c384330ce2489c98cc97f183e2b947518f0083332bc442781991c65489e6968221044a07a49134e0f847e248c7074039837e071401c818ca62f0bec29a531585c2110c18f51cf949a32cc5598281239e20fa989c1930322063c6a18b7509723c7a988d073047a4be40c784b8a61f1eb428485328dd71b1c3754c27984e2352490c4c500d22482986cd2f0d9e4c2e3668a4c9f830d1400f8e2d1f813f461e084831fa24b3a935c6c30dd94736607835ea32b49847348706a27731dc1af40e58e0e09e4101862881c3038400580e49d0f1edc743512389be473281ac71320693ac675886a6a1b3436426e4e319042448a06ec0dd1c61444e88983f4a0d744ec5de4323801a0c8a1f3c3e72329385e471906a8a27053c2894a8391ba385a52ec049150523164628a5c8e6f1cdc935525b80ea496a893c8dd224d34363938d0c961f15b4587507591ba41d27b4cf6916e548963f889028b631a342d845e991ea17a2904c5932449462e22592089eeb239c7ba51838d3e462a8b1c6a722c505be2b8816e9c1b0ce47064fab91ba3eaa1d2c71b07493d6e1998f5a9f0b3e147614e378d9638da574c8e715d130664718c188977348c25d499f8aea267a7cdc57b218d3b5e4778f9a974b002476b423184622e926dac3411b6943162b690c49f1f0cd47c74fcf8ae23f3a39bc59723050dfe017837e87031cdc1c04e0f884a383a984c19103fe35c2983c6c1260b239c383530382c639a2980cf590a754bfe47392fd8db61c2a97dd2bf23b21fbc3e580a8a5f3318c6b852f7910e4bd643688aea5e719c435f52f18f461e1c3f65207803e1b2c8428a7114d630545fa9206a5df463c45148cb8f921fba1d8c883110a221c5b2871d0b320d7c8df874b033217cc46583b09b8f112c6e352ed8e5e21ca975c8dd11614ba676f859925cf05a40f052e5a09a0d7c20b827884e3234c13888d0a5c705945c04ca78d12329a970c20321294b7e34287b51819222e433888b11a9354e3d88d528b63127c305814f0b6123c647888aca5b3350c96c4f518942127c7a84b559cb62d5469652dd910e235296dc671116d3c3e2168f0e91872374461884525b32dd445852d78f721a1c5ef52d5867e3c02969c065020205dc14c8920a5a3053411252cf85020c1a804ccc313ae164494a850f20110e6e22783bb02f20a5c1cd52cd91ba3064965cd0b10e5477e3db91de97cb2f948d752c98672050a963c82103414b16005815f011e007c1228ad318a6165c2ca863b181d4b0e3078611003d17062a685c1116d3696308807d1b4a1bba335c245047a105c33552c18c16053c0e252bf8f8e476a95ec7b725551dd638c871b0ee94aee56792b9900e420495bc89b0c92220295ac17703854ac647086a70e114abe327889e9b731edc6dc52ad8ba62172944c62f03414a1e0138aeb0a99495e022803f064148d63f790a9a1522a82907c3f52129479e307861107ea063c84a51cf85360b1281bc321063e0a6c81b518d8b5e0892897c1e90c920882896c2a912361c52887c6111bb9443640e81a0924f1fbc2738927153d439e34487b7155d4366013867118d21bc43db8ca8a16b2f4c0ba81bea0cf0f348d78bd597aa0712829c1c3202335bc5504bcd87a6) (ReplayFast.packedGroup 6 0x42846a7873b14a9073604781cd25f10756062835b03aa23fc7e041d5818a0fd40ea4523860e4b3c1118283188510764408acd042332140fe822283ab0d7477b86891686106422c840306b623a488d87cd0fda2a5c54f8ad117ba228c44f90850de2168432786c10d8e3fec5268d8b159a0c243c08880818b0d74062802703aa08442918ef716861a24539805d00f610741fa86392426078220ecb430839148e10881d5018a009c22c85230e9703342c3c0f90f9a3652291cb43077a107694287f11b7242fc54f85f917ba42f21dec8e920790846062821108b20d7462985c5077a35a21edc15f17f90ef66e186dd1e462d342cc41db9b7203320eac3f1018a009c108845923ce4a144718cd283a717d40f040c5842211640ea8d69032613e413c835d083a314c0e983f109220ccc5d88119048208ec0628163084e197c2cc41d3842211640ea84f91ad209e41ae841d18a6074c0af81c9001e124424a8113069623b20e9c41d04220d74629823b08b2075413c84f9220a039c0e98b4307520f6a0eac1d306ba1074629821108b2100c360901903aa222411f8e4f176e16642cd85bb0e962ec46b8818f03b60fc41de83f483b712540ed88b90a450ef607c868516860ef402e806100da01ec0f08587076623b47968e2b097e136c39c8a2f0a12142c7e18b2b0bf225ac59a4a2f8a6628bc2b14e2b9002140a1dec0f90d0a2d0c0918945128e307c6ea8b49135229ac6888be7236e164466183bd1cea38aa764c08b13ad39b68c288a2996b2d2456885351132201c25448c79d560b223a5c35d083a314c108845903a640640ea8889047e393c2cc85bb176e1b0446380df03b6002401083f50b0e0f6e19d83da8b0f161c5e1860f0a061d2c6e548c788b2084420e835d18a6074c80c800d017602fc21388b9118e2b847368dfc9113058c0af859901be1994291c0bf084d075680c81930bbe148c6b8823f1762447425d41d386ba1074629821108b232d495086c11d9246b47cb88f90676125407c92a502c6057c0e481d503a6222412086711a86179c9738c1f14d61b9c3079232a5cf048c03d9233900248ca764c459042210741ae8c53196a033476492a5847608fc6a18193176235c2764c0f90f724a84360816302be1f343f68a9715422a5454f8b491a7e32dc5ee81230ad2159c01e8889048219c46a185350dce172400b8ec891132ec406f8d71017e064c4448426a54309e46b481931a8608fc120815f0176037a5a6c163047d10765a687b9083a033494eca631b3d1bae2fc8605149910765a6821108b20d6c20e923d0d8209e407381250dd625143e18ad11ff621d491c523d8f721a1c5fc441d969a084422c841d250a479e09280e704f2367c8a0c3f108b20ccc7478491082a3c6e45f8f3292a725c44a9815a969b11645a6842b11f23e5c65a835d110e1fdc95287570b512d3622c8b4d07e20d04701c8ed09312d365a1868704221164201841d07ea23fc24c833b1cfa2d344a283ed1baa2d2411282211a220c1c29a8533050616b432a815b174607f25a6ce030251107634389fd024a107407389c104f22f74360914093fb2d0c4a28c1f07da37545688a6b044a088418388a316161bb432882830bf227f220ecb43060e0a1414183030d0e04a4092806100f6039c057827912321b0450b8f1b083a12a45a65019848208ec32d85231e4d28be65b8a2e9f87141c2858b229e7f1a1454a8a9f196e2f742b386e7236e3b26283850b185d37ce3da83a8996b23d481e47639be633da375c7b51f8604922e2c1931e463cfa259c1191ae10a3e3e188d684230d6c100820b041e3b243e083f12032084434486871b42009a108c20103c6082c1078ec920320d6c3e083f1042236845a192a0842308041ad820b041e3b243e083f52032123c1f88a7f012e105c21281e3067608442cc81931b2e0524375821c8423009c53f809703c6166c1478211001e365c01a81490b7e171410e88b112fe26045a18c1f14662b6453c8e7d17d232d429a428f804e059c2598763051d1f0653f809720561f040ef859902ce084280cc4590402105c24b81e323ce3c14110897f17ea33e44764ec98402105c22c901909220fc41fa807b0c1e3b248f3c6891e0940661008417041e082c212845906b64a94247923d0fca0ccc8f390190d12238a80cd0190de148f622c8201084a105c952807b247a4a72952c495207a0fc403d8ecb0ce21a2445951e78bea479c3e081e1001e059c2cc529d804e23fc3438ecaa47b29cc6d0502b812e29fc0f04b8d809204623e0c5930f8120a626e86a10f83064c71946f9a0562a82379c4370d461c1a2e3c8b710521252137c11d247a073c36d8cfe823b09bc2bc8b8d1ad235c47348dc90de604741f886f8823b012469180e7004e017408e80a302322b140b381230676171c11e89451f2e201456886910f82228a5c6c26f0af2240c0e6818f0df2126408e833b02322e32137c8ef04de48f636d8d6884df064c0e681cf04de12641a5923d012e044c5c6523d8b0a13748e04f43a47a0bc237cc903253909be05081cf00ba0fc40c881930b0a137413787b70df23d0c6a0c7cd01f2486237cc6f9244a09e46a08aa0a527166457892e6a2cf0d7c105820f0fca4a92814c3f103be2e046e48af1086e1c047a18467092a35a413d837b041a40a279fc191031e))) (q (q (ReplayFast.packedGroup 6 0x30e47d81cd19fa3bdc21986b7090a0644384811d1ad2030c3f29028839b23ec014884f08ce3c1468b8495023a3bdc35b81911b423b0c6b487fb018633320b3c00902e50476014884f079100a608e802908b20d741ad86db11de4b9413d8279207a1094641411d80520474107841704d22bc40b388ef1dea04cc3854167805223bc22c811d082e12541f881cd0052083c57882690e163cb40738da102ce2d0c2b687f100f62a920e6c11d04d200a41078af10e0e105c7968263041607341ad833b171a04646cb80090b7e05ca0b3c11d082e3cb422c849507e2039c6f98da0823b00a422c848f083204746e486371ad21edc641411d8052116408e826d1ad2064c0b3826f89ba15d4382426d9cd209b42f64167823a04245d98c6306ba123c77b81cd005211646b4819304de12ec0f0814902ce166427c848d1bd21bfc5a1841d244913e63858133093109be20c845907ea122c641411d86ba123c77b8b430832039c0e6802908b2100c1ad811d1cd213e46b481930b32190c3db87070e1619c426e896d04de4a7c2bc807b024625141f68dd516920c0c2998a0903c2320c1fa496d8052047473487b708b235a40c9870709ba25b42474a098f2202dc0a481730446002c0fe897313660464178496d81ce0d746f98ef68f6f00a4477411d805223bc01484590f6e25b42df8d1d03c209b408e870a92db00a422c87070e1a09b408e81de8f6f123c1fa841908b21edc458cc831ad11ede01486da891f00a436d848e8dfb14142a245ed8212318c5d981671b2d123e01484591ad2123c477849503a21c1a247c5ed08b235a40c984f901ce00a42018b9509ba123c37e88ef092a40f41d983f103a21c2c6f98579067601ec08c81230156251c4d489408dfb00a422c86fc891f00a422c81091766123c37ec8ef092d123e099848f092a0744385448f891e1bf40f045ed88b235a401481c911de125220eca9707da2d245688b40839b00a422c835d18a608040628cfb04f2064c9309299048207240e584ba818b39a436c8163253100a622c835d018a00a46298201039a318c97c8279031e4c4c25c90190b89073606a8e9680530734062834508b200a44768496839b00a422c83bd018a073420e87cd1162183c3db833f08b200a43f78aa1135e2a5c5a48dd50bf218142fa840306ba238c4438495076617b436f896d18d2385a4b6c6870f7214cc5f392cf0a6a142c5268909128227645068017052e453c254496b8e9221322f6c09d1906235c46a827b0e9e04cc42685ed153922c620e845900521fbc54c8a9f15722f744718887092a0ecc42e885f1062201446a88b10d8225b23dbc41d1e091aee7ac86e6883b073422c8029018a100c35d80e718c6004445c849107660fc46608a9f17ba2a6455c8a95196e2a5c5688dd507da00443db87cd0d123a1c20e88a3113e1b9c42e864f0d8e0e4c6c648b98f9a1a2419f8f7b16862a5c5508a95153e0fb46ea8ad1125632dc5ee89632102227c7da841d0dce193c363900b149a0c74566875785ca220235dc1cd1686330454b8dd516721a2422c8029018a1aec5a181cd067e330454b8ad1113e21d4451880b1f6a420454f8bdd154226bc6ea83ed1532100c1ad842719d6083c3ab87c10c1e1b9c327830305ca3aac4408ac913c229541ab88370ba222263e58a4e8eaf0314014845919d62ecc213820f039a0cfc20183b3091e258c4a081e30a46088c034814914fe365c1338c828d771a240e6845900520314201849107660fc46608a9715420fb46ea8b4915a226bc35d87b72102258c18188a3113e3ed44a082e5101621d402e8eab084e04f416281e30446148c6d48035129e3d4c5618be711011aee16f81d596860c0a0e6c4590052031408883391c1a124424b83f1039a0b7c5a18dd90605073622c835d1e660c9c45f8df9031e09ea014c0c508b2100c1ae84171dee10540ea8029039a063c35d811106723ccc19382791bf2450235dc459082e100c062835d1dee075401482a304f21b040e681930d122d0c3e68f7b152e2a5454f83ed1baa2d245688cb717ba46dc37386bb060e09fc14183f1067e282235dc60f013a1a248408b43113e3ed44b1841d020a2d9c48c8a4b142e190c32984a90b32158429684bf0ae229da151c6891686039c63180110f9a3dec54b8aa1152a2a7c1f68dd515a224ac65b8bdd12c63ed4451889f083a1b9c36386c31b1a29342c88acd123222041519012883b2d0c34488a3101610743618baf044910765a186891146202c44f89630ace1e343298baf083907363448b4325f235a46b880110d82039c08887cd1ef62a5c54a8a9f07da37545688cb717ba258c7da88a3113e159c8db880b0f1a194c65c841c8053105c0628459039a35c40148110839b031422c841711da075420c835d1dee0d1424c81d10392063c0e686890d76299c55b87570c1e428437388310d8223523abc57d028a10fc631802d0eae372a35dc1d10392064c01386bb0d122d0c5a48ad10a6a14cc2828d190b321b74337402988b2031420b834511da12640e683f106ba009c77b81d50d122d0c20192f91ad235c436080e71112365c014843f0afa183c3738a2114ce29a40348b491572340c74988332141222636083b30d122d0c2fa86e712d6299c5358a691baa2d245688a3f15721eac5f38fb5113e1b744408a7f1592) (ReplayFast.packedGroup 6 0x36ec05185f51dbe3944360902d0dcd028e68e81df004608a46b8804901462db2064c6370e0e4c0c68e408f807a030c01388ff0052213c24a842f0d220d8424c833b16861fdc047805d025225141f68dd51692089411083070a6a14cc32a91a3003a16b44a9408f86f631fc0f092e90dba219c46c403d8052213c01e8467011e0d1447f8498811f030c5a187f1007a023c06484670052213c0e7809d0422104a047c0c908ce023c0618029109e0cfc5b4849103c20dec21e41cf807a03242338029109e073c0f0821183be06441af837b0779073e1088a9715a200f40e780c908ce030c0478b430052213c09d82a3092a10f41be8873240a1d2497f86890612227c43a89ab11ad0a8e01e88e8842300f42338029109e4a420e7c03d0052213c474911a819300f443780c8825f471c29a40c9807a3b7c321808f018618dc34486390bea119c5a18029109e126488d833f068a330454b8a99153e0fb46ea8ad10ee22f744b1889f0dce21d436088d511ae210467486c706121e0472d888115922b3483f8210811f00a4427808f1c5a058421780c90c5a2ecc0678dc08193063c13284b90475023e01e8029109e023c06481930322063c1af84b902c208ec10181ff17664ba2064c03d0052213c0648b810cca483a047c029109e0a8a01ec08f025e02743078a6d007a4b7c061412f807a030c047868514da1ed42338029109e04bc248833f0672330454b8a99153e37545a48ad117ba073c7da92392102396c3d592cf060e14d42998eab0506194c4408ac9141e278452a84a9236e131c2e98888839f023c2338029109e04bc45c81930322063c1af84b902c2450c0f0823b1916080c53f412f807a030c047868514da1ed42338029109e04bc19c848d19822a5c54f8ad117ba227c0e782a392da314a0e7c8750d0a10f41bd8b8103c217d437386c1190504be0478a6d018600f43da846712de04bc0a281110f9a0a8c3f38f4d1cb504be014884f0186119c4b7843d06f6078401e8a6d0b6a023e4778029109e023c94d803d08ce29b424a812f254649844248c52825f00a442784952536030c3da8691087a0dec9498b810daa1fc454b8ad1113e21d4641408f811e073c09788ef25f904be2338029109e04ec4778498811f023c631846722b100f62338029109e00f42ba8f31153a023c5d98135025e29f497c827b019639a46e486a11a3a170c2a24a7d807a15d40c98a7c953b00f42ba8029109e4a6c53ec4dd1ee500f62338029109e00f42e280c911732e040b1815f0cca318c2cc85ed8dbe4602064c08f0bda2eca01ec467018629b4014884f0d12148c01e805d011e02745d98c630c1e03240c8835f06c233e454b8a99153e0fb43b88bdd09e213bc37384c10d821b0c13c91c703c6088a064c60f1ae209ec06486c10dce29ac5fa8cc106723c6c88d452381a23d4c0c7810d1a8900f6291813d18c600440738fcf0c1e29b45dd80c30d12330454b8a9515322a7c6ea8ad1196e1dc45ee89d50dce1b0c30786891686258c4518fb51a1a292c2788aff007a2d9a291c0c30d12119c536833f06722d0c3e687e7152e2a8454c8a9f07da3754568892b0ee22f744b1889f21023ed4291813f01ce318c00888b90812373a291c1330ae2183c3738ce90d8209e40f18522832b330c0ca46d18da21c32536c467068a00a44278e02945f130c5244a098b720dfa4b7c029109e1244029896d8462075c424c19120e64be23dbc96f2345030e47180c28ccb057c10192f88bdb07fc97c45c78bf216422dac58109fd13e680b8aa088bf00ac851420f82322e343168b8103be0d7c0b18a7d1ec9047668e81df0046058c0b0800f0b320d7c7dd8e088187030c014884f1992083c2338d17092a3bdc218819109f2165471985f508be1a1c08e86c10cce1ba46b88a7101ce29b208ec0c30052213c2338d1708be1a1c664820f092a3bdc0c8811d1ad212ce07381e32362049222fc0c309f2165c014884f08ce12542188d171dee06442ca8e3308be18ec664820f004e03346d080a1170205cc004800b0966046408e44b38cce12ca27cc45f1992083c014884f08ce345c24a8ef70322030c64d86c109f236ec0138da1157e2e040ef85b9176913e6360848f0bea177c374859914e216e469f8b8100ba04a2247cd1d03be052402e82251d1a04a222fccc9041e00a442784671a2e125477b81910186117c76f90951a3a01740a4812905b625146d083ed004e1a1c112445f8052213c23384951dee06441e4841d908a1b7446a43c98cda19946b4426d8d0e1ee4655426b8406058434f823e8043008406f426982c218b40f0819304ca3b7c53f8c8b047d083e014884f2236030c19f834508ce345c24a8ef708620e1c0c8826919361b0436f820f0b3209ac68e81df004605242e1813b176604d497c81e30196151434387b9044643ec68a426b8f9a17d42dc862b0b6a2e043f7805d011e04ec5d9813515322a7c97c877117ba032c2788d570dce15142958f4e84d300a44278467092a3bdc1a2833f2236221436e88d511ae212442282b90611083e5db8d1d0b7e38ca0e6c26b25c6318a061c8fb0186083c73481cd04d204cc233811c84d323ec664420f818623ec014884f086e1a8c38685c71dee117c0c88eff0276077a061c6db11f600a442780c32321082e31a80a117d5073608d8b950e11)) (q (ReplayFast.packedGroup 6 0x9c3489255168634b49878d110a6a39f433e82251d56128c24f8c43004206144904029801603dc03d8121128e1dc44a28b490ce200a42fa8af11aae1a5434b8ce91a9100a647780291e0a2e5435386d724d21c2a01ec6d711de458446288d8805319c400580f700f604846c78a9f128a2d241f68029089e33040138b430a6a127c98c4029801603dc03d81211b1e2a7c4a18c7b128a2d246ea83ed007a097c10e86cf0d9a00a201ec00b01ee01ec09089471352079c0f281e9007a0ecc4a083f4807b002c07b807b0242363c54f894318f625145a48dd507da123c112817504c21b3c014ccc10043009c5a18d11025d002e014884f007a023c00580210186119c47786db092a1c1c3858bb906be0dec68e819309ba16142338029109e030c47784950db6002c010870717720d7c1bd926303c1059e0ef929b039e0644089835f2526083436a8278818700f4061808f02ce29ca0e7c1df2066073a0b3c03d02ce0184036805d004200a442781df03220d7c81980ab03c2052400580c30d12023c112897f13022fd456c91d925e2480c3f741698d1232920b3c03d011e0c9401080c30052213c5a1816703be07840c8814906be0d8481980ab062a082c0b48cc101f22a5c5508dd515a234fc18387ab1cb6048c89e8015041d0c5601e800b01862d0c0478689044a25fc60f89bf17ea049418183150fd905a6014884f0042059c0f081df03220d7c0b48193007a023c1058e6912021c1c385858509b9059e01e808f02ce030a192c0210016023c01e80c30052213c2318333092210f41bd81e102cf01745394021811e030c01e85f50016059c01086350d122c2c6068a7114d61ebc3d18d3f17ea1fbc094806d00c23ffc90142758f9a03e43b1402182ce023c3be802082cf023c2338029109e059c1998499018617d40058b430fe22a7c5ee8b0b11dd059e01e85f50016023c06181670c6a2c2c5338a7114d6375469f8bf516863dec18183150249059e04780c30bea002c6dc8021011e119c061803d0bea002c014884f1b922bc421b8cc1152e2a8454c8dd515a234fc3b8816706be0d845a18e5b12c60c1c3d5913d0192083e5298907159226440edd2b90515059e1ac81911ad209ec1068b8d0232059c5c040c980de00742784021811e030c31b800b0d1217d43788a6b17ea299c5688dd507da41a40ed400b841e119c005808f007a030c014884f019206440e5835f18a60ef40108a7f0c56080c36e823b0fee037c0159297214500862338029109e030c01e808f0016083c064819118a60ef40e5802106be063c0c982750c763c7c2c685b708be037a064c5f516860094885868514fe1fc454b8aa1153e2d2469f8bdd0a6614d406486e7093e1b0432688ff1e49083e233803d001617d404780c3168600a442785c5004a1fc454f8bdd0cca124424a820f0cea4072107c0251686442c76f87f1154234fc0648a9715a2254c2cd86811012166444c8dc30dbe178c43a81ff04f6236c107832492a7442c76f8a7f0fe22a6455c8771154234fc54b8dd5004a17d447f84f112a608c42774953a216004400e830102460b7c0738d7104f607fc2ef88bf001e166407c8dfd0b7201345c048ff94fe01740378063170224642dc8efb0b2103268858a7f015603b4091805d00f608bc5c0835f02be16e400780c90b3119960128b4322163b7c53f87f1153e2f7454c8ab90ee22a8469f8a9715a237542fa86651702017427784f105aa219c437823102462226057830290df007418348678b4a212640488a285ab19d495786e68463448c75b85d7141a403c58042298d824aca08ec7e5170100966e48e5515e10086578861f04064a62005c4670052213c108803d023a064c0c8818f0b8a071c1af8c5300a608a4010800b124616f48518dd105a9008601e8021001e3c7c01282308fef07fc11d80bb04f108a62cc82031c9e08ec8c080bb00410476014884f0422017401e808f01862d0c68e802302c20d7c08e800f2612039c08987cd24310476108800d0239012668e827b1ad212ec024822904563c7a3a6cdc915e2187c72a820303964a6208ec049023a080c6b842318b7a428a064c84b1eca35ca047c08f067600a442788ed1d1d023e013803d0186023c014884f08ce23b424a84990682032434282310e9a10bc4fe81288e9b2d0c1af838701f2048c4a28dd516922b4472d8d110f5614cc44f8cc30ca62b3c44046658b7208a46e1863a846300a4427846711da12641a08495007a030c02e807b04620d7c21e8191042216d68858a7e846300a4427846711da12641a0803d0192009c0618685092a023c21789fd1b3d0326014884f08ce23b424c8341092a00f4118837b0192017457a81e084631b6c014884f08ce1254061835f087a0644118910b15e21c1a064c03d11da00a4427846709320d0424a808f01860d84217837b0192251409440c9804e1a4436d8b431baa2b4472d9239019221d46418d1c86f30dec1bc828d0e9a41945c0441387da2d2456882250a6a3ed4451836d14e90a8e0928be9011508460f081df02c2073e0c8835e819318d401385f516862bd4772849f09462bc432180c9144a13bc70e894713523c5c4ec84c11499032669f89af02463c5c76440a38b2e3ad2047c467011e00a442788ff09320cec1a08495004e00f4061835f087a06441188e050192) (ReplayFast.packedGroup 6 0x363c54f80c301ba439423287ef0fe21e0c60f8a6b24ea251c55c89a9128631ec4a283ed0ce219dc3418f591c2e292c52689fb1dee02a45548ab3070e1cec22f86e508a2000403082b1175e330c243c1e70435117e66c885d06ce206a1fac0dd0186002c010858907ea23d423284951dee21145bf8f630bea18e476f807b110a368c46a88d3128e307c36087c301ee2d8c3b88a6b1a56443427885250dd1066607780e91655030e005808f0042060c59789451b1e0fb46ea8ad1153e030c344928120d1030e00580210306030c2c4408f801600840c18199011e0fd476f845f1bf6121c62d816124360782243c199011e0fd4005845f11d237ec76f802103060ef424a842f0696394c16d90390cb9117e0058589001600840c18199011e3b7c1fa88e908ca121c24a83bd085e394c537865d00ba40e21dec43320850c56471800b1c2e22cc45b8c5b1c1e209c581408f8042002c0c1808f08be18142fc84870fe22a8454f8d3f17ba0ef4782834b06290ef69388a4b077a379218ac00b0042060c04784870fe22a7c5ee92f3062912964188c18890f002c010818316862bac243445f801600840c1808f087a117c9598b43090f10cc7828e170696119222fc00b0d96008221ec67115d630321eac6cb0f9a30221decb430fe22a840368d5e864b27843494199864a066447143a996860ea2192c19908661a7c83741999686008400581830332190c04783250fe218142fc8aa10b2234fc85f432596861fc49598c0d15421b243408d3f0527292c107c12900da37920ccc00b0042060c10788e90e6e066414942b991d210cc34f88851c450666010800b0332060a149c8e907ea16542cb829306b2118442284950cba10ca149c00b18a6466c5f6420f87ea037421988f5092a08369638c5a83331b2c6ed412f908a314a06ec00b168600847f08182811f16240054021801600842c4403d86660fc40f08b3b02be3854149805318ee1cca010c02111de2ef431a800b01ee023c01e86911be630f42bc8b43165e3dcc38589450cb60fb46ea8b490d7a089418385350b3636a4141828519e212a201ec02111de2ef431a800b1e0a368c6c78a9f025e03744278487110e06641068b950d2e00f43e18fca841b23bc459420b91de062c7b9419991de15e4412818b8e16061636b8b94825f002c477808f1b46363c54f894318f625146ea83ed01ee00845de81991dee3dcc1c385790f7243ac8e187eb259e0c0c3e4812e81bb002c477808f1b46363c54f894318f625146ea83ed01ee00845de80dd187a11943dc849523861fac9678ef70f9243ac1818387025f02a4722840513ad0376005808f1e0a368c6c78a9f12862ffc63d80dd01ee008409781991ee60d2c2bc412f91de2ef400584950882316c1b0812f15be1f3468a915306421ec43d2829b052e3aac38a8ed10d9e44da097c6351e0a23bc24a820b18b6220c15c88af0af222cc1c18f1917522e5206ec8ef004218d41fa80dd1e0a17a42bc8b65069611943ef8c6f092903761fa800b011e00844778bbd0c6a1a4406e81e102922a3c6d140dd91de18d406e86d324c503761fa88ef177a002c2808f7301ba224c35e408f811e008431a917111de3c1435584330e0e1b5c2cc820b1c2d023e010863524ce15e400580f711de37cc5de40298f7229ba010c07b0016062c055820d011e00a4013869102522d0c4a2894307da37545a48d2d0cfa089468885350042006c2d68c43030a422c07784c924b900a603d800b041a04a46c78a9f128e1dc44a28dd507da023c0148b43060e0c0c8758283025d023e047820d91de002c1068457067603dc67b8d8f153e33e43558314841b01ec00584531b1e2a7c660818b11de083435584331246466470b418b91de002c0c5820f0d5610cc4598e17116e383c1c18c5a862b10cc2328e16841f062c00580f711de08349428cf6841b01ec0138129128a375492a820f0419087675582c6841f01ec0058129128a37545a18e5b1a22251c3b889a912862ffc6c780f7060e0c0c14187ab1cfa3aac848820f0882373c3e88d790e2a0e344908918841f42441d9849518a60e1c4e98fdb249e27a42628ce90fa20f544288744841b0cec22b418b801603dc03d8121128a251c6c783ed1baa1dc454f802908ca023c5a1830706060a0c14282df025e1f7419d832d00a2045a097c67d1686470c3f587c913da295450689b1025e34b454982f0825f1a443478fe7095613aa047c02908ca002c07b807b0242363c54f89470ee226a44a283ed1e0a0cec8e1808f0bea18dc578861f1faa326467484ef0562190c5c3874f0982268442691c7149a0e1c2d284a52049023e0148f05067623bc09786d30dae023a097c70b0e0e1614353408f8052002c07b807b02423c1419d8465128e26a42cc8b950b363dcc2c292890562385c014800b01ee01ec0908d8f153e3c1419d91c3128632dc63d89451baa0fb477b90eb070e062c3e489ed015239144a789d703ce101483c821a8053002c07b807b0242251c4d48943196e31ec4a28dd511de00a47b9808f1e0a030c01387fb24aa04bc57887070d821b5c89b85990b36082c70b8ef7091231bc1c382b119862f6c49787d10e29082e0058c5b090e4822097c8ef2221030e1a58f04811f002c07b807b0242363c54f8cc1001603dc03d8121128a2d246ea83ed1286)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8400f803d168609dc2f487f1153e2f7455089af152e2d2422f831501fa040c19c845711de1b2c0738465013a08ac09e868507ce20bc8db85910a6a0ecc48c80171ef9117e13b80210672115c477820b1686002c36286750fe22a5c54f8b4917ba1b9c9618be7045500f601082770672115c47785e908ca12fc2c0803c862b09dc010833908ae23bc1058b43062a0e3c34292ee87e32b44256438f8016008413b833908ae23bc365846504162d0c00f822b258600f43f88a99153e1dc455c8bdd1602217c373838f03e21a046ab84ef09822c2201ec02101b20ce4115803d00150c56005802104ee0ce422b88ef0d96117c118403d87e22da401e8bc909221f8c21492c5062a17947914231804209dc19c845711de002c11592c3003e0364105880916861fc45e18a9715324b146ea877115721f8c09e805d176613c427780ab10de08c222fc00b0042007c10582770672115c47786cb16861a143f88a97153e2d245ee91b708be14ca25fc021013a17a427f803c88bf008413b833908ae23bc2f48581013a082c342800b003e202440386cb1686346c3e487e715422a5454f89af196e2f742b486e709a21d0c2fa88531f8600f414182c484ef082c5a1800b0042007c13b87cd020e1fb454b8a95153e2b4465b8bdd08be15c42bd86850d960f9c2b48567236e141c25688071a3612fc2c6c44f089a3632256cb431145117e13b820b1686002c010801f0f9a1fb454f8bdd15322ae43b88a95196e2a5c56881070b1a1cc422f844f089a363425686c10d9623bc2ba86930e6e17d4383867111451cde6c6885f1fbe07c466184f1093e1642256c00b0416008400f82770f9a041c5a187ed152a32dc54f8bdd0b1a1cc422f844d089e363454c8ab90ad2130c25692c30dce2be43408f40895b09dc00581070f9a082c5a18021003e1fb454a8cb70ad2130c2b38731153e2f742c68a9915722a5c47785750d262f6c2e28d1b0c1212b2398c6cf1a111636010800b0d9a159c28386470aea4b0c373445f84ee082c5a1800b0042007c3e687ed154224ac54b810708be4b0c30488ef0aea292c34985c5206d117e005810704ee082c5a18021003e1f343f68aa112560c7c17082e3191a117c54f8bdd15322ae454a8cb7152e163447785750d263f7c2e28eaa8d27008419f8ee08b1b1b2c2c086e70ace145c3408c60897f1f2c3a18c8c84ef1a7c1058b430016008400f87cd020e1b2c3f68a97152a2b4465b85690ace12fc2828277067e16342fa92c30c0a17e404e85030e621ddc24e873921e6346c06c85490ce2227c3c6865319c5163628287cd16861fb454f8bdd0dce2f0c34280d90a9109de005869f0d961f34083820b168600843f68a95196e159c2828a9f17ba2a643b8858d01b226f413b458d8d3e00840a3805d0d26027213bc02104ee002c34f86cb0f9a041c1058b43003e1fb454a8cb70ace2a844d78a971692375425c8d2301b212ec72d80350b1a1a142858f3f076614d400b89408d3f499c7b9861f24c11a4e105800b00421b2c9618bc309e21b9c24e86850a891a3e3658bbe8ccb1c6c15a465d906e217231dc8a3113e202c40380a913ae079c204825e8bd3008419c8ecf04ee043c25c45c5894243ca2c6c02107e20cfc3fa442780420ce476943e78c0a19fc373431580422da4005801f1702077c0b2901b1c2a0d7c2f18c78851f26dc567422b8ae23b4a105c0211e0a0d1410584330672238c18a8d43051e05841158c5b092a213c443842722c21e64485428f80423c141a2800b003e0cfc105831515d61fc455089af051e0ce41f38d971a3a01745d983b3109e02ac201894087cf082c18a8d430866238c2f585f107ce294446a43e78416008418a8d43032e12e478283450016163457587f1153e2f743388c5b07ce02749618b368b4b20c446a43158016008400f820b062916361058433051e238c0108f050d5645c4933870702721b5c793824484170a3c782858d04161a5c8b6420b80423c142c6828f068a002c19f833911c6082c379870b0e0e16648b1857b0ce217243dc81070f9a345454b8aa1152a2a645a4892b196e1dc468185351aa60a648a98ce90b3e353c12a89208b1b00841a2800b003e0cfc19c8501258618142fc858d0d0e1ee41ea458d8d96041c3e687ef1d422a8454a8677125632dc4f089df0ace15a45138a190b1340d46c288a909a5082e14780211e0a0d1400583390d82082c28092c3013a48f42b886e10b263e22105c6c1051e0084782834500160cfc19c820b0dae041c3e685750af616643dc859b0fd62a5c54a8dd5196e159c5ed85690a0e43ac7f3428f80423c141a2800b067217d414785011d810c562198314851f17d40108f05068a002c19c828f110a2bc4280c6cb09931f346ee428f80423c1419c8345067e238c147848509922bc434b88b28993002c010801f020e3bf2147c5f500423c141a2800b003e0cfc19c88e3051e235446b88310bc61d3c426838709923f6431a44c98bea13247ec8af08993165405191630f723d3c64a829b145d117e17287c7063d11466ea83ed044a0c1c0a4827f07090fd688681a1108a2d8c62b40dd8d0619dc3438f591496330c51482811b0a0bf2010c00b0042368a061c1490449023e93a86ed0de21b148434021801603dc0058021183e29ac35f800b011e1624010818307ea) (q (ReplayFast.packedGroup 6 0x6c446489811359233e12d8e5d03ca416a0d8c1b303620c52464c5fb244d23163d9828513e2345237ec8e908ce1bf2454cb43112701dc537486f8d962d0c03b80f7024e331c6c78675153e1cdc87288518fda213e3e487c5166920be6038b43105e007c3e6868e905f25342498c2123b249c439b9276875b01341d641a391d2068a413c4672521209636186750dd9206e094812500d6022a3fbca0d09510c5622b82cb062a0b223facc1f14d63aa23ccc00b092630f23bfce6b117a186c930477d82461dee031911e8eef0f1487889d68eaf313469585091fcd1d1e34882250b9e14d23a2ca1513691a7e1a9869e8e6f181c2fd8a4c8dfb12548f68c528d3f0a0444f875705fd1a4e0a592948bd3314c00588e9092a342c1f48201048208ec0d385bf001205c22e0c3bb078e3f6a269ca130c22181c54a8cb7152e2d2403280711f862d9c07f85670aca1b94269870f095214ba2c6c7cd246916263e686730d863a8225fc2011c4e3c3a246c7b917ce29342998509174d0e3e8e7835119650ae654f8bdd152a32dc00580d90ae20ae43388f230dce17d41c78c63027e2aec04381ff08ce0f5663181a7033e4be21c7c571012612c409f850301ce44fa15cc57101b22a5465b8aa11ade070409f80e718c6159c25886fc83833f3c06c800b00ba2aec0498f3503fe05243bf8241091212142178c53091a4be40b88175075e16e443983d30c26070211cc01f1f9e15c406c87cd0fda2a7c5ee800b1eaa4aac37685f50c0e17ec26880e7027e2aec0498f3503fe1dfc1208489090a314c2468873075e4be200fc00b020e007c0c186cb0f9a00847aa823901b2443c2b8838f0572181c1ea8a6b0dda19c425f87ed09a32a8454a892b196e15a42b3864713be292c50c8a290b1112fe2b880d900162d0c8de8433258e31b40b8824487ab28fc5fa85670fda1414575854885731bbc9558a6b15d60ae21c7c5c90bf63c8c3778a6b057328fc71042398016007c0c186cb0f9a3d5400f81830f9a1b2c47487b925560f5496186710d0a08e41ee8c92847310cc24a82b918b618844108873116e210c6a14021867e008404f828f0472007a147c0d90ae2051a11cc1830f9a002c3658dfb1e02360c3da8ca88043007c0c187cd0d96002c308833f03063d541f988e9257a38ba00fc021068a3de4010926d068a2d74010857f068a007c00580a51ce2050c11c8dfa80430a3c0108f78851f008414784ff0042007c1478abb01561f3402e8107001649fc55089af125612b42c68dfa851f0a3c2ba800b071e37ea147c01f001602947388143051e0362010c01f00160cfc09d813500422a8425f927f09fd008600f813502760cfc3e6805d020e002c4d7892b095a134455d80ab004216361e9894089ff23bc5de44d1801612fe05288ef051e1aa438687091b7e1b4c2dc8ad2851f002c1c78020803f041c005801f0afe15d42bd87cd051e0cfc03e87b91a2a2a8454a8a99135e24ac65b87710e62109c22f92430b21117e256845708be0eec66144ad889a2cca22fc2cb05920a1414182971b9e11346614457878e3c22213c5070d9a159a1c7c7b91a2a2a643b88a95196e2a8449589af00fa1f3408383d30c2a0ac478b8e751efa343c21384f0851f007c2bf87cd0af615d4083800b0f723de403e88ef1a2a2a643b88dfb0c2a343c1c7420b87e6240424d401f807a007c010828f047223bc1058eec862b0a147554239897200d406c800b07a6041c30a807d062a49b41a28b3f0f861d1c3bd871f0e5e08e44d389c7143a28ec1588e751e2e0b2c2788283084f127c6e7930d1d5908e6083800b00fa0c549368b3f0f8647cc6ea8b4904723cf414d8297249e125c46488cf115e1c245a186711a0508e6005807d020e110422784970472493c38484c30d8235421c7c00b07a62a5c5508dd5135e24ac73a8f170596493c14190dd092d0c56005807d020e1f343dc88ef23e6345454b8a9515322d2465b87711a0613c433885250e121b042b3428f803e002c01083d3020e051c1a287cd051e185403e91f311de0c545508a99135e24ac3b88ab905623c5c7be82c919d23f6c18f844d197e217218ac7cd1a2a3dec3dc8aeb086617048b1428f807a23bc005820b0e121c3458886270cce090411e842f02e1082e93086310d52186c38585e724c900f606a8fa1027d00865b992610d321b5c546401f867e3de2005c00b004200f40c1857f0d3e082c5a1803d004e082c348800b24da00841a281830afe2cfc3e1801f1f1636d43ee8107051e271c51d8731062a2b6c56b8983138628cc96785330a6a141c8e38224862b041c398869112f63ed44518d4f0d9a292c2c69036851f041c3488dd516922b444b183071cb61eac29985351f6a48e400e850711022b2452989e100d217f48f9403d8416002c010801f168600f414787cd0d1e23bc18a86911bfe2a5c54c8dd516922b444b183071cb61eac2998535247229e4451801d0a0e202c4408ac91326294c52a8f6f06ae0a2c14c8835149d0c562ba8f84851f008401e820b1686002c14787f1152e2a7c5ee82771bae15d213bcad1169237545a1869104ed0a3e105803d1686109c34887f1152e37545a48ad104ef0c0c299930f247202dc2068507110208c614782f0807b117c01082770672115c47785e900161b2c01e858104620e3a01ec20b0016) (ReplayFast.packedGroup 6 0x245252fc9d917f6245c285905c94a3102c0598bfa9463000c1418b2917f526de0948a51136e1db43788a71182a2d7c514c129024a03ac4fac77b1fe526de094876d00f64932160c02716861a1410489f51cfa28c40928129006e28a43788a5f136e228c00a82c115ae02045198a6d89ca14d252fc85316be294603d876c94632d0c4a28c1f1baa2b445028a6b1cb6228c44f847f0de21bb42d0864f0712172c4ed4a2994ce29c46ea8c1523520c0a3facd9f0016301c3fa4a198ba20dd24fac2050d0a08241db86f114e234fc60a8d3d1036275a4dec6510b21252e092812901d61dea104c9f513f6252c1e083c507860d841d98637137a28645b481e111ce379c4218a29041248b2514c7b50d222f7a513c7e3179128664a589bd078a0f0c4fd83c106ca239c509931b246d284e31b87730b0a3b745b94209a4c208224fdc94b07820f145af894b13ea0f141e183670db627ea507c089031e077a4fed00513d304544f449fb8f6a4bbc31b8671260927d61b38685137a1ed497749f1802e02024f4c11320c526f64a583c1078a2d7a4dbc685168639b4183494b86c60d9c1a983610766002c1e583c7129626dc5af800b040a1a143da8c46936f38b4480849906660cfc5a18307138226fc6c78a3515ae38b448086db136e19c4348870701ca2bbc52f49b79686002c29988a10f1a194c440881b1595252e00583c707960d841d9894b120226dc70a8333093126de1d9800b0796252c48083c7136e0cfc24c836118b5252e1b1800b07960f1c4a58205137a060a4dbc363136d26f63da86f11636464a4dbc0f5136b2d0c4d5c3071cf604924a5c6850d22240477c89ab049a1dcc00580790f6a252c22949ab9202008477c472d89421cb24d0c2e3126525ee31b8de292df0fb45a482210a5e19540fe496d876a12024a9c345129b2e746808ef68c2701cc7814611953625a22c6c84308822e4471e4205840a184c30887730b1a2db2102c1b10c2618441028b6d0ee62d947d581a121522bea497c8d300a20ca44208845056916362c681b091ff0d243b948cf81b204fa102c205180d23263e291da8fef0f0c1db8cc28e6f15c406c8335028517ee3039201198508163088613040a17ec33a8737036218443098773235e28145fa91d9119d17ee0d886110c2617ec36583010dd9181e1db8eee860329c460a83008bf723243e687f70fde06c430385fb15422a7c60a8bdd090611fc41283c3076e10244ed48c98fee06c44648a01140a281c5688bf517ba1fc497888250f5e1cdc467c8cb16692326241847f07860edc204888d93a627d422a41ad843e06b412d47f796861fda437c6930252049403580ed165520be46587148fef463c44f469380be332a2e1c7c90f8a02a20b6c16d006514363e587ee860346bc3b9429f87da37545a482211dd20c1c29a85330e5612a432a9006847330d48d740b18162193459141b180ae184c0d883f3047201dc6038a7310da068202bc61303620fcc11c8077180e015c68584030766184430385fb0d0e04a44a2894707da37545a489a90f724b3c29a85331d2216244ec8301053e2cd2180c7910a1a0c0448482830fed162650a8a4d0d2612a220ecb3513b20b9414b831c8473015c11c86cb180e477c20e448d97ea33e2245c76716c5107630981b111ea0f7477b92f71a150fa646b912722c21b8211cc61303620fa471680571a160f74603861104721224245841708323f3c91e86c1146108e6308861316ca184c60381b11a1623a45ce83390f9a1e0444692f500ae184c0d88d0b0806301c3448b4323a21fb43618a970e6e2b4456691dc826b003408481a681771a1c60540578362015c309887080af02ec30981b107e6015c1f482391c5a342c1ee8c071152103205dc61303620fcc02b807707d208e47168e631a1608041ee8c530766301c723823f048205240b68129128e2f4c0dd81751ae202ec007834b0229015e30981b107d208e47168e631a1608041ee8c530c2217d420e8e47047e09040b685c3097204d409c92f900ae140a20ecc070c2639e430887cd03620fa411c8e2d1a160fcc1d986070bf619c457587ed152e2a845a489af09a63c8c20e848c89a7210c36f88d5111a2d92206c8871a86103436f88d4883b301c3e6861303620fcc30385fb0fda16244ef8a4b1432134a11cc61303620fcc6038dfb047210744378338883b184c0d8882f07e508e63098dfb03620fcc60386110bea08e43b38b630696007a206c86510864b6211ccd0b110e0fa462d83dd083a458443292d88363301c0d88ddf16861fc454f8bdd154234fc206861311d218442fd88c90dda19c4342901f217e08e473c48c9881a184c2fa86c10d961bf2206cc07036218443098b650f02377c303868916861fc454b8a9f1baa2b445ee88a3113e42143278737159a2aa44408353081a3e3440c486181f248aa0d8c6110c262d942fa81b111ea220c26888731042316c68b44d1908a210c43092d8883b23d471292cc8363377c603861311ea18445b287810bea232477b8431070e220c62d884523da31bc4398b7f0f8618bc0d882070dbe10742cc41b18c2617ec303861109a21b0483a85fb036225e491344d18d821a1c3f79075020e1342464c61311ea18445b288c910423622464c61311ea30fa0d8c1070f9a181c2fd8c7b196e44dc2b388cf02f2))) (q (ReplayFast.packedGroup 6 0x16ac7d9438381de002c03e8027072e0e0c24a801f25120684402893d22c6002c08387cd00fa06c4365909f23e6354426186bb23861fac3d980a913ae21de89b907b09591aee5508a9f135e24ac5ee845f0d75125607788f508ce4a240d08fa70d4212544538aa48d4323d4685886525b90e0e013839701de23d4005834b07062532288c4c301510e5e077839706720fd42884695892e191624c842b1a150fd601380cd11ea11948868b6307ea358c44383e887eb119447a83f51ded0e5e07783970a2344345b184650342123e5c38b89110e2e121cbc02701de0334005807d03623c42177c683149903be005807d004e0e5c077861507a633043e68a9715422a646f089af0ee22ae40cf8e7509e244e47ef885f003a34348078fed10ee144450687a30f260bbc4e84383a3de124a077c0ef07062ba21cbc00b00fa009c247861507a60e5a247c0ef15d2123c2ebcb43004e1fc455085af9a7e47aa247c00b091e0f4c30a802700fa0e5e5a187f115422a644d7877115720b247be84f109de2d6442e90ff1a2612ac0228397141a266c15444b387922352247c00b01de2404013807d168629bc4cf40ef8016009c0d880ef0966140424744b3804e01f41e98ee30d9629ac5348da517e6337c55c84c1098613c442f801b1fda34343d187c50cea2aba247c00b01de06c403e83830d961bbc5338a7114d60fb46b78bf519be34dc27888e91cf2392401386cb1b4a131426091d92375067e14b8e3a81df002c0d8807d004e03bc3e1848f07a6119c1c187cd06720444709819f052a30421c1c00b0706009a247c0ef001606c401388e9091e1f346dc8e78891f002c1c1c07d14e5067e1e9807d038a070c0ba827b0d82360c6708da514d629a42eb8399098a337c55c818d09e22d6487f895b0036282a077c027001606c403e87ef1bba2a8454c8a9f1ade26bc3b88ab917ba13c42778b0b0de217443228681033e002c0d8807d09de174436080ee833f0f4c7ef87db038903be233800b00fa13c488988e9092a314c22b83870fb641b40de40cb95421fc2026c6a10d4e1aa433880ef1cd2013401380cb033e039c00584ff00f24a14093419f8016032c231827903c608844bf8c1f1b5613fa065c57502224b22026c67109ba1aa4353869501de1a84734804d0706009c065848f096616bc0cf448f8ce2137435486a70d2a03bc3508e69009a429c1c140cb8b92039c065848f187204942418389128a0f0c257419f89ba067c0ce86710d521a9c34a86a11cd20e0c0d381e3044225fc60f8dab0ada08e22d7c4dd0ce21aa435386950d4239a41c185c90b5d12ce1c185c9096616be220848f08fd0e0e21d8b4315e2064c2d78383096735a4259827a87071104673847f07d6280468e838308a116be065802684731a9c26e86950d5219c411c44af96860fb46ea8ad104420c0c44f865714a108e601385c9019608e4247848307a2482a247cb43140228141f68ad1183e0884112889f1ffe1a4c0948dab0cae48ea11ccaf10326123c1d983eb0906339c500891f1b85032e5a190a715e2064c24783b3090624945008a0500c201b46ea8ad1183e2fd487592f11ffe480c3f6404d804e1a9c35080ef1cd21a5426e857502223e3c09f8b430472315423a82791f7609ec0658193033e151c052835f095e2d8c026423984722eca077c69509ba03bc2d785750672050c0a3810b158a151c57e87970f36119447791608b5f03bc2ba869509ba16bc36b8b030ade46bc5028bf511392c0e353802711ce12366a3848d140922760138cf90d4d20a655d84b10fc605022d7c0ef096f15d47c7415787a230da077d31b0d521a9c26e85c90ce234b411082250cfa20a40778a4b149a055c12790f7002635820abc1251872307c2248a0523962762077c6a90d4e19c41108b0315a2009c33e82251a5a13742e48159029e16bc0ab88a3113a1e8c25b888101de2b241ab844918712c0e4a28a0108fe093c09248298cfa0894696800b0ec6053c077805f149a2b3408f89451baa2b444144b019c822282414cb430606403444f429d87760a7416447638442089433e8fb0832f065c044805a809b0d641ad88db11221e7438d8331009a0ad21b2c483044a0d940db43f188fe111c6ad8d3d09061d8c344882906ce0d941f88689004e299c54b86f10dda180c2fb91f90c9e194444e8b47043d20a601384831a7a356c23f84470ec61a244ec89d725f62a7c5ee853a8ec70ecc01386db11ce18dc4cf870701f21f34414876306c20f5a2e5c3550d12120c50083ed0442281460f85cb15df02b409245cb8d12281c5ee86ed0ca21bc42e58a0107da07f44b889e10b460892575cebf03792b6600581b118492b4e1b4801919d91f6e72f85ad0fb51f1e14c806505911d267248d3719850f266b483c9084a326a38ec5d109dd03c63e380eb01e2480a286d1d90a1a2fc438a43b191061c743a488dd10e64bb4317882107611c8e2fa86ef14e230548d787cd0bea1bbc5358cdf14e2305495987830f863b7c3218ad309de13c43918fe7093e2d0c0d092c711ba22144318b7b11a52b4e0f88482957f096412e81030d9e2de2552cef7108a118446a4a9d867e126254dcb430d220fb46ea8ad1044a088418392391146195c2d791a3174636a2547c8f702362e543684a7d8636155c18c4a7986360c6453ac7d1020a) (q (ReplayFast.packedGroup 6 0x40e423a8fa714152ed61fb8115022632f4831800f1dbe057c8644baf8112434c3f2491f80f2247a191c3231753161c013432386461acc04185b9092a179e03c85d787a224922dcce7f055a0454044818f00b608bc3929005040608042f38823042216642dc8b808647009c5a185d706462d0603c8d408647009c2eb834d06461aa45a18083168e39fc07c87cd0112063c7bd8a97154237544958c15060e09fc5ce84410e9a1b6c5a0915e973b0c8423d829507660b722ebc3230d522d0c01380830bae055c47386db08ea1c9c0728629022a080c90845d78d5239fc044818f045e175a191c027064627d45ce8ba896e344543f649f5968639f45b889f514e52ea60138b43064639f404180f90f9a1fb454b8aa1152a2a7c5688d3f1256305465b8bdd21e24c54241838b13aa20941eb8ba394961a048c943239686009c04183230c1e055c53992b3087a01743608e7f022a063c11790048647009c1c18322973b009c1c1c07914e50c8e04183f708ea0e0c1918cbc87070fdc3aa816302c23e9c1c18c7313f92e3630a83d117aa120a5a3c24103fe1f945a34b718c1e280c5028a0715722fd45ee87ef0fe24afc75c86ef0f5e225c33a868110ab46e442a45e187a21c82157c00b08c62dc453d8b1d07b202441008134832f036412081ff0122080410182451cfe267c0b18823039e043415785990bc2065a5c5cf491b0d2e166118d8f0d8e2a7c93e445988b2080467d824104f2013c65e4b7188c60ccc2484b4d840609025a3c241133e0f7c95145d7831e175c67387250e9a2d061138d9696730fdc31b8a0e933f090412282011fd1208e1ef83eb06bd1c9667381151ae109d62af87ee81933ffc8784083804e032404183cf133e09d459c87210d4e15d44708dc51d8601f48d78157140628145e989a90ee22fd469b82cb05921fbc3928cc110452ce6064904501052cce7ed831c84eb09d44cf8b290192020c1e780270e43183c2418a03140a281c55c8bf517ba217c42e87ef0fe21bbc75c87210b4e1f1436191b8965315d458dc6db25612c0e277885f10ba13041b58cbe84eb009c13a80c9004e020c58d8615160646ba58dc07b133e032404183cf004e2c2435386db11c211d456285f515e22e1c44287c311aa1fbc418910315312c263078b8b09052c0e03d8a03140a1dc460f8bf509de33dc2ae87ee958b23848e04aafa22a3302541c8a3113e194c6c6499f8192020c246802690471cfc01387c5225a2cd400084c5142a47a22ebc2451e3e058c0b08115032b39a480240838106009c06485af0bae065404180c911ba44340d092c716c6229c455848f0e472dec46988d722c2465c37086632241175e0ca85d70bd744340d092c7091d175e2eb8a9f17ba065404180270d96237488692c70dde2d8c5bd85f5040a0fa41d8ce430761175e0ca8083004e1fbc3e188dd251244340d092c7091e2dec1f49127110e208c2cc835f11b217ac43691d68b5f33047cc8aa0832b16bc041802701922ba43658b430fe24acc5508a9f0bee30545ee848308fe20bc93883c1088a0652247cb7b16c6123a2d7c08300f603242d78aa11f26175a2d7c5af0105175e2eb808300f6009c06487ef221a06849638b7b01ee049c6158c1f089211145028a6b090647541d98cc30e4646bc8e283b117111c8e46e87c317ca1b2c39183b123a6465c469496d9042221c5bd8e30905f11244b645d78bae020a290c7f123b21e8c41741d382ea414a041c0c903a6020c0138be515d1074e04190a70191020e01380c903a614844cf8083092a33045508a9f182a2f7438b848308fe30041e0844319864c044ec408383a6148498986b301b2020c5ba83e303ae412c11e8a0d82c63e9a10ed0830439267e479899e81073c7c12080830406080468290948a43009c13a81d3092b2374944910d034211d424a8fa716c6229c46b449591ba4a2488681a108ea3e9c5b188d7114a2a0a0e9c027019212545a187f11542305450683f10192009c3e68b430fe22a844958a971baa074c17180ff05fe0c7415d823483a7009c0648b430a4203641a487f11542305438b87cd15321dc449589af152e375489a813d01ce318c98a815f14b6395c1d981d319d1148606c80c9004e1fc45508c150e2e0d243e6892b152e375402e81f100d204f423d80e70886395c171852105fd283624a8ae9004e032424a8b430fe22a7c5ee8aa1182a2a5c56886df0d12227c29d848308fe10244fc83b508a91b7e23a8111226a282c36f8fa71e46058c81c91552621282e8c0900507de40e24cdc93d1112159a49ec0b70605247e4308026913b18dc393c8e723811aee5a1807b14dd16b60c982631e4608f224ac07b14e6009a1cbc2032216072c11e43838eaa3c7c08a8ce481df080c76f40c981de03241c186a711f615d47b4906b0a990e0e1cb800b07060f4c30a80ef00fa1b2c6c18bf314d629a466f8ab909e2217c00d85ad0e4e0db47d940c9872e002c1c183d30c2a01f401384951826124c84f8943128e2ffc5e989a90ee207141658d3301920da474885ad0956283450a890713a23d7c5b84495872e002c1c183d30c2a01f407b8127128e2f4c4d487711a6e071416582c91a66355c67480c91d2216b4823439781de009c06687cd00160e0c1e9861500fa37846608aa1153226bc3b88ab909e2217c748801d06d6) (ReplayFast.packedGroup 6 0x9c87380d8806302bc0618b29004e00c42f080310186020c013849525120684963805a83af21043a888d8832f4b1c82692891f4e23740d086b3232e23544538b8a80b741347d387cd11ba08143f78ddd15422a7c3638c1517ba11fc24186f1088619c43fb8b8b1eb2229c8cb88d48063009c06180310c1e016c3e687ef15422a7c60a8bdd032e211c7f98eb918020bba0cbc083015e2da43599313032e2dd421683df04222e040eb901b0bbe412a02dc0270062020c0578b69066a026c7a980d9055a063c39083b31732283c50482dc806308dc057802700b61f3406180830fde2a8460a8ddd08fe068446e80310d8211044318df71dbd08de02d8083015e030c2fa803196d20fdc0ef819318d24c4c0c88a0f1ea6078494492c71f4e05cc1bf8031056e2e2c97281330a99016e04183f7015e2da4088809b1ea60ab40c78a0f00b618943ae84d6818702bc0418027018608dc07883351686330454b8aa11532375460a877115724154132861507a22c941b2847b16b2110c4eb8cc3132a2ad413780731f5d09be145916e84cb08dc01380af0db6020c5b480f1066a33045508c15090609941d9864325362bc4137403b9686396a00bc7cd13ae276449c8a4d098213bc493801700fe2cac01d832084cb020c05782371686009c06180f1066a330454b8ad116d21b6c1f88fb515322ae45508c1520aa09941b287710f9a34f47f98cc3142a293456784c109de249c00b84ab0e224ae21f8c5750d52233c3828c6315e2080c8394265810602bc5b480f1004e0cd46608a95196e2a5c56887cd0aea2d0c2fa85fd04de1c140c9929b0ce2208c451889f0806400c6c68a8301ce193c2b34237804e030c2f080c30c1e009c0578083046e026c6608a9715422a7c5688c1517ba2d0c16a826486cb202c1e2885e80ff00dc00b807e84cb183c60090490de108de0138db901b1030e0578ae9004e030c3e68b430fda2a8454f8c1517ba08dc10286f11a7a120c6008364846f009c06180af0f9a2d0c3f68aa1182a020c5b483f707e2036481c850d209a0584316875504ca08dc11e450d9f4e036445c91810326098c6318f231e410d963fb901e8187020c0578335018603c62ba8b31192e02147a940c388ea030c1028b43015e04440418027158e36e436080d904f229ec0ff80908187020c057802716d21b7c1fb80c2815f009c0788cc1015e002c07880790df103c61b280af804e03c405780c915423302064cd3f182a28a2057c0f10bce02bc06486a711c211d45628af1170e2d8c39785408193009c0788b430fe22a5c5508dd51a7e305418180c908fe120c20289f7077211521c5c4c109cd04763d78eea81e30e2c08e80af01e21a9c48f8637158903c601380f1140a34f423f848307e2111c1e187f713b2252c6c78a9f0a190e2e013838b0252363c54f87f1168612521c5c0af0106017403c83f72536137444e40af804e0e2c057800b00f206c408e80f91b562e1456c438b815e0d96013800b00f229cc06640af97520d942f383650c1e009c08e80af1d9604a453786770d06251c3d987a70ee23f9c27740af823a183c013808300c601bc05787ef1bba365454f86c70ab603b45ee89271232459475c40af8e420f141dc860f015e3ae4377884718021a0c2a9855f1496164461c812516ce330c4a28407080a24ca057ca6714e229ac1f68dd51a7e30545fa8125090643943f883c50f4e480c1c580af015a1a0c17e895704350d961b2849487171bc45338a7107da34fc577822081e3307c5fa812900de1fc43f787af01e204921b2c11d004e29cc0318b4314e61a246dc87f1152e2a841f68d3f182a088409280ad06c9030e5a186891b721fc42fa8a9703c20fb4061411d823a002c03c802707162184066438b823a009c191c3830015065642286f4823b065448f811c832b0e2c1918083032a071e0248b74832b0c8c08e838b0d52020c36d8049032a0fac5d5882325ca105c6b4804f039225220cac02700920d3436d86a9032a459c826843925ca370c6b4841914ba046465e80c7038e3272024c6db07be06442398d69004a012495141c7838e19bc916438b823a247c013811d0646020c1c5860f13ea10d45ba904d07be06443e688611bba01743608e1e87170c8c04183f707160aac5ba438b804e047407c87cd16861fb454b8aa1152a2a7c5688d3f1256305465b8bdd01920e2c98a848313aa20945d189d685570644239910b212a3b7c68e8a0d009106560b08baf06f104761918083023a065403c85d7055604740418323032a01e43548cbd1ac2045422088e70db60392155c083064604740ca80790d52239c36d84750e4e03942fa862901ce442c8ce812702ea052457541958d520aac0ca8a61141e418c65e8c9d06f6058c73489fc8ceb1b6c67242ab8d520fac5d58823082e447411e8cbd031e1c920cac6a9032a32f411980892249065615587e5193a044c1bd816303290aae951929b047a48b41bd81630daa339c8ca81cb1ad10476013811d00f20aac1e88b088557047410280270cea125208ec0270646020c5da860f0e420ecc23a843d0cea2dd415581911096442c069859902c6327408e4675968630343f892b30cea1a0455086c71a7e03245254bb58646020c1fb8bb5046f3c8c11b8c7e976b2ed45dc80890fca32f40ff8c9d06f6071c87e4bb987ee)))) (q (q (ReplayFast.packedGroup 6 0x116493886ef0dda0f5e3f683d51dce2a521b1c03101ee36740188b4301ee120c23f8449088a0f5c1b189aa892b0f54376445981ee367401380f70842170c6c991d8884320bc23f91d50a7d0f562e6859d0c3100c601880210c6615b497f412f804215b435490d6812f00842b681df2536063c81184db14ed00c60188021091500c601880970672030a04bc0270062033400581b1025e2c2c6108096825f00c4013800b036203344748ef9010e1bbc37886c11c6e19c4097809391d2464422c8d0a810f29c45358d3f17ea42fc29040318062081421080870126281c5ee8b0b0929024e08880210ae246bc23f809f066a11047f28f530281021e2108111004215c410288cf0e6e01740498abb010e07fc23a83d520ce3c8c8a54421804e12540b9cb4314c6025e5a182051ffe1a4c76a8919181a407c36392b280b32d143784031804218e404b8475006215c4088809d027e3d4c06b8523031e4be41ad8d97084205cc6fe805914ed00c604184950d122d0c0188fd1140212bc1da85ca87973ffc09280f301010d3e1f68dd5044a086c17e8677081625d204bc0210c72009c146849508ea0efc1a783cb05be01441968cbd0226025c007815f0b5a415a1e5cb430796298c85f43cb96862aac2908a97154237545688c1505fe4754241847f050a0ed44468409113e226c3408818877f18e405083f7167640e47d389fc851b00842b8809d01b2044409f40c380423f3a041c0210ee500c624a868908fe120c8ea8389111a101c204917d16161a240108825210a1b1c30c85a30b4247dc1124021804e020c01880c30016008414683bf25aa1f34083861500f2114c8f98943128e363c5ff8bd30ee22ae454f84ad1aae34548e187b30e2a27bc5568e9b198620fc1e581c506da216a24dccc30e2a132c3a18b32877f00841df86a70186020c944820d1e923dd44228ef71b0d0efe013828d0186002c01881b10a0109961d9826516390a3604180c3066600847804265894a2172010c0c3001600c404180271686099419f84ab020e00843e6868f096e18547bd8a9715422a5454c8dd515a235bc4c7892b196e1dc455c89631f6a12b43988b2511de0a3454e849707662c747db885d10be10645b38831101623544eb8a4b0d8207a41c8428d91de002c30a8b250f9a0084083833f0882116c62d8c8d163a0d8414a849b051a017476d8d57077e349a25bc0c304ca009c0188b430956020c01087cd0d1e2ba2255c0c30106099419f84ab0aea3e3c7a98085021e0512255c0c3001612ac30a802704ca2d0c0188083090e299c53583ed15a22fd466f87e7164a1f0c23284d7096e1a247748a9321021436595884e896f030c04184b7004d135e3e487c5001618542438a6b19be2c945348ab914e2263c6b786cb07662c7467090ff10be2d64201880b0b86275c1c98179106e09740df81c30026423225bc33f00a60d7463b8775163d12ae061808304ca0cfc1f984ab0aea082c4808f8f153a3d4c70a8085055a0a32255c0c304ca2d0c0058031004e06c42438a6714d60fb45688bf508ca23a473c86891dd22a4c44f87e710ea1a242438a6b19be299c1f687c30f8a235c8b086e10c862c945958acd1a5a22021bfcc77163d0abe00583bf0796274c74540c38062020c01382af01860dfc25385750d4e12ac2d7848e8957129c4708dc51d860f440ab84830f6628045018a0507da2f4c3b88ab917ea3edc592885f10ba1fbc40288310f86213c2e188b716562a9c6448a93042e0d8458344a78d96183c37792b31bba29c43d98c150b8633ca1bfc02701860abc018808316860dfc2ba84a7066a055c76944a7894e009a061c031004e16bc06144a78f9a488c01840c38106030c88681a1258e23745b18b7b209e31a4452916081870abc0618ae886cf079c44040c39686009c01886cb158e0abc01886cb1686020c1b380d901850d9e842868914ce29c45688c15114611fc2418367089211141eb40c381060fdc1578b69066a00c409e8a27021e042c8388ec70185123e06c84b6890f1b2c10286ee87e322cc4428af0855f0abc01883f122b62a821f8c027055e00c487287ef0fe21e0c07b87c9109e02a46798a05183e3ffc3be437f8d96183c1bf8ddd256633cc3e287c90f5e02a21bfc60f140628145038ab917ea2f743f787f11d7249c437787af0f461a0444b885485df292c4eb814f090d0abe0188fd7006203dc1328083221a0684963848f0d963ac4827426f91ba221446b88d30cc644848cb4265804e2d0c5318da3006108de2fd80f1888a11fa061c08307ee00c4831800f0c4a057c791903b21960912057cb43152e2a846ea8c15090611fc224844507ae0d8c183405b8f1e08c2018c031010602bc19f8f010062002c04180af067e03c40d88027018608dc3e68cc100b62a5c54c8a9f1baa2b443b88ab917ba2d0c16a8265027a017404884f1227213bc6ab80ab10ce448c52684a70f562cd2132ccc1152e2b4454f8bdd16860b5454c8771164a2ae454a8cb7154224ac6ea87cd01ce318c4ea801104de266448c826505c60d441df8b5b05fd09be80f88490b21099648d891905c624f418e856509860a9a11bc027010602bc018833f01e2002c0d8811119f22a5c54f8dd517ba2c2c06c82af18a62d0c93740c3815e00c4041833f07e6209a02dc083015e00c419f80f10016) (q (ReplayFast.packedGroup 6 0xf1424140839e461abc2f6403181ce4792001c45d010e23a400580310042009c0d881970ae21f340499289034208344028169051e1b2c083808305723bdc45388ab070e2a9443b80dd0c42198c25585431ea6127401a80031476290c65b8a411baa35bc4958c9521d61e9c1e383f51c923aac1a54003857a024c0d082b90042065c2b888ab010e23a44538aa501ba18843318543093a190c01880270f9a05a40059289041a0a3c365810710ee3bdc1c38083100a06c4462831713b2330c51582bf0d96159c2b487150a2e13340018f59083d0af604981a1057200840cb85711156021c47488a7154a037431086630a86127477b83870106201401880270f9a231415e82bf8e261e9c7a742bd810e002c0418071032e00c4010809325120684106828f020e1b2c01387cd0ace0ae445580dd11d2229c55286210cc612ac7a980350c8605a47b881e5057a271c4e683ed131a086c0d49128857b00c401080dd0c42190c0cb809303420ae4455808711d2229c552866309563d4c01a800b010601c4944820d051e041c36580270f9a159c7b882e30ad205a443b880507220c740bd8eab057e0af4894814d131a0dba06ec031004e065c3e68169010e002c010809325120684106828f0d96041c43b88e905723bdc42288a711a60f741c388ab010620142b881b11ec62dac3c087971ea6150c01a849d118a037451d8a43196e29046ea892b192a0f1c18b83f51d5645fa1e3c1070f9a01c46e7834b06160af417e434b820e1f3418e917f05f617040a6836e81bb05a4043800b0362065c010809325120684106828f0d96009c1a586e90d06211c402803101060ae477b83dd0ae222ac4748845114e234c7b187970a86127446287810f9a041c43b83870ad20374409831721310376043800b010601c40cb80310042024c94481a1041a0a3c08386cb004e1f342b38569100a0ae477b83dd0ae222ac4748845114e234c7b187970a8612744628b6b1ea600d43c0838702d203740bd84cd22521c544c68cc3029a0a041e3836e81bb065c0188021010e024c94481a1041a0a3c08386cb004e1f342b38569001606c40b4834b0dd2211c402808305723bdc1ee8571115623a442288a711a63d8c3cb8543093a23143c083870722145406e434b804e024c0d088050062020c04382b91dee0f7401081970ae222ac10688e9108a229c4698f630f2e150c24e88c516d63d4c01a8781070e4a2414781070d96002c0b487cd0362299c5388a6b07da37544c78a3f226e159c1a580dd02f644a403883f486973a54774841e8573024c0d0886d0106009c0188021010e024c94481a1041a0a3c08386cb001605a43e681b111d20ae4338869b18d2229437486210b92210c1f48a6714e229ac37183ed131e26bc4958a3f17ea1e0489b85690ace34543d9834b0722117c51690350e290e46041802700620084043809325120684106828f020e1f34005806500e2243484b8f70869707a472e821f072205dc28942b98042024c5b2808711d2268a147c8e91f4e1a84147928282d3024c9448197010e00c400f84330d661252049c031010e009c3e68093001606c40b44093804e00c40cb87cd010e23a4010801f1f9e119c19f8b430fda2a8415c8d6f0d82024c791869d108612d446a879509a62242049c087032e00c400f846700423f3c06c857111d2024c0e08c530912318c42291ed0962235431086690a89065e043802711d200c40cb820d01060d2c34a44ab804213d42a544959f4e024a0cbc0270062021c00581b1032e2d0c585816914ce1f2c1f68dd515a2328a0cbc087006200840138dfb06961dca043c4ab15d200c401387cd010e08147ec8087040a009c0188197010646bc5028a0717ea2f745f888cb21ca1bbc86f884701523fd2147c8dd0c42218c6fb4197810e0814013803109561f340108fcf0692065c90f8b43088e110c3f692ab15422a7c3638c1517ba480484986f0810f009c01887cd00420a3c04381070d96356c50089ff140e0fb465b8bdd1d2a15a424a86ee810f12ac01085710062021c013428f8956008404e8027006223fc14744b780ee2182255c0270b0e00c2252ccb108fd0aae1f182aa8383030c19f80210ae2070446740879e620d2404140318042021c01884fe87eb0a0c0a5891c80630fd4043803115d11176010856d24150fd604385ea8063009c018808307632d0c7e880f71b4630e46c78449088a2a7c661852084df26c41784087810e09bc19c83f5004e00c4043800b04de121c5358bf514e235bc5338ad107da0d8c36581b10d122d0c5498ee91146020c872852123a2170c48c8aa702ee019472081bc86c70ce4010857106ee3f14147430186662b8424c845d1ded09be0188087001606c47ab8082810f00c401080870602121a043c02704de021c01880210c72020c25288dd221a4b1c5b183b116f6235c8b08c6906c5129636591d10f8a481a137c031010e09bc2438a71182a46bc041445993ae170c86880a884df036401085710c72027409f810f0fc612c40af875b1b95021e0108087006208149148f10810f00c401086cb010e368c7578c1f14d642143769289221a4b1c33886770d062d8c5bd86190b9209bc2cc40878062008431c8027010e1acc46e910d258e413c5b183b10e450d8e13786e0810f00c407b86cb004e00845a18363010e) (ReplayFast.packedGroup 6 0x9ec1fd86670f81020e00580230006008414690c10d66031c86a820d0105031e0af816102c62ff47d390048107002c001802121aa08f464e8245040629fc8158c0f06e20fea011c023004e020c3e680ad001606c47ec40ad804e1f346ad80dd1409020e01180830d96008419a80ad02e6031c06b8f530fc60ab43b58f6c818f008c04186cb015a008404f8335018e05cc001848714d22ae45358a3f040a15c409f80e702161f8c4148011036e077428285670f8609947ad8d070f3e3a9a0eec0210ae2151a0dbc6cb02e6000c2438a6b147e29c44c78a6715a20fb41028b430d12016454988a32102202c7f58409055e06dc2b385690ca61e3478a41b78d122d0c0138003090e29c44c78a6715a21b2c3e287c90c760e4c6704173a162000a063c0030d9642c41b140ad81060cd4010822a8133170c3f740838046020c07a86cb02da146c005408d99aa159a041c02301061b2c0b640838046000c00580f70106368c61c8eaf128a307c22484450bf218141f68a051d2a120c5268ff08107008c005808d01ee1b2c001809924ea1bbc37685f50c0a0c94321864702e602b404181b70f86451470340838d66008405080230006031c57e81170452220c02780830b2607745ba83df10963d920eec719116a400441683eb03b9020e38d86e10b32020c70083df109906de05680230042341c359851d0f3e08a40db82cf065908a65bd846b086a058412141b7857e2e5a0b9c0f70d96009c0108cbd024a00d44a18d8f196e2a7c703856321ca1f143e4890c815b1acc2a58549004213da04ccfe30045023636580270006026493a86ef217a20943028169149628145fa808c8133009c0018a7114d630545fa8cf3011b43942e18f7a8047008c0138003011a026405683d102e642c424186c70d8628145038bf517ba437c93d41738046000c04680ad07a2009c04c87cd0042027c2b880d9119e318c258928716e102b619f80c2813302b4046c023011a05cc046802700460264001417382da367c36386c3183e068453590de813305b436386c3013203341e88925090601ac02f8a01140a0fb460f8a591ffe2c8a04cc173004d023601385870042026465e802300060ab408a816d0d8211d4046827b0336341c23a871b0fbe21346fe879d11b5023604684d5036d06860138a4b24f6364440d416d804e08140018d8314e229ac69f8bf51daa3ffc34990e51656213c6ee409982da009c02e8861004202640ff805d0046009c102800308ea044c0d08b43019a0f4411481c302ea09f436090b084532f4c50184828343008404c8113004e008c23a81ff040a08a413c416d804e161c01180211a0e1e0415e86c10ed6068423a8b6302da13dc8ff8549055a045415fc79f06610af601382050006360c9598ddd14e21ecc3e48d3f10de2cd20b6c0211a0e152c3cf879b0a3214742a684f30ed62d8c23a875f0006009c46d88d702da164c0db85f11096003c15e890516ea400445a838100650af6199805319f62c720b6c599109a31dc194833105ae04540b6800e84eb238c90e41b7855a04543f941a1804e081421e412b8406221433740838fbe1e6c46d40238016008405081a10ae23cc40db80231ea604ac0c7808314fe1b745d2900304f6078c4118441170211fc0a4917681070b6450740238106009c0d087cd004215c4798916904ea0af486c862303260b6401142bd804246f213ac021096200242b88f31014217d4281875f05b2427426d41b7804206842b88f31014203648b484b102be0b5c01941a19752020e056800b00420284041820d03420af437786f1108e1b1c3418a4b0d8e009c0db8a05183e2fd413a8124857b000c30285f9004202840568083041a068400582bd0d861b9452581b7140228141f68c1f044a04a400983ca857b000c30285f9004e44c43768677149a06dc5028bf5051f1fbc872884e836f009c0018021090611fc1dc83c5111a101c202828f0b861fbc6fa8d95152e03b407983ed036d0a3e01390e50f662df2106c475004232f40c781152211020e04180ac834302b400580030042299c53883ed1a7e305409483cb090611fc00983b9078a068444640ad80420cd47e74083804e002c0018021015a1fbc54b8aa107da34fc60a8fff0106377436086c70d860a3c241847f024a04a41dc83c5111a03cc20381b7a476086a041c0270016000c05687ef154234fc7ff8c15152e0fb42fa8083090611fc092812907720f1444680f3036e0686203821a81070084050800b01061b040d040ad804e02b410686c10d8e1b0c2af828f024a307c6c78a6b153e1bc487286830b86292a147c475004e0084050843d051e0ae41cb8a7e85732cec4fe428f9046080488e823c841b02b401387c500421bbc5338a711a7e3ffc10681290796004c00a834e841b009c9598b4308ea008421e80830b7229fc58b8b74815b009c00185f90c0a02b4361855f1496170c6c990e483432cec7fb89fc815b000c30285f90bea009c3e487c50042020c05690e50f662a5c5508a6f1baa34fc1e58015060d020e005802101422cec0418113022a003c831905702be0ecc13190b70479020e23a8083200a3e0c7d340ad8152009c00191311496299c538867707da34fc1128221024a04a400980ad006e480a0cbc76b16c505a6813808701e2330a06ecbf523f9024e2258bd8810f))) (q (q (ReplayFast.packedGroup 6 0x339c6b0816100ba467494d929282e33f940898af1004a072c8ce4141966a27b44af8aa3031a0d441cc8db0811305040b8808905562dd20b8c6c11a862edc8ab8193205d022678f899f0482066c04492e082df000c3dc8afb152e2a846ea8d3f182a049423f84830606222420283890eed050613c9021141500c659c863702c2418c63f8030822704bc831811303fe32749818278825f18c434c8e6923022bc44f44095812a35fa093c00315f62a8460a8ff6823b2bec00140db8da2046c93040c39686208c2348ff7140228146ea8c1f06060b7c7ee87dd0659026649e82f0812f052491b408380f22492018d2611939009e00187b508fe14f463340238242000c4a2894716922f4c57b8c5f1d25008625b800a8007020c01380310f9a0084011800301b6025c1e780990d4e23840b78f9b020e112c7c389ff140628145ff89a917ea1cd48f0931524620b8c52d80711b9d02660018027012e036c01887cd16860d243f480c31f462a8204bc0210046026404b80270b5e00c204bc02101b6027c018802700061f3401180c31686025c26e82d90fd24a6c06ed0af1541025e5a18031004e1f345b8802101b6027c011856d00060ecc1e8863503be1c140ba86c101ba1d7c04b40dd8062371c63e8d5a81b7009c2c380318046008427f8021004600c404cc8e1177900c60018027091a00c2026c5c323f500c60108197168600c419a80030042008c2b6804d1ea6043c1568fb906560f4416f91b4809b00c419a8021013e008c2b68141009a46f43f140318042008c06d84ff0046368c4a283ed15a2307c5028d8f153e00c44708021161e000a018c003004e00c433e816908fe23246798acf088a220408e809881b7008c01080db11de431206dc0230db611d401880210ada000c06d823901ba23843818b110c3622145c388d50fc2213408ac2f71165036e01186db004215b431a82390e09036649b8d4681af2d0c6ea8ad10606226c4058fda81a3053410d40c786060c1c14491868127079c0f28f42807b20cc42e40318042008c27f809301b20084011856d007a1dfc01880c70dee036c068403d800600f41e781150125031e01186a9004215b436d87048127024c01186a9004215b436b86d3150d024e011802109fe000c013803d079e031c3e6809300461aa4010856d00621c14588862704064674120837b151205c2063c003007a0f3c01380230042035c09785f50c6a2c443138643024e031c8b18d47140628145e98ab917ea3cdc42e8fdf16b21fa440485c30bb625540df81c300260572063c023004215b406392870fc613ec09f41278042008c0978635007a03dc57a8127183e28148d740d781a200c201ec03d0107008c01084fe807b035c041800307a200f408ac16d01b100f608a86c10106035c00180230d5200842b68173089631744ff8a0518f6307c44781e31b3e027c01e8241047a0dec542817082e7045404180230d5200842b6848f01ba23847b3411581ae020c08a80d900060f440b6c0f72171045606b80270042008c2b6811508961f3490f92b0825f008c35480210ada1c1208ac08300461aa4010856d091e0374470870316222c5468340dd804e000c1e88483140a307c5fa8ed50d263ffc872850d1ef5035e011802109fe035c01180210ada1aa406d809f01b2452206dc0270f9a0084011856d1b3e363c58d8a9f1ef5035e04180230db6034600183d10042008c2b686a90e0a17d45888203015a32f408a847504f102b6101919d048205241bd848319ce280c85a8e548107008405080310042008c31a86a90ada1c1436b86d30b3248bc0b190db14ed00c601080230c6a04ba011c0270046000c01886cb010608141e984871eaa05b467092b314e229a43e187cd0f8a1f244188b430f66263c4d78ab901522cd442f8ab1100a42c419c836308ca306447188d916fe15043708b1f0b920a5441f82c9072601940388fbf1655020e01886cb004e008c001800b079e42dc04180ad01a2120c5028a0717ea2f7487287ef24ea170c89840d1804202742b880d9027e042c3f184b102be19ac2a2408380621b2c01380230006008407b8083148629c455092750dde1bb487287ef2386232c30285c30e2a292c85f864b0c8e250c2b18c7b121a010c12d40c7804212c406d92868107000c3fe80228063009c0118003010608141e980311b72031c06687cd1eaa1fbc36386c315422a6454f89af15722f7442f885d21be29341c78ab30e1e0a148ae883e818f00c4011800301060f4c102802702e61b0c8d78a03140a281c55c8bf517ba217487287ef2386437c8dc40318046000c04183d3040a009c21e80310f9a3d543f786c70d862a8454c8a9f1ade24ac60a8ab917ba217c42e86f10b4e46bc0d083251496277c48481c11fbe2d644ad894f01ce318c81b80110726057401c4031804e008c0418205087a008401885710222233c1b1805d15763cd40a490668063020c013802300ee034406680c7168600c2068c16d0d861b1c011800307a6081411a90c114e22b043788f370b4e0c92063c0230006020c1e98205004e03342318b430fe24acc55086c11ade30c413d40838046002c013808300060f3c55740838006008c00583cf004e008423a80830906281460f8bf521ca232c8e18715217e15c404e8111027e035c0688f530a46063c1ad835d25f2) (ReplayFast.packedGroup 6 0xbd6294800285e7149c00142db8a0e000a16bc67b00050b4e33c800285a319cc00142cf8a1e000a166c50b00050afe2508002857b142400142af8946000a146c68500050a26343800284fb1efc00142698f62000a132c7ad0005090e3d2800284831ee400142398a5a000a11ac52f000508ce2988002845314d400141cb8d22000a0dec533000504be5bb8002822712f400140c58f6a000a01ec003001e038401e409784f209ec8a3819122cd00f6001800f007a23dc35586db0e0e17d40628bb1012e0f4470c844104f601e46d581751d99025e35586db0e0e012404b8af116ea09ac82640c591ee0cdc3ee847502d633d4443888306fe0d7a04bc6ab012e1c1c30f80d30e99025e35586d91cd237240698163018a066c29c40438006048c4a38771128632dc62685650d8214949288706807b003c02188eb0db6025c02e807900c601bc01f9105007a11040b892a304f100f633a804911d600f41d9929b25464984916823f1d8626e44008378807f00fc0c790ee812f025c089403f9ed605c45788a0e804b00946cb8233044e00fa02bd0031045010e3ee847511d61b6c46c85e7009205c409787070c3e1d6442640278fd6000c50c8f50801f000c08c800b00f2003c0138057046a072c4b48a6b0de21bbc339867f211e052411481bd071a175469c8043239244f211ac119001601e401380030016015c8d68abd1d510396480870701ca18a42428b4c804f04640058079004e08d4014c029000508d60018119001601e40078341120633f43488b43025225141f68dd516923ba41128221060e3554299814d051619543db8990804f000c08c802704570d0448185768233003c2c38118845301e410281c48397000c60f8bf5178e252c3d892768163000c3438483124a28045028a0700c601bc5a48c1f17ba02c40924119800604640e58687001e2d7c106c0c914e23ae20eec205038a070c0ee8e5f09da06320eec1c50386397c2ec84e88397046400781cb16be073e0018443088e183c0648a2514e23ae437786730cfe073c0ee85291b3e251460f8a051fe632143bd81f901d626820eec06f00c603245608e7d0ef624647f989d90b2228041e285d31baa21640e8c36b060d073e49283c513b21c7452640b180061bc437685f70c061394058852e8397369c00741c78006275c4ca830709e2184c250828a8383000c03c80f92272130c2c885070ac906fe0018943196e25145a487150a122f6c29885330aca17448b241a1886a2dd48268194823304642c3800e83370804411411982322d7a0a8c61d0c522e544428b87182e3012093c6ab0e11046609388f7001e04646cf894507da1b6c6d38441088e110c0a881970e0e187c5788885170e244c3ec830d05ee21320cbc671172a08840f18dc282a30f440cd4119801e03e409388f70d561b6c38385f5036e01e46d583d1034225144a38441088e110c6ea8bd3038607140ba8d6904f607fc08c803502a2256c0cb818c82a3274c0a8836920b2001a0dbc6ab038e2d1a0d0c07907a231aa0cdc003128e2f4c4a18cb7128a0fb407c80790c2a3eb496081c31986274c4ad81970b220634283867b098a3f242b14197928e1dc489c41739936165c2ca86970c821c1a093cb5f11d6000c2f3800f024e2a6c4a28d9e824f1b6c2f3800f024e11040b8809700ba4a6c95192611ad208f40e591c0812f000c221844701f22d0c70e89451286251c6ea8ad1196e1dc41818313061605cc04b858f0bfa13046ab84e9094624ea04bc003168637541838b4901f2340c04b86790d160a2461d875682e7000c2628929189a15942ea864d15061a2c61d41718db6208c1008dc31ad249840e891c0824f179c007811300ba018c037803d07664a6c9519261047a47040b081cb209a009201ecb4308f628045018dd515a2025c55c858f0bfa00f449d411380062d0c70e8945128e307c6ea8ad10ee2281472d87ab060e11ec82a89fb19862744567899125720a2c38a84a3098613aa04bc003168637545a483031a060b8c33c8cba8113000c250849f19c500fe0628d68801f003c0018023004f1ee4946800a80470ccc5af901500062d0c00580790c2a008c3428ea91a96299c5388a6b169234fc66f91b30242128c013803f09dd009e0018d571d39008e001800b0c2a01e4231833312063be466d849919ba1a441d98b1d082e105401380e7004604846778d56804f09cc193400f8006003c3dc802702e2025c0148afb00ba01e454b8aa1024e2d2469f812501ce02243438a6d193d02260448ce7086a09ac134409782e21da4013803188ea1b6c5b18ae6804f000c007838315f6049c54b83ed1692009c16d81710226000c31b8031012e0782013c00f02e2009c54541138d0a1dbc8d984e5005100c631b8b390062339c089402780061ee457d8a971baa0c0c16f8aa1182a1f7c013417182de003e001833718b2003c0b581710b062e6a0b8cb1919ce23dc4418cf482cb0cb419782f32275030e1688e0b1045003e0018c5916322d7c19b8b43001e183c7548a6714e2375469f8303024a11d416f8aec801f000c5af833718b2179c0618b4316321d940b8869108760594007844108fe358461c8a0100c63754444841282cb000c073812504ee2512007cfe5065a0cbc17982f518ee0b4c16681cf001e0d7c21b816510560e120b8c1710882)) (q (ReplayFast.packedGroup 6 0x118c5388d3f041e207a27cc081103e01142bc86ab11ee431c03b8021117a0f3c07b8c1c8103020427c853288c749d42318605149a0b4471c44638dde1bc436284628a673304040452f940a281c5fa8bdd051e14b629386eb0979149e168926a897b1bbc37886c30d8e118e17b8a4c86f70e4c42e408181020d1e502812b97ea0472040c02108fe02040228441025614f4092812901ce0174151862b0d6207640b18d97181e40145ba8267047d0a8e7d3918084d31014181416da3020764802412ba15a0082056c6f1169606f2047d275011d02060408da2811f023c16883468103020460f8a6b24ea363c54f8eaf0d96181437682d1149a0a3a040c587008a008404083cf02da238435584750db61c1c2fa863516220f44056812b170e03043cb837a80db09a41218b3480430114010806d08c6060c00581b1054601dc1e9843308ce3a8c72c8e4b1e56251c33886c102ea2f4c13d81c5090a3c72231c8f90d5615e4776402185460084036434785ee292a151c06d0b0e207a036d28b008a01b41518433030623e419d8463092d0a8e00581b100ee3c44066406d80164a2c03b83d3008a1aac47d8541019a31144a289471b1e2d245e989a9153e3594165846504823df414285450fd628543e187c9097a2e1c1a58b110b363ddc383406191f63be2022c533008a0a241a383cf00c214b453886f10dda17e43028483140228141f68c1f05463f2452540618a5e237c02283470a660a243ee8061183e28145358d770a861bb2030c533008a0d1c1e7852f0a4e01840368289024a03b45b384831402281c1f68bdd04421bc437686512111149e3ee88df0a4e2f5c2a1c6c10882445a296c3cf1a7e3054151852c8a5f14cc02283470512150c29788cb0f922a8454f8ea11bea34fc5ee86c70d8601b403081250de203b4617454384d243945378c0d152e01b403085f90c0a2d2427b81bc8a5f0a24586806d00c214bc4278b350fde090c54b8b49079514be50a8b2b01da0b340928945183e2d2453582350de2181425443478a6601141448b130015011629988e1008a14bc2c38579068e3e2a297c0450a6600842bc85430db63b5c2978cfe8a8714cc02280210a86002a2a3c14f0c1a07122a1c0f51d06251c4d4807707a62b7c16482b10f8e3c5c16589c50f020a144e78fdb059a3662022c8e10a66150c1e785470af2152c31a8a8f01ee368c4a28943128e307c1f68dd5169232dc4d48a0508f21124222804500da01842a68671064a1c0c36085570502422c8714557858a0c1c132827d05ea44b439f85668a9b088454984ed2106024c17e40459b46251c4d48943196e25145a483ed01ee18d42bc854d0ce20c9438186c105620b2416589c513ae422c142821b1ada0a8402280a9189a1e242b1454d952613b415882c90596275c14291e32105152e2a188e10a8e14cc1e787dd00ee04a460f8a0508f211042a5911919e9152e2a18533079e151c03b8129128e2f4c2bc87dd01ee3594094894507da2384635844108922e1c9138b111941151e2a188e10a66151c36d8475214e18d45628697172a064c42b83c919364c742a4c35b07f5151e6d18c1f1b1e281454f8d77010e409c87287ef088a170c4eb45438a66002c2a083d300ee0334094894717a626a46b282cb0a860b5c1928541001601dc0948d8f153e29342a2c241050a21422a1c5330016150403b80cd025225141f68b49128e2f4c6c78a9f07a626a416583d31aca09046968285037a08a43f5884f059a16243068eda8a8323dc2bc8c3d0676118c24b86b70ffe1c3229ac00b00ee00a2299c81f0b0e14cc144928b0a6a090429f8a01140a2d2460f8bf5037a04942ab87ec8a7f021c23f848307722234203840516ae088229ac53305121b2c66245338b0e0202296d055010e120422189d6810314cc120852d0f861fb454b8aa11baa34fc60a8307025204947ff8483002a03cc1e880808a5b14b423a88e10a6a33d229ecd8f153e047229ac8831a0d14ce296874a8a631c2c297c697162114b61208fe080072a6c001452ba42e000a104c209000514a64fd80028a4f3d140014525a46e000a291c7f5000514863a380028a3f297c001451d92de000a14fc29f0005146e8d980028a33496c00145178e5a000a05dc0bb00050f9e1f380028a2b171400145139426000a13bc2770005109e21380028a1f39cc001450d8c26000a285d317000509b613680028a13327c00145079a1e000a282cd53000513fe2d8800289f732d400144f79f86000a27ad30d000513ce80480028827104c00144eda61e000a274d23d00050386070800289cb4a8400144dda5ae000a26bd15100051356920800289a7492c00144cda492000a265cbdb000512f692f8002896f495400144b59af6000a258d2390005081e1038002895731d400144a39cc2000a250ced90005127e7548002892b3554001448f8f52000a244cc8f0005121e87a8002890b2ec4001445f9b76000a22eca21000510f671f8002883f344400143f59a06000a1e5ce9d00050f1e7498002872f3b9400143919d66000a071c0e300050e362c2800287031604001437f8b06000a1bdc51f00050dbe35e800286c72bdc00140df81be000a1a7cd4d00050d2e68d8002866734bc001432b8a56000a194c52500050c96346800286271a2c001430d893e000a17bc67f0005) (ReplayFast.packedGroup 6 0x275a1f3c00b07b701e401443d5802a185403c8bd30ee22ae40e2850d21fe0572074c015024a03a4878404f84f2013c6b443bf91ae23445d58865115d0ec65a4851d059a08d21c8c6ab1165085e22586db088223545c88cf510822e541848797115a208431782170b32105c337438997222e546c3435b8c6637c41a6c34d1b0e2e544218b9308b6316c6858adc869b3bdc55283dd108a41dc7bb42b98ece2d8c49740c786060bc48c380c713620a1c867426f844a173c11441b18e8a12a2065c3db0545005600a8b6d0b0e0054065835b1be223741a681b1055611d43b38b6322c2235c1d892d883630d6c15c81b10722005407b86cb1d5e04944a18c1f1b1e32dc5028a6b153e149c37690e511960f5413780a908410d3600a80cb06b637c415c81b107222374144838908ea02ec3e1824111ae1b045fc40bb84820a2413680bb0a561b1c361834c876318bc7d343a987ba342c443840d04e90e4600a80cb03620ae41c485870c66237436d847521da210c24588d88713368c07b8c1f1b1e281454f882f21ca232c8ea8c39088a11621adc1b1214e0ae20d8c535057103b607682cd0ac5032e00a80cb16d9047e47e8e6e8197032c00a80c5023e0d6c146929d072206c41c484750c720ec4092812901ce0174151903902c60ecc1d443b1851a03144a28c1f1b1e2d245358a9f037a1bb42a98f7a87530ea436084aa83630d6c1c880c5253a032c00a81b1040a0efa1adc11f0196005431982b9018a4a741d888e708ea1c9c930884317262f3c35c8795084a0d6c1ae86e307f2370a1d4c1250252039c02e81e107de3414826820104f10e261028e58869b167c30c411f823e0ae2065c01501962db2176ca111361083e5a481bc8197031406582b91152002c3f880c503962a5c55083ed16922b4460a8525044206f444f847f09062fbc05a840f0cae0d32065c0c505da002c15c80cb1a7e30541078420869b0e245fd42ed818a224c15cc0150ee5096e1ec8fa481af031414680d68393198458840d7840a3032050cab3159a031416d82cd1232285c0508a97156e1f9c3e485510aa6213c40380d70b16183457c40d7956e261c48c85911ad618044f1825b10be20dc1048d6c8143072c1f68ad11a5a220444c880909f5017e15e81bc802b072405080d7002a017c06287f1153e2f7454b80c5037e23bc94e82771df1072605083d100be00540628c36837f081424f40a185720282079c2db0471028602f80d7002a03cc14681cb05da3dec54b8dd5014103ce02f80d7002a03143f88a9716920ea4537822901da03cc4f840a1814218d401b820106ba002c06286db08da06fc6e1915f04f24984242834d060e08f413f81c9056d0bb63e681bf8c6a06fa15cc05f24e60052137c7c5057a159212bc28d0d7d06fe050803708d21b6c15c8d0705b21f7c06141b1818a0a3460640d781ae005402f811f818a224c00540d7802a123402f408188a2280203bcb4315a201ac4338b431baa01ac183841f1f3e1cac2b9406b968637545a4841f060608cc1ab893d057a09ba02fc01500d6017c005808101ae207c61e807707a62d0c0e580f51d0625144a383ed1baa2b445e982210f5612c47da8d651d49035e2bc800b1dae119c36d8cff1622198432f82791ad2244c027c04f19010206035805f001600540e581b10306127c53383ed16922b445a18ee90a3612c4840822114b202b4254840f0cae02d484d405f80d60054040805f00b628046a3881e80b72d0c0e583ed1baa2b4433e8a931a5a0c0c258805b2019017e5a181cb1ab62d545008a0507da37545688c1f044a19f4181830709623ed402f808fa01a38d46d44081802a2d0c04088eb00d6072c04787dd08ea14fc67a8a0110ea2b44258408f80d6005440f8b430396351c5008a0507da37545688003183e08847cf84b11d06022c32b8973234501ae00a806b001623b404785790efe03dc1268c3d0f3201dc1e98945128e37544d48b431cb6107c06b87cf0629035e1e98947135239d45e98d651c52250c65b8bff084e06fc20e8cc3149a183469b408f80160a34589824c80d702044758579011e0f442418a05183e207c751808e80bf2d0c6ea830706062b4407a87ab1cb60b8c08f8e831e52017c0358acd132e4ae414583511016035c45186492019023e31a8edd218d02068618014808b1f7423a8b43008a0494073828d21820cdc19682df0606270451a8bdd037a15543764045851a251460f8ad1140a29ac451848310a6127a010c1910b6a303a00ac021002a3f5c0108015010201140478d9f183e281453582118a5a3fca0eccad305d905b617b90ba811f1aac47b85791179005600a84f901020084022808f08ea1db42408bd7140a281c60f8bdd024a149c073881f00ee42fc0b682a30d82166c2e38c48811f020400a84f90042207c6bb8a05140e307c5ee820f011d00de4118210802b095c22084f90102008402285331402280c5028a071baa2ae460f8bdd0252049407380370eda3ffc2968527132e27e400a845507260f9c40f82a317d221742cd90b2802b0174220840306a6101418182fd04fa005414590a7054618ac0ec8163239914ce04080210eda120a1f3c08118510a4e10281c284af13e40108445089202042998a05140e307c5ee812524ea095c1f386ed103e0b44149453381020084679808713b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c150892880df072c0058b43002a01e40078129128a251c6c783ed1baa2d245688771153e3ba41128221060e0c0c24a81bd029e053405a840b0caa1e44037899115460a2c25188a10fd622043e6823080df005403c91391211018e5a0801480c30e34737403d802a124c4a38bd300f24b043b88943196e25145a483ed01ea072c696803d25a2011600a849519861214020c7d1038100f60e58179052e34dc49085ff0ec5008e5af800f808a003c6b080450082008c01e8061039e0052022c03d002a183c00780230252307c535849f128e2ae43b889a9128a2d24030800b008a0f4c73a850719323cac0cf83750f8e0c342ec8d3902820b442764045807a0054307800f0252307c535849f00c205bc8d64041807a003c2368014801f008c01e8061002a01e403d800b001e03840208c1f140a073c23f40418046005403c800b008a0ee40378063078a3f6c020806100f6003c070803d02de26dc4a5812505a22b344ec80eb0116073c7f98973140207dc6ea84110f0a0c0a022c01500f2002c60d8061002a01e403d800f01c2008c005803d00de183c092808b039e03241068c4915820bdc16892ad1495010601e801500f2002c8288023802a008c822816f066e010401e83d500290106011803d00c205bc0224023802a00f4307806102de002c03c80231d46251c1ba8f2b1a761dc42ec80411a260e544ae403d807a045c1e781db002a01ec0948945128e307c6ea89a9140a38a478b8e7505620b2423c8d7908860994755411783b605bc47580610db600f400a807b0016119c30a83d3022e08ac35581270866125c07c87fb0246236445b8b83128d08ae0058117007a0f4c00a861500c2119c0b788eb0db601ec0948947062e0dd469d8bd3038605d42ec8d31080605ca08bc03d07a6005430a81db00f62d0c07c8123128a251c6ea89a90ee22ae472d811683b700f40b7806109021b6c3ee88eb08ea2364005833b0696126424b896507463bda090cb43137639dc23d82811402280c6ea89a90f56396c463411785962c0c16441158df60fc206fc7dd08ea11a201ec06102de005401e8061002a003c0b780e10455018600a80df00f6018407a81150016112c6d74115802a037c03d806108a6251c4d482b11e2e1dc45e989451baa0fb44a180f50c2a0f4c28687c71aca07142788e751fb60c3408a8d6d04420cac6bc411582ba1f6c4a78907059a48fa06fc061165e307c5028d5b02de002c1a0824d09163c0204ac6cf0b210186030800b090204540b78015066e045c5cd837f02de0184005833702d62dec3ee88df0d564a9c06f8af116ea1c1c1ef8c770dae025491640df82de237c030800b066e05ac35592a715e21c1c36b8f7702c6091449187e501be0024917411780c2002c07b8c39002a01840b780f703b6048460f8a05128632dc4a28b491baa1f740058337088211142248b4319e60c0c04389b305be2764028832d022e02ac17887130e2213b43c5831309e9076e03080f7001600540378b43136a456c0928adb128a307c6ea8a050606107417581db080a30e20edc169159e021c5a18cf3132a076a217c08909e1045608a903100290456030800b002a045403d83cf025225144a38c1f07da37545a489a90ee2281416582c91c520ac41418479088a112466189d906d233a415086090bfa1c5452682d709d90da62a68d6d064a422c10d411580c2002c0b7833706d205ac3ee8b7b11ee1d6462c888322c216a45ca811486d301840058015039603dc1b483b9085e018c037931b09c510be00583b90412072c00a8121128a251c1f68ad10ee219f4696819906ae35745648cd086d3002c124c27716c1066600a830d055e276484581990a4a3a34090406180c20f4c00a861500f209240948d3b128e2f4c4d487711a6e07140e182cb1932344c0bb83690552397c4a8899c86970cec23287dd0932125c629842f07460e7c35a88d30f3a108a124c06107a6005430a807902de03dc09089451286251c1f68bd30ee234dc7d692c11f6e35942838b251aae0d2c6b6851d1a5a34ec16b8d35055101860b78015066e018412483d586fe2e6a124c24902de060c1e881bf14e229a460a84f907a909260b7818307a2005403c82891d72299c53883ed1a7e35bc0908249052501860b78337002a185403c848d11ee13ec03086ab07a205ac5bd80f70242251c55c8c591106441c6de88ac89f705bc24688f7066e005430a807909f60f440b587dd16f603dc0908943128e31ec5e987711f5a4b047db8d650386355c0bc817709ee35b428e84451fd6347c50f451d996e0d5c4ec8edb1522293449884270f161f4a27dc48d2515123e0f3825e891b005403c816f091612341e880f70242307c502848f09f3111423e448f82de122c24683d1002a01e407b8121128e0f5600a861500f22f4c55c81c310be05e440589d1129e0f52246d26d1df1122e0e580150c2a01e407b8121128a251c1f68b4917a61dc469684951f5a355c74d848593ae330c054848f00bd1206822801488db0a2476544698db623843798cf511b22e1c1e485f10b3105be00a816f07cd025e47086db04f6025c0c991471906221494940e9981a4acc3f882f705a21b245508a4b1a7e03a222cc8d11b6e25aa22ac32b09c50f9e1f380148843080401b43238646005220ec01500c62d9c67943f99016) (q (ReplayFast.packedGroup 6 0x3848d78118816b005424a80f9004612145fd87d10ca244ca059cc85015f0ec4037c2af061a422a020c023001e23f436d87dd08ea0102019c31305a61642018c3ef1c9900a63b480308047009c7eb802300de005403d8129183e29ac502894507da00a40198cd7004e003c4178d6123aa1104222808b1986465c8e9828904a20882053c7610521022e5bf8bac80df005403d8033051a1ef2011c02300530054014806f001e022c46e83f70066009c26e8241151603a44418fab0bea1344439408b80de009c00780af023900ce0198b2f183e28146ad802680c71aac38391971eee18bc4398f0f1a0900ce019801500f604a460f8a05004e11fc007806311e6022c0138bad0ec2220c7d5858d172a23c2045c033002a00a603d80288067003c041863700c623cc00a83f716be09040198a8b0f023eac439838d01ee368c42189431b1e2e5463d8a9f0e061fac3608f770f92166c045848f014d022e00a80271b46250c65b8c7b128a2d246ea83ed01ee26ac222844904de031c16b82cd01da13347f34033801e23cc00a86ab0065020e013801501160f3404140a781ee009c4a28dd504820c0c1838d8f153e250c63d87eb04be1f243e280b3018d022e0078b5f00df0f6c00a406b861a491a031c0271fae003c0318637004e2d0c00a806f00f604a44a28943183e239c1f68dd5169231ec50283070606107c035847907660ed404580f7014e102c12c825f02ea4c1c68e926102c2210c6f340a780de005403d81291b1e2a7c67c800f183e2814013806b08f2018c4a28b49168637541838303083e0ed45d68781050a250c65b863719860d5c38a89b1098602641788671260e03b2045c1cb1a5a022a035c06f002a01ec0948027168625146ea8f9f083e250c65b8b49001e018c31b8445089247ec66189b321ee01ac18680990ce20b4c19493072312164204cc303037a13b404c408b8332142a037c00f00c62d7c08e88e7152e016c2894063804e2d0c00a80791b5625144a18947183e375463d8771140a018c07a844b1cb631ac92287f7076e0f340e381b30c1617fc13089bd04b1018e00a8383001e2d7c0138b43002a36ac4a28dd5060e307c502894717a6250c65b8079079a107c7cf828508f2111422491fb13a20d5c87b894f15462b24035830d00c6397c0dd81c502ee05ec12a84df09ee158a031c0151b5625145688b4907da2d0c0e5867d00c613b44404063801e072c5808524808b18dc4738b7b07de20841ce403d9ab208ca019c637071a1c32013c00f006623d40138467007a0ea468b403d802a002c03c803d0252307c535820505121bc2013c00b007a0814007803311ea005403c8183048204a460f8d8f14d62a7c0228433004e1fac3e1806308ca2cdc3388275110e22146859197192622dc46c881d0c5e46fc9068598804f01bc338802680df003c01980451e9209d2013c033008a10cc00783f30346005401e800b00f2060c0948d8f153e307c53589451692090410286e904521b140134045802a00f40058079030604a46c78a9f183e29ac4a38bd3128a2d241f68241040a00cc1448d2d0dd208a48ba86c5061a16443a48027251500f6007803311ea0f9c01e894d08de1fec23386db02a2236442190ec807b003c019803d0d56010e649846107ba0ef201ec00f00660f9c01e80f5002a002c03c8b5f025225146ea84b7128e1dc44d4894317fe0fb4022826500860a6c0cf82c9058e0a0c17d831d0e7a4b4c22a84ea8087005400580790252251c5e98d8f00662cd438a80a91596010c16b8325149a21f42ff8749089a0b840f389dc8087005400580790252251c5e9894507da307c69692d100850116007803307ce00f400a800b00f22d7c09489451baa12dc3dd8015001601e409489451baa396c96780f5128e26a45e9894317fe307c019800f1d56010c0cf82c713a20a0c551881509fe01bc969804521063f6c6cc406f8e7a126a022c00b002a01e409489471352067c4a28dd51cb64b3c1f6894325a60dd42ff84f28087005403c800f0e2a02a4661874915620e6c2ff8838807b1f7447a8465170e18a41a6896d259a21144218b951d8900ce007803311d20c8c01e8523069500f6191800f11d200cc0058dfb007a119c36d8e6f0ff6010646c8843009e498410186290e4d00f600780330646093401e8dfb11d22d0c00a800b00f22b9407a8945128e37545e984b71cb6107c020867106260b4c8808fe7008a1f440214045966a1c545268cc30bfe34da020c03306460934007803d001600546fd8ae5128a375420f8b431cb612dc4a3877117a6250c65b8b4901ea01e411481bd09da0abc18682db059a3aac0228d6b20c234dc2ff83f4807b0cec7334033968600540058079039601bc01181291ec225144a383ed1baa2d245e9822504420c0c20f81bd029e02d420586550066060c5fd81fd077625c414989e102fe294a019c0e1168600540e5800b00f201bc0118129128a2d24114849d014e0fb411281491baa0c1c13f8033060606f43c882210caa102c05a81e3029e12dc4a38771128632dc01e81fd08ce1b6c4b8897704f229540208bfc807b2d0c005806f0046005403c8129128a375418181cb169206f41f682210caa102c05a8225029e107c25b89470ee2250c65b8f611ad603dc045803d07760112045c7910caa102c05a91870126) (ReplayFast.packedGroup 6 0x140c36b921489732edc30d88d511ae1d3c42644a991de3bb200ac30d002903ee1e68479140227fc5018dd518f626a424d848100fa03ec848449b82961462135cccf092900c621a82a104d63b7c0184495898241f20eec95f122e0772249c1111b99123e72d89db091b0b5c16d81bc891723d407b84851c2a10c4732448591ea19146d941fd844a08846d482fd05c20b8c0fe448185ca0994181446d827a090a22acd9701da05ba175cb110dee080c13c42cf85d60b3c3c94453827e2a3c07a8111014910fe13e8285165a0afc4f9441d8c120c948c6885e848704446c041198482055a02fc24300bd029608c80b1014a10f2208ce491b364b42205c01f01ee0d2a1f8c13f08dd089e09683b301d2077c0af901b02fe177c19c822703890956092825507cf02c40868146810704f4041434f8286020a12fc325061a14aa02bc12d0326015c94d400f801e13ba07dc0fb1f79023608386151aa21314046825f1316262451f8cdf17a6109c28685471221097e12f9137069e3b6c278834199be25a2177cce701ea31dc1af820104e50b76096812906462a0416e42e9a44e0bbc19282e901510b761a082dc85d3293417489d8869b0b341a643d5898217fc0bd85dc81fb057c191408d859a3efc07e808c860304a447d83d506022eac57043db813208a40de89b1061a0b6c4f043d591f612646d983d91ded0ef604e83b3079e18e40f081df02be063c0bf8147024602d41a4813c86ef18d425d41d196863e7c20f8f7f04522cb492c401d9baa2d2456888a303a20c1c11487290b5600741bb43bb968637545a4841f23e202620d1c10f03450096096809b028e063c1178ce700490ea6220921e86872d0c7bd8a9715a2228c5a48dd50a0a14ac03c8099055e0dac1a141bb825206ec06381470122043c05841b19f3e43ac29580990b5606c21cec12901ea0dd21cdc3b31ba60e5609481430c6a066425d8374871b0afc14284b48707002c00f82cb014a39c421e8118846704247d440838466037c0bf823101aa020a1bfcee9044a08840de836d03c60b345fd81fd070e25c463281a686ef0a2c81f84a886eb050c04f80b0869b03f42b3434b8286008c11980d5022d0d161028dec816f0c0c0de80b7230d0d0e145899313610d061568146810b02140a3405382a24104029433f964a04ba19ec143013e020a03fd2d303ca2caa007c00f00fd0cee0078a7a8673003c3bc4017801e005a19bc00f12a504d60078134866b003c54e4323801e289a176c00f12f50b2e007850e8583003c97c42b1801e22e20e6c00f03990a8600793128523003c5e44255801e469a11fc00f20e508ce00783768463003c55d422b801e3f32106c00f20e107de0078b5c83b7003c8c141cf801e3e6a0e3c00f2235071600790e88383003c70841bb801e3e3a0d1c00f1f7106660078ece832f003c73c410f801e043a086c00f021905fe0078c6281ab003c06a416f801e2eca0a8c00f067d02160078084813b003c04e409f801e027a0a3c00f097105160078ba08287003c2bd413f801e15fa09ec00f0af904c60078130826f003c09b413b801e04ea09cc00f192d026e007809a8267003c21f412d801e2da2048c00f012104a60078334824b003c1a14123801e04fa08cc00f0285045e00787e28223003c19e410b801e3ce2084c00f068903e600786a481ef003c19c40f5801e0442077c00f177503b60078f3481d7003c62040e9801e2e62070c00f0215037e0078108819f003c09940cb801e04b2064c00f0271031e00780ce816b003c09e40b1801e0512041c00f028d01ee039806716550186007857b0efd01062948740804f17fc8f9401f801e007a011c00f0af63f1a00aca9715420fb45a48d6f037a34dc279400f8106008c00780c901620aac00a8b75018d0056011802708ea0052013cb43004e01046cf929d183e0b04692401596860104146800f002a02d403d8061025235d447287dd128a1b0446b8ad11d3d02d6020828d0046020c05880c9001e037c81c80cb0169037e013801500460464041804100ba1f946918d75017a429205ac041051a020c064800f03c217d43b740b1804e0104011801501c20a240588119078201ec05a83b5025235844a2888d07da42aa063c0c702c605847d3904d06be080427240c9804e020c0078015076643841fb40c78046020c0078c7f1a86091411f80ef0a7102d60208027002a01ec07c905e80c31aec00a40418046003c020863700c222741559261032600c48268f2f06bd01e65a1830680c30054030807b001e010431b8023025225141f686db113a19c4112814900f243b40cb8b0518fd01e6013801500c201ec0948c1f140a01e438b894507da003c0118041113a19c41108b491baa2d0c20f8e5b12c602d203cc01500c201ec094894507da003c0118041113a19c41108ad11692375403c88fd08ea1f7406f8cf5168621d418182291142102c18684a305da026203cc00f008218dc0118015071a4bfa030c00f008218dc0118027002a04641fb80e109761b6c44e8ce518fe4982020c023001e031c02080e911ce1b6c737806100f21aac75e4079804e0f3400a8dab128e26a44a28dd500f22d0c72d80c881d3003c5af8061818e008c00788e71cde0e3400a4041818e008c007801511ce018402040c98f560c52063c027002a36ac60f8a050046))) (q (ReplayFast.packedGroup 6 0x28045aa83ed1baa2b44112867d0f5601e4258908117de00641458881158626420a2c0070202112c00f80c50fda2a5c5508a9515a224ac60a8cb7020e0c7c398842720aa34f40b48d8d159e00cc80688988203040409f87d6805700ac42e4101803e017e02f800681d73b1c21c405f818a1f9c54c8771152a32dc5508c15152e2d246ea921f02ae05a46798445136624e400780330131003e2fe84c10e62003c493402b878e20cc1fa4027818a001c3f38aa1182a2a5c5688b4907da072c451889f101600ac23e83b91a5a202c0e5802680571114224802799862b3c897805f1101007e0a1801f0056009c7c540e5879e112c23d8a011baa258c7cf89ff17fe2b441f681cb096242045aa912f0f56373c4408101121d00ae003834b1a8e016c500401f803e207c013d223000d007e40f814303763dec00ac277152d001e00588ef000e0054245835b059e01f4015810904821fac54b8aa1153237545a489af0ee2067c035801f08ae44e423786db091e033c06486ab01c9007e005807d020e007c01392cf091d00ae477848508c2116c77b8b6e802b001c477800b002a1b6c23380a1028a2d0c0de813f028601f43f58a9715422a646ea8b49135e1dc40cf8457227201ac2478dfb019e032407285e90df60f748f640158016005409f8143005603dc0a8801f039603aa015c015027e03140a18007001637ec0e5802b00fa1fac0758a9715320fb46ea8b490ee234b489c83da805723bc0038dfb0016072c00a813f018a050c1f98335088211940838b550fd6122454b8aa1152a0fb46ea8b49125632dc29082250cfa2a4c3d5822906421cc45bc82a501110056003800b16e619c400a802b021203dc0a8801f01d701f45a187eb154226bc22b819f152e0fb454c8a9509362d547a78221244e2764263807e805700540158383002a002c015807d000e37ec5b9867111de119411984991686029468580e70fd6009c2018a9715420eec1f689af053a1d8a015c0071bf60054477800b07e6082c5af8b43066a119462d837d020e0b2c02e8091015634540138a990ee200ac10c80ea80572dcc33888ef00162a3438586430bea0cfc1cb4015800e2dcc33888ef00162db431980c50e161b0436b8f7724c2166c3b98b650f02005407b87eb020e2a5c5508a9516aa0a7c7b08489131e24ac65b817b050a0a042b482611d56133c227917e802b23bc00386330e162dcc7bb85bd01d62d943c087730dae49843608b6d002a041c68a82cb10ee2a8402e89af005503ae22d88cd259500ae005849907660c5200ac8ef0ee6119412d84991a16106420a82b8800f23bc00380150db6119c046802b08661aac24b8ac5019e032413c827b048a080c2f28f0c805723bc00a86db037a001c167808d027e002c015807d01d6119c1e98173019e090413d81d31a2905ce01584670db623bc00584991b663bdc21583a102e5023623386db11de3b5c093870b172a17942f184b28057050c01540158016001c16783d311de005409f81430c2a01f4046825b003e041c013909f04820c5c68a8a97154237545a48d6f0a8e123a12dc46501ee125a046c00b00fa18541e984331dee090418b83870fd639dc54b8aa115320fb46ea8b491ade1dc4181848d1aca096a00ac007059e00ac154801502120e0a00ac00b0552007c003802b059e041c03e80270c2a0f4c47780150ce20b5c19287090b2229343608d51011a130c226806d0e92404468a40158552001c167802b0016185400f83d31826041c03e802704820c5c5aa8397002a3452167c1511e010aa6003802b00161854477846501ee0c0424b849900fa10cc77b8431014a0e1c1d1839f01ce03845bf80271d76108c35a8b6304821c7c3f58317152e2a641f68dd516921dc4181848d04b7355c174402b91de12a434b86a316223ddc385400791de002c01586db08ce03ac050813f028603143f38a9715422a644d787711572143459281bd028a0f4c03e90ff10ba2d6489c8d57033e20c441f88d5155a21d44ef89ef059e001a0a2c4670db623bc0058151066a2c741ec8cdb082e10646138144837b119c07b81c701ea125c13d837107424b92050c4670db623bc0058ed70e1616cc027836f0b3217942f18cfb179d013e330865f005b013c46a402b91de00ac084813f03ee36d459f83830fb900ae477800b018a00ac0a186150fce2a643b88ab9164a00b400f8ef908ca03dc1e9807d092e355c6298387179a3f4c154891b156900b60058615018a1f9c54c8771164a2a5465b8a971692072c0168107037900ae062800b005618543f38a97152a2a645a48cb70ee22c94050801f020e072c0dec73107e90286005802b0c2a03143f38a990ee2143455c8a95196e2a5c6ea88ef08ca03dc24b8499076621744188c4b005a498477c8c530e1201f41c386c109de266c7f78bcc805b002c30a80c50fce2a6455c80f708ca12641d9885d1062217c4058b590ee22c942868a95196e2a846b78a9715a237541f681cb113e21d446a86c1069a001c5958aad159a265c016807d1a6e3eba016cb1d0516100c182867d201900ae20580c50016072c01583d30fce2a5c55083ed169226bc01681070f8e2a4c77481bd09da2cac050402d91de002c23280f712c900ae25488ef02a2027c19e83750596045c087846515c200b4015833504b62c7420c84b90e16) (q (ReplayFast.packedGroup 6 0x1c00e8143001e010402f877f11d60d2436d847501ea009c13c81ff0461017e00e8007001e351c50089ff140a37545688bff17ea3dec475811103922d0c7cf844b020e19c47424041800e00741ff8143001e072c6a38a01140a0fb45688bf51ef623ac0888b4308764b4425880e5114612bc43a86db100a0e1c0e4870b08a2413425c401d801e007402082d90c6a027c0a181df03c2058c0af8f770e0a49842f780848083003c09280c5126e008c36d800707a200740078125018a027c094814320aa11ec2208443004e039c7bd8a97152a2a645688cb71572341c3c08041233e1c142e486711506227c45185670c9e3632020c5f51622010442e885f0c86330c4038d8d10661c52013c1430efe1b6c091827b05d6051c0ce919e8047001c0078125244604a200ec00f024a027c09480070286006436d801d0c6a1c2c011904d118222ec1f581cd2066048c06080bf0f42341a011c09f024a008c28182d90ebe215c50784da8047072c062849d0a55007606283d116e1003e003800f11c223ac06287e7154230546a3801c803f19d40af817e803b007400f800f11d623840038023004e017c0968097021a05fc0a3815f02721bfc3808245047e105c01b4097825a1b6c19c80b1038a1c04210405f818a1f9c54c8ab90ee22a8460a8a971baa0f444b19055007f11ec221820a804f003c47580070046238406287e71542305454b8ad11baa0fb400f8025a0aa0512011c00f11d6238400f8024803b007c00788e111d60314003834f0396008c00e8f7b152e2a846ea8b4915a2305472d88a320aa074200ec34f039603147bd801d152d008e0a186db08ea03d40118279016202f4118401f800e003c475801f0896487c470401f801e238447580c5000e1f9c5508c151a8e007c1a5800f11d6017c470401f801e238401388ea801f001c00f800f0db609c401f813f15e6049c54780f90e1617942f18c5108a60294073817f002212cc2208479140227fc60a8dd517fe10fc6e7403f803e003c36d8007007e025c3558ac50bea03740ed8af081bb1fbc54c8ab907a2217c42e880501ba413421a88b681bb20c446c88d51106242a04bc007003e003c3f78a991572037404b8253079e1b6c3798219022a04c413f8ac50d2e2e540c9929b0792326c5cf854884ff17d4578885d110a1692129c7ef154230542208d76822b094c13d4097803e001c00786db04e200fc06e87ef154230544958a971baa04b4120830704fe025c0738b9d0eea11044858468812f04b410c86db00ae025c5ca904d08e647041f58379022909c60a18531039105a607a847501220cec0a382ad1fca0c9c3ef82f8807f007c007827108ea1b6c07a8279007e09ec0ba800702d218440c542718db611d407a827b0de6094e64181931e95062e1e78615189d05a607a8475023204b404b400f803e001c00783cf031604fc7c581690896086403e82530d5636fc384859b0d82041c79e829b04d311e44ff8a03196e26a4714833284a73e2c03e861508960f3c119c0fb08f228044ff8a03182a37545ff8bd3093610fc0e182531b9d086676186970d463ddc2b74169831605a20e4c1431dd9062e0078171800e0f3c8a640b9828618d40c581ce80570b3405c400f803e003c09f80f8801f001c007844b0fde2a5c5508dd51256305462e812d020e09045ce827f060d003e015801f000e003c35581bb01ba04b40898b7b086a045459d4113825a032c5ba842d18ee0f7c399877516c62c7a065c1bb0226045c065815f0489044e14880c7028e0ab4193832f0fbe3d7417c40dd81ba1fba007c00700561fbc5508c15204e021c54c8771152a32dc54b8b491baa0fb4089824108fe33cc22283071272330c13782d7064a003c2c84113a15a001a017c731149900ae003802b089600ba042c76b0226140a017c007067a0dd45ec83b307a20dda015c0070736453200fc007003e1b6c01783cf01b204fc385870902d2021401580db81b6498403e85e50bc60404220812082031b6c6b48201179d00ae33885b30bea0f3c1b785970cc2197c3208b431162110423d81211402280c0348b49157200aa042c6db0e1219c4385877f1a8e18d45888b43087628041ff804f00932b4482688a3100a114201fc6db02861c2c0e48708805f007c36d802f027e1c2c38481390b66207c01f836f010a095201fc5b30eb2165c32f8641025a02c462c87650faa2b8c4268270805f007c00380c5004a040408e8a9715422a641f68dd515a230543b88ab912c641540a2802f08f60ecc1e8812d007e4a8c94d814724c20ce411f817e805f1104221820b009204b401f8171028e4a8c158929b06720adc930817f005e08f2105c6150a1a2c941b28b20828b03140e584b10a56228c2438e5b060601e42e7880b0ca629441114101800e1b6c0a1870b0e1218d458883a9009d009600380c5073a3dec54b8aa11532375413b8c15157200941e8861508f60d9442e839304d2223200fc007003e04041e7814502d2074e2258b4308f628044ff8dd50a2a2ffc7cf89ea82d304fc59e41458202036600380c501b1040600f80070202051409f801902d1067e76192610d321b5c2b74169820e001c5a1844b1ab628044ff8ad118f62ffc65b84ad063e1cc421382e502d205ce451889f10123a620b4c67106261c248bc86c1111d00665a181cb1ab6) (ReplayFast.packedGroup 6 0x2d2444e86710db608a4186807b21da17240c9805f06c617cc01a873909b101ee6ea8241259e2b4413b87171146396c4e88aa3094500be007802f027e001c02b801711ce01ec31b82ed04321c2c3388b430d821b5c3698f770b3616f42df809f0896041c4c281e5014a0ecc23c8a0113fe0fb46ea8bff044a3e7c20f9153188502964398845048d027e017800f05da239c09f86370e163ddc2df86d700ae005c08887dd034606640a9843d074a2eb203dc00f005e04fc0038057002e0f3403d8b6d092601f4225810708f228044ff8a031baa2ffc4d48481095a0c5202bc8e700ad01ee5a183cd03963d84031844b020e11e450089ff07da2ffc968822122a61cd46b640638222200a017c00f012e18dc473802f00c6003c04b8241000e1fb45508c15152e2b44017921f090611041d9807b001e18dc47380071d861c1c36b86d31eee48b40b19209026e36b2017c00f012e090400b800711ce029405c87eb152e2a841f68dd5169224ac7cf90eb013e00bc3388b951a5a17241ed402f800e005c00780970482239c05280b90fd62a844958a971baa43ac7cf809f169212349678a95196e30541f686370e0e3ddc2cd862f25520ecc6828479080611241b489d9020600ba052c2410fda488400a409f889627aa04bc007246a005a02fc7eb219a0fd2014c8e7172a210c5c988a510e5005e0078b5f002e003c01483f70c6e2274096929b03c2014412086710b7e2e540a485990c861fb454b83ed1baa2b4413b82231cb6120464384b08053005c00788e7005239bc02f86ab158a18a444281a10721017e00780170052090400387ed152e2b4454583a90db6017c393807b8ce2498444f88751725017e473888b0c5100a61208007002e003c473805f005201ec5458d1511062a8460a8479042e0e2203dc00f002e001c02f802911ce009c12083c3076e345454b8a9907da37545a4877112c6396c24687f713b22fec03d84d32272164202fc241243e072c3f68a9707da09dc9688447095d005e007801716bd015e5b9863124c23ddc895405191ce0fdc31b812d20722cec7bb87070d56498434c88431795005e00382b3001e239c02b80170d5606ec011c0230e0e3ddc31788c310e63c3c1f0402391ce18a4442839116ea11c40ca4017801e015c12080070252239c0288023002e0fdc31b812d03be2a2c3f58fab152e2a844398dd5182a210c422830308f2069416f82ad2315008e0078772802f01440038241002e0c943f58a9715422a546ea8b49182a32dc23c808500be008c128824f098615a2042c303080a0c1c3888287099a47ec49e8f468047008c02fc9831386086c183814d02963fe48fd40178482017c3f58a9715422a541f68dd51692305465b822107b6005c23c405f888a34b48b9847880a3003c02b82410252239c1d9808500be18dc09681df15161fac7d587df152e21cc6ea8843108a0c0c87681a505be233402840858736001a02fc00707860edc007800704821fb454b8aa1152a2a641f68dd51692305465b8307060611fc11b840523f62ad413789b305ae0c942c8803f0d9e20ec4cd871305e1015e0038f7b15423054241805702520d2c00780070766082402f8637025a078459d815f05b9017e7bd8a990ee22a5465b8aa1182a2a5c6ea80c5046e181c90f844513b20d0c01986cf133601ec89c4057818a016c7ce403f8d9e0f5201dc005044a359c1e340258396228c5f78f3b1c81008e128824f066500760d58abe802f093c398400f800e003c00e802311c2005c1e7803b0db6009409f8111151e2bcc0938ef10e1601f42e485e50bc612cc22084791402280c60a8dd517a626a455c843f0902062c96087c71cea050201dc01d002e001c1e7802311c2003c012813f02220864225861500fa00ec35587091b7e1b042cd81071aa2130c134403b80fa112c119402582e2005e01188e1003a003c0038125025209043f58a9715422a646ea8c150ee22ae401286db002e1aac0938ac5019217d40db83d10a1a2c9442f885d1062258c82a847b12322d9c220844313ae235446c836b101e220c18482ff0e72100200bc0250db6003c0928241003a1fac54c8771154230544958a97169237540038129004623840ab896320aa396c10c86f3019e04542468057088241345ca8361158a17d412f8016804b003c0928241003a1fac54a8cb71542305449580070252112c0838731095a0c84213847b20aa0f144e989d9133a2934304830d124e130c92b82a680470074007800700461b6c012803b079e00fc475813f022239ac06d8708807f036401dc0250046001c00e800f024a04a406287e9152e2a8454c8dd5182a1dc455c8963007604b47fb801f0db64a6c9519261038a08f201dd05507a200fa012c0230db6001c00e800f004a0f3c02f88eb027e044438587091de22d0c2d9836f0b2e190c330865f0c8222c4220847b02422804501806900ea37545688ab90076258c49d885d106a395a02fc007001e008c0128f7b152e0d2413b4025824a04a406287e9152e2a841f68dd515a230540124023800e00740078023079e017c0e9811080bf0364011401d803a0106470802784e206140e4401d8286003c003801d004e18d402f86db0e161c144758f7b1542305454b8ad1018a19c41e7847b113e10241a480c50ce23dec54b8ad111462d246ea81b0804f)))) (q (q (ReplayFast.packedGroup 6 0x258c02083d1000e1f3c3e8803d0065010600a813f11d6072493086d70c361c2a01ec3d100fa0482019c015103e18545ac8b250a1a2452011c029002e001c011801e8053005409f88eb000e1f0c0848b3e8047072c5a18f61020e1f443e7844b079a11e450089ff07da375463d867d25a208945498303060e35e47f5814f1ad60c3c14291b9127d007e00a813f11d6001c3e18125167d005e00a813f11d6001c3e18111167d005600387cd003e005c00387c308ea008c23480150047005c00f86db08ea03d413d818f032609e4151900503fe080493081471e3e10dc0b7837102cd005600a811c803f001c3e68017000e1f0c00f80290046238405c86ab023a2a5c6ea803321d600a400b800b000e1f0c00f802311c202e43558033079e04745508c15152e375412085c308f64b3c8fd40338252044c238846b16ea208c01e4023802e002c014824100460f3c01987f1152e2a8460a847b088a112403b40338052008c00b800b079e0904003811d152e2a845688515182a11ec3e285c30065008e00b800b0052007c120800702521f141a5811d152e2a8454c8ad1182a2ae402090ff08f6111401980230b8617f484092b905a64692020c00b023a2a5c56887c504821f0c1d983c5077200f401d840313ae330c95d85c2807b04b4094820d0eea0c8c08b82dd018e051c1178055083500ee096812901d6002a014c01f002e239c02b863700a2050c01d86ab00521c1c6828f770c5e3c3a01dc01f002e014400387c90f8a002c08e8a971542375460a803b08f643ac054841f23f500ee1208017003e014402b8143023a2a5c6ea8a990ee22a5465b8ad1000e1f243e290eb03e2002c1da83c11f3e2cd44f680a914ae2a8c4eb803b0206131467484eb0b3e185c40c86cf11460ca42b1403b96560b9c181401f802e002c00f803b0082016c50084831a8e0ecc1ca403b802e002c00f8241000e047454b8aa11baa2d2460a847f19e602142e1401f802e002c4738637003e050c05c81cf0e16016c36b86d31eee28042de85bf09060ecc052401f807a005c31b88e70016090400387c3003e08643e287c900520ecc1f78d0507c62dec4438b8911a645844208b9525d6105449780cf02760cc414a82b5007600d402a83ed1baa365c7cf83030292024c10d4029802e18dc4739205008a00a43838f770c5e4aa201ec0170c6e239c1fb812d03be007c5458fab10e6210c42281a5001200340718322803f090400f4017800e005c36d803d11de1f340de403f8142023201ec0070f9a005c08c86db08ea03d413d8279000e1f0c4738cf511b219b42128843190218a42cc800d0e4e084c3184033888a2b2c8fd880b256e228a011cb5906ca013200bc017000e1f0c011803311de1f3412d846501ee12641b883fd06ba0e7c1d1928e8067046400b402587a6040c03281770a8e359498582608047005c00387c30f9a04a408c88ef08ca2b8419a8b1d07b2106464484150b521d4c7534017800e239c00b87cd032e00944738017000e1f340cb805702861f243e280330d56008a019c03d023a2a8454c8c15046e181c55a8033107600fa01ec24119222b445a4889f023a2a8460a823708fe2b3c38a8445057e03cc440403b934e28041628479050a0a042228be0803b07a416b848d1ace088200bc01d002e001c3e68025091500be960834100d500961a391ae803b005c00387cd0f8a1f242458241004a0b5c1928773005e0fb46ea8b490606007422280850b86461c8fd81e501a1007600e89ff140631ec3b8803b00e6019c049821b035235f201dd139011200f200ec479248a0edc00e807300ce06d4871401d803a1fdc04a803a803b079c173821b037200748fa800e80770edc3fb803b156a164450d883b0bfe3a22017c0070f9a1f143e48017091600943b9832505ae09043e18a1d005e1104222844915ce1b0401d807300ce017c15f80630bfe0e2a031ca4d09ee27642668287146e270c183405f8f921f1442785c31fce293455885ff02f620ec4f1403ba27229340448b3513b213ac1438551060e3a04266402f9402261c23c9245076e00bc0398067035e35b46be402f943a261c89c800f149a02240d989d909d6079c8bd4025800e1f343e487c50ee60904648824107da37545a48d2d0a0a02da00bc8e7000e1f0c3e68017004a119407b825b0932342c20c8415125d00963e281cb018a46bc5008a0507da2b445fa88a3113e43942e18acb154e390410f81e906cd005e00387cd11ce005c23283f30669007e02d8c90802f001c3e481cb018a1dcc00f8f770b36005c61b806700e60f0c1db81b51ada00ec5e88b6723f5005e0628c370f921f140e580c5076e1fc454b8a9915a21dc444f9139002e21ec75282db03960fb45a48ad1043e08e415f8024803f001c47387c3018a1fc40e580c5152e2a845688c15113e225423f4017a27201ac0e5800f011213ac2a885590aba08e451b8a331306263c56b81ad1d4a227a007d139085d001e003800f11ce005c01786db003e04fc1f8811f25fe2dcc5a181cb0bea18a431b8633238a018c3218f61009e01f4208844108f2280450183ed1baa2f4c11089631cb6070c9608bfb030205f42c8401f805e003c4738097113a017c00f86ab24c231fc0c9884307de4134080405f802e001c0078097048200bc31b92ff02861fac5508c15152e) (q (ReplayFast.packedGroup 6 0x1f40138109066e125c24c828d1686342c20b8419005a1b04014402d803e008c233802c8073007c0118467026a35c40d380090096038c05a4027800e004403e802311d208141208025005e065c68a8a9715322d243b884ef0a1a2c9428384c30795009601380068047001c0248011079a081401190b1068a120c36186c705ee280c2c88bd315722564012835110ba0e647c08292804b001c0088023004a013446f90b10d861b1c1a282f7009e11b42c8897712b225841e68483140626a45e98a4b1402012400f82050072014c038806502ba13dc5b3835305c603fc0fc893280a7001c0248205003e00441e6859112c200e456981c305860a6469c404f80220f342418a031352012403e81d91719008e0268b6d000e007c024804d11ca008c1469197009e014c008807d05a20bdc1e682050906419c6008a0315a616445e989a9058625840e18299052e0632029c01100fa0f345388a6b1ade26bc60a8cdf08f21c5c2218457000e004403e8049079a007c0ee89d8809f007c23a80f50fba0444196832f16fe37ac6b883ab04e501360038011040a46bc5028a0717ea2f7446590e5097a01b442840238046001a024c0070512008e1a28011800e007c01182cf051a05441028049009a37ec12680c5009e2a5c54f8dd515a22f7437386c10d8e014c0bf801100ab001c14688a32102227c16a880b10122934566899705160bfc170900c80a70544233827903fe08040488b1d016a08b4248404f80460b3c026824d018a3454024404d800e007c01182cf051a05442338205009a23b424c8b43163a2c2c20180ad00b2299c16682bd05b60fb4440822123422b32026c0070092008c1678205194d01260118151003e119c07a804900823b8445f832f00a60f941774049803e008c02480f502a2119c47687dd038e336c196841516390126003801f00460b3c102849f14ce2b445a483ed01ea0a3423380c500b2228c110848d081e0dfa011c007009a008c1e8801f040a013c09290b109061b0c3638a011406281c0248dd517a62ae45ee852d037e1bc40b68aa911be05ac338859112c201541c3885f00720db45968b0680ab007c1af8b75097d01462b484cb0a21013e0038483140a281c5fa8bdd0a5a49e2026c0070046007c61990b105121b040204023804601345af4049800e0a2410286f114ce29c41f68c1525a22964241847f149a0122026c007040a09043e687ed15422a7c60a8bdd0906480423f84bd00930edc27e404385e6139a01fc4c9000d008e00f80230d82010401f8b5e808304a407a847504f207fc1008168807f001c1208205051209b42a980ac8047001c10286ef14d62fd408e8b5e803f001c0118183003e1b2c858401f8046007c5b6403388f228046ea89631f3e2d9a00fc007003e041c011818300660f34225807d007e0bdc1688041149a11e45008a031baa26a42408ba68083001c011818300660f3400f844b040a05ec7838967038500fe0038033003e1b2c0118183079a112c1028be2803f008c019803f16da124c00f8671007b239487c401f800e01f40118183079a08140858a7114d635bc4d78cdf003e34dc283803d04ca0b242778743225900fe0038023004a060a01ec00700fa0814365802880672d7c011c007040a008c28080068047001c0118241040a3034146845f11c6096a017c0070ce20a34021402988ba1ba2013c2050a110096003828d0689008e0038241040a047460692b315420bdc16886c9182a08dc2c8401f800e081403292b4802f2d8c1f44015985a2c9a007c0d7000f001c3e1801511d604fc00786db0e121c2c00b811b0ade18dc32f8458802f005c00a813f001e23ac36d870b0bea00fc003801f079a008c1f88027024e2bcc03e85c90bca178c259844108f2280450187cf0fa237545e989a9157212dc017818b0f8e0502011c01f002e005409f800f11d61b6c3858709007e008c012806124c217942f1803d08820402012c015027e003c01f8023003e0ffc5a188eb0db61c2438585b30ce210ec1b78d47009e01245004023802a04fc007803f1686007c1e688eb0db61c24338870b000e1f0c73786290876013c32f8441209a234423c886b10c60202007c015027e23ac014800f1d86086433880171686008c5aa80250066351c50083ed1baa2b4433e822500f20c0c7da808f113d00ce012800f004600a400b8015027e23ac10c8b4308963b0c33880070c6e1c2c3e881070d821b5c3698f77130a166c2de85bf03ca02941d98479140227fc1f68dd518f6089420f8f9f169e35e2012c00f0046005c00a813f11d60864014801916bd008e00a88eb027e067a007c029002a04fc4758007002e112c01180f9079a009402b86ab00821c24511807d0d821f3c3e8847913fe280c63d89a90ee2223c022909103e6003a012c0170052005409f802301f20f3422584791402375424089ff18f6001c3e88107004a3e7c96783071af23fac14281790ab22cd403f8258804b005c0148015027e008c07c83cd089611e4502804d000e00cc5b687d1140237542408a0313522f4c4ff8c7b04fa2cd401280451655013608382e303ca0b3449a404580e23df2019c7d1079a112c23c8a011baa12045018bd3169203ec03e85530d9e1b3496084cd19c5008e00b80290896005409f8b430046015c1e884791402280c6ea87711572) (ReplayFast.packedGroup 6 0xaec0288c0304d62e3a028c007001e0a24301830d13ce08d4512892b14f9013e003800f0016002400082e1088605bc055801716be0a244e3804f12fe28cc4df84ed05fa135c14182bb14f1013e0058007001e02741448a67171e2874000805d002e2d7c1e08221044a07bc8e38ef30c06300c5d6828309d61e0425a827d1fcd0006003800b001e027400b802516be0f041da828913b2321400083ed076201bc11240018016001c0078017004a00245af83c1076a27644af816f015602741448a67171e0624000822512f225f428c8b2b053204144904001800e002c007809d0512005c0048b5f07820ed44ec804f0c06269c48b816f015601748458da90002006c25a826504fa0872027c00f0016001c144801716be0f041da89d9013a299c5c78a1d00ba211c2508a4c801b002c003800f0012009400b8289000628045338d3d090611fc104844713b214ec5b64009804a005c47281110fba11d407a832f16be013c045884510820eb415a80ef00120034071404f80160924003800b1686009423a80170fba044407a832d05be0a241048b5f076a09dc1818a01138211fc4c090ab111900960038017004a081c5af4039800e005c3ee88e516f6022c421884506be221c46b803d0cb61b82012c01716da2d7c003800b051200bc5338a7114d60fb46ea8b49182a08845498d2d09da120c23f882f078207c4127824b23f626cc04c82f104fa0bf405482bb2106130c4964021800e183c5348ab914d6337c7d7401f899645ac0284017801e001c00f809d00420a341448023000e090400b802517ee118a012c00b002e0a3c5508c15204e021c07889d88043002c00380210f9a09043f68a9f17ba2a8460a8211002d0086007800b004a007c04e801708ea03d401c80290546008431581e11b2e063c0a3829107f60dc41b98245047616ec0ff8b508073002c00380250482005c297853e804b09045fb802e8047076c53f8052803f003c00580070702007c011803900520094338828d01da05bc026834907ce04ca026c00f005203b40b782a117020f7c4118b751c350096003800f0482007c0118029002e00e43e687ef153e2f7454c8771152e2b445a48dd50c1e1b9c01686c10d8e009409682af00aa0a841178b81209a00fe41182011ad100a60078163005100e60078007002e007c01180f504821fc454f8bdd0c1e11d4013828d054237ba013c6f1000d008e003800b094e005e003800f0482008c01c8027051a0b4402586cb002e1f3408383d7007d005e0078df111ba18e400b8d0516ca13447d58872802f001c6f888dd08d610b43b38016804f003c00580390c7202740138023048201340178053009e1f341de87ed152e2a846ea8b4915a23054451871708f6110c0e8404f801e18e404e847501ea013c15181632072365c682818f04ce051c11d887110d22d943ef8c8880a7003c15080450052365a027c00f08ea03d4505404d825629aa01cc0070016009c011811d15422a7c60a8bdd00720bdc168804b105e3004526848308fe0f0422289d88097001c007828d0ce2076c1508edf08aa01140144039800e002c0078027023a2a7c5ee8a990ee22a5c5a483810046090401685f7005e00e41a481330093051c01a83f48073003c013811d153e2f740178241152e2d2454c8771005a17d4011847501ea0a8c02280390d8209e450581ff02dd011600781630b260a846a184548073001c013811d153e2f741208a9716922a643b8802d0bee2a5465b8ad11baa228c01c87c906c500e602282db0071011669482388073001c30185f7149a2aa4251402f8d7e001a016c00719d21b9c36383f4804f1dcc0078007004604b41fb903904820e040dd87cd0fda2a844c7802d0bea3b7c013828d03b61b2c955402d801e001c00581e103be05d401486cb1b8d00a6007815f1f4e05fc6724027800e09040118381195a06ea012c4e70a9e08e2011c00f000e0904144801f017604742748a970aa6083a00fc007001e0a24120811d09d2142454b86c30d8e180c1f68dd50b22089418389591b510046007812d01ea04a4058400b8016003e003801f0046119c1028025001e23b40848499092e117c2198c5308520e841d1910b00221b9c3608e3711aa1f544484011800e0094011801f08ce003c4768109092e10cc5a1845f0022020c03e820508b9003e00380250022009c1e98023040a09043f88a991572217c402800f11c610cc96d80070022009c1e982410fe22a844d78023003e003c06687c711c6081454c8ab910ba20c442f8045153e2f7454b8b491baa119c37386c10d861b1c71b88d511060c2439c802912320b8c26b83ca805316442d5880d04720af438a402580460094476810903ee001c1028289003e008c2338025021223b424c8011004e125c1b883fd07460e8425986c10dd2299c5a484ed12ca29a455c8a6b19be29c46b78fa70b360f4c03e84951aae2c9414985070281009e01188e9004e2db41208029005e065c3e68049000e008c474802716da00a40cb87cd003e00bc102802d0d823e9c01c86b104e900e60038bc11ef500b601188e9007200b2024cb6d10ea37c47bd8bc5113d00e6011801f040608043108d0b0df900a6003802716da081401487cd04d900a6011801f11d203d407b825b038e340468584170071009e0038023003e23a42338011040a))) (q (q (ReplayFast.packedGroup 6 0xbd46bc4021800e002c22581070d9600045259179003e31c413e8032803b002c007800700060034225810703e20ed41e084951e15006e0058d5b001900660058a011ab50046003800b001a1b2c00880030896041c00c8dd5003629c4535892b182a1c5c23c925303e200741708020803b001c66f8a3f0006003408386cb13ae330c00f8aab04fa0a142838a47102e145a00dc0070016003c00686cb000600645a4844b020e00045c786e90c06006c4ff8c7b17fe32dc6e3888f003a0b6c0fd835506a63c2a00ec56309be08d200dc0070016003c36586e90c0617d45c7800d0022000c00c8dd5002e00048cb844b11ca1c5c23c9253076607c443992ed175a208460287811106234c00d840305c20d7c1d381df1a3a05bc0a480ab004a007414182af12390096003800b05c2112c08386cb03ea223c4c589cb00430c6415d82fc803b001c005844b020e1b2c2c88a4b12320a6463889c9139a26a452082c7050a007a00dc0071692000c00681070d9627644eb89d3198629345568acf05b620f443f865909aa13342628299003e02a451e87d1149d00660058007001e112c08386cb130e271c5008a3b14ce371c447871724a62e3c51c86e88023001c005828d0a6d0036008800d1baa003c00b87dd0222000423a80f505460cb423b82df03aa0112006c00700320a340064019801e000c00b800100720fbc410843502c20e1410680a6801b002c0068a71182a0044001847f105e11141dd40118016001c0078003002e1f7408888e500022804533800d009611d407a802905460cbc23b84830dda0ecc36081e111b2075c1d6400d800e005c0178671051a00f2001c01716bd0006003800f05120004008801b07da375400182070026281c5ee816d0de2149c2fc859112b225dc0fe40038016003c00d8011002e003409e800101f20064001401b8016001c00880011402299c1084011801a000400b80110026280413b88df08d90046003800f0016005c006813d00020a2407c80111686095c365801d14ce29c41f68b4915a2263c1128a931a5a13b428d84b117de104c00d88810206433c564400d800e002c007800105123ae45338a7107da30541128013001a356c82a80871fe611fc6428443015d004e6a3800a801b001c005828900023ae453383ed044a05241108a71182a2b440068407081e11f42588008801b001c005828900023ae453383ed044a29a455c860f001a0f141b6885e801b001c005828900023ae45338a69157229c460a860f001a11f4009837b1119004e003800b001e00041448eb914e2305423e8a6707da08945348ab90892274c556841d0042004c845400d800e002c14483ed044a05245a484ed15a200041dc8cc3159e00245a184b1091a2202004c00b002e1f7408888df02d62dec62c87591106441c2d483af01d1000600b8b6d0016001c0078289001a0fb41128221169237540048051002e00945af8001009e014c1aa835308860b840f781eb08f228c44e789ff140e2ffc5ee8a7d171e471c11a40538016001c0278289001a0fb41128dd50012014400b802516be000402983510502055417e82e3139e0b144d289ad135232dc5ee8a03171e11e431e82db0d860c42029c0070016003c144800d07da0894004802500a6111c05989d880a7001c005800900a2013c02c80a90fa2005c5af8eab00020a2423c89ff1406281c5ff89a917ba2e3c02982c50e6a454c14184e080b3001c0078289001a0fb4112802512aa25cc1d8830d0036056a006c01716da002c00380090002280423c8443002e2d7c38b8a67134e01441448b8f009e00344bc897f137e014c140805785fa015618582c480a7275c4e98eab01522ab43e884c3107a2922006c007009e299c1448b8f0012014400b8b5f04420894006815902aa014c14d89cf015207b45254053801a005c5af8281134e0004162400d8016013c0048001140211e42218051002e2d7c755800c809f001c00b8b5f051209f41c6400d8016001c007804f00a600240008a0108f2110c00b8b5f0e2e276448b8289044a299c5c789a7001a180c8458da900ea0b0a006c00b001e001c0068d05110e0a2411080090002280423c8443002e00945af871714ce271c47288470dd218f452886c101fe0efc3e1831c80a7002c0078007004a00040048a0108f21104144822103c608940a48443002e00345af871714ce271c02888e503c217d476f88470dba221452888d70d5a1f0c602831d0e3e3aaa028c007051213b47408480809f002c00780090002280423c8443002e2d7c38b89a700ba05bc0558a5a8003002c007800700120094144801707662d7c1da83c100022db40f8804f07da37545a48221044a05240f085f51dbe190c5188a510a3e0bf422181eb0576279c0288771180629a45c7404f800e002c00b8b6d00122d7c14489c700a6110c170804f044a25f44bf8519146626fc27682fd09ae0aec18c831b01fe29d2029c0070016005c0048b5f07820ed44e98aad13ae299c1448b8f107a013c112897912fe28cc4df84ed00a6123c13e8eab01521f445174053800e07c4301830d1de5013e0058007001e299c1448b8f002e0ecc5af81f100020f040a481e10bea211c8e38ef28003002c0078007002e00245af83c10512017404e816f0156000422182e1009e0fb46ea8b490442089417e81ef0506) (ReplayFast.packedGroup 6 0x5d43fc86c711b620c42fa89e48023005c002813d000204440dd80110105004e017800d0bea009a006c00b001e005c002813d013a000412a8029000607846cb8c0f07f6063c1b88147235608aa004c00f000a02740008022800b0034003800505a20bdc00180090c1e099413e832b1fce139c5128c15002500360058007000a0b4417b8019000600241e7860f001a28045018dd50ee22ae47cf896319d221745b38a4b106620dc6bc400d8006004c00440058016001c00c800300120f3c307800506aa110c23d8a03140e30544d4877115722f74012885d10be1b9c5a1826504fa1b0c363838f1f220c347fe4005800e003c00a8001003a1b04363801f14e2006c60a82a1000a003200fc007001e002c00e86c70d861b0400a8019000600241e7860f0002007c150802d04ca09f400289ff14062ffc4d487711572217442f838f061a139c26185590ab61cd47c84005800e002c13e8265002a00640018009079e183c82a847b088209ec6b480e703c600145128a43158221747c887d10986010c2b24005801600640018009079e26bc0158005004100ae00589af138600640018009079e015c17d802b210500b60128c150019009600380030012183c5128a3700590036005800900060f3c23d801920aa270c4d78963001a00860348940803f001c005801d0d8e1b0c00c800300120f3c3078b4316a6363482a8a0114062d243b8802c803b001c0058019000600241e7860f0dce299c5388a6b1baa26bc60a8a3f19be415423d8ce9001a09f402b82812106275c07f801e801b258c841800c8037002c00380030c1e00245358cdf19d200645388c1520aa299c6ea8b4312c6395a00cc007001e0024001860f0002005c088801508ea03d4014801b05461b0400c86e70ce20a3407688df054201140b78d710b6e03bc11688b68033001c005800f002a11d400b87dd022203d419682df000600241e7860f000229a400c8ab91686217415088311ae2441c6f54015800e002c0018009079e183c00a401b801e03d400b87dd022211d4197832d0002401413c827b06b237ac0c78664803318fc53340118016000c1e78c2d005d002600580070006183c0048019000e003c00884031046002400b8125025a000c0008029006e2e040c9818f0322322c0a3835f06f2267a008c00b000e0024001860f00020044338828d009a00663658cae8023001c0058009003a005c092800100222d0c0b5856b001e04b400c4011800e006c3638010803b003c00b8125025a00040738107067200a40a380d5031e08bc5c0904d10460804160401b800e002c0078017024a04b400080110d821b2c00d816b0542413401f82b08037001c00580110d861b2c00480030c1e006c0b98adb15ae2b5460a8a331572415400e8d8d10be002c0078007002e049419c80df000200a400182271a42064c1318c8b0479006e00187cf05ca006c6c688a315b6270c240401b8016111c65890548023001c005800f0012005c092812d0006183c00086e714e230546ad801102d6006602682a1209a350c158819b1b85004600580070006183c3738a71182a41545358a3f14ce2b4484088a3003e0fe2004c0070016003c0008017024a1f7401880030c1e004400d86e714d22ae45358a3f14e2263c5338ad1003204b400485c90982009444f80330042100c222840f104600ec12e820d02ea08bc16e4033857a1e1c2b04031801e11d404d8fe5028d0096005800f002e1f74092812d0002237c0b58d4316f6032c5ba842d01a631dc1ef80fd163e2e041d791068043001c005858f0c1e228c44f880b11022b241ab83b90cb90026003800b001e000c307801100361b9c538898f14ce2d2400c812d0002007404d829101fa039c0048403088a208c13081751701007600080488037001c005800f002e1f7409280010ce20a3402688df02d62dec0658b75085a31dc35a81c1163e1e7411f8db70cce0852004c00700320044001860f0dce002453382db041d0066005800f000e005c3ee8125000600045a1875911be05ac62c8b7b1106059406185a91b6e458407a80e1021e418c05186e08023001c00086c10d960102004c00f000e002c001860f0dce29a455c8a6b19be28fc538898f14ce2b440008011006a13140a385630ad2026c07e82bd148a2a0c004801901121cec42e4019800e131457f80028023001c001860f0dce299c5a483f4801b015417f4003801a005c47280010022012c001801b0032005c5b6401b801e00a4155803103b60a84826835f1dbe11542068d1c8033001c5a180190d861b1c00d8dd51692258c00e81050aaa04bc11c401d800e002c00c86c30d8e006c6ea8ad11686228c010889f1692007422182e110f212943e88553011208e2010cb430d3e20448d2401d800e002c5a1801b15a2227c00c86c3003a120c4ff8a0717fe2f7429d8acd13b240342238f12803b002c003800f1686006c6ea896300321b1c0f883b51cae2764262829912be14ec0c4804714e1006e00580071402299c38b8d3d090614ec10489d88033001c0058b4309561bb410483b514ce29c45358dd515a2305451f8963113e34f472b8cc3098a0414567856309960b6c4404011802e2db4003800b001a1b2c001810700220bdc16880191baa006c4ff8a0318f62ffc65b87711b8e223c00e802109821cc40c385630fa2)) (q (ReplayFast.packedGroup 2 0xa3417b82d111be03e40048243079e1b2c7c38107089631244ff85f918f62ffc6e3888f22f23e52006c00b001e001c0098a71182a299c5688dd514ca005c002813d013a000c00080111ab641540418255001200341de8b431146227c3158a7f08f6258c43a8fa70c86080c22084431cae35a44588d8d099e) (ReplayFast.packedGroup 0 0xe002c00780170002000c002813d001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok697826 : (runProg 6 (evenMask 217) (s697826,get4 s697826 0) p697826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h6 h16 h22 h24 h30 h39 h40 h63 h64 h80 h116 h118
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u25 := Z1254
  have u89 := Z1255
  have u103 := (R u39 Z1977 39)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have u127 := (R Z3916 u63 63)
  have good : Claims4 f s697826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u116 Z2885 116),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z647,Z3615,Z647,Z647⟩,Z1446,Z2233⟩,⟨⟨Z165,(R (R Z3131 u57 57) u63 63),Z165,Z165⟩,⟨(R u22 Z894 22),Z3778,(R u22 Z894 22),(R u22 Z894 22)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),Z2341⟩,⟨⟨Z317,Z3309,Z317,Z317⟩,(R (R u22 (R Z1118 u6 6) 22) u24 24),(R u116 Z1863 116),Z2478⟩,⟨⟨Z522,Z3456,Z522,Z522⟩,(R u89 Z1323 89),(R Z2077 u103 103),Z2681⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2985,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z695 u6 6) u16 16) u30 30),Z3656,(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,(R u89 Z1490 89),Z2257⟩,⟨⟨Z187,(R Z3183 u30 30),Z187,Z187⟩,⟨Z946,Z3832,Z946,Z946⟩,Z1724,Z2366⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),Z3332,(R (R (R Z375 u6 6) u16 16) u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,(R Z1173 u24 24),(R (R Z1923 u97 97) u103 103),(R u49 Z2527 49)⟩,⟨⟨(R Z560 u73 73),Z3505,(R Z560 u73 73),(R Z560 u73 73)⟩,(R u89 Z1370 89),(R u41 Z2120 41),(R Z2731 u118 118)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u127 Z3030 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z721 u80 80),Z3686,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1553,Z2273⟩,⟨⟨(R u65 Z227 65),(R u127 Z3246 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1003,Z3864,Z1003,Z1003⟩,(R u39 Z1770 39),Z2382⟩,⟨⟨Z402,Z3370,Z402,Z402⟩,Z1245,Z1968,(R u49 Z2589 49)⟩,⟨⟨Z589,Z3533,Z589,Z589⟩,Z1405,(R u105 Z2151 105),(R u22 Z2754 22)⟩⟩,⟨⟨⟨Z147,(R u116 Z3080 116),Z147,Z147⟩,⟨(R Z749 u16 16),Z3752,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u127 Z1586 127),(R u105 Z2309 105)⟩,⟨⟨(R Z297 u86 86),(R u127 Z3293 127),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u22 Z1044 22),Z3896,(R u22 Z1044 22),(R u22 Z1044 22)⟩,Z1822,(R Z2430 u103 103)⟩,⟨⟨Z497,Z3430,Z497,Z497⟩,Z1288,(R (R u39 Z1998 39) u40 40),(R u116 Z2665 116)⟩,⟨⟨(R Z617 u80 80),Z3569,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1429,(R u105 Z2198 105),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2958,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z654,Z3619,Z654,Z654⟩,(R u25 Z1460 25),Z2237⟩,⟨⟨Z175,Z3141,Z175,Z175⟩,⟨(R u22 Z902 22),Z3787,(R u22 Z902 22),(R u22 Z902 22)⟩,Z1643,Z2345⟩,⟨⟨Z328,Z3318,Z328,Z328⟩,Z1148,(R u39 Z1874 39),(R Z2485 u80 80)⟩,⟨⟨(R Z535 u9 9),Z3463,(R Z535 u9 9),(R Z535 u9 9)⟩,(R u25 Z1342 25),(R Z2081 u103 103),(R u49 Z2693 49)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2991,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z703,Z3666,Z703,Z703⟩,Z1529,Z2261⟩,⟨⟨Z193,Z3194,Z193,Z193⟩,⟨(R Z962 u17 17),Z3848,(R Z962 u17 17),(R Z962 u17 17)⟩,(R Z1736 u33 33),Z2370⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z3338,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,Z1196,Z1932,(R u49 Z2531 49)⟩,⟨⟨Z567,Z3510,Z567,Z567⟩,(R u89 Z1380 89),(R u41 Z2124 41),Z2742⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3043 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z735,Z3701,Z735,Z735⟩,Z1559,(R u41 Z2282 41)⟩,⟨⟨(R u65 Z237 65),(R u127 Z3252 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1014 u24 24) u52 52),Z3869,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,Z1774,Z2389⟩,⟨⟨Z459,Z3395,Z459,Z459⟩,(R Z1249 u86 86),(R Z1974 u118 118),(R u116 (R u113 Z2603 113) 116)⟩,⟨⟨Z594,Z3539,Z594,Z594⟩,Z1409,Z2170,(R u39 Z2793 39)⟩⟩,⟨⟨⟨Z151,(R u116 Z3087 116),Z151,Z151⟩,⟨Z765,Z3760,Z765,Z765⟩,Z1593,(R u105 Z2319 105)⟩,⟨⟨Z302,(R u127 Z3297 127),Z302,Z302⟩,⟨(R u22 Z1051 22),Z3903,(R u22 Z1051 22),(R u22 Z1051 22)⟩,(R Z1840 u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨⟨Z501,Z3436,Z501,Z501⟩,(R u25 Z1296 25),(R (R u39 Z2002 39) u40 40),(R u116 Z2669 116)⟩,⟨⟨Z622,Z3582,Z622,Z622⟩,Z1433,(R u105 Z2208 105),(R (R (R Z2862 u24 24) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2965,Z35,Z35⟩,⟨(R Z666 u73 73),Z3635,(R Z666 u73 73),(R Z666 u73 73)⟩,(R Z1471 u30 30),Z2241⟩,⟨⟨Z179,(R Z3156 u121 121),Z179,Z179⟩,⟨(R (R Z932 u81 81) u86 86),Z3821,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,(R Z1653 u80 80),Z2349⟩,⟨⟨Z334,Z3323,Z334,Z334⟩,Z1162,(R u39 Z1885 39),(R u49 Z2491 49)⟩,⟨⟨Z544,Z3488,Z544,Z544⟩,(R u25 Z1353 25),(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57),(R u49 Z2700 49)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2999,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z707,Z3672,Z707,Z707⟩,Z1539,Z2265⟩,⟨⟨(R u1 Z207 1),Z3207,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z984 u81 81),Z3855,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1751,Z2374⟩,⟨⟨Z386,Z3343,Z386,Z386⟩,Z1200,(R (R Z1947 u6 6) u40 40),(R u116 (R u113 Z2551 113) 116)⟩,⟨⟨Z574,Z3521,Z574,Z574⟩,Z1392,Z2143,Z2746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3062,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z740,Z3712,Z740,Z740⟩,(R Z1575 u63 63),(R u41 Z2289 41)⟩,⟨⟨Z277,(R u127 Z3258 127),Z277,Z277⟩,⟨(R u116 Z1024 116),Z3874,(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u39 Z1784 39),(R Z2405 u63 63)⟩,⟨⟨Z473,Z3413,Z473,Z473⟩,(R u25 Z1256 25),(R u39 Z1989 39),(R u113 Z2614 113)⟩,⟨⟨Z601,Z3553,Z601,Z601⟩,Z1413,(R u41 Z2181 41),(R u39 Z2806 39)⟩⟩,⟨⟨⟨Z155,(R u116 Z3096 116),Z155,Z155⟩,⟨Z770,Z3764,Z770,Z770⟩,(R u127 Z1597 127),Z2329⟩,⟨⟨Z306,Z3301,Z306,Z306⟩,⟨(R Z1068 u17 17),Z3910,(R Z1068 u17 17),(R Z1068 u17 17)⟩,(R (R Z1844 u40 40) u52 52),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z509 u73 73),Z3445,(R Z509 u73 73),(R Z509 u73 73)⟩,(R u89 Z1315 89),Z2069,(R u116 Z2673 116)⟩,⟨⟨Z632,Z3594,Z632,Z632⟩,Z1437,(R u105 Z2212 105),(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z2970 u57 57),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z678,Z3644,Z678,Z678⟩,(R u89 Z1480 89),Z2247⟩,⟨⟨Z183,(R Z3179 u64 64),Z183,Z183⟩,⟨Z942,Z3828,Z942,Z942⟩,(R Z1657 u80 80),Z2359⟩,⟨⟨(R Z349 u103 103),Z3327,(R Z349 u103 103),(R Z349 u103 103)⟩,(R Z1169 u24 24),Z1905,(R u113 Z2507 113)⟩,⟨⟨Z548,Z3496,Z548,Z548⟩,(R u25 Z1357 25),(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121),(R u113 Z2720 113)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3020 u57 57) u63 63),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z717,Z3680,Z717,Z717⟩,(R Z1548 u86 86),Z2269⟩,⟨⟨(R Z218 u6 6),(R u127 Z3240 127),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z989,Z3860,Z989,Z989⟩,(R Z1759 u97 97),Z2378⟩,⟨⟨Z395,Z3355,Z395,Z395⟩,Z1235,Z1954,Z2575⟩,⟨⟨Z581,Z3527,Z581,Z581⟩,Z1401,(R u105 Z2147 105),(R u22 Z2750 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3075 u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z745 u16 16),Z3726,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1582,Z2300⟩,⟨⟨Z288,(R u127 Z3262 127),Z288,Z288⟩,⟨(R u116 Z1033 116),Z3878,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R (R Z1814 u97 97) u103 103),Z2415⟩,⟨⟨Z478,Z3420,Z478,Z478⟩,(R u89 Z1272 89),(R u39 Z1994 39),(R u116 Z2661 116)⟩,⟨⟨(R Z613 u80 80),Z3560,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1425,(R u41 Z2185 41),(R u127 Z2818 127)⟩⟩,⟨⟨⟨Z159,Z3114,Z159,Z159⟩,⟨(R Z774 u80 80),Z3771,(R Z774 u80 80),(R Z774 u80 80)⟩,(R (R (R Z1627 u16 16) u24 24) u30 30),Z2337⟩,⟨⟨(R u39 Z310 39),Z3305,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1093 u81 81) u86 86),(R u116 Z1858 116),Z2469⟩,⟨⟨Z518,Z3451,Z518,Z518⟩,(R u89 Z1319 89),Z2073,(R u116 Z2677 116)⟩,⟨⟨(R Z641 u9 9),Z3611,(R Z641 u9 9),(R Z641 u9 9)⟩,Z1441,Z2229,Z2875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2890 u118 118),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z648,Z3616,Z648,Z648⟩,Z1447,Z2234⟩,⟨⟨Z172,(R u127 Z3133 127),Z172,Z172⟩,⟨(R u22 Z895 22),Z3780,(R u22 Z895 22),(R u22 Z895 22)⟩,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2342⟩,⟨⟨(R u39 Z318 39),Z3310,(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R (R u22 (R Z1119 u6 6) 22) u24 24) u30 30),Z1866,Z2482⟩,⟨⟨Z529,Z3458,Z529,Z529⟩,(R u89 Z1324 89),(R Z2078 u103 103),(R u49 Z2682 49)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2988,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z696 u6 6) u30 30),Z3658,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,(R u89 Z1491 89),Z2258⟩,⟨⟨Z190,(R (R Z3184 u30 30) u64 64),Z190,Z190⟩,⟨Z953,Z3842,Z953,Z953⟩,Z1725,Z2367⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3333,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,Z1176,Z1924,(R u49 Z2528 49)⟩,⟨⟨(R Z562 u73 73),Z3506,(R Z562 u73 73),(R Z562 u73 73)⟩,(R u89 Z1371 89),(R u41 Z2121 41),Z2736⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u127 Z3031 127),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z722,Z3688,Z722,Z722⟩,Z1555,Z2276⟩,⟨⟨(R u65 Z231 65),(R u127 Z3249 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1010 u24 24),Z3865,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R u39 Z1771 39),(R u39 Z2384 39)⟩,⟨⟨(R Z403 u80 80),Z3392,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1246,(R Z1971 u118 118),(R u49 Z2591 49)⟩,⟨⟨(R Z590 u16 16),Z3534,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1406,(R u105 Z2152 105),Z2787⟩⟩,⟨⟨⟨Z148,Z3081,Z148,Z148⟩,⟨Z761,Z3756,Z761,Z761⟩,Z1587,(R u105 Z2313 105)⟩,⟨⟨(R Z298 u86 86),(R u127 Z3294 127),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u22 Z1045 22),Z3897,(R u22 Z1045 22),(R u22 Z1045 22)⟩,Z1827,Z2435⟩,⟨⟨Z498,Z3432,Z498,Z498⟩,(R u25 Z1290 25),(R (R u39 Z1999 39) u40 40),(R u116 Z2666 116)⟩,⟨⟨Z618,Z3572,Z618,Z618⟩,Z1430,(R u105 Z2199 105),(R Z2836 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2959,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z658,Z3620,Z658,Z658⟩,(R u25 Z1464 25),Z2238⟩,⟨⟨Z176,(R u127 Z3145 127),Z176,Z176⟩,⟨(R Z907 u17 17),Z3791,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1645,Z2346⟩,⟨⟨Z329,Z3319,Z329,Z329⟩,Z1159,(R u39 Z1875 39),(R Z2486 u80 80)⟩,⟨⟨(R Z536 u9 9),Z3464,(R Z536 u9 9),(R Z536 u9 9)⟩,(R u25 Z1343 25),(R u41 Z2085 41),(R u49 Z2694 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z2993 u121 121),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z704,Z3668,Z704,Z704⟩,Z1530,Z2262⟩,⟨⟨Z194,Z3203,Z194,Z194⟩,⟨Z967,Z3849,Z967,Z967⟩,(R Z1737 u33 33),Z2371⟩,⟨⟨Z382,Z3339,Z382,Z382⟩,Z1197,Z1941,(R u49 Z2532 49)⟩,⟨⟨Z568,Z3512,Z568,Z568⟩,(R u89 Z1381 89),(R u41 Z2125 41),(R u22 Z2743 22)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3044 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z736,Z3703,Z736,Z736⟩,Z1561,(R u41 Z2283 41)⟩,⟨⟨(R u65 Z238 65),(R u127 Z3253 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z3870,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,Z1775,(R u39 Z2391 39)⟩,⟨⟨Z470,Z3397,Z470,Z470⟩,(R Z1250 u86 86),(R Z1975 u118 118),(R u116 (R u113 Z2604 113) 116)⟩,⟨⟨Z595,Z3540,Z595,Z595⟩,Z1410,(R u41 Z2171 41),Z2794⟩⟩,⟨⟨⟨Z152,Z3088,Z152,Z152⟩,⟨Z767,Z3761,Z767,Z767⟩,(R u127 Z1594 127),(R u105 Z2320 105)⟩,⟨⟨Z303,(R u127 Z3298 127),Z303,Z303⟩,⟨(R u22 Z1052 22),Z3904,(R u22 Z1052 22),(R u22 Z1052 22)⟩,(R (R Z1841 u40 40) u52 52),(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z502,Z3437,Z502,Z502⟩,(R u25 Z1297 25),(R u39 Z2003 39),(R u116 Z2670 116)⟩,⟨⟨Z626,Z3586,Z626,Z626⟩,Z1434,(R u105 Z2209 105),(R (R (R Z2863 u24 24) u40 40) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z2967 u57 57),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z669 u73 73),Z3637,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u89 Z1474 89),Z2242⟩,⟨⟨Z180,Z3158,Z180,Z180⟩,⟨(R (R Z934 u81 81) u86 86),Z3823,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z1654,Z2354⟩,⟨⟨Z340,Z3324,Z340,Z340⟩,Z1163,(R u39 Z1886 39),(R u49 Z2495 49)⟩,⟨⟨Z545,Z3491,Z545,Z545⟩,(R u25 Z1354 25),(R u105 Z2101 105),Z2705⟩⟩,⟨⟨⟨Z87,Z3007,Z87,Z87⟩,⟨Z714,Z3675,Z714,Z714⟩,Z1542,Z2266⟩,⟨⟨(R u1 Z211 1),(R Z3208 u118 118),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z985 u81 81),Z3856,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1753,Z2375⟩,⟨⟨Z389,Z3345,Z389,Z389⟩,Z1232,(R (R Z1948 u6 6) u40 40),(R u116 (R u113 Z2552 113) 116)⟩,⟨⟨Z575,Z3522,Z575,Z575⟩,Z1394,(R u105 Z2144 105),(R u22 Z2747 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3068,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z742,Z3716,Z742,Z742⟩,(R Z1576 u63 63),(R u41 Z2293 41)⟩,⟨⟨Z282,(R u127 Z3259 127),Z282,Z282⟩,⟨(R u116 Z1025 116),Z3875,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R Z1789 u33 33),(R u127 Z2411 127)⟩,⟨⟨Z474,Z3415,Z474,Z474⟩,(R u25 Z1257 25),(R u39 Z1991 39),(R u113 Z2616 113)⟩,⟨⟨Z605,Z3555,Z605,Z605⟩,Z1414,(R u41 Z2182 41),(R Z2809 u63 63)⟩⟩,⟨⟨⟨Z156,Z3101,Z156,Z156⟩,⟨(R Z771 u80 80),Z3765,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u127 Z1598 127),Z2331⟩,⟨⟨(R u39 Z307 39),Z3302,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨Z1083,Z3911,Z1083,Z1083⟩,(R u116 Z1850 116),Z2463⟩,⟨⟨(R Z510 u73 73),Z3446,(R Z510 u73 73),(R Z510 u73 73)⟩,(R u89 Z1316 89),Z2070,(R u116 Z2674 116)⟩,⟨⟨Z633,Z3595,Z633,Z633⟩,Z1438,Z2221,(R u116 Z2871 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z2971 u57 57),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z3652,(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,(R u89 Z1484 89),Z2254⟩,⟨⟨Z184,(R (R Z3180 u30 30) u64 64),Z184,Z184⟩,⟨Z943,Z3829,Z943,Z943⟩,(R Z1658 u80 80),Z2363⟩,⟨⟨(R Z352 u103 103),Z3328,(R Z352 u103 103),(R Z352 u103 103)⟩,(R Z1170 u24 24),Z1906,(R u113 Z2511 113)⟩,⟨⟨Z555,Z3498,Z555,Z555⟩,Z1366,Z2117,(R u113 Z2724 113)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3021 u57 57) u63 63),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z718 u80 80),Z3682,(R Z718 u80 80),(R Z718 u80 80)⟩,(R Z1550 u86 86),Z2270⟩,⟨⟨(R u65 Z221 65),(R u127 Z3241 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z991,Z3861,Z991,Z991⟩,(R Z1762 u97 97),Z2379⟩,⟨⟨Z398,Z3361,Z398,Z398⟩,Z1236,Z1955,(R u49 Z2586 49)⟩,⟨⟨(R Z586 u16 16),Z3528,(R Z586 u16 16),(R Z586 u16 16)⟩,Z1402,(R u105 Z2148 105),Z2751⟩⟩,⟨⟨⟨Z139,(R Z3076 u52 52),Z139,Z139⟩,⟨(R Z746 u16 16),Z3730,(R Z746 u16 16),(R Z746 u16 16)⟩,(R u127 Z1583 127),(R u105 Z2303 105)⟩,⟨⟨Z291,(R u127 Z3263 127),Z291,Z291⟩,⟨(R u116 Z1034 116),Z3879,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R Z1817 u97 97) u103 103),(R u127 Z2418 127)⟩,⟨⟨(R Z483 u9 9),Z3424,(R Z483 u9 9),(R Z483 u9 9)⟩,(R u89 Z1273 89),(R u39 Z1995 39),(R u116 Z2662 116)⟩,⟨⟨(R Z614 u80 80),Z3561,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1426,(R u41 Z2186 41),Z2820⟩⟩,⟨⟨⟨Z160,Z3115,Z160,Z160⟩,⟨(R Z775 u80 80),Z3773,(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R (R Z1628 u24 24) u30 30) u64 64),Z2338⟩,⟨⟨Z314,Z3306,Z314,Z314⟩,(R u22 Z1102 22),Z1859,Z2472⟩,⟨⟨Z519,Z3452,Z519,Z519⟩,(R u89 Z1320 89),Z2074,(R u116 Z2678 116)⟩,⟨⟨(R Z643 u9 9),Z3612,(R Z643 u9 9),(R Z643 u9 9)⟩,Z1442,Z2230,Z2876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2946,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z652,Z3617,Z652,Z652⟩,(R u25 Z1458 25),Z2235⟩,⟨⟨Z173,(R u127 Z3134 127),Z173,Z173⟩,⟨(R u22 Z896 22),Z3783,(R u22 Z896 22),(R u22 Z896 22)⟩,Z1634,Z2343⟩,⟨⟨(R u39 Z319 39),Z3316,(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R u22 (R Z1120 u6 6) 22) u30 30),Z1871,(R Z2483 u80 80)⟩,⟨⟨Z530,Z3460,Z530,Z530⟩,Z1340,(R Z2079 u103 103),(R u49 Z2686 49)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2989,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z697 u6 6) u16 16) u30 30),Z3660,(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z697 u6 6) u16 16) u30 30)⟩,(R u89 Z1492 89),Z2259⟩,⟨⟨Z191,Z3190,Z191,Z191⟩,⟨Z956,Z3845,Z956,Z956⟩,Z1727,Z2368⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),Z3335,(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,Z1184,Z1929,(R u49 Z2529 49)⟩,⟨⟨(R Z564 u73 73),Z3508,(R Z564 u73 73),(R Z564 u73 73)⟩,(R u89 Z1378 89),(R u41 Z2122 41),Z2737⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3032 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z723 u80 80),Z3697,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1556,(R u41 Z2277 41)⟩,⟨⟨(R u65 Z232 65),(R u127 Z3250 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1011 u24 24) u52 52),Z3866,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R u39 Z1772 39),Z2386⟩,⟨⟨(R Z404 u80 80),Z3393,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1247,Z1972,(R Z2600 u52 52)⟩,⟨⟨(R Z591 u16 16),Z3536,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1407,(R u105 Z2153 105),(R u39 Z2790 39)⟩⟩,⟨⟨⟨Z149,Z3082,Z149,Z149⟩,⟨Z762,Z3758,Z762,Z762⟩,(R u127 Z1588 127),(R u105 Z2314 105)⟩,⟨⟨(R Z299 u86 86),(R u127 Z3295 127),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u22 Z1046 22),Z3898,(R u22 Z1046 22),(R u22 Z1046 22)⟩,Z1833,Z2436⟩,⟨⟨Z499,Z3433,Z499,Z499⟩,(R u25 Z1291 25),(R (R u39 Z2000 39) u40 40),(R u116 Z2667 116)⟩,⟨⟨Z620,Z3577,Z620,Z620⟩,Z1431,(R u105 Z2200 105),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2960,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z659,Z3632,Z659,Z659⟩,(R u25 Z1465 25),Z2239⟩,⟨⟨Z177,(R u127 Z3146 127),Z177,Z177⟩,⟨Z923,Z3803,Z923,Z923⟩,Z1647,Z2347⟩,⟨⟨Z331,Z3320,Z331,Z331⟩,Z1160,Z1879,(R Z2487 u80 80)⟩,⟨⟨(R Z538 u9 9),Z3465,(R Z538 u9 9),(R Z538 u9 9)⟩,(R u25 Z1344 25),(R u41 Z2086 41),(R u49 Z2698 49)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2996 u121 121),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z705,Z3670,Z705,Z705⟩,Z1536,Z2263⟩,⟨⟨(R u1 Z205 1),(R Z3205 u118 118),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z968,Z3852,Z968,Z968⟩,Z1749,Z2372⟩,⟨⟨Z383,Z3340,Z383,Z383⟩,Z1198,(R Z1945 u40 40),(R Z2548 u52 52)⟩,⟨⟨Z569,Z3514,Z569,Z569⟩,(R u89 Z1382 89),(R u41 Z2126 41),(R u22 Z2744 22)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3049 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z737,Z3704,Z737,Z737⟩,Z1567,(R u41 Z2287 41)⟩,⟨⟨(R u65 Z239 65),(R u127 Z3256 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u116 Z1019 116),Z3871,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u39 Z1782 39),(R u39 Z2397 39)⟩,⟨⟨Z471,Z3399,Z471,Z471⟩,(R Z1251 u86 86),(R Z1976 u118 118),(R u116 (R u113 Z2605 113) 116)⟩,⟨⟨Z599,Z3542,Z599,Z599⟩,Z1411,(R u41 Z2172 41),(R u39 Z2797 39)⟩⟩,⟨⟨⟨Z153,(R u116 Z3093 116),Z153,Z153⟩,⟨Z768,Z3762,Z768,Z768⟩,(R u127 Z1595 127),(R u105 Z2321 105)⟩,⟨⟨(R u39 Z304 39),(R u127 Z3299 127),(R u39 Z304 39),(R u39 Z304 39)⟩,⟨Z1056,Z3907,Z1056,Z1056⟩,(R Z1842 u52 52),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z503,Z3439,Z503,Z503⟩,(R u25 Z1298 25),Z2067,(R u116 Z2671 116)⟩,⟨⟨Z627,Z3589,Z627,Z627⟩,Z1435,(R u105 Z2210 105),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z2968 u57 57),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z670 u73 73),Z3639,(R Z670 u73 73),(R Z670 u73 73)⟩,(R u89 Z1478 89),Z2243⟩,⟨⟨Z181,Z3164,Z181,Z181⟩,⟨Z936,Z3826,Z936,Z936⟩,(R Z1655 u80 80),Z2357⟩,⟨⟨Z343,Z3325,Z343,Z343⟩,Z1164,(R u39 Z1887 39),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z546,Z3493,Z546,Z546⟩,(R u25 Z1355 25),(R u105 Z2102 105),(R u113 Z2718 113)⟩⟩,⟨⟨⟨Z88,Z3008,Z88,Z88⟩,⟨Z715,Z3677,Z715,Z715⟩,Z1545,Z2267⟩,⟨⟨(R u1 Z212 1),(R Z3209 u118 118),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z986 u81 81),Z3857,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1755,Z2376⟩,⟨⟨Z391,Z3349,Z391,Z391⟩,Z1233,(R (R Z1950 u6 6) u40 40),(R u113 Z2556 113)⟩,⟨⟨Z579,Z3524,Z579,Z579⟩,Z1399,(R u105 Z2145 105),Z2748⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3073 u52 52) u64 64),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z743,Z3718,Z743,Z743⟩,(R Z1579 u63 63),(R u41 Z2294 41)⟩,⟨⟨Z284,(R u127 Z3260 127),Z284,Z284⟩,⟨Z1027,Z3876,Z1027,Z1027⟩,Z1800,Z2412⟩,⟨⟨Z476,Z3417,Z476,Z476⟩,(R u25 Z1261 25),(R u39 Z1992 39),(R u116 Z2659 116)⟩,⟨⟨Z607,Z3557,Z607,Z607⟩,Z1417,(R u41 Z2183 41),(R u127 Z2815 127)⟩⟩,⟨⟨⟨Z157,Z3105,Z157,Z157⟩,⟨(R Z772 u80 80),Z3767,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u127 Z1599 127),Z2332⟩,⟨⟨Z308,Z3303,Z308,Z308⟩,⟨Z1084,Z3914,Z1084,Z1084⟩,Z1855,Z2466⟩,⟨⟨Z512,Z3447,Z512,Z512⟩,(R u89 Z1317 89),Z2071,(R u116 Z2675 116)⟩,⟨⟨Z634,Z3608,Z634,Z634⟩,Z1439,Z2223,(R u116 Z2872 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2983,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z693 u6 6) u16 16),Z3653,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,(R u89 Z1485 89),Z2255⟩,⟨⟨Z185,(R (R Z3181 u30 30) u64 64),Z185,Z185⟩,⟨Z944,Z3830,Z944,Z944⟩,Z1712,Z2364⟩,⟨⟨Z353,Z3330,Z353,Z353⟩,(R Z1171 u24 24),Z1907,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z556,Z3500,Z556,Z556⟩,(R u89 Z1368 89),(R u41 Z2118 41),(R u113 Z2725 113)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3022 u57 57) u63 63),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z719 u80 80),Z3683,(R Z719 u80 80),(R Z719 u80 80)⟩,(R Z1551 u86 86),Z2271⟩,⟨⟨(R u65 Z225 65),(R u127 Z3244 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z992,Z3862,Z992,Z992⟩,(R Z1763 u97 97),Z2380⟩,⟨⟨(R Z400 u80 80),Z3363,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1237,Z1959,(R u49 Z2587 49)⟩,⟨⟨(R Z587 u16 16),Z3530,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1403,(R u105 Z2149 105),(R u22 Z2752 22)⟩⟩,⟨⟨⟨Z141,(R (R Z3077 u52 52) u64 64),Z141,Z141⟩,⟨(R Z747 u16 16),Z3735,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1584,(R u105 Z2307 105)⟩,⟨⟨(R Z294 u86 86),(R u127 Z3291 127),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1036,Z3881,Z1036,Z1036⟩,Z1818,(R u127 Z2424 127)⟩,⟨⟨(R Z484 u9 9),Z3427,(R Z484 u9 9),(R Z484 u9 9)⟩,(R u89 Z1277 89),(R u39 Z1996 39),(R u116 Z2663 116)⟩,⟨⟨Z615,Z3566,Z615,Z615⟩,Z1427,Z2195,(R u127 Z2822 127)⟩⟩,⟨⟨⟨Z161,(R (R Z3126 u57 57) u63 63),Z161,Z161⟩,⟨Z776,Z3774,Z776,Z776⟩,(R (R (R Z1629 u16 16) u30 30) u64 64),Z2339⟩,⟨⟨(R u39 Z315 39),Z3307,(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R (R u22 (R Z1116 u6 6) 22) u24 24) u30 30),(R u116 Z1860 116),Z2473⟩,⟨⟨Z520,Z3454,Z520,Z520⟩,(R u89 Z1321 89),Z2075,(R u116 Z2679 116)⟩,⟨⟨(R Z644 u9 9),Z3613,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1444,Z2231,(R u116 Z2883 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2957,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z653,Z3618,Z653,Z653⟩,(R u25 Z1459 25),Z2236⟩,⟨⟨Z174,(R u127 Z3135 127),Z174,Z174⟩,⟨(R u22 Z901 22),Z3784,(R u22 Z901 22),(R u22 Z901 22)⟩,Z1637,Z2344⟩,⟨⟨(R u39 Z320 39),Z3317,(R u39 Z320 39),(R u39 Z320 39)⟩,(R (R (R u22 (R Z1121 u6 6) 22) u24 24) u30 30),(R u39 Z1873 39),(R Z2484 u80 80)⟩,⟨⟨Z531,Z3462,Z531,Z531⟩,Z1341,(R Z2080 u103 103),(R u49 Z2692 49)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2990,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z702,Z3665,Z702,Z702⟩,Z1497,Z2260⟩,⟨⟨Z192,Z3191,Z192,Z192⟩,⟨(R Z960 u17 17),Z3847,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1728,Z2369⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3337,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,Z1195,Z1930,(R u49 Z2530 49)⟩,⟨⟨Z565,Z3509,Z565,Z565⟩,(R u89 Z1379 89),(R u41 Z2123 41),(R u22 Z2738 22)⟩⟩,⟨⟨⟨Z113,(R u127 Z3042 127),Z113,Z113⟩,⟨Z724,Z3699,Z724,Z724⟩,Z1558,(R u41 Z2281 41)⟩,⟨⟨(R u65 Z233 65),(R u127 Z3251 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1012 u24 24) u52 52),Z3868,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1773,(R u39 Z2387 39)⟩,⟨⟨(R Z405 u80 80),Z3394,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1248 u86 86),(R Z1973 u118 118),(R u116 (R u113 Z2602 113) 116)⟩,⟨⟨Z593,Z3538,Z593,Z593⟩,Z1408,Z2169,Z2791⟩⟩,⟨⟨⟨Z150,(R u116 Z3086 116),Z150,Z150⟩,⟨Z763,Z3759,Z763,Z763⟩,(R u127 Z1589 127),(R u105 Z2315 105)⟩,⟨⟨Z300,(R u127 Z3296 127),Z300,Z300⟩,⟨(R u22 Z1050 22),Z3901,(R u22 Z1050 22),(R u22 Z1050 22)⟩,(R (R Z1839 u40 40) u52 52),(R (R Z2456 u40 40) u64 64)⟩,⟨⟨Z500,Z3434,Z500,Z500⟩,(R u25 Z1292 25),(R (R u39 Z2001 39) u40 40),(R u116 Z2668 116)⟩,⟨⟨Z621,Z3581,Z621,Z621⟩,Z1432,(R u105 Z2207 105),(R (R (R Z2861 u40 40) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2961,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z660,Z3633,Z660,Z660⟩,(R u25 Z1466 25),Z2240⟩,⟨⟨Z178,(R u127 Z3147 127),Z178,Z178⟩,⟨(R (R Z931 u81 81) u86 86),Z3809,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z1650,Z2348⟩,⟨⟨Z332,Z3321,Z332,Z332⟩,Z1161,Z1880,(R u49 Z2490 49)⟩,⟨⟨Z543,Z3467,Z543,Z543⟩,(R u25 Z1345 25),(R u41 Z2090 41),(R u49 Z2699 49)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2997 u121 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z706,Z3671,Z706,Z706⟩,Z1538,Z2264⟩,⟨⟨(R u1 Z206 1),(R Z3206 u118 118),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z970,Z3854,Z970,Z970⟩,Z1750,Z2373⟩,⟨⟨Z385,Z3341,Z385,Z385⟩,Z1199,(R (R Z1946 u6 6) u40 40),(R u116 (R u113 Z2550 113) 116)⟩,⟨⟨Z573,Z3515,Z573,Z573⟩,(R u89 Z1383 89),(R u41 Z2127 41),Z2745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3052,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z738,Z3706,Z738,Z738⟩,Z1570,(R u41 Z2288 41)⟩,⟨⟨Z275,(R u127 Z3257 127),Z275,Z275⟩,⟨(R u116 Z1022 116),Z3872,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u39 Z1783 39),(R u39 Z2400 39)⟩,⟨⟨Z472,Z3412,Z472,Z472⟩,(R Z1253 u86 86),(R u39 Z1988 39),(R u113 Z2612 113)⟩,⟨⟨Z600,Z3543,Z600,Z600⟩,Z1412,(R u41 Z2174 41),(R u39 Z2803 39)⟩⟩,⟨⟨⟨Z154,(R u116 Z3095 116),Z154,Z154⟩,⟨Z769,Z3763,Z769,Z769⟩,Z1596,Z2326⟩,⟨⟨Z305,(R u127 Z3300 127),Z305,Z305⟩,⟨Z1057,Z3908,Z1057,Z1057⟩,(R (R Z1843 u40 40) u52 52),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨⟨(R Z507 u73 73),Z3441,(R Z507 u73 73),(R Z507 u73 73)⟩,(R Z1314 u30 30),Z2068,(R u116 Z2672 116)⟩,⟨⟨Z628,Z3591,Z628,Z628⟩,Z1436,(R u105 Z2211 105),(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z2969 u57 57),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z671,Z3641,Z671,Z671⟩,(R u89 Z1479 89),Z2246⟩,⟨⟨Z182,Z3175,Z182,Z182⟩,⟨Z941,Z3827,Z941,Z941⟩,(R Z1656 u80 80),Z2358⟩,⟨⟨(R Z348 u103 103),Z3326,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1165,(R Z1896 u33 33),(R u113 Z2506 113)⟩,⟨⟨Z547,Z3495,Z547,Z547⟩,(R u25 Z1356 25),(R u105 Z2106 105),(R u113 Z2719 113)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3009,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z716,Z3679,Z716,Z716⟩,(R Z1547 u86 86),Z2268⟩,⟨⟨(R u1 Z213 1),(R Z3210 u118 118),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z988 u81 81),Z3859,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1756,Z2377⟩,⟨⟨Z392,Z3351,Z392,Z392⟩,Z1234,Z1952,(R u113 Z2557 113)⟩,⟨⟨Z580,Z3525,Z580,Z580⟩,Z1400,(R u105 Z2146 105),(R u22 Z2749 22)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3074 u52 52) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z744,Z3719,Z744,Z744⟩,Z1581,(R u41 Z2295 41)⟩,⟨⟨Z286,(R u127 Z3261 127),Z286,Z286⟩,⟨(R u116 Z1028 116),Z3877,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R Z1812 u97 97) u103 103),(R u127 Z2414 127)⟩,⟨⟨Z477,Z3418,Z477,Z477⟩,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R u39 Z1993 39),(R u116 Z2660 116)⟩,⟨⟨(R Z612 u80 80),Z3559,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1418,(R u41 Z2184 41),Z2817⟩⟩,⟨⟨⟨Z158,Z3113,Z158,Z158⟩,⟨(R Z773 u80 80),Z3769,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1606,Z2333⟩,⟨⟨(R u39 Z309 39),Z3304,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1089 u81 81) u86 86),Z3915,(R (R Z1089 u81 81) u86 86),(R (R Z1089 u81 81) u86 86)⟩,(R u116 Z1856 116),Z2467⟩,⟨⟨Z517,Z3449,Z517,Z517⟩,(R u89 Z1318 89),Z2072,(R u116 Z2676 116)⟩,⟨⟨(R Z640 u9 9),Z3610,(R Z640 u9 9),(R Z640 u9 9)⟩,Z1440,Z2228,(R u116 Z2873 116)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u6 6),Z2984,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨(R (R Z694 u16 16) u30 30),Z3654,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u89 Z1486 89),Z2256⟩,⟨⟨Z186,(R (R Z3182 u30 30) u64 64),Z186,Z186⟩,⟨Z945,Z3831,Z945,Z945⟩,Z1723,Z2365⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),Z3331,(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,(R Z1172 u24 24),(R (R Z1920 u97 97) u103 103),Z2522⟩,⟨⟨Z557,Z3503,Z557,Z557⟩,(R u89 Z1369 89),(R u41 Z2119 41),(R u113 Z2726 113)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3025 u57 57) u63 63),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z720 u80 80),Z3684,(R Z720 u80 80),(R Z720 u80 80)⟩,(R Z1552 u86 86),Z2272⟩,⟨⟨(R u65 Z226 65),(R u127 Z3245 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z997,Z3863,Z997,Z997⟩,Z1765,Z2381⟩,⟨⟨(R Z401 u80 80),Z3366,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1244,Z1965,(R u49 Z2588 49)⟩,⟨⟨(R Z588 u16 16),Z3531,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1404,(R u105 Z2150 105),(R u22 Z2753 22)⟩⟩,⟨⟨⟨Z146,(R (R Z3078 u52 52) u64 64),Z146,Z146⟩,⟨(R Z748 u16 16),Z3745,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1585,(R u105 Z2308 105)⟩,⟨⟨(R Z296 u86 86),(R u127 Z3292 127),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1042,Z3893,Z1042,Z1042⟩,Z1820,(R u127 Z2427 127)⟩,⟨⟨Z496,Z3428,Z496,Z496⟩,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R u39 Z1997 39),(R u116 Z2664 116)⟩,⟨⟨(R Z616 u80 80),Z3568,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1428,(R u105 Z2197 105),(R u127 Z2828 127)⟩⟩,⟨⟨⟨Z162,(R (R Z3127 u57 57) u63 63),Z162,Z162⟩,⟨Z883,Z3776,Z883,Z883⟩,(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),Z2340⟩,⟨⟨(R u39 Z316 39),Z3308,(R u39 Z316 39),(R u39 Z316 39)⟩,(R (R (R u22 Z1117 22) u24 24) u30 30),(R u116 Z1861 116),Z2475⟩,⟨⟨Z521,Z3455,Z521,Z521⟩,(R u89 Z1322 89),Z2076,(R u116 Z2680 116)⟩,⟨⟨Z646,Z3614,Z646,Z646⟩,Z1445,Z2232,(R u116 Z2884 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p697826 ok697826)

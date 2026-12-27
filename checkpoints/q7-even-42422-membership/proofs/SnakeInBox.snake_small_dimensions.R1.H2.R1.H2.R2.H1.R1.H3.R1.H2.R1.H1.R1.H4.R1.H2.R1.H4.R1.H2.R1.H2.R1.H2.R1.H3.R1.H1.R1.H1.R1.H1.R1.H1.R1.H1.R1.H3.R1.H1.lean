import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s700171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16846250155) (lf 57349) (lf 57349)) (node (lf 156136825651226) (lf 3457287) (lf 156136825651226) (lf 156136825651226)) (lf 16577405111) (lf 16040681671)) (node (node (lf 40134926016521) (lf 68727329300565) (lf 40134926016521) (lf 40134926016521)) (node (lf 10847144912192706764806) (lf 3506473) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 16845889723) (lf 136903762043081)) (node (node (lf 25840603750411) (lf 69827377979451) (lf 25840603750411) (lf 25840603750411)) (node (lf 59927477723179) (lf 3539273) (lf 59927477723179) (lf 59927477723179)) (lf 140200551866527) (lf 139103322218701)) (node (node (lf 10256632915856673923078) (lf 14093884494345342271550) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 106114751783057) (lf 3539313) (lf 106114751783057) (lf 106114751783057)) (lf 1468229558448218118) (lf 6778560549))) (node (node (node (lf 9463472261) (lf 68726792429613) (lf 9463472261) (lf 9463472261)) (node (lf 10551960982613777399822) (lf 3490065) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 35737953542169) (lf 745557)) (node (node (lf 110512261111941) (lf 1117027413064843444) (lf 110512261111941) (lf 110512261111941)) (node (lf 1333088032240467976) (lf 3506479) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 68723839311917) (lf 9150562459341049888920)) (node (node (lf 11745222795) (lf 1144052860663447770) (lf 11745222795) (lf 11745222795)) (node (lf 846773498580123812) (lf 3391829) (lf 846773498580123812) (lf 846773498580123812)) (lf 175926223028284) (lf 12913153249393756520478)) (node (node (lf 1253401) (lf 9445881518900173848766) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 3449251) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 180324806459400) (lf 1958119))) (node (node (node (lf 2617368583) (lf 132507192090799) (lf 2617368583) (lf 2617368583)) (node (lf 8191210140077751713934) (lf 3490073) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 136901614297241) (lf 14564368581)) (node (node (lf 5033385995) (lf 140204444672215) (lf 5033385995) (lf 5033385995)) (node (lf 11879653513) (lf 3359035) (lf 11879653513) (lf 11879653513)) (lf 1135012671898730668) (lf 16846135515)) (node (node (lf 97316510998665) (lf 14020088513050675216444) (lf 97316510998665) (lf 97316510998665)) (node (lf 11142328850567594852390) (lf 3440993) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1153027620096901296) (lf 140202699579551)) (node (node (lf 119309428007049) (lf 141304224686273) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074901) (lf 3539325) (lf 4094074901) (lf 4094074901)) (lf 1486237360156401674) (lf 16712081637))) (node (node (node (lf 7305658333200028598407) (lf 202317723713644) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 3522847) (lf 99517145063557) (lf 99517145063557)) (lf 1531963) (lf 7986667543)) (node (node (lf 112711552835723) (lf 136905775554777) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218878664843) (lf 3178821) (lf 96218878664843) (lf 96218878664843)) (lf 34638307647519) (lf 53332555767885)) (node (node (lf 117108257235077) (lf 1153060609204125884) (lf 117108257235077) (lf 117108257235077)) (node (lf 131403384971407) (lf 3457383) (lf 131403384971407) (lf 131403384971407)) (lf 112713432342661) (lf 140752589668568)) (node (node (lf 50031738740763) (lf 3260675) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 1671244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12249124504285601153092) (lf 1925227)))) (node (node (node (node (lf 1106053) (lf 62129722712141) (lf 1106053) (lf 1106053)) (node (lf 17044242358287) (lf 3358987) (lf 17044242358287) (lf 17044242358287)) (lf 12282290327) (lf 16040681615)) (node (node (lf 79791760605869319544422404) (lf 13724918087123332661300) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 127005338443943) (lf 3309867) (lf 127005338443943) (lf 127005338443943)) (lf 9224227824150619963546) (lf 136904298930389)) (node (node (lf 9961448981879698046982) (lf 13946306041455445753914) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1351139264859291684) (lf 3293515) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 140200551768223) (lf 1135030266232520908)) (node (node (lf 100615985504407) (lf 141304358887647) (lf 100615985504407) (lf 100615985504407)) (node (lf 97318390276241) (lf 3277173) (lf 97318390276241) (lf 97318390276241)) (lf 13490512007) (lf 1876133))) (node (node (node (lf 10000375941) (lf 1957999) (lf 10000375941) (lf 10000375941)) (node (lf 122606218076311) (lf 3277077) (lf 122606218076311) (lf 122606218076311)) (lf 66524279119897) (lf 1794261)) (node (node (lf 110512261243017) (lf 69827109511255) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 3227955) (lf 92919941079177) (lf 92919941079177)) (lf 8389107765) (lf 6241869899)) (node (node (lf 11745353871) (lf 1144052309766652090) (lf 11745353871) (lf 11745353871)) (node (lf 846773498580074636) (lf 3359067) (lf 846773498580074636) (lf 846773498580074636)) (lf 106115691421873) (lf 123710025195679)) (node (node (lf 10330428896601853558792) (lf 141304359002337) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 483383) (lf 3162491) (lf 483383) (lf 483383)) (lf 119310502125705) (lf 16577847527))) (node (node (node (lf 4765048839) (lf 17114734831) (lf 4765048839) (lf 4765048839)) (node (lf 55528357437477) (lf 3277083) (lf 55528357437477) (lf 55528357437477)) (lf 101716973658265) (lf 16443482325)) (node (node (lf 10403029131) (lf 1144050661371723958) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 3522875) (lf 32438747504683) (lf 32438747504683)) (lf 35738356244527) (lf 14967070875)) (node (node (lf 96766755192972) (lf 141304224768245) (lf 96766755192972) (lf 96766755192972)) (node (lf 105015240155307) (lf 3539297) (lf 105015240155307) (lf 105015240155307)) (lf 42336097181701) (lf 193520556818524)) (node (node (lf 7969822186296669536392) (lf 141303956119745) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7852171285) (lf 3441023) (lf 7852171285) (lf 7852171285)) (lf 15772262603) (lf 16711983273))) (node (node (node (lf 40133315338247) (lf 24696987758) (lf 40133315338247) (lf 40133315338247)) (node (lf 1026919682631073957) (lf 3260709) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 8254890043) (lf 16577667287)) (node (node (lf 112711552835717) (lf 136905775325369) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498123) (lf 3293509) (lf 129204227498123) (lf 129204227498123)) (lf 96114251522628260181950494) (lf 6510321741)) (node (node (lf 116560313385109) (lf 69827243728959) (lf 116560313385109) (lf 116560313385109)) (node (lf 8781505959783715651750) (lf 3244397) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111747289221) (lf 876647)) (node (node (lf 120407194820747) (lf 3326211) (lf 120407194820747) (lf 120407194820747)) (node (lf 3825655831) (lf 2064508) (lf 3825655831) (lf 3825655831)) (lf 12249124504285601153092) (lf 7315742763)))) (node (node (node (node (lf 1089541) (lf 59930564993069) (lf 1089541) (lf 1089541)) (node (lf 52231030431771) (lf 3490059) (lf 52231030431771) (lf 52231030431771)) (lf 1515577) (lf 16040845455)) (node (node (lf 92919001325703) (lf 139104933028021) (lf 92919001325703) (lf 92919001325703)) (node (lf 1035923583082487942) (lf 3440941) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 68723839311931) (lf 136903762026649)) (node (node (lf 87420906365063) (lf 140204713140443) (lf 87420906365063) (lf 87420906365063)) (node (lf 103915728511147) (lf 3490125) (lf 103915728511147) (lf 103915728511147)) (lf 9371810785588751483038) (lf 69825498701915)) (node (node (lf 118209782161559) (lf 140204578889919) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833297) (lf 3228023) (lf 132503030833297) (lf 132503030833297)) (lf 1035945575462789254) (lf 1892455))) (node (node (node (lf 13221666949) (lf 62129856897071) (lf 13221666949) (lf 13221666949)) (node (lf 122606218043535) (lf 3211543) (lf 122606218043535) (lf 122606218043535)) (lf 66524279021593) (lf 6241820741)) (node (node (lf 7379454317793297612932) (lf 66528440148023) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 3473717) (lf 101716168335497) (lf 101716168335497)) (lf 139101174472891) (lf 8255168603)) (node (node (lf 149534722342920) (lf 68727732084797) (lf 149534722342920) (lf 149534722342920)) (node (lf 61026049810471) (lf 3178845) (lf 61026049810471) (lf 61026049810471)) (lf 141300197728441) (lf 17114603743)) (node (node (lf 1261038683667202056) (lf 141304358969537) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1532087) (lf 3277179) (lf 1532087) (lf 1532087)) (lf 14564270217) (lf 16577781927))) (node (node (node (lf 11208302727) (lf 140203773485231) (lf 11208302727) (lf 11208302727)) (node (lf 55528894341157) (lf 3391773) (lf 55528894341157) (lf 55528894341157)) (lf 136902151184553) (lf 16443416725)) (node (node (lf 11476787339) (lf 66528440393785) (lf 11476787339) (lf 11476787339)) (node (lf 58827831877675) (lf 3350935) (lf 58827831877675) (lf 58827831877675)) (lf 35738356211743) (lf 9224371956933029609626)) (node (node (lf 1677893637) (lf 139105067049149) (lf 1677893637) (lf 1677893637)) (node (lf 105015240155279) (lf 3260771) (lf 105015240155279) (lf 105015240155279)) (lf 55531042086981) (lf 23623114846)) (node (node (lf 2080595979) (lf 9482770506747171569856) (lf 2080595979) (lf 2080595979)) (node (lf 12416622741) (lf 1179664) (lf 12416622741) (lf 12416622741)) (lf 15772377291) (lf 16174882985))) (node (node (node (lf 13745036271621) (lf 141303419363505) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 3211559) (lf 1368103) (lf 1368103)) (lf 8254873627) (lf 14967038103)) (node (node (lf 918828891447050372) (lf 136905641107641) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 837765199746654346) (lf 3260743) (lf 837765199746654346) (lf 837765199746654346)) (lf 106115691372719) (lf 8389369941)) (node (node (lf 30238650343447) (lf 69826975227999) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959233624260750) (lf 3285391) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1026932878649892996) (lf 1925351)) (node (node (lf 119859250946186) (lf 3424517) (lf 119859250946186) (lf 119859250946186)) (lf 7986470967) (lf 121509793849485) (lf 8255266891)))) (node (node (node (node (lf 2483200005) (lf 68727060930637) (lf 2483200005) (lf 2483200005)) (node (lf 52231030431759) (lf 3375377) (lf 52231030431759) (lf 52231030431759)) (lf 31339772715033) (lf 130856783528078)) (node (node (lf 92918464454789) (lf 139104664330421) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 3359023) (lf 22542605918217) (lf 22542605918217)) (lf 35738221977645) (lf 136903761928345)) (node (node (lf 10671497359) (lf 139105067032763) (lf 10671497359) (lf 10671497359)) (node (lf 103915460059277) (lf 3227987) (lf 103915460059277) (lf 103915460059277)) (lf 35738356260921) (lf 69825498701855)) (node (node (lf 963857191877664902) (lf 9445881521099734106334) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607889) (lf 3342711) (lf 132504104607889) (lf 132504104607889)) (lf 1477220814650114056) (lf 7986798663))) (node (node (node (lf 1006706695) (lf 13503584177088541573222) (lf 1006706695) (lf 1006706695)) (node (lf 999886538786652302) (lf 3375385) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115288719513) (lf 5704818709)) (node (node (lf 1812062219) (lf 65427854778423) (lf 1812062219) (lf 1812062219)) (node (lf 11879653541) (lf 3506487) (lf 11879653541) (lf 11879653541)) (lf 139101174472877) (lf 8255135771)) (node (node (lf 18253750280) (lf 68727329235005) (lf 18253750280) (lf 18253750280)) (node (lf 61027123585063) (lf 3318163) (lf 61027123585063) (lf 61027123585063)) (lf 9445602264933595545776) (lf 14967070879)) (node (node (lf 101715094462601) (lf 141304224751857) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639461) (lf 3391869) (lf 3825639461) (lf 3825639461)) (lf 50032947060747) (lf 16175128745))) (node (node (node (lf 13355835527) (lf 16040911023) (lf 13355835527) (lf 13355835527)) (node (lf 10773348927599370608644) (lf 3522845) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 9150449853405433594024) (lf 7986733143)) (node (node (lf 13624500363) (lf 1693419988264583224) (lf 13624500363) (lf 13624500363)) (node (lf 58827026554891) (lf 3473729) (lf 58827026554891) (lf 58827026554891)) (lf 69823350956063) (lf 6510321755)) (node (node (lf 5704425477) (lf 1153060609606975676) (lf 5704425477) (lf 5704425477)) (node (lf 96218744414351) (lf 3424613) (lf 96218744414351) (lf 96218744414351)) (lf 11953940565910847266820) (lf 141302345474265)) (node (node (lf 6107127819) (lf 3187075) (lf 6107127819) (lf 6107127819)) (node (lf 16443220149) (lf 1409068) (lf 16443220149) (lf 16443220149)) (lf 1679437) (lf 1080990369708572840))) (node (node (node (lf 40133852209157) (lf 68727597867109) (lf 40133852209157) (lf 40133852209157)) (node (lf 30239321546759) (lf 3375401) (lf 30239321546759) (lf 30239321546759)) (lf 12685107355) (lf 9076798002144061472918)) (node (node (lf 25839664226315) (lf 9445854497302812229816) (lf 25839664226315) (lf 25839664226315)) (node (lf 1053944579064422538) (lf 3408201) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 140200686117039) (lf 139103322218715)) (node (node (lf 47832447000599) (lf 14093884496544902529118) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 3441009) (lf 132503030849709) (lf 132503030849709)) (lf 47833655336967) (lf 7315693637)) (node (node (lf 6241624085) (lf 3547567) (lf 6241624085) (lf 6241624085)) (lf 93696104730989123407757334) (lf 112713499443340) (lf 16846282987))))) (node (node (node (node (node (lf 90117) (lf 15772246187) (lf 90117) (lf 90117)) (node (lf 1279072875734843412) (lf 3178761) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 12819292327) (lf 13624729743)) (node (node (lf 40134926082057) (lf 68727329300533) (lf 40134926082057) (lf 40134926082057)) (node (lf 10847144912193109417990) (lf 3522857) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 12550758555) (lf 119311441666201)) (node (node (lf 25840603750407) (lf 69827243630683) (lf 25840603750407) (lf 25840603750407)) (node (lf 59927477723173) (lf 3162443) (lf 59927477723173) (lf 59927477723173)) (lf 105015642808479) (lf 139103053717709)) (node (node (lf 10256777044238889312262) (lf 115457101795695841518534718) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 132504104607919) (lf 3178869) (lf 132504104607919) (lf 132504104607919)) (lf 1468229559387742214) (lf 13134604257418382180388))) (node (node (node (lf 10000343173) (lf 59930162339885) (lf 10000343173) (lf 10000343173)) (node (lf 10551960982613777367054) (lf 3522833) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 66524816023605) (lf 745559)) (node (node (lf 92919001391241) (lf 1135041811574325428) (lf 92919001391241) (lf 92919001391241)) (node (lf 1333096278779019272) (lf 3522863) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 8389140541) (lf 9150593986187708924056)) (node (node (lf 96217938911367) (lf 1144052860663447738) (lf 96217938911367) (lf 96217938911367)) (node (lf 792728653582860428) (lf 3424597) (lf 792728653582860428) (lf 792728653582860428)) (lf 175926223028280) (lf 12913288357382577635358)) (node (node (lf 13745439023113) (lf 9408965512754617893054) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827363070096) (lf 3473785) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 13490512069) (lf 2023655))) (node (node (node (lf 4764852231) (lf 140203907735783) (lf 4764852231) (lf 4764852231)) (node (lf 1351717) (lf 3522841) (lf 1351717) (lf 1351717)) (lf 106115288703145) (lf 16443449557)) (node (node (lf 5033517067) (lf 140204444672183) (lf 5033517067) (lf 5033517067)) (node (lf 12416524425) (lf 3391803) (lf 12416524425) (lf 12416524425)) (lf 1135011022429913260) (lf 14832853147)) (node (node (lf 792713258540826760) (lf 14020088513050138345532) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328842320922066958) (lf 3473761) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1613893) (lf 17114587295)) (node (node (lf 828746454143238280) (lf 141304224555201) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7852236853) (lf 3359103) (lf 7852236853) (lf 7852236853)) (lf 1486246156249423882) (lf 16175112393))) (node (node (node (lf 1122313) (lf 202317723713644) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 3178789) (lf 99517413499013) (lf 99517413499013)) (lf 4228358203) (lf 12618104422856248573974)) (node (node (lf 95117487743109) (lf 136905775554745) (lf 95117487743109) (lf 95117487743109)) (node (lf 129204361732267) (lf 3195205) (lf 129204361732267) (lf 129204361732267)) (lf 69823216672815) (lf 68725987057749)) (node (node (lf 117110136316053) (lf 2089087) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015105872015) (lf 3391851) (lf 105015105872015) (lf 105015105872015)) (lf 117111478853765) (lf 140752589652184)) (node (node (lf 50031738707979) (lf 3285391) (lf 50031738707979) (lf 50031738707979)) (node (lf 1499191) (lf 1835104) (lf 1499191) (lf 1499191)) (lf 1495245658989871172) (lf 7449976939)))) (node (node (node (node (lf 1138821) (lf 62129722712109) (lf 1138821) (lf 1138821)) (node (lf 52228882915351) (lf 3391755) (lf 52228882915351) (lf 52228882915351)) (lf 16577388711) (lf 16040845511)) (node (node (lf 84122371432583) (lf 13724936101521842143284) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617059360903) (lf 3326251) (lf 100617059360903) (lf 100617059360903)) (lf 1548349) (lf 123709622493337)) (node (node (lf 87420906365067) (lf 13946297033705294348346) (lf 87420906365067) (lf 87420906365067)) (node (lf 1351139265865949226) (lf 3342667) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 7084410014100092207262) (lf 1135028616763703500)) (node (node (lf 118208171548823) (lf 141304358887615) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030833321) (lf 3309941) (lf 132503030833321) (lf 132503030833321)) (lf 15503909063) (lf 16443547845))) (node (node (node (lf 11074117765) (lf 69826572574827) (lf 11074117765) (lf 11074117765)) (node (lf 105014032031887) (lf 3293461) (lf 105014032031887) (lf 105014032031887)) (lf 35737953443865) (lf 1794263)) (node (node (lf 6198790635083801870468) (lf 69827109511223) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11342766245) (lf 3277107) (lf 11342766245) (lf 11342766245)) (lf 8389107757) (lf 8255152219)) (node (node (lf 6420178585566483398790) (lf 2072701) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 3391835) (lf 1433647) (lf 1433647)) (lf 141300197744829) (lf 15101321431)) (node (node (lf 1261021641035644936) (lf 141304359002305) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 168229171806260) (lf 3187075) (lf 168229171806260) (lf 168229171806260)) (lf 13490512009) (lf 16040911047))) (node (node (node (lf 79187223900077411688054791) (lf 140203907735727) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 29139809902597) (lf 3293467) (lf 29139809902597) (lf 29139809902597)) (lf 136901614280873) (lf 14832803989)) (node (node (lf 11476770955) (lf 1117028512710705334) (lf 11476770955) (lf 11476770955)) (node (lf 25841543503883) (lf 3244349) (lf 25841543503883) (lf 25841543503883)) (lf 35738356244511) (lf 16846119115)) (node (node (lf 96766755192968) (lf 141304224768189) (lf 96766755192968) (lf 96766755192968)) (node (lf 97318524510351) (lf 3162467) (lf 97318524510351) (lf 97318524510351)) (lf 55531042054213) (lf 193520556818524)) (node (node (lf 972878684850667656) (lf 141303419248833) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 93091568025198314593222676) (lf 3473791) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 13758980235) (lf 15369576617))) (node (node (node (lf 22541666164743) (lf 24696987756) (lf 22541666164743) (lf 22541666164743)) (node (lf 1026915284316102788) (lf 3309861) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 4228341803) (lf 14564384919)) (node (node (lf 774698310208405636) (lf 141303956283609) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816082649227) (lf 3342661) (lf 102816082649227) (lf 102816082649227)) (lf 106115691405487) (lf 8389402717)) (node (node (lf 116560313360516) (lf 69827243663455) (lf 116560313360516) (lf 116560313360516)) (node (lf 8781442908838841073806) (lf 3260781) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 125907840311429) (lf 194620672491620)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (node (lf 7986421815) (lf 2080894) (lf 7986421815) (lf 7986421815)) (lf 1495254456089550916) (lf 8255299691)))) (node (node (node (node (lf 1409359877) (lf 68727060930661) (lf 1409359877) (lf 1409359877)) (node (lf 34636696838159) (lf 3211535) (lf 34636696838159) (lf 34636696838159)) (lf 35737953558569) (lf 130856783528134)) (node (node (lf 110511187370119) (lf 136905641074869) (lf 110511187370119) (lf 110511187370119)) (node (lf 1035927981128999046) (lf 3457325) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 4094124077) (lf 136904298930377)) (node (node (lf 96216999387271) (lf 140204713140411) (lf 96216999387271) (lf 96216999387271)) (node (lf 97318390292621) (lf 3539277) (lf 97318390292621) (lf 97318390292621)) (lf 9371810785588483047582) (lf 53332690034719)) (node (node (lf 100615985488007) (lf 140204578824383) (lf 100615985488007) (lf 100615985488007)) (node (lf 106114751733905) (lf 3252619) (lf 106114751733905) (lf 106114751733905)) (lf 1646665) (lf 7986864231))) (node (node (node (lf 13221798021) (lf 69826572574767) (lf 13221798021) (lf 13221798021)) (node (lf 122608365592727) (lf 3277079) (lf 122608365592727) (lf 122608365592727)) (lf 94300641436780481776877608) (lf 7852499029)) (node (node (lf 7379454317793767399558) (lf 69826975162455) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416524455) (lf 3506485) (lf 12416524455) (lf 12416524455)) (lf 139100906021037) (lf 6376087579)) (node (node (lf 149534722342920) (lf 68727732019261) (lf 149534722342920) (lf 149534722342920)) (node (lf 34637770743823) (lf 3244383) (lf 34637770743823) (lf 34637770743823)) (lf 141300197728433) (lf 15101321375)) (node (node (lf 84122774184073) (lf 141304358904033) (lf 84122774184073) (lf 84122774184073)) (node (lf 12483739828) (lf 3309947) (lf 12483739828) (lf 12483739828)) (lf 972888033719779464) (lf 15503777959))) (node (node (node (lf 13355786375) (lf 16040943791) (lf 13355786375) (lf 13355786375)) (node (lf 10773348927599370633253) (lf 3440925) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 136902151184537) (lf 9003002018649834291348)) (node (node (lf 13624270987) (lf 206716307161204) (lf 13624270987) (lf 13624270987)) (node (lf 58826892337163) (lf 3375425) (lf 58826892337163) (lf 58826892337163)) (lf 69823350956087) (lf 1810525)) (node (node (lf 3556974613) (lf 141304224522429) (lf 3556974613) (lf 3556974613)) (node (lf 131404458762415) (lf 3309923) (lf 131404458762415) (lf 131404458762415)) (lf 46734412128261) (lf 23623114844)) (node (node (lf 3959676955) (lf 9482770504547611443392) (lf 3959676955) (lf 3959676955)) (node (lf 16443187381) (lf 1245208) (lf 16443187381) (lf 16443187381)) (lf 14698504331) (lf 16711753897))) (node (node (node (lf 22541129293829) (lf 17248952497) (lf 22541129293829) (lf 22541129293829)) (node (lf 30239724216359) (lf 3260711) (lf 30239724216359) (lf 30239724216359)) (lf 94905178124558541550600218) (lf 16577650887)) (node (node (lf 918828891648401540) (lf 17249018073) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1053944579064430763) (lf 3293511) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691372703) (lf 8389369933)) (node (node (lf 47830836387863) (lf 69826975227967) (lf 47830836387863) (lf 47830836387863)) (node (lf 97318524526761) (lf 3309935) (lf 97318524526761) (lf 97318524526761)) (lf 1026937276696404100) (lf 15705358564)) (node (node (lf 4093861909) (lf 3449251) (lf 4093861909) (lf 4093861909)) (lf 3691307031) (lf 121509793800333) (lf 8255266859)))) (node (node (node (node (lf 4630683653) (lf 68727060930605) (lf 4630683653) (lf 4630683653)) (node (lf 10551816850382935736334) (lf 3408145) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 66524279136297) (lf 130856783495310)) (node (node (lf 110510650499205) (lf 134705544077493) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833174537) (lf 3408175) (lf 31338833174537) (lf 31338833174537)) (lf 4362575925) (lf 9150593986187843240136)) (node (node (lf 11745239183) (lf 140204578791643) (lf 11745239183) (lf 11745239183)) (node (lf 103915728511117) (lf 3277139) (lf 103915728511117) (lf 103915728511117)) (lf 1441187619047702584) (lf 69825364451359)) (node (node (lf 963870386419859607) (lf 9445881521099734106302) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 7084346957107568115856) (lf 3375481) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1477220814650114056) (lf 7986798631))) (node (node (node (lf 1543577607) (lf 13503584176538450182190) (lf 1543577607) (lf 1543577607)) (node (lf 999903581552459926) (lf 3408153) (lf 999903581552459926) (lf 999903581552459926)) (lf 136902151184567) (lf 7852433429)) (node (node (lf 2885804043) (lf 13798705064517816729654) (lf 2885804043) (lf 2885804043)) (node (lf 12416524453) (lf 3522871) (lf 12416524453) (lf 12416524453)) (lf 139100905971885) (lf 104576584825608357357895706)) (node (node (lf 79724190736521) (lf 68726792364093) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049777679) (lf 3342687) (lf 61026049777679) (lf 61026049777679)) (lf 1153027620231151800) (lf 140202699612319)) (node (node (lf 119307280507017) (lf 141304224751841) (lf 119307280507017) (lf 119307280507017)) (node (lf 3825639445) (lf 3416479) (lf 3825639445) (lf 3825639445)) (lf 58829040082955) (lf 16711999689))) (node (node (node (lf 11208417415) (lf 17114718383) (lf 11208417415) (lf 11208417415)) (node (lf 99517413531813) (lf 3359007) (lf 99517413531813) (lf 99517413531813)) (lf 9150418326558640242840) (lf 6376054807)) (node (node (lf 7453250302387237781643) (lf 206716307161144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736881380184383498) (lf 3506497) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 34638576082975) (lf 68725718605901)) (node (node (lf 5704687637) (lf 9445872513900345000124) (lf 5704687637) (lf 5704687637)) (node (lf 131403384971431) (lf 3539301) (lf 131403384971431) (lf 131403384971431)) (lf 11953940565911115702276) (lf 1153045214564942040)) (node (node (lf 6107389979) (lf 3195139) (lf 6107389979) (lf 6107389979)) (node (lf 12148056213) (lf 1425454) (lf 12148056213) (lf 12148056213)) (lf 51132458688581) (lf 1117019166727536808))) (node (node (node (lf 40134925950981) (lf 68727597867093) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540153895) (lf 3408169) (lf 56628540153895) (lf 56628540153895)) (lf 16845873339) (lf 123709622509769)) (node (node (lf 17043571204103) (lf 2056315) (lf 17043571204103) (lf 17043571204103)) (node (lf 1417261) (lf 3424585) (lf 1417261) (lf 1417261)) (lf 140200686117023) (lf 139103053766861)) (node (node (lf 30238650327047) (lf 14093884496544902529086) (lf 30238650327047) (lf 30238650327047)) (node (lf 106114751783081) (lf 3457393) (lf 106114751783081) (lf 106114751783081)) (lf 56629748359175) (lf 7315693605)) (node (node (lf 156134677889044) (lf 3358983) (lf 156134677889044) (lf 156134677889044)) (lf 12819308727) (lf 120960038027404) (lf 16040943819))))) (node (node (node (node (node (lf 90119) (lf 1126030764498567338) (lf 90119) (lf 90119)) (node (lf 156136825651220) (lf 3211529) (lf 156136825651220) (lf 156136825651220)) (lf 12819292311) (lf 16040845515)) (node (node (lf 79790579942186610048679940) (lf 13724936103172250566740) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 3244331) (lf 100617059377319) (lf 100617059377319)) (lf 16845856939) (lf 136903762043033)) (node (node (lf 9961376916589078724614) (lf 69827243499579) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1351112876580225060) (lf 3244363) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 140200551833775) (lf 1008927827197329612)) (node (node (lf 10256777044239291965446) (lf 141304358985951) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 132503030849681) (lf 3195253) (lf 132503030849681) (lf 132503030849681)) (lf 14430052551) (lf 2007269))) (node (node (node (lf 11074084997) (lf 68726792233005) (lf 11074084997) (lf 11074084997)) (node (lf 87421577519247) (lf 3178773) (lf 87421577519247) (lf 87421577519247)) (lf 31339638497305) (lf 185823505596500)) (node (node (lf 110511187435657) (lf 2023543) (lf 110511187435657) (lf 110511187435657)) (node (lf 1333096278779002888) (lf 3162419) (lf 1333096278779002888) (lf 1333096278779002888)) (lf 4094074925) (lf 1794139)) (node (node (lf 10671480967) (lf 1144052860663316666) (lf 10671480967) (lf 10671480967)) (node (lf 846773498580123788) (lf 3359063) (lf 846773498580123788) (lf 846773498580123788)) (lf 175926223011896) (lf 15101321435)) (node (node (lf 31337759301653) (lf 141304359002361) (lf 31337759301653) (lf 31337759301653)) (node (lf 450613) (lf 3506553) (lf 450613) (lf 450613)) (lf 110514274869385) (lf 1892551))) (node (node (node (lf 2617434119) (lf 16175194343) (lf 2617434119) (lf 2617434119)) (node (lf 29140078370853) (lf 3162395) (lf 29140078370853) (lf 29140078370853)) (lf 106115288703129) (lf 14564368533)) (node (node (lf 9814001136677396004875) (lf 140204310323415) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 6789194545579406164104) (lf 3473723) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1135012671898681516) (lf 14967070923)) (node (node (lf 79724123619464) (lf 114852565098911132447113276) (lf 79724123619464) (lf 79724123619464)) (node (lf 11142328850567594852366) (lf 3490145) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 46734412161093) (lf 9371954918371161194654)) (node (node (lf 972861642219094152) (lf 141303956250849) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557072917) (lf 3383707) (lf 3557072917) (lf 3557072917)) (lf 1486246157188947978) (lf 16175112361))) (node (node (node (lf 13745036271623) (lf 202317723713644) (lf 13745036271623) (lf 13745036271623)) (node (lf 125906229502117) (lf 3195173) (lf 125906229502117) (lf 125906229502117)) (lf 4094124075) (lf 14967054551)) (node (node (lf 112709673787525) (lf 141303956299993) (lf 112709673787525) (lf 112709673787525)) (node (lf 102815948431499) (lf 3227973) (lf 102815948431499) (lf 102815948431499)) (lf 69823216672799) (lf 6510321749)) (node (node (lf 98966248267908) (lf 69827243729007) (lf 98966248267908) (lf 98966248267908)) (node (lf 131404458746023) (lf 3441003) (lf 131404458746023) (lf 131404458746023)) (lf 125907571875973) (lf 843877)) (node (node (lf 10404369013426501148682) (lf 3293443) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228325431) (lf 1966192) (lf 4228325431) (lf 4228325431)) (lf 1495254455082893380) (lf 8255283307)))) (node (node (node (node (lf 1138823) (lf 68726792478797) (lf 1138823) (lf 1138823)) (node (lf 34636696870927) (lf 3440907) (lf 34636696870927) (lf 34636696870927)) (lf 16577388695) (lf 14966907023)) (node (node (lf 92918464454791) (lf 139104933028069) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338427527) (lf 3375405) (lf 127005338427527) (lf 127005338427527)) (lf 35738222026797) (lf 136903762026697)) (node (node (lf 96216999387275) (lf 13946306040904549089338) (lf 96216999387275) (lf 96216999387275)) (node (lf 11068532865973856059428) (lf 3391821) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 9371810785588751548590) (lf 1135030266232471756)) (node (node (lf 100615582834823) (lf 141304358756543) (lf 100615582834823) (lf 100615582834823)) (node (lf 106114751766673) (lf 3342709) (lf 106114751766673) (lf 106114751766673)) (lf 14430036103) (lf 16443547813))) (node (node (node (lf 13221601413) (lf 62129856929839) (lf 13221601413) (lf 13221601413)) (node (lf 122606218076303) (lf 3326229) (lf 122606218076303) (lf 122606218076303)) (lf 66524816023593) (lf 14631485652)) (node (node (lf 7379382255801213173892) (lf 66528440279127) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716705222823) (lf 3309875) (lf 101716705222823) (lf 101716705222823)) (lf 95509714830349899919687724) (lf 6241869851)) (node (node (lf 1187857) (lf 68727732084845) (lf 1187857) (lf 1187857)) (node (lf 34637770743847) (lf 3473755) (lf 34637770743847) (lf 34637770743847)) (lf 141300197744817) (lf 140202833862871)) (node (node (lf 1261038683667218452) (lf 141304358969585) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1499317) (lf 3219847) (lf 1499317) (lf 1499317)) (lf 14564270277) (lf 16040911015))) (node (node (node (lf 9597689991) (lf 16175194287) (lf 9597689991) (lf 9597689991)) (node (lf 55528894308389) (lf 3326235) (lf 55528894308389) (lf 55528894308389)) (lf 136901614280857) (lf 16443416773)) (node (node (lf 13624254603) (lf 1144050110474928310) (lf 13624254603) (lf 13624254603)) (node (lf 58827026571307) (lf 3211583) (lf 58827026571307) (lf 58827026571307)) (lf 69823350956091) (lf 14698504347)) (node (node (lf 96766755176584) (lf 139105067245789) (lf 96766755176584) (lf 96766755176584)) (node (lf 97318524477583) (lf 3195235) (lf 97318524477583) (lf 97318524477583)) (lf 46734143692805) (lf 193520556818524)) (node (node (lf 972878684850651272) (lf 9482770506747171700960) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685090997) (lf 3506559) (lf 12685090997) (lf 12685090997)) (lf 129207314784459) (lf 16712081609))) (node (node (node (lf 40133852209159) (lf 17248952559) (lf 40133852209159) (lf 40133852209159)) (node (lf 1026919682362613892) (lf 3326245) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 4228341787) (lf 14967038151)) (node (node (lf 918813498284261508) (lf 16712114393) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 129205167055019) (lf 3162439) (lf 129205167055019) (lf 129205167055019)) (lf 106115691405471) (lf 68725718556749)) (node (node (lf 1237015) (lf 69827243663423) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651726) (lf 3244399) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 125908377182341) (lf 1892581)) (node (node (lf 102265185853578) (lf 3391749) (lf 102265185853578) (lf 102265185853578)) (lf 4228309031) (lf 121509793849541) (lf 7449960523)))) (node (node (node (node (lf 2483101701) (lf 62129722662989) (lf 2483101701) (lf 2483101701)) (node (lf 52228882882575) (lf 3244303) (lf 52228882882575) (lf 52228882882575)) (lf 35737953558553) (lf 122059348295822)) (node (node (lf 110512261111943) (lf 139104664461525) (lf 110512261111943) (lf 110512261111943)) (node (lf 1035927981531652230) (lf 3506477) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 68723570860077) (lf 123709622395033)) (node (node (lf 9731956871) (lf 139105067163867) (lf 9731956871) (lf 9731956871)) (node (lf 103915460059301) (lf 3162451) (lf 103915460059301) (lf 103915460059301)) (lf 9371806279240076607646) (lf 69825498701911)) (node (node (lf 118208171532423) (lf 140204578693311) (lf 118208171532423) (lf 118208171532423)) (node (lf 132504104607913) (lf 3277175) (lf 132504104607913) (lf 132504104607913)) (lf 40136939708425) (lf 7449927751))) (node (node (node (lf 7231862348606289805445) (lf 69826438324271) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 122608365592719) (lf 3293463) (lf 122608365592719) (lf 122608365592719)) (lf 94300641405253634983526424) (lf 6241820693)) (node (node (lf 7379454317793767399556) (lf 69826975162423) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11342766217) (lf 3359031) (lf 11342766217) (lf 11342766217)) (lf 106115557138605) (lf 8255135819)) (node (node (lf 18253750286) (lf 68727329366109) (lf 18253750286) (lf 18253750286)) (node (lf 61026049810447) (lf 3277151) (lf 61026049810447) (lf 61026049810447)) (lf 141300197695665) (lf 140202833862815)) (node (node (lf 101715094462613) (lf 141304358904001) (lf 101715094462613) (lf 101715094462613)) (node (lf 1482805) (lf 3342715) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 16712081639))) (node (node (node (lf 10134610055) (lf 17114718439) (lf 10134610055) (lf 10134610055)) (node (lf 10773348923201055662084) (lf 3473693) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 136901614182553) (lf 1761367)) (node (node (lf 11476885643) (lf 1693419988264583224) (lf 11476885643) (lf 11476885643)) (node (lf 32438747488267) (lf 3408193) (lf 32438747488267) (lf 32438747488267)) (lf 35738356146207) (lf 53332555817037)) (node (node (lf 5704458261) (lf 139104664395965) (lf 5704458261) (lf 5704458261)) (node (lf 131403519221903) (lf 3342691) (lf 131403519221903) (lf 131403519221903)) (lf 55530505150469) (lf 141302345490653)) (node (node (lf 6107160603) (lf 9482761497348356702400) (lf 6107160603) (lf 6107160603)) (node (lf 12685058213) (lf 1294366) (lf 12685058213) (lf 12685058213)) (lf 15772246155) (lf 1117024664420122824))) (node (node (node (lf 40133315338245) (lf 140753663541424) (lf 40133315338245) (lf 40133315338245)) (node (lf 25841275035655) (lf 3309863) (lf 25841275035655) (lf 25841275035655)) (lf 12819341499) (lf 14430036119)) (node (node (lf 1171471) (lf 17249018041) (lf 1171471) (lf 1171471)) (node (lf 1053937981860438154) (lf 3342663) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 140200686117047) (lf 105181121531399715726983244)) (node (node (lf 30238247673863) (lf 69826975096895) (lf 30238247673863) (lf 30238247673863)) (node (lf 106114751783085) (lf 3375473) (lf 106114751783085) (lf 106114751783085)) (lf 1630279) (lf 1876069)) (node (node (lf 6241345557) (lf 3482023) (lf 6241345557) (lf 6241345557)) (lf 7986405415) (lf 120960038027460) (lf 7181262891)))) (node (node (node (node (lf 4630814725) (lf 62129722466349) (lf 4630814725) (lf 4630814725)) (node (lf 10551960965571011592206) (lf 3440913) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 66524279136281) (lf 1071978770662473870)) (node (node (lf 92919001325701) (lf 1135043461982748884) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 3440943) (lf 31338833158153) (lf 31338833158153)) (lf 68723839311925) (lf 8265118743802991411352)) (node (node (lf 96217938911371) (lf 140204578791611) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 3293523) (lf 103915460010125) (lf 103915460010125)) (lf 1441187619047702584) (lf 69825364418591)) (node (node (lf 963870386017198214) (lf 9445881521099733975230) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8855301943827497320616) (lf 3408249) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1477220814650114056) (lf 6912794663))) (node (node (node (lf 4764803079) (lf 140203907735787) (lf 4764803079) (lf 4764803079)) (node (lf 999903581552459918) (lf 3424537) (lf 999903581552459918) (lf 999903581552459918)) (lf 101717107875993) (lf 12544308438262509764628)) (node (node (lf 5033287691) (lf 13798732086115580952630) (lf 5033287691) (lf 5033287691)) (node (lf 11342749833) (lf 3178809) (lf 11342749833) (lf 11342749833)) (lf 864795044787683500) (lf 14967087323)) (node (node (lf 97316511015053) (lf 14020088513050675347548) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585039) (lf 3375457) (lf 61027123585039) (lf 61027123585039)) (lf 1153027620231151792) (lf 17114587351)) (node (node (lf 119309428007063) (lf 141304224751809) (lf 119309428007063) (lf 119309428007063)) (node (lf 7852204085) (lf 3473789) (lf 7852204085) (lf 7852204085)) (lf 58829979607051) (lf 16711999657))) (node (node (node (lf 13355901063) (lf 9372026984762366017710) (lf 13355901063) (lf 13355901063)) (node (lf 95119098552453) (lf 3473695) (lf 95119098552453) (lf 95119098552453)) (lf 9150449853405433495704) (lf 7986667591)) (node (node (lf 95117487743115) (lf 206716307144760) (lf 95117487743115) (lf 95117487743115)) (node (lf 10994736881380318601226) (lf 3522881) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 69823216705583) (lf 6241869901)) (node (node (lf 10182981059645284720644) (lf 1153060609606779068) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015105904783) (lf 3359079) (lf 105015105904783) (lf 105015105904783)) (lf 117111747322053) (lf 123709958095064)) (node (node (lf 32437673615371) (lf 3219847) (lf 32437673615371) (lf 32437673615371)) (node (lf 16443154597) (lf 1572928) (lf 16443154597) (lf 16443154597)) (lf 59928551710789) (lf 1117024664419893416))) (node (node (node (lf 22541666230281) (lf 68727597867061) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724199943) (lf 3424553) (lf 30239724199943) (lf 30239724199943)) (lf 12819325099) (lf 136904298930391)) (node (node (lf 25839664226311) (lf 69827377979499) (lf 25839664226311) (lf 25839664226311)) (node (lf 33538124898341) (lf 3457353) (lf 33538124898341) (lf 33538124898341)) (lf 105015911243935) (lf 123709890928845)) (node (node (lf 47830836371463) (lf 14093884496544902398014) (lf 47830836371463) (lf 47830836371463)) (node (lf 97318524493969) (lf 3482023) (lf 97318524493969) (lf 97318524493969)) (lf 56630687883271) (lf 7852564549)) (node (node (lf 156136825372692) (lf 3383707) (lf 156136825372692) (lf 156136825372692)) (lf 12416639143) (lf 120960037978252) (lf 16040943787))))) (node (node (node (node (node (lf 141837671120900) (lf 68727060930667) (lf 141837671120900) (lf 141837671120900)) (node (lf 1302559) (lf 3293449) (lf 1302559) (lf 1302559)) (lf 16577454263) (lf 14966939791)) (node (node (lf 79791760533807327459983364) (lf 13724936103172250566708) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196615) (lf 3260715) (lf 96218610196615) (lf 96218610196615)) (lf 16845856923) (lf 123709622493385)) (node (node (lf 9961448974183116652550) (lf 13946306041455445885018) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11068532865973856059428) (lf 3260747) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 140200551833759) (lf 1135030266232520916)) (node (node (lf 87421443301511) (lf 141304358953151) (lf 87421443301511) (lf 87421443301511)) (node (lf 106114751766697) (lf 3228021) (lf 106114751766697) (lf 106114751766697)) (lf 15503794375) (lf 1876165))) (node (node (node (lf 13221568645) (lf 110016824868412175078228012) (lf 13221568645) (lf 13221568645)) (node (lf 105014032031895) (lf 3227925) (lf 105014032031895) (lf 105014032031895)) (lf 66524279119913) (lf 1761493)) (node (node (lf 110512261177481) (lf 69827109511271) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 3195187) (lf 101716168335525) (lf 101716168335525)) (lf 68723570810925) (lf 6376104027)) (node (node (lf 11745222791) (lf 1135045110511911098) (lf 11745222791) (lf 11745222791)) (node (lf 846771849111306380) (lf 3490135) (lf 846771849111306380) (lf 846771849111306380)) (lf 106115691421881) (lf 140202833862875)) (node (node (lf 31337759285257) (lf 141304359002353) (lf 31337759285257) (lf 31337759285257)) (node (lf 483381) (lf 3539321) (lf 483381) (lf 483381)) (lf 14564270279) (lf 1892519))) (node (node (node (lf 4764917767) (lf 132507192058031) (lf 4764917767) (lf 4764917767)) (node (lf 24741763391493) (lf 3244315) (lf 24741763391493) (lf 24741763391493)) (lf 136902151184565) (lf 14832804037)) (node (node (lf 9597722763) (lf 140204310323383) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 3506491) (lf 1400875) (lf 1400875)) (lf 1564735) (lf 16846151899)) (node (node (lf 792713258540826760) (lf 14020088509751603462204) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142328850567594819598) (lf 3514795) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 55530505183301) (lf 1843297)) (node (node (lf 972878684850667668) (lf 141303956250817) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7852171301) (lf 3408255) (lf 7852171301) (lf 7852171301)) (lf 14698520779) (lf 16711983305))) (node (node (node (lf 22541129293831) (lf 202317723713644) (lf 22541129293831) (lf 22541129293831)) (node (lf 125905692565637) (lf 3227941) (lf 125905692565637) (lf 125905692565637)) (lf 4094124059) (lf 14564384967)) (node (node (lf 112711552868493) (lf 16712130777) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167038635) (lf 3260741) (lf 129205167038635) (lf 129205167038635)) (lf 69823216607263) (lf 68725987057741)) (node (node (lf 116558434312324) (lf 69827243728991) (lf 116558434312324) (lf 116558434312324)) (node (lf 7010555477762724118670) (lf 3457387) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 125908377247941) (lf 876645)) (node (node (lf 102815008776331) (lf 3318163) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825655847) (lf 2031736) (lf 3825655847) (lf 3825655847)) (lf 1495254456089550922) (lf 7315742795)))) (node (node (node (node (lf 9262121092) (lf 68726792478765) (lf 9262121092) (lf 9262121092)) (node (lf 52228882915343) (lf 3457291) (lf 52228882915343) (lf 52228882915343)) (lf 9076653869361651826838) (lf 16040648847)) (node (node (lf 110510650499207) (lf 139104933028053) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035927981531660455) (lf 3391789) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 4362575931) (lf 119311307448473)) (node (node (lf 9731956875) (lf 140204713140459) (lf 9731956875) (lf 9731956875)) (node (lf 1351139265865949220) (lf 3457357) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 9371810785588751548574) (lf 1826911)) (node (node (lf 118207768879239) (lf 140204578889951) (lf 118207768879239) (lf 118207768879239)) (node (lf 132504104607917) (lf 3211639) (lf 132504104607917) (lf 132504104607917)) (lf 15503777927) (lf 15369543845))) (node (node (node (lf 11074183301) (lf 69826572574823) (lf 11074183301) (lf 11074183301)) (node (lf 105014031999119) (lf 3162391) (lf 105014031999119) (lf 105014031999119)) (lf 66524816023577) (lf 1744981)) (node (node (lf 7379454313395251101828) (lf 66528440279095) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653543) (lf 3326259) (lf 11879653543) (lf 11879653543)) (lf 106115557187757) (lf 6376087627)) (node (node (lf 149534722342920) (lf 68727732084829) (lf 149534722342920) (lf 149534722342920)) (node (lf 25841409253391) (lf 3539291) (lf 25841409253391) (lf 25841409253391)) (lf 106115557171377) (lf 123710025162911)) (node (node (lf 1261038683667218440) (lf 141304358969569) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1532085) (lf 3244411) (lf 1532085) (lf 1532085)) (lf 13490495625) (lf 16577781959))) (node (node (node (lf 10134560903) (lf 17114718443) (lf 10134560903) (lf 10134560903)) (node (lf 55528088969221) (lf 3375389) (lf 55528088969221) (lf 55528088969221)) (lf 106115288604825) (lf 14295802005)) (node (node (lf 10403045515) (lf 2039929) (lf 10403045515) (lf 10403045515)) (node (lf 32438613270539) (lf 3244351) (lf 32438613270539) (lf 32438613270539)) (lf 35738356211759) (lf 16846119067)) (node (node (lf 1220629) (lf 139105067245757) (lf 1220629) (lf 1220629)) (node (lf 131403519221927) (lf 3228003) (lf 131403519221927) (lf 131403519221927)) (lf 55530236715013) (lf 193520556818524)) (node (node (lf 1269787) (lf 9482770506747171700928) (lf 1269787) (lf 1269787)) (node (lf 12416622757) (lf 3539327) (lf 12416622757) (lf 12416622757)) (lf 129206375243915) (lf 16712081577))) (node (node (node (lf 40134925950983) (lf 16175194289) (lf 40134925950983) (lf 40134925950983)) (node (lf 1026919682631049348) (lf 3162407) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 3959775259) (lf 16577716439)) (node (node (lf 918828891648401546) (lf 16712114361) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 129204361715851) (lf 3211591) (lf 129204361715851) (lf 129204361715851)) (lf 140200686117051) (lf 6241820749)) (node (node (lf 17044108140551) (lf 69827243532351) (lf 17044108140551) (lf 17044108140551)) (node (lf 8781505959783715618958) (lf 3260783) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1026937276964864197) (lf 1925349)) (node (node (lf 119857371897994) (lf 3416479) (lf 119857371897994) (lf 119857371897994)) (lf 4228309015) (lf 112713566560397) (lf 7449960491)))) (node (node (node (node (lf 4630585349) (lf 62129722662957) (lf 4630585349) (lf 4630585349)) (node (lf 52231030431767) (lf 3293455) (lf 52231030431767) (lf 52231030431767)) (lf 66524816023607) (lf 130855441318030)) (node (node (lf 84122371432581) (lf 139104664461493) (lf 84122371432581) (lf 84122371432581)) (node (lf 1384489) (lf 3522861) (lf 1384489) (lf 1384489)) (lf 8389107771) (lf 136904298930329)) (node (node (lf 96217938927759) (lf 139105067163835) (lf 96217938927759) (lf 96217938927759)) (node (lf 95119232770189) (lf 3195219) (lf 95119232770189) (lf 95119232770189)) (lf 1581121) (lf 53332690001951)) (node (node (lf 118209782210711) (lf 140204310257855) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030800529) (lf 3309943) (lf 132503030800529) (lf 132503030800529)) (lf 180324806475844) (lf 7449927719))) (node (node (node (lf 1105927) (lf 69826438291503) (lf 1105927) (lf 1105927)) (node (lf 855771350710796430) (lf 3326231) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115288719529) (lf 7852433477)) (node (node (lf 1138699) (lf 69826975031351) (lf 1138699) (lf 1138699)) (node (lf 97318121808009) (lf 3424567) (lf 97318121808009) (lf 97318121808009)) (lf 139101174472885) (lf 6107521051)) (node (node (lf 149534722342920) (lf 68727329366077) (lf 149534722342920) (lf 149534722342920)) (node (lf 34637770711055) (lf 3293535) (lf 34637770711055) (lf 34637770711055)) (lf 869299194305118384) (lf 17114587355)) (node (node (lf 119307280507029) (lf 141304358772929) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094107701) (lf 3375485) (lf 4094107701) (lf 4094107701)) (lf 58829979623499) (lf 16175128777))) (node (node (node (lf 11208351879) (lf 140203773452463) (lf 11208351879) (lf 11208351879)) (node (lf 10773348927599102173188) (lf 3490077) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 7084382990303170461848) (lf 6376054855)) (node (node (lf 13624369291) (lf 1693419988264583224) (lf 13624369291) (lf 13624369291)) (node (lf 58827831894059) (lf 3440961) (lf 58827831894059) (lf 58827831894059)) (lf 69823350956079) (lf 68725987057755)) (node (node (lf 3556941829) (lf 1153060609606975708) (lf 3556941829) (lf 3556941829)) (node (lf 105015105904807) (lf 3391845) (lf 105015105904807) (lf 105015105904807)) (lf 11953940565911115726917) (lf 141302345490649)) (node (node (lf 3959644171) (lf 3162371) (lf 3959644171) (lf 3959644171)) (node (lf 12685058197) (lf 1376296) (lf 12685058197) (lf 12685058197)) (lf 1053962173263995018) (lf 1117024664420122792))) (node (node (node (lf 22541666164741) (lf 2007157) (lf 22541666164741) (lf 22541666164741)) (node (lf 56628003282983) (lf 3326247) (lf 56628003282983) (lf 56628003282983)) (lf 12685107371) (lf 16577650839)) (node (node (lf 17043571204107) (lf 16711884985) (lf 17043571204107) (lf 17043571204107)) (node (lf 1053944578930204810) (lf 3375433) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 106115691307167) (lf 123709890977997)) (node (node (lf 47830433718279) (lf 69826438225983) (lf 47830433718279) (lf 47830433718279)) (node (lf 97318524526737) (lf 3408241) (lf 97318524526737) (lf 97318524526737)) (lf 56630687899719) (lf 7852630117)) (node (node (lf 6241624091) (lf 3514795) (lf 6241624091) (lf 6241624091)) (lf 7986405399) (lf 990904631520952460) (lf 109412288176133265261412394)))) (node (node (node (node (lf 9592613182896179576837) (lf 68726792429645) (lf 9592613182896179576837) (lf 9592613182896179576837)) (node (lf 10551960982613777399830) (lf 3457297) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 35737953542185) (lf 712789)) (node (node (lf 110511187370117) (lf 1135043461982748852) (lf 110511187370117) (lf 110511187370117)) (node (lf 1333096278779019300) (lf 3457327) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 4362575917) (lf 9150593986187843240088)) (node (node (lf 10671480971) (lf 140204578660539) (lf 10671480971) (lf 10671480971)) (node (lf 6936768500368374268044) (lf 3342675) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1441187619047702584) (lf 12913288357932669026390)) (node (node (lf 963870386419851398) (lf 9445881521099197104318) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8855234388183685070992) (lf 3424633) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 180324806475784) (lf 13208400242012120989734))) (node (node (node (lf 1543626759) (lf 16175194347) (lf 1543626759) (lf 1543626759)) (node (lf 999903581552427150) (lf 3473689) (lf 999903581552427150) (lf 999903581552427150)) (lf 136901614297257) (lf 14832836821)) (node (node (lf 2885902347) (lf 140204444672231) (lf 2885902347) (lf 2885902347)) (node (lf 12416589993) (lf 3277113) (lf 12416589993) (lf 12416589993)) (lf 1135012671898730676) (lf 14832853195)) (node (node (lf 97316511015049) (lf 14020088513050675347516) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142112669538808283150) (lf 3408225) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1153027620231119024) (lf 14967038111)) (node (node (lf 119309428007061) (lf 141304224686305) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074917) (lf 3506557) (lf 4094074917) (lf 4094074917)) (lf 1486246157188956235) (lf 15503794345))) (node (node (node (lf 13356032135) (lf 1974385) (lf 13356032135) (lf 13356032135)) (node (lf 125905692598437) (lf 3490079) (lf 125905692598437) (lf 125905692598437)) (lf 9150449853405299277976) (lf 5839052823)) (node (node (lf 112709673787531) (lf 16712130805) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816082665643) (lf 3547567) (lf 102816082665643) (lf 102816082665643)) (lf 69823216705567) (lf 8389369947)) (node (node (lf 99516071190661) (lf 1139548161054572732) (lf 99516071190661) (lf 99516071190661)) (node (lf 131404458746027) (lf 3424615) (lf 131404458746027) (lf 131404458746027)) (lf 125907840344261) (lf 140752589668572)) (node (node (lf 50029859659787) (lf 3227907) (lf 50029859659787) (lf 50029859659787)) (node (lf 16443154581) (lf 1638472) (lf 16443154581) (lf 16443154581)) (lf 59929625468997) (lf 1117024664285675688))) (node (node (node (lf 40133852274697) (lf 66528306045013) (lf 40133852274697) (lf 40133852274697)) (node (lf 56628540203047) (lf 3457321) (lf 56628540203047) (lf 56628540203047)) (lf 12819325083) (lf 123709622509721)) (node (node (lf 25840603766799) (lf 69827377979483) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926403964965) (lf 3490121) (lf 59926403964965) (lf 59926403964965)) (lf 140200551866543) (lf 139103322218709)) (node (node (lf 47832447049751) (lf 14093884496544365527102) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849705) (lf 3506545) (lf 132503030849705) (lf 132503030849705)) (lf 1468220762355195910) (lf 7852564517)) (node (node (lf 1279072875734843412) (lf 3424519) (lf 1279072875734843412) (lf 1279072875734843412)) (lf 12416639127) (lf 14966939847) (lf 16846250187))))))
set_option maxRecDepth 524288 in
private def p700171 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2eac5a54c1998321d4a3e7c7cf17ca206c6934cd38116334a6e0cdc117a50446088800e9a5b02346964dc58f921dca6e1c99d133e1ea46004dc18d0a062c0e34dbf96ee21aa6deca99178a2dd26ddc149029a042c6694db987020e645ed8be51b6f20cc4314ccf8f6a333a6dac47b08ea266a6d9c137068a34c450c4c6f97ca21d45ed8c6f17ad36c603e82a49b5f2e94520cb47148133fe0b98cfe98ef31dc5f24cc5879a11d46624dad99b60f6447c4dab95a6296e5e28a5a9b532f5c1428bda9b4f09d419f4da591f2253c4cd4da393be001a6d0c1371b3f340428d4d9d89de13d41d94d9b97ae096c1944c138f9a304a6ccc84d10e9365e3f2890c9b07360c4ef4845907e21143b94d9597ca2f7c626c875107e21146264d939aa61d42526c9eb149936465c98b189a47348c3a94d8f85c636363e287b90ee5362e38b874e9b13171c2fd4d819b022f7a6c3cbe5085e10ac6354d39810606ba421c8431a7136165ec8bd704ba0ca26c1cb93148d36063e68be697532eac5d44d7f9a26148a6bec74f1a17342c2914d7b968e2b6a3e9c7d317ad35e655283aa9aef1d4c61189469aeb28a46b9cc2d000d297e4fb8a5e9ae31cf44248612988f1f0c6234d6f89a205ec1114b158c4a28945d58b1498df211c4208c6e9adb07141ff81cc9ad72eac5524d69908e21043b94a4597562912054c0a917ad359e68085209acb14946b1cd0310d535862178d5c9abf05b40d74d5d8ea6356e5a289f715b614926acc5211aaf340409b4d558ea6354e09b8d519686353e5be8a1e9a9b1494680cd01143d352e387874e9a9334643a94d478a4235164fc8adc9a8701ac13a81af1a830a8c51f8a7f96fa29fa69fcc190e99349e69387529a7b276458a862498a32d1462889429a772074672cce510cd33464218cd09a7320f43b94d378e261d3269ac63b11b934863878d2117c934ce59e8d31978a2a62697c9f7168a1d32696c099001d34ae5238d2997262aa2693cce310d534965be8b7a9a4706bc67c8b409a431c645f58849133d347e4248be49a3b0f244a34d1b838e0734027819e935b26b45f34d19968a27dc56d85209a2f10bc68ac51f1a272b6c688c9f7168a1d4a687c51f1a1b1d34685cadb1a132d1c5a24d0797e234162908d0396f634065be8ad899ff148467ec1af19f72b5c67ccba1147933de56a852099eb2e041518a8393f22a0a679cbc5178533c63448cda99df27d45bd886a99db2ddc675cbbb177133a604d8bde99cf21ac672c74919c72dec670cb7d1685337e4ce8bea9847308c5dc4cdd8e1e046411e4cdb91f219243c288a299b313cc0c484390476071c66bc6bd0c7e3356332862c99a7025c0074cd1907a333e3e08772999b2ee44f78ccb967e1d22664c97d12fe1e4c45d4cc797722eec56a4cc587f60eca661c0a317ad33064a089430eee222265fc81910d532f65228bab144932ee26384d917aa045c11f4cb991f21e843c28772996f128c2904457875e0ec422b4cb58a7a150427684f3088e0eca659ccb30ec21d7c37c868899671ca43978689194a1d8a658c7610ebe1b0c3444caf81c603945ec881d17c132b6398885b0236186a655c31f17b132a6414811b06d9329e0d185a0993b230c46088bf076618b464e87728a0b223c448888d0c5a0ecc42b872d118214144d04c8f89fe323a64ac9111929329637f86f90c59328e3968ca19182267264fc73110b6267a64ec3d70f0e194a64dc48b1919326624f8c8104b22a945d58a62992f13fc489899c992b1c9c4cf41c383862f4a649c851121e266a344c67d0d1132464cc89a11226323e28283b2991b22344b04c8b82a205546174c898a921514617c007185e1892643c7a50b213216460867899071d7c3b186650e4e1a26344862c9903126c24783aa98ff044c086800e98fb0b54080834498ef01f403f8c7698f71f445ef4c4f8f8a1f0c6274c7980f201dc63bcbdf18eb1f445eb4c738f4217ec2fe87fb0f0e1dca635cc6b17ad31c61cb87b910ea20f4637c7c50ee531b624f85248f771f1c3dd877290af214442b877298d71f3c5f34c6990f22372633c30b18cb2954631cb7d152531864a388dd17722eec5ce4c5f806a003a27cc4f917b531763a58c5b8bd6316659f8c5797762c3262acc2503f9314e52b8c51968e2efa627cbd701062f7a626c7c30ee5312e43a8be498932f944258874988f1edc3b94c4596a61daa621c6eb181e301c58a8c4197562e0a61fc84910e91f4e3e98bde987b1bdc3164c3b842a1d4261cc0ff026930de3bb877f061d30d600389e713c930ce38c87509863303c0038c2f963630b65b889e098572294614c99917d5309e21b84430765309660f875298472eec59f4c2190822f6a60fcb3f183b2eec5284c1b90ea1f143dc883f0ee5306652d8bc51679305e265851e982b112c21f83b28b9b17342fd4c1391ba2f9a608c67b0d0e18b2607c6d90dca1892606c6eb0ea5302e3c983f70cc2189458b8b1b13ba278c5c78b51117a20ac3b54c098d261a5c5ef8bd3010606c2603c6331115301606e82e10645300e2e485fa980310340c588ca97ff19441ef88a085132f5c1448bda97fb15843098bfb8b96003a5fccbd717b2097c1944bf78abe17f25fac32706520d2c17c4bf38c26186c06985d697e320744354bef91ba234c1f588bc97db16842cb803d0b05) (ReplayFast.packedGroup 6 0x2fa4251851f15aa27bc528862f13c2278c58d8d8302e61894777c6df1c3307541004d8397aa1ccc436861a98f73a045fd40ad815a31ea53bcd8303c91f4626384d909ae2f545ed811f109a3862056c2d513962f747768bd10bb23a840d089bf17d2128c4d98beb138a2f9c31380630b2602b453b8bdb1dde147c26c8bd502521f42777c0631dda2f440d085930bb202b43138ad913ea287c09880f50fa13bb61c58eeb9a5a3ba606e8ee7821e0522772cb0f16fa2ef2771c8fd11fe387a57fc9f715fd34ae1d58d2b03c93b86171836a85ab306c16a4edd9ca63b7276fc4d50a413b767318e5c9ca710dc7294edb89e6398a6ddcdbb17d502b601080ad01d93b6640f8ecb8a8e17aa756c42f1d1502b600680ac85ab18a47568ecb01661d8c314868917ce190c3af83910e661cc45ea82d510e93af63128b1b16e205bc4f0800685ab2f4c5f58bdf17ae10c438780b3072218bc31480631052211442686110eea2f6c75e814909ce2fa401080b11d2200dc5e18bc713fa27bc51c8af717362b0c0d881af11b6054c0a8817302e2229c16a89dd15de160c2cf42d589ce276c55382d5000e0eac0e88901092e11ca76bc1d503a2322276ac5a10bd63b4e62b8af89da31dbc43a832306520d8425782f89d9f039c2fe4ecd93de2ee44a34ecb8d161d8a764c23104660dba763cec5087211147318d9d0a793b162a0853f096a36724adc95b17d13b0e2518ec1885a149275fc5fd17c13af64b0895709661fe44944ebb86de2f6a4ebc9d7000d3ae601183d702c93ade005800d0161389e0708e269d6b002c00680ae9d67018c2638e8a9c472f6c27e8e229d6314f45ee4eaf888211341d94ead98221d8a755c1331d5327e45114def86d6185c17185d6908f0e2c1b58841108e37bc19045038a062f6a753c38b10e902860508095001d3a961b58bda9d47135c74e47d198360e2c3e282bd0f721f4443687730646200c30b8053190d306e1c58c1a9d43272c4e28bdd085e2f9a74fc6150c361fec2eb4e9d836233ec291437186e22f6a74dc62918221a2c0594e9984e222942074d839b06001a4efcb9313bd3a5e43c8946933b1cd44d9899c9cb7278c72d40b59bba0882059c0b5001202ca74ac1851c1718945188bad162d37963b58e0b000d177628f8de51d21176e2ee85da94ef272c4d98bdd17d610bc26b8e8a93cb0f74136459993ce16644f28549000d27ae4f58a769d270eac0c28aa7175a28c2748c97f130223f447f8e8f9152229c70f4e8d85be0d9a745cd7b02713a2626a82209d0f38745d14e8586f22f92741c283075629c45d68aa6838f071c0e6804f1d0300840074e7f812202740074e7d838e2f4a73dc7330eb9387e312876b1c3e2c6a2edc5430bb6194c43b89469cf301a403a80069cef1cd44cf4e75933e2faa739c8ef0f0a1f6a738c4a30a4935ee5108d7b0a4539be1948bd89cdb1e742cf42d593b62a9c00382d5075539ae41284a7061d39a613984e3068d399e16484dd0689399616583449cc712bc25a83b29883222c6208a2e9cc318ac31384b70e15397e72e84b709620ecc6138e529cbb150429e84ed184d396e5a8876a9cb313cc21d853e9caf2d3c3b54e55888a0eca729c4f30a7d394625884ed0a75393e0f883b309e608da700c7b90f8a3802726c149029a042c6964e4b8e061bec3164e498e3213641104e478126027c0074e4593ce28aa721c81b10d539062c1800715de2eb44ed4e3f912212ec4b04e3b81fe38ea71ec081026d38ee5ed884d06f221d2557caaf0c4a27ac58f4e3995560eaa71bc0070212276c5d68a12944f2e4c5134bfb8bfa17ec0138bfa99a333445f54e3593422faa719c6530c5930b661683aa9c632f943e68bde9c5f224412d84bb07c138b60f384888223042c0884e2b90a62f6a714c9f914c127a600389eb13d1389e2e585fa90ab21545f54e258aea1662711c503076538861d5876b1556387e5b88b50954b31045524e1d93ea2bf270dc83b16df278c5b74e1985c20db26e3c8890ed6371c5c14e178a121d0c11f4c2d800e30b45554e1586da2f6a709c40d0339384643488d30f262fba707cbdb06fa0532051c0a31c1b0df40a14e038f7a1f2434888ed1c061dca4cdc99b17d5382e4f28b3916a538264f98afb0b41381e348888f0ca515c63c385709c0b300c5f04db59b6a2faa6f6cded17b5380e316891512ad380660187729bff300c3dd4dfd823205120a1c117028537ee4a08d97128d37e65a08df797422bea3e6c7d10f9a2f5c2168be69943131c26a84d719422f526fac37306de0db414282df076537ce41488669be3001c6eb8ae09bdf097c3b948c191822faa6f6c7b90f8a1dcc1c5884105c60da415583229bd7344c65b4d6b886a0eac6b58abc9bd301a42cf8043026d379e012826c9bcb33cc5694de3826e37866a8874e9aeb35d40ae4ddf8b9217e26eeca5b143132865f587411941376e1d589eb155d276610f8221007e001c4eb89db13b227745128a3102ba187c0c1470d8da61d4a384c70d0c521c22668ccd110e92c5658a815c807b00f41504dd9872230fa6ebcbab13ad375632d818299b7071c68d83ad081a336a6e9c891097625626e8c75319c7338c4334dcf90d2373667187529b77131c4cf44c59b76022c0a644c1898a0ebc2604dcb8f7a23b43b9890f12b137261718bda9b8f)) (q (ReplayFast.packedGroup 6 0x115e66787c10ffa27d419083cd1bce115c25f4de78876398a678c7a113e61f341bc8cf117ce333c3e087fd064a0c8c1e68de699e327cc16a87d117a20de404d88cf0e661f6c5ee87891da205223e6c7cd13e70de43e88eeb17a11f367138bd30fa22f441bc809b015a189c6528be90c7e1b4c317862900c62f5c16a89f31d8a150429f876117d6122c73184b5098e1c3c1f1840709e633c45ea8be708621f3441488450c221dd40a48e9100422f0c05889fd006e3a6e51c8a4f036208040a98151187f074c0e88c2c8f9b0b543e64a3d82e63af24f9c2d506f230fc5ee82d506f202b431f86490c4e32945f5873317ce23e466787c10f6a23341d683b110ea12fc3fe83250642008413647338c4e02b46528be917ae389c5e9842b09460b541bc86fd17c218fc369862f00c627cc5ea87330ec127ce26c851f15aa2b5c4f789f3177228f45cf836f098a236c4538ee31286203443a876b10522d442ee89e30e3633fe58d862485ab389c5e987d117a20de404d80ad0dfa189c6528be90da618bc31489cb138a26cc3aa8ea117ba2f9c5f582d50292008406e80b100a63a7a16acbd309462f84031804d05aa02c4012811917aa136467f851f15a62b5456b89fd13de27cc5608bb9147a2e7c1b781af0362236c0b88153114e3a6c771880d06461dac1638b5113c62aac1d581d308e53a6e26c8cff0a3e2b544f78bb906de3a5e77189429c4f1f445e883791dd2334a4fac3cf04d908e611c8bd4913f05b411dc23b17a91f46056863f113e1f444d987608fa3227c0318139143e27d456c8beb0c4e02b46528be90c7e389c3e88c4d17b91f461bc809b015a189c6528be90dfa18a465b87d109ae2f6c42681291b06321c74f4e2797aa31342fe8bdc989b272c3b0489f80c602b409c8a1913fa2f0c3138ca517d218bc38787550e622fac3998bd50f9a20a4422884d0eea1f045ed8be709ce3a423e6c87506f302b43138ca517d218fc031838f07220de45ee8bd117b6128c09c8a1f13ea2b6444f87cd0ec1227e4d98ef509ae2faa3e6c7330e622f545f585fd89b232da04dc0ad01362f443138ca517d21f344e587550bfa2f74626886d113d313603180f51807355c738489f8b56186a3e6c063189a0e3c1bc8bdd17b6128c43787cd0b56149456c89f5143e04bc07a80ff0c36226e3998bd4908327bc0e78a51040117f64e28be713962f74750842d015302a45e9409b811e026c00780dd07223b9a262c173035d0dbe40f8e9686d7150c2d0432990823b8218fc4c517a90b8e56e85a113f22c0216ac021018e04ec07640ad85aa272c5ee89c517ce02b45eb842d137e2fa425189b317d6018c18f82e301ea01340078027004a0084011836f06d621142fe89bf138a272c314862706460ca423b84bf07b2194c60887570fb6321c3b88bf286d7018c16a89cb17ba26cc5f589bf17d2128c4e28be7015a2f5c21682e301ea0c7c026800f004e00841b78023004a1dbc1b58323065211dc1d982f91136046c74d865286df0e441bc8bd117b604bc26b8d9e86d70eb41d884bf17e90b8e18f82d513962f744e28be7015a2f5c21689bf17d2128c4d98beb0c5e018c7138c0317b6213477c8c7b001200dc028805306d60dbc30b861b05be0b8c263870f0eae1ccc2878bd5075a0f8c25f851f15a62b5456b8ad913fa27bc4f989f51786294453e8a1f1df6039c2f78bd11de60a94151889f0eea1e1474886530f2e3bfa4eec9dd1df9227e3b9889f0f22194c77fc283029e29c40fd89dd03a63bf64ed8aa7000e092c1d54efb8bfa0ca42b3826c9df3300c5ed884d1c4e0c7c16a89cb17ba27145f380ad17ae10b44df8be9094618a40318d83001e00840a48bd11def1494776cad91bdf27d450f81389b0701440298dee9807389c16a89cb17ba26fc5f484a3180605245e889cb17ba26cc5f584d700c63bd2601cc0305aa272c5ee89c517ce02b45eb842d137e2fa425189b317d6135c28e8ad713e62e7c18f862900c6008400780ed00a6022c0478e9f17a61d5c74e814f11ba15c443b865298070b544e58bdd138a2f9c0568bd7085a26fc5f484a313662fac26b851d15ae27cc53e832b1c4e0c7c0318c7b00a6300c07389cb17ba27145f38bd7085a26fc5f484a313662fac26b851d15b227d450f806317a204bc07f8d829807300c152824306460ca423b82f89c4f21cc16a431f85aa272c5ee89c517ce02b45eb842d137e2fa425189b317d618a40318e27063e2f6c26b851d15b227d450f8ef71dda0e445e88e9b1cf604bc07f8bd49def03d4087812f17a13bb631482d5139626cc0568e27063e2f6c5eb80631dda16ac75a80dd02913bb64e58bdd138a2f9c21689b317d6135c4df8be90946147456c89f5143e21b430d86170e6603340a48bd517a20db607f812e863f00340058379109a0484170836d06d6100c149876d0ee21ecc5f986170e66033428783af08ea09b418f40ad85aa26fc5f489cb17ba128c4d98beb00c60e2c7768bd1015a2f4c73f87d11deb359c09c4ef19d5204e2056c2d513962f747768bd1071626cc5f58063015a2f847138c7b006e014402680531de2131c26b8bdb109a0dba778cea1137e2fa44e58bdd0946147c56b89f3147a06c40d781511d42272c5ee89bf17d2128c28f8ad913ea287c77880071b063bce07b812e9de33a844e58bdd137e) (ReplayFast.packedGroup 6 0x2f842af8bde97fb2f845fe8bde8acf159c5f0455d97c215745ef45698ad22f822b7c5930bb215ba2b1c56317bd15865f0856117bd15962b28bde8b47168c5ef49cd9256233c3a3896310be27324e9c8cf10be1d1c4b1851713a532a65e88ca917b523e647c8be6839b07345e941c983922f4a0e5c1cb17a514de29b8bdc8a7f14fc5ee4bf597ea2f62190c32117b10c9e1938bd892c325845f4495d92ba2fa2192c32517b132365f38c8d17d115062a08bdc8a7714ec5ee45398a722f72058c1a10b260a5c05847dd8b26233c42f82970fb91f7e14b88cf0b26217c3ef432386462f622d2c5a517bd02565ef809517ad029e5ef8bd1014e2f5a04fcbdf013e2f4a0ddc1bb17a502965ef8bd1014a2f4a674cce917a1025e5e8809717a502765eb809d17a505060a08bd0856f0adc5eb40a981522f7a04ccbd701322f42046cbd1011a2f5a055c297034204b405540b3852e0684096859301650e7e195885f025a0a5c17d839e873b0a5c28b832b05f6217c1ce426d852e09b2135c29705f609aa3edc8cf0b260a5c3ed413b852e145c46781a102751f5e14b88cf10be1f5a604cbe318122f9a2f6c5ed17c117be2f78be08b9f173c5f045d78bb2175a2e5c5cb17c102be0968593052e02ba0ccc1a1040e0662078c2fb0bb203c2075c2fb025a03aa095c32b040e04b4095423d847a2f52120c24117a908fe11f8bd4828b05145e8414b82962f420b3c1a102cd15ce2c985728d471d1c46781a10b261a8a340cbdf0d022f9a33ecbe30cfa2f9a0cac19517a9065e0cb8bd483172f540c58bd286270c4c5ec431b86362f6225ccbe917ba12e45ec431186222f62073cbe117a2039c5ec431986322f621c4cbd917ae0e245e8437397b62f641b98bd6871f2f645ee838f17c90e365ee8bd1071a2f621bacbd917ba0dd45ed40e997b203a45f040e397a2038c5ec437797b22f441bb8bda87370cac28b8297025a0bec1cd43a186560a5c096885f0a2e0e820a4c14917a1051e0a38bd0829b05345e84cb597ce2f5465a8bdc81c32f840708bd881bf2f8406f8bd081cb2f840728bd08d132f9c3448be28be317c45f045f38be62f8237fcbe30dfe2fa2652cbe9194a2f8a37dcbe10df62fa237bcbe10dee2f8a381cbe10e062fa237ecbe10dfa2f8a3aac75517c51c065f08be30e022fa2382c5d90e8e1c12383c74712561c1a384c92b0e8e1764384495392a62fa239ec73d17d51cae3958be28e5b2fac3968be28e832fac3a08bd48e4f2fac3938be28e8b1d1c4b182070e891ce639c8bd48e7f1cfc5ea474397d61d0c5ea473b97d61cec5ea498d931a2faa118c23117a91cd65f18beb0e6a2f5244dc89b17c51cbe5ea872f17c51ca65ea872917c51d8e3b18be28ebb1d745f1475b8eb62f8a3b0c76117c530165ed8bd1180a2f62385c92b0bb21c2a4e7c92b119e145c4b1885f139d274649589630a2e1d1c46789d099672f545f38be919662f8a1c1cbdb17ba0e0c5f2437b86f62f721c0cbdd17a20e045ed49b197ce2fac4d88bdc93932f745f389c917c50e565ee8be5072a2f5a1cccbe517a20e645ee485390a621643b94f2d928e250c43e890107553cae21787531e53236c793cb41133f2e845cf4999933e101c4cc4f25827204d403e80ff06f72f5c1bd8bda9e471a2c33f862c9b8b020403e8bdf0d2b1a545e949a1933e268448788bf1b893c8603f81389e3f243c427899e9e3b1a4c3b04f1b8d2a3c663b087630e56329278bcf170e6e1cf43164f178c3618644d086730b8e18b278ac3c502b93c4e349869717be01fc5e94da5896212dc1d988c31b493c4636389289e1f111c21d83b285730c9415c8326850b0624142843d081d3c3643d88791d1d3c1e4df8ca50ebd288607b8f0693c701f4255812f13c627de51082a313ee2a02785c87b02aa279a4f7ca51177628ea4f3c1b11b5e23724f1c07d025e286c4f78a51040208140ea81d302aa054c3128b1b163a278c4f389e1155a001c13c83aa9e13122c2558e6e9e0f074409780c514322f145044f05864614cc1934f0384ee09d46f24ee78b961852551c8631dce2e0473489f993f22a8a3dfc7cb0f7d3c062e486149dff161430a4efd829e07160e28bd29df721a477cc1351dd72dfc774cb4714413b9e4318b7713de2ee4770c943128e240447f8edb90f621f45574e81818e3a0261ec6fd18793b463b787710fad3a7e3af87610dee304211bce8d00b608da74dc14d01ca04440a54aaf955e0eaa746c237047a19c40ce4e558dce1d3a727c2df09d60da2713c285075a37d41b4804d01a2003a3dfc7bf0ee533c603e8d9293fb0c2c18782c9059a09141248e2093eb17d42d2861693e710b42914875885a3a2a424cde102711f4621c8e548f9b131c26a8733846e2f5229ec4b30e11149e01080ec88bf096c1f0445d823a079c27e823c88af3a345ed43799d8a309c25784ef0a790b562a08edb0a7d04ee22f83ad08b9026e4f982d506f221d4424809a815b27e4521409b97d6026c71389f31d6e0b541bc88750f4220a44f982d50f9a389c5e987d117a20de404d8627015a32945f4863f0da6018c6788021027602c43b08037009e0144387845717ce1f6c399876f0eea1e245ee85270a7a0c8423e835f05f1149e208862f0c52122c1e683191cc612bc29383e31c9e0d9c5ea8bdb09ce3a445e189fd1d35))) (q (q (ReplayFast.packedGroup 6 0x2f622d9c5b317bd1f265eb87c917cd1f4e3e98be6858b0b145eb425b97ae096c5ec425d97b209745eb426184c22f5a221cbd708862f7221bcbdd086e2f5a613cbd7184e2f7260acbe7182a2f5a638cbd319862f42228cbe717ae11445ee47c597ca1f145eb4c6b98d62f92447cbdf18ea2f923dccbd70f722f92348cbe517d62f446388bd68bf317e45f0418d831a2f4a0c7c18f17a5023e5ef808f17a1024e5ef809317a502465e9809117ad022e5e9808b17a1079e0f38bd483d307a45ea435586aa2f6a116c22d17a904365ed810d17a1044e5ed811317a1045608a8bd0821f043c5e84127824e2f6a090c12117b5042e5e8810b17a904765ed811d17a9048e5ed812317a904960928bd4823f047c5ea411797aa2f6c08b8bd08d1f2f9c4478be88d172f7c3478bd28a2f2f9c3488bd2897b2f4c3458be285f7145c17d84bc8e632f8c3988bea8b0b16145ef45c98b922f822c4c58917bd046e5ed811b17a1347e68f8bea909b2f944268bda82532f6c0948bd482332f4408c8bd490972fac5ed884b17c90d4e1a98bda85830b045eb413f827e2f4215fc2bf17ad0df65ed8bd706fa2f421c8cbd917a20e445f2438797b22f741c38bd699632f647428bda90df21bc5f2437f97b62f941bf8bd6872f2f945eb839717a121c64388be4870b2f6c5f2838517a10e4e5ee8bd107262f5a1c5cbd917ca0e2c5eb45358a6a2f72299c53317b917362e68be08b8f171c5f047378e6e2faa392c72517c517ee2fd8be08beb17d45f045f78bee2f825fbcbdf17ee2f82641cbeb17ce320c5f14c8597ce32145f54caf97c632c45f3475f8ebe2f8a0dfc1bf17a51a565ef869517c506de0db8bd28b5b16b45ef41c183822f4a341cbd30d062f7a342cbd30d0a2f9a33fcbe30cfe2f4a33dcbe30cf62f7a608cbdf18222f8a2d8c5b117bd16a62d48bde8d2f2f9c5f1869717a51a365f3868d17bd169e2d38bde8d0f2f8c3438bde8d272f7c5f1869317cd1a763a381a10b261a7234fc1a10e8e233c34f469b8e8e164c467869a91d723ac5f348e591ca2f9a18bc31717b10c7618e8bd881bb2f6406e8bd0827b04f45e846f997d21be45f14987930e2faa4c2c98517d51d5e3ab8be291e723cc5f3452b8a562f724a5c94b17d11d663ac8be28a6314c45ee48f591ea2f9a4c4c98917d521b64368be4935b2f944d68bea935f2f9c5f189af17d526ee5f38be913762f8a4d4cbeb17c626a45f449c797ce2f944e38bdc938b2f945f389c517c526e65f28be713722fa24d2cbeb17ce26945f449bd97ce2fa44de8bdc93572f745f589ab17d1269e5f28beb134e2fa24e0cbe517d227045ee49b597ca2fac4da8bdc93672f945f589b317c526fe5f28be3137e2fa24e1cbdd17d2270c5f149cb97ba2f8c4e58be4936f2f745f189b717d521ce4398be497ff233c5ff489d9256233c44e46a1919e164c0d086a093ab233c495885f0a2e1d1c4ea47d58b26233c42f87d484df0bec13740f385f604b42ec80f281db176409680ec98ff2f6c63f8bd087470bec14b812d10be145c1d140ef85f6176409680ee919b32bc5e848c992c623323ecc59310be0a5c3ec45918b26164242ec8cf12c62322195c32b10be258c42e485797d6215c5ed48a39256228a134c29705f609a2450c8cf114132565f48beb192a2f8a1b4c36917b51eee5f387bb17bd2fce2ec8bf2993b2f9c64e8bea924f24ac49349219256258c49049239256258c491492992c624a24d1c9a317d5328e5f38beb19462f8a64fcbeb17b6327c5f144bf9256145c25f41ef840e07ba0b2c1a102c932465f48beb19222f6a649cbdb17d2324c5f542ed85da2f6a17bc2fb05ed0bce19582fb05e50b9e1738bd89b9337245ec436186c22f6a1afc35f17b50d261a48bda86970d2c5ed42e985d22f62170cbd905c22f6a175c2eb17b50bbe1778bda85cb0b945ec42f186560bec17842f586560bec17a42f986560be24afc95f17d125664ac8be892af255c5f4436586ca2f6a159c2b317ad0d661ac8bda86b70d6c5ed435786ae2f6a15ac2b517ad0a9e1538bd685530aa45eb42b185622f5a143cbdb050e2f5a149c29705250abe1578bd6869b0d345ed428d851a2f6a1a7c34f17b50a56195829485170a2c5ed429186560a5c14842ad855a2f5a28ac32b040e258c28a428f852e0cac14748cb919e232a0cfc207033d066e0d08207033506760d0819c82d306840b444c392560bec2614c8f97d6323c5ed44c19256145c17d84c088b7233c14b81a108b5116646782970a2e1162259cbe909662f62257cbd9095e2f7216fcbdb05be2f62258cbe909622f7264bcbeb17d2325c5ed491f923e2faa48cc91917d107ae0f58bd489eb2f7427a8bea8a5314a45ee44ff97d613fc5ed450f8a2e258c103850e86bb0d745ed44ef97ba13bc5f5436386c62f6a1a8c35117b513ae5ed84eb17b913c65ee84f117b51446195820712c6145c288423384662f524c5c98b17d508be1178bd4845708ac5ea4235846a2f52296c52d17b9144e195820712c6145c289450d8656145c4b1850c8a170cac28b82070a1514265f58bd50a122f6a281c50317a914065f5850117a913f65ea84fd17b513ee5ee8bd509f62faa27ccbdd09f22faa27bcbdd17aa13dc5ed44f397ba13cc5ea44ed97ba13b45ea4cad97c62fac5e88cad17b515ae2b58be08abf) (ReplayFast.packedGroup 6 0x2aac6404edd846e3b4611f8ecf8d9207c2764c3ad075e0da4752850f022d3b1e4ac89610d8224a2762c6b71a553ae626684d309b23a4a553cbad154e0eaa6e2cadb183f34243a84beb8c2e18643368c8697d31ba468a4be7983e08125f1cf2711b91a3624589588d031a04346862c8fbf210c4cc47dd8fbe1db43ee4bdb9d6215042758c2690a7214c5ed499993322faa5eecf2517b92f4e5e98f2317c52f5e6e28be293432fac5eb8be913422f9a75bcbe91e3e2faa5efcbe317ce3c745ef4eb597a62fa45ef8f1b17c539ce5f48f1917c52f865f08f1717d536965f38f1317c52f665f48beb17ce36945ee496392c63c425eacbe71e1e2f7215ccbd905722f5a142cbd317ae2f6c1428bd497cb2f945f18f0717d139865ec8f0517b9311e7738be093cb2f946238bde8f7f2f7c3df8bd68343068475c45d997ba17647304297852e27926f3cbdd17b2379c5f34593852e164c739409b97ca2f6404d8be29d432f947508be29ad32f946b48bda9d5f2f4c7578be69cb32f9c5ea8e5917b931365f28bdd189a2f8a050cbdf01422f5a72fcbdd17ae2fa472f8bd49b1b3bfc5ef4c7b98f62f824facbdf13ea2f82422c84517c9149e5f28d8d17ad04b609685d90a4d210e5f5884317c9071e0e38bd2933b2fac5f18be5133a2f52746c1a11d1a2f5211bc1a1046e2f52711ce2317a9117e5eb845f17b138b67168bd49c9f2f6c5ee8e4f17b1115e22b8bd89c4f2f5c5ed8e2717b1211e5f28bdb17ae211c5ec4e6397ba398c5ec437997ba2fac5eb837917b13a9e5ec8bdd17aa3b745eb4c1b97ca2f6460d8bd697a32f845e88ecf17b1360e5ec8bdb0bb2360a74fcbd917ba3b145f54e7797aa2f8c73b8bea9d372f945ec8ea717ad0ca65f28bd906522f6a742cbd51d922f6a22ecbdb08ba2f5216acbd917ba0b545ea4e5397ba2f547298bd69cbb2f745ea8e5d17ad391e5ef8e4717a539465ee8be91ca22f5273fcbd517c23a6c5e847d197a61f445ee4e7b97a639fc5eb4e4d97b22f745f58ec717a530f65f18e7b17a9233e7808be08e8f2f8461e8be28a7b1d1c2ec853d17b1217e42f88cf052e3b42725c2970b26068475b4e3f852e164c0968eb49c772f845f18e9f17bd366e6cd8bd89c0f2f9c5e98e0717d137d65ec8bdb1bea2f5a717cbd717ce2fa47178bd89c2f2f9c5f48e3f17b1384e5ec8e3b17c9333e5f28ccf17cd37b65f28bd71bda2f62707cbeb17b6385c5ea4bfb97f62f82696cbd11a5a2f5a669cbd119a62f4a701cbe917ae2f9c7018bd29b972f9c5f58be91b962f5a6c4cd8917c137fe5f08bdf1bfe2f9a700cbe517ae38045f04e0d97a22f5c7268bd4994332845f34dc397d6233c5e98dc317a9321e2c98c869bbf377c5f04d9997ca36645ed47cf97ae1f3c5f3431f97a60c7c5e84dfd8342384a6eccbd71c1e2f42051cbd317b62f5c5e880a317a9336e5eb8bdb17a238345ea414397a22f6c0a18bd492572f446fe8bd4840f2f9c103892b19b62f4a6e0cbe71b822f526e9cbe717d2374c5ec4db997ba36e45e84dad97c2392c5f445718bb2164c2b8411197a204445ea4cd197ca33445f34d9d97d62f945e88dd917b1346e5e982071a3535c65f28d7117d5304e5ef8c1317c933665ea8bd319b22f726c7cbe517b22f6c6c78bd69b032f746ce8bea98932fac6248bda9adb35b45e94cdd925636b45f34cb999722f9a65dcbdb19762f42661cbd119ba2f5242cc85917b5326e5f38c9b17d1213e4278bea90a32f6c4288bea984330845f2483f907e2f9241ecbeb107a2f9248ec91d17d5246e48d8bea922b24545f44917922e2fa24c9c99317d5243e5f4890f17d523164628bea931f263c5f5499193222faa463c8c717d522fe5f588bf17cd225644a8be891c323845f348df91be2f9a471c8e317cd225e44b8be8911b2f9c4468be8929f253c5f4494d929a2fa24a4c94917d108961128bd4845308a45ea4227844e2f521b3c36717b5230e5f388c317d5064e0c98bd491232f9c4488be8913322645f4489391262f9a0f6c20703d924964958963124905860b08bd282c7058c5e9415f82be2f4a0c8c19117a530065e98bd5119e30020c3cbd3030e2f520d9c1b317a506265e9818917a910f65eb843d17a5161e2c38bde918323045f3491197d624445f4485b97b6216c5f5450597ce2fac5ed8be30a0a2fa24cac99517d5265e4cb8bea92272fac4898be88a0f2fac2838bd491e323c45f348e991d22f9a21ccbdd08722f4a227cbd317ba113c5eb443f97ce10fc5eb444197ce11045e9444b97ce112c5eb444597a611145ee444997a611245eb444d97ce11345e9445597ce2f5c22a8bd2837306e45e9444797ce111c5ee443b97ce10ec5ee41b5836a2f4a0dec1bd17a5114e5f38bd308a62f72639cc7317c1239e4738be691db23b45f347c797ce1f1c5ef42c385862f5a3e5cbdf0f962f5a3decbe70f7a2f5a47bc8f717cd23be4778be68f832f943e08be68f872f943e18bde989f313c5f24c7998f22f923dacbe50f6a2f9a3dbcbe50f6e2f7a25dcbe909762f6225acbd9096a2f7225bcbe9096e2f724a8c95117d125564aa8be88a5f14bc5ee45af8b5e2f7a2d5c5ab17bd1a665ef8be70d322f4a63acd8117c9099e1338bd884bf2f6412f8bd685770aec5eb42bd857a2f5a132c26517b10aae1558bd6862b0c545ec426384c6)) (q (ReplayFast.packedGroup 6 0x1c3c4bf49498f1209b215ec32104b61bac3698527057a0ecc4a4891712bd0af6635888f057a0aec2938fcf0dd61b4c7f6896112be269c43687ff122a135c7f780f501fe2fac30b861903261634387862d0ea22d2456f8add0a4610bc0e1864503953fbe09a8fef143e2df456c848f0a413fd609286189fdb3f3c7f6887704be096c63582bb057a22845ff8643026a287c5be8ba311ba10bc0e64fed8dd63f3c07f8c6b1fda131c26b89a70e863fce75b85269fdb097c12d88a117fe190c44782bb057a3fc40c481c892930c8412f86eb1fda25244228527100a1ba42e44ff1885e01fc7454fef826a287c5be8ad91686148429183b7082e0eac5568b39163a303c38a87509fdb1b4c4ae89170a4d3f3e36986eb138212e44b08fed06420c9401582971f9d3fb636986eb097227044ae89611f9e3f6c00580cb052e39ba7e7c6d31fda1bac4e084b91f9e25727f6c6eb138212e47f5c321057615027f4c6c50c2d3f9e190836704b63f8e2758fe29fcb186c30b86c50bad3f8e27883b29fc3309c29c4fdf89f23aea7eecea51d7611f417b4fdb9002121417c4fd99b920c927e0cc271f820eca7ebc2df062e309c1624fd591522aba7e9cecf0e653a060268e809fa3031c1b34fcf9002149a7e6cc270a813f2e61384f10a713f264b189290d9618727e3c62911413f1607082e1064936160748d84852f1e3414b4e0b9c16060a7e1cd8f06493f062788da90f4237d402a87a3081d3efe027840e9f7b020403e869903953eee40c886690eb020443a4fb98a120dc27dbc7ad05253ed603e8fb382723ec677588689f5f32347d6c6c112b13eae6e487ba9f53256448787ba9f4f2ce45354ca9906632a2552c3ab154a222a7d2c1af054605b413880609f4710ac6ae4fa1903e1df44a34f9f89461bac3a98b4915be2b747604f9d90ee2372668c9ad19a13e6e04181af03620a9446d88dd07ee19840aa824918863a547ccc7110e993e5e2c486169f2b0be41904f93906621a27c8cd1f0c353e3e47f89429f1b1d0c30d4f8b8dd23e266e68bf09f0f36b44ab4f858b923e0e3a186189f03135c2904f7f9032206c0734f7d81060a944348a7d17422de27bdcb4316f72df45bd88689ef33d3c7a58f778b923dd62c787729ee70c3c7b8ca8f177636fa7b7cb3f1ed32eec5474f5985963c0a7a8c9b918952bf63948bd295f719c46524a23831608ea2b7cd5713e50b0e764886d15f6018c2b787b91d92269c4df82c3111e149c03f84490b923d443a88b4916862b7c5be8a2315fa04d407a8beb0c2e16342ba8dad0b2e3d562a185f49ea30eb438787190c2618640948059023e0a54007826105892bee2b782c31d9226fc44785270272287c50e8b7d17422d0c57d87510b3e1c3c7a3c57519c317243094a93943e33843a8456f8f720b0c76489bf134e26e41da888f0f8a149c7ac856f1ed23d0426b8f551d1610447b7456f9eb20ed4031807f08923dbc7a88f4716fa2a4c50f813501ea15bc12182ab1d4a0b1c24f83048adf0ed47a88b7d143e04d407a8f4700fe11240318f59058a0a1c5f585d50add3dbe1d6825b06423d041628803052a015c02f86169a671d44699833e9d5b018c75680a89edb2b7c51181349ed727e45e74f699bde3d427b3c4c709aa3d963a18e349ec7222c46c4f61989620f42934f5f8e023d766398c4a9eb7225c7634f59876a122c25d8f510dd22df43a98a1f15fa2cfc5a48135027237a47908bbb15be01d45288add040a0804290846d041a02e42698d750c4234aa2b7c449001e057c1f088990ade3d5e07780349e83096c7a04f4789ae3d445be8a1f026a04e407c8e7913c22dc45558b1b1e8e2b6c5a38b450ea21d4c38a87110dc218927aac3b500c60af47a981391d16287c2178b7d1cf63d4417483209ea7122c77a4f5195b22d0c3a887530e2a1c443708625163a2ce45568f47099a134c1d54f478a46148420b848d07553cf607a8e1485870b0c764cc4b173f1f1442242c390da3b2463889b9085e26fc79e89a71eaa148c56d8b47168a2b5c5d08b9f00c63a740a78d2d0a4e0af416188dd10ee0f842458be90b9e3d42764cf3d1e6e3ce42938f47137e269c4368ec90da63d546898f529eab131c26b84d9022e3aea764cf391e6e257c40087ff1d92135c7a88b4915be2b747a9c5230a421044162849f04b53d463a88f4f8e1e1c6408c86189e8f25643fc8c4a9e7b0eb479e87b9056a3d1c6374f3d856a3cf27a6c14f07c13d2e38c81191e853d26315866517e53cf61d68f3d0f723d1e14a805702953d162e486169e871c3c30d4f3f8da61d3279ecf3d137e149c155886d1e7e2d2456f8add0a42122c24f8f419b920c8279fc7530ea21ba4387811b0b92186279ec9a709b23cee08b814a9e730f4c1ee82c49e6f0f341ea82c49e6b096c1904d0b9a161d42799c99112ad2fa64dc89bf085e2fa2798c70f1c693cbe0718c7e9e4b0b8406e8caa9e470a2416287a11a5a04341708ea49e3f39bc60280e31a5a003c14382c49e3b37243df4f1b98963c663e18d689e2f37244f24f138b12186a5a7c76b16d22e4c5a74f11937e312a787c8a713012d865be8b610f3d375e0038dd717052c3659f8b4317762df45868b7b1e013c1e2ba859e9e0b05b40304f01901221843f685e69dff1fdc5bb8bbb16c52c3e5be8b0e9dcf2e7c5d08bc89903) (ReplayFast.packedGroup 6 0xddc6024f1580323c526fec6771bf9445627b8e14a227185c30c873f0b21444618f80df19a5288e3a08a22a21f1b1c493510d9d62150427687d0a217048c00751098b8e249a883c6eb215544160c4823ea20713dc0948ebaa203047c00750ff9ede0c2a87ece810c2d24be497897ca1f7172c30b48d790fa235a87cc6bd0c5943de8668e730df22f4a87ac273054543ce86687470cfe1cac3b050f18e5a231480a50eda13630e286ac55d0c5935c66b890d49d7b131475e81ae96a70134095800b01552c7637485450a8e15243a587130e2e189458e8b3916a629ac3b582cd0b761fb4185830919120d0c25290eca047124c81150ef9d76034417b50ed84ea095a875c245054943a60b987170445439e86890e3096e3602872c17d044542fe85f84b709623604613853ea1c73ac429f84b10fa143860b68222a1bf113c2a050dd922230a286dc5b50bcd277e00389df175d43660e890b8a1af12dc25883b2a1ab184c869c7370c5943462a08eb1088a3602867ce8f11b543363b1875f14c31c945e94a518b0a067a521cee50e9a074c0e88b3f16922eec56f8a5114c2290c1028223034642e2865cc110b6543263b1875f218f1c9c60850c580ee091c5474ee58402088452d8a4e9787151c1b78ee50bd52aae273874d15562cf44538837178a2f0a861ceb10a7e0f3426183b108b543060a88204a17f150475884431b0142f62a0853f08ea14541d684c2a177199c2c850b9835e06c40b8816f02a6054461650b78a8a168285ac943128e23fc47e8f0d11b62e9c56f8a43098a06bc0b88ee0a167213484450b18e9a229c79450af9e0e185a856c8ab11b541de2a081c307ae05aa5e1cbc313013cb65a880e501be31fc5dcccd302952d460a68149021a334a5a2c11b20ed2aae38c86eb0e9a2cfc5a28bbb168e2ee45d28947128621e443d88ff11fa3a3c3b58b5116e22aac796841d11b5406e38c901a93c710c426289e2a157407409c50a9839a070c79b866b050e067a853c4f109d61f441d984b70a8142963af876321471c9c5e94b0397562c0a850c47705ed427e040909d8272426e6a88c32a133048400750978c521a6a84ac6e721271d3c848cd5102693dae16688fd106a25fc7b58344a11f229c46d508d84ee3882845c27704e63882844c6171d4a38542c484f10525421e60885a70e4a184a842c6e70ea5420e2ba8616a10313e41b44ae796e22b9a83fce6913f941de30b8ebb1d4a172c83b507d9be2156280fc0fb203e171283dc07d027141e63368590a0ef13ac17b50298e5240a2838c14b20e2053283ac08f19d2044400780dd029141ce706906120e3038c0885063a0da334c0a59063029941be071800ea0db03740878148a0d72c7431250698e62186a833c3fb08b60ebc28a506581ba418e0718115001d41860a5814901ba34b282fc171035d417676d8946a0b70b543e884af09da3ac282ccd290a6d415e16f8324a08f41143e884af208d415607a8eba9e5b3cb424b84a907553e9e44d81250c3528ae7d38a2aa0a72e8c46d505181ea185a827cc270512393a826c2d51bce32d2825c781054941268228bd51bce411e2758eb0a08b150429f84f11cc5410e27b853ea083307450d4a4b83ca0b745258b39151140fe73e8d1b207b19dc47c503b80fa04ba81ccb13152f2b7c54b5037861640d67b48a1aa067111c6c0503184922a3a817c00b0ae540b613b82a2951f2a3c1874a99978a2a647accf59068940ae394875ea0531cbc31650278e4a1d7a812c49520470b241855021848a39aa556caad0755407e4f48b0aa03b35443a9501b9bc230e27dec0631f79406638c9012a02f18ac3329015985238d42408926a02703fc6c9501182a60554444500f804203c2547c2a5151e2eec53d500d88320a8a805c1150b2135e65d58d7893af2eac4eb50098b6a1b426c8c5c50c4a3644582500797522892802cef116913d661a382cd1eb1400e73e816b0047072c0118e7ca003047c30c4fff8d2e1d8a7fec7250c5934a62768ffc95970eac6948aca9ffb13cc1d94fef84920a9244fc74b035e1c3c38c889e9f9f1c6427380ff044139e647886890df224644ad4c0f933622446c042f3900212141794a7d974229f215ec6e9057921d63b887da857b1bac15e8fcf0da621d44478c750f86279471888010ffa0ba44018c4b0bf617d44d380e90632168c2d6855d0b5e135c745800f12be185c03e88a117fe01541e981c890eb1bac15e8fcf0da6303c73c8fef1372269c2fa84d7100621d42934e7988ee0c6473c85f69fdf25747ed80cb1d7d303e37582bd0da6303c23b83190bf639e640180d905f1303e3c38c0f01d2032c2b98fdb0c9a257a607c5fb1cde200c06c80330a4e3f6c14b895e963711dc17c478f8f1e15ca54fce0513c9287e5be8a9e857b3fbc44782bd0dd63fbc2458fcf1836269c26b852115b22b6c5be8b47143e2d143a88715181e2c6c4f0cb7113c204d409c80f91cf13fbe3758fef1ff7269c7fccd1f18953fbe15e86e909163f3c26b852115b22df450f8fef18ea3fde04081389fdf135c43a87c3129627927f6c5c91009252e6ca88450b92252c40242bd9f9e1b4c1908325048600ac37582bd052e25844af89b9134e23ec21684d70a462b4c56b8ad9178a2e845be8bc314fa287c43682a5053e02044f287ff026a2b7607a833b0c32)))) (q (q (q (ReplayFast.packedGroup 6 0x45e667f86251ae628dc07b81d1026a286452d8221043a13940c1517791821cf46145175901645ce41688669d47049c751517193620de28b7c9c90d1245aa8b6c7250b8e18528b5c763224e1d828b4cd3d0aee2b228b3c149029a18248b2c115021e17e48b1c027001d45860a4814d022a043c8afcce9001d45763238572a2b705240a6810f1a59456607f915790d245567758136a2a71cac30287250c5a19042fa513583a6137c24b913514ae07ea8a5c6010b0a17d4016855f0aba452c31651518b661e843c387d6a29f075438d88ff03fa2b1652c8ac4a29b1a4c4e4875aa1ab1cac30290d49633218c58c8b78a2971eac2c48773001e1fe406486d0a2931fec3df51478ff61eea8a2c151025e4104102514393921a243b0513f848600bc1528411039944e689f91392282184c2c287470bf617d4063802d001d450689c85c70c0630445fe85b2a273016402a9138a27f1cac303913d8e4a1d1c316913b8aba17d289cc6130b8e172460885b30f0e15746cdc7731b3618b289bc4df2269432e86585890b0e16143a39137019a171c2e485ef001e3044316877300521e1432951378e8e186486ac5f50e4a4352865c61b0c2e1c942f790caa26b074c899c49712022aca898c7c90f7a1dca897c8a911b544b659c8cff188a093c6b9512b841206a2894c5fb0c32449e3958746a24b1d1c891c62d0ad23afa890d11d0c3618642c485850b96003c3a3911f8ac23afa88ec72b0e4a1d1c31690f18aba3afa835c7071f9718fc2d94ea3850e3f5c7524e578c2e380e2e385ef0d0616ca6e5c0e101d2003a3c7c0330f1d1a0e34586830c59368e6d185f90bf615842af855d0e0e1af4360861300b2161c007877301a23fb26d1c5c70b92180c3038b630e0e18b475f86830abe2ff43b980551b371e8c33c4d838b921efa5b1c55d0d1616ca146cebb1c2a0a2c1468e6316c639ba61dc5f90bf618642ae8be98d7a1c1a5a2c11500a2014c7a28b44978b04542c48bbb8c2e2eb62e487ba9757051c674808f001e172c2fc85a50c2d2e8629f8de71d612e4e30d861900a6163402e85c70392058c3164b91824e3aec02f861a970f206c5c2c13916fb3ba45bf886a96e312d46cd4b6b9c2a0b7c6fa8c27096a14da5b3c5c91fda265430c4b65886221ac5c08b7f16b702b47548b5a96c70b7c7e28dc90ee6099c132800f0766049c1458eba96bf10c41528a8116bb29047748b5b9a1206bc61d813696b301346c14b5797d227025aac6851c052d363e48dca969710bc7514b478ee243c2568c37b1f9528b65688a2c94db2b445364a8b95a22a2a51bcad1146d2ce659c906a966f2ce459b4b0996722c22579cb3915e52ba659c8ae8942f2ce450b4a079672281a51acb3914692cbe5b88b6a960f2dc45834af196e22bc2534cb7114d12a1e5b88a8694e72dc45394b2d9726395a55ccb9315710eae5c983aa96572e4c6d14b2997262e42593cb93170d2b965c98ae494cf2e4c5334b17975a2c5a55bcbad156d001e5d6800695db2eb45c24ae3975a2b8a532cbad14c92b265d58ac895bf2eac5764a6f975629ba517cbab145d11ce56f847287f32b7c1fc4a5995be2962331cb470cc503165a380c496232d1c5884a57968e295a591cb7d164528265be8a0880972df4025479f97421e7a58ccba116312aee5d08aba941f2e8450749f1974227c24edcba113b52c965dd8b248f072eec3c146bb97761aea31ecbbb0c792ad65dd8ab493ff2eec4ff401f9776007a590cbc516412b0e5e28ac295832f145604aa9978a2aa2506cbc5141927ee5e289fa93db2f144f647f796ca1fda592cb630fed2c8e5b387f68f3f2d7c3cf4b2196ba1e7a3c1cb570f052c7e5ad878296332d643c1476b96aa1daa58bcb4d0ed52b265a5876a8d772cac35d4ac7965a1aea562cb2f0d752b0e59486ba8cc72c9c3314ac1964a198a31ecb210c792aee591863c8c4b2c7c3124ab99632189255bcb170c4911ce5648472956b2b0c2394ab3958e11ca558cac508e52aa6560847287f32aec1fc4a1195720fe2507cab707f1283655a83f887972acc1e54a0b95620f2a1d5caa90755031650880c49413283c0624a01941a03124ffca0b018927ee50480c48097280402549f193fe012a4f6c9fb0095007e4f6801e93b727c400f400793b6001a7e6c38b09760ebc16189c11f99446e14a82c4a2330c7c06e8cd320e12b7619b8adc9b0700346c14bc3903e2f0a4d0c9a513413a762178e9c9fcf0dec7f34e039b5a380a6e5c9a51b952f664d28bd8a22f26944ab4ea380fe3a8a878c62b21e114164d285049e6726944ae4987930e3cca713c3731c4d429e85390e2a03f02f480f5075a0ea41c2827c373209d405e33490169cf326ec73c4c9b8946326a7b3c4d71ecd330e38c8cc28d1b128c3464f4186e63d027d7c88d1f5d3f2e1d88fca9e470df47914cbb89ae32ea744c0ff1d1131f626d8c7c99330efc64c50e7885a237285fc9c321ed41ce4d590e6a0c326ac85f4bdb86f62f6a824c38920e5411e1c49060a08b0dd48234f6186ea4122792c37520893ad64d38f6086f30e1c1bc4cb3937632ca281c9c31d690a1628182849d4f0e1c7534e0f8252383a727c3751c9d320e4d78c82992b26a464a45cd8df61732194ccb1065131be1bf8c6e8d23269c3484e2f86ee3c92225c44b1c5d328e4d78ca2980b) (ReplayFast.packedGroup 6 0x496e217925913d201b475e525982a201e40d8525790f61bc44a35255938e48f691e8c4aa4a7222c2ad924d95d22e2a8c3c6eb0956080410281d5189f07446454b4592ae2aae8e785f48d47493435191a9006e039c06f80e523162ee4555884d168a052a555c83924661c642738aab1382312c414883f108a149c3ba87870f0a313c21892510da636b43a6865516922cf454189f9015a33cc15182a5036225fc13b824702aa461c0808f58a4a3255c2fa89610d96493e23d89289557139c38c86eb09562aac3a6880f10422cfc59e8c1d19e60814100815102aa07444f48e91106e1daa926c6a301ce20e438c84d92497127c68c8750a4932b6c6848c32a48f1f94185524589b21c6491c5243885249060a981b0a46f26044bf8e91115624040aa92371c7148fe7a8923d9842333a91dc36b1d7d48e6375874f1692351465b46a38d46052291bc429036148561d6850e8d471a8c90a52358856148a915ce05199d290e3c385728d471a8c52189c11896182442287870bf1290e3519233021e48b48c580110236045407a88392456290a919c9c71b37366c6254a4389ce1c643a68b491c52088c0b784ab233210a4521522b8da62fec0a646a3a4561a8c918cf511b371f0442246a3823620e4273918b021e1c6491680f5085e148c5698adb14b63424111874d02da1b4c75f85fb1c0a15a42b585c70c0e180c3518d9aa457046c41c918b0022043c07a84a11dbe2b545698adb1ed2296c6988d091c9248b427387191ed643a4915874d03be0b2c91186e319fe0d1441088371cb548be2158d0aa45b334c0a6522b844643a40b7874d1ae61b8c36b8cfea4470b2c18548399072488c914c0e52352023c913d18b02954826192832307aa09b25e8c247061d263690488da907320e44c680e70bf62f4470285cb244e462c08d80331635489e4c6920ea44b1cd43af498da44603944c681112352347c3a1861b00a639fa4c6d22323e646a401b849f01ca334468f8c4b1366269c375898d0b92149c2168ec115aa2b5c56d8c1d14fa267c684820111b623743a681d503a2074c43d87171db633fc1fa8d7300f60a8a911c83922c717ec75f814901a6458c0a652218b06487e5798b96a43b0974191521b8ab6061451b8aea8b9f27940a6808f19d216bc00785cf0bf1486626584d1242f376c5cc88bca42313544f948399072039c9089215821e462c08d9213829a458c0128ddf16370c8c58d8e6ea42320e4907c0e702912dbe08c8f82907320e45b752059a8a14925d5c42f085a31c473f4b6f9a3e04647c185f1029120e641c92051a3e2eac4f2918b0ac2377a41cd1f31a3e312c4d98cd1134e4814369814901ea462c08a811b002213548fe8ad515a62b5c56d8ceb1a62267c684874d0e1e1c4c38b88390a4e17246ef86130c8e321c3158706907312842168c6911b623747ac887b0fd62dbc67f47eb8f2620e440787eb12854836669808b021e482e2e58beaa413020c0d782a307e609dc45e5207829a05240868d2ca40b1b4c8f980e5235217c44c65203989620f44f2498d9a3e462c62586190c2e26cc387898d00be1d3475d9201969247fe6a291fd893e3b7a8fdc1c5088a05aa8fcc7470e5a47de33f8760a3eb2b9c71c51f3936a3fe28f8c81b10cd47be39691ed8e4e18b28f5c9b7214947a60408fb2a3cf2c2454451e5897225828f1c4eb08ad47867928bdb086e398a8efd0a50ebe1d8c39686410d41477603f85a0a3b71d8c3af86c50d11476602b8055081d475e86b88c3135632e45ec4fbf80a23efa8eac07f00fa1efa8b1c04d22c5474e03185a1011d27d64fa90caa3a301fc7d951cf8d1e22342b951cd8e02171c2e48b5ea39716146c686650b6547266138536818b040416581d1018a2a841a147f7a2b22e5c62288bd10160b3446d899f0fed4566418882d18892d7603e8b5d01fe456438b8d92a38f244c4ae51c5935613e46d490d70a71470e37286d90c494706454912f1dce25e28dfc29f11ba1d341228c429fab2374469841d1fa946f62af85f4a3770a1c227809123731e2416251b79c8e03344fa51b5824e024c8d9c5891cad46c603e909ca35f002400680eaa35b3dec3a851ab801200340758115011a052a8d4c0e501be003a505c127050e3aea223c8c10e7a26f471a91770c2636044a68667088e23e2442cb3917162ab4442824502a6109450591a794fe0a928d2c865234727f48d0ca971701467e25b84b10766230c5ea89bd21a6213c8cd8cb9111a1a1428b8957233b244431650d389622f5425b8d8117b21a14869519b90aa213c3b948bb96722e5c45d51998e9a2d2471491978442088c0e881d3232b05c46165193935612dc258895113320eca571cae315dd4646031814ca31f0d1c151918d94fa2a7258cc81704922c628c5c115021e003a8c4cf7b0e9d461e61a89e9188a240c3124b658bf6171c88e8c110eb52d7e344875b0e561cc4316868f12c7255c4b0847b12c52d765b2843116be1dec5ae8b7f150221a415187e30f2e461641d8b2d16d9434e25884b70766230c22989bd17b2145c8698e34a2b303fc03e8b6508622d7c6c9813722b21f8c6aa877b0e2628744188cf9188a06c431a8b38a3071c643a74b5f80fa2d7a8c0c6370ab545062fd85cb18e644740509141224145fe6c18612a2fb43c46d6917b9b1218b2878c70321e1)) (q (ReplayFast.packedGroup 6 0x4ac63ca8582a55f001c53852ad95d24602953c2df09110ae615c8c6e9e8b149c2d085431bbd3a8e2ba8f4496cf173c5b391f318662d247548ff7254e173c5b391f318662d2475492ad18de21b415c8dcb1d463c8404842b98a4e37246f6852b05714ab62e78b6721da47ca953cb6723e6173c87692a713823662953c5cf254e4aae0409106a54f173c5b391f321da30cc5a48ea918de149c43692a7026a03d42e492a9a35e2faa953cc3316923aa409a80f50b92381430c86170cda4a7635e87449ff71b4c2fa4b678b9e2d9c7fd8c331692351426c8d1913e6122c6c285cf18662d24754852721da3f14007828706524a4e07a81349ff730cc5a48d4509b234642918499091a105c9498e3896cf173c7fd884b1896269c94e92a3181a2d0c5a08e1d133e4a9c29392a51b92372c505812716cd4a9e040842d1d8227cc2cf88db093a19743cc9218a54b149c6f68dc9191e096c19152a395b64a866848c0ca53f1e445f6529d89424a5694a85210a4a132c26884231c722ab494987530ea21b5c94dc6e30e2e2ce2949cb4916863aa470e8de925254a663a992978da6381294acad715b22b6c6fb8d4f1a1237a43a987510dae1b8c38b8cff252704e403a8d7301ee04d27fdc0ff1ff64a4c15e9091a1221d4a949c4a125173b7c943cad91a9e30e268ccc3309b23462942c5cb0c314a0632e88bc9073318c56c45cf8b9e20e48b3524792fe491c4c052559a1a14928b3ce7f011e33a48d48111029144ce30b8cc18b9227925d5c6d31d7d20e62e78cc1107227145d587470cfa1cbc3b04bab8ec61d7c3948688907333048b385cf22224a2c73f806310722eac8998117029246a4943849f006e149456b8cf914fa267c0d782a311b644bc1f988a7241f06141418a73146544ce41c84d70b9e2eac8888e7f00c6148c74e8ad515ae3da467c8a7d133e06bc94080df2352127c92181551a5a00dc46d82a511ba44bc45588a7049206144fe8a3115da2c5c407888a998344cc66092550b9e330408b9285241d4a4632f859ea50b173c8999111093e4a14215852515b634243a986eb24614a3e4e3904c99833304945c0e725014a261d684be998344cc91991330b9e444441c84d7250a10ac2918d9b15aa2b4c56b8adb137233ac6988cf91a12128404181b1035e1bac7cc925902a605543a68715167233fc5c58cc112d6240455681751cd209cc6b980bb06814a1663591338b9e4a2473f9133022e13dc0a480df01ce46a4028804f1d760d9c3998c2124fb120c17b51338b9e49f407388390b9e44449448e7f00c649f474080df1a5a46a401b8053251610c4422883f0eea4a1459f8b491682342460e8f69150602b44cf82a324b206bc92181b111ba44bc947827302aa06145188aed000e2a9c44581d90596137489952859072173c88892891cfe018c93e8e8101be34b48d4803700a64a2c4228775107e20a42188f99250a294c5488bc9251e2e9c5d18a83015a38741519259035e490c0d8827302aa3a5438a88a90cbe26042ce84dd23ea156a947c43111b623748978877251a122c25589c11d6213b4763528d914e22ac94189fd1d1e2ce4166880f17160c14122888aa50b10c467c8a7d133e4a12945c43118963d0c4e086eb09563c2c3a68b3f16922d0460e8a83015a267c10082a324b206bc46d912f07ea061474a8a3103b2001a944c8390b9e44445d5928101ce46a424f8037250e020c2928ad715b633e453e899f1a124a12943c5cf01be34b473f5111a22239fa942d2431f353e6636c8f98a50705543728204a503173c93e527f9116237293ec11902913e3e36b8f8ea4f724044be52798abe17e285ed0bd20ce430a93bc90112fd49d6485897ca48f3a3c3f99246a4b705340a48ce918fd47ee8fd81ca8d47255c4ae85f50c9a0f6445045cf8d4648a435185ce9e2315848c546a38d46496c788923d938a48f2788d25b0d463c44938c9cb1b313c4693880e7093e20e426c86a32352496c0728c7f24ca10bc28f8ad7133e2b5460e8ad3109a3c4477788db11ba44bc4558edb1e1a074c48082d1155149ce0e88220a4e3496c935c11b0291496e351925b138a366a5ccc701168928de51b8b98a4c71c94344525b8d46496c8b3c9cb189645ac8b380e52352462c0a5805324ba4986395874722a549763af85f10c29496e41c84e70d46498492d80e724ba3d7c2eec42f0946147c56b8cf91bee267c92c88dd11b644bc43d8879114e177441a9270a4b720e4351925b01ca46a48fe918b15ae49944cf842f225e49ac8fe8ad5183a127c7779262a4b71a8c7af883909ce4974217852315ae33e492c899f1bee496c407882111ba236c897887b114e49c66228ae915e6156c5f6525b89ce10bc2918ad7093e267c56a8ceb24de44bc92d526f8dbe3e3a930c6a310724984073925d085e3d7c16bc71b0e3a139c251851f15a62b5c4cf88dd11b622ac4b38f0d1db6074c16b8aa8a4db172c58d526190721c6c38e86a324c203948d4918b24ca498c935c9bf0e023c4441f884524d31e1c933c78524a14996045814aa4c747f456b899f15aa307424f842f24b6203c41090cf02aa1bc410252618d4649847afc9bf1ebd498641c91fd15ae4974217899f0e361c7492d880f24bf237478688daa4b747f456b8cf915aa33ac7b4849f24ae488c92d8624a4bb05340a480972315) (ReplayFast.packedGroup 6 0x430461748f5a29246f215cc8f505723342889c4c90a4137ae228853891eb0ae46f5923f1bd6366499e85cf1bd6444c15c8c6b199e21b40408dc911ea122c99985c91fda04a423d86190e72249247ad1131bd60ae46678dc90b9e4cf4635808110da23cc47a87c1064a0c842e480e91b961bac99f933b1ce209b4093870f08562e4a9a2ce231be94d0e23a8deca683134c291533f8dd6212299ec2b91bd6444c4e38f609bd70ae46f59230a6772b6456d8d4f1a1204dc3a780f526431c3c30c50af8ea635545a180f51c3a42ba6f5c5cf057248cc88982bd09ae37aa889c2b92642444c91f53399122237c99bcc8f19254cd62928521083e104c993c4cd15594c9624f8ef6a2274c9c25085cf26424c9404082b9109a334466787b50b924ccc09491130c3246bc96885fb0c8e17e2999c4d91de94cc6290852509a6133420f8ddaa65f1cec3a08dad0c5a1a3c4ab532d92ba4cae4878ccea6531ab47055241884a4902526ca4d16154c862e7932501024c84993c2b924654c9615c8c6aa64713342108aaca643173c15c8cd11b36135c4dc84a11de94b563a892d50ea54c7e7118deca63b0c8c23b83591e6e12fa98dc25b1b1e0c8a98cc48b1cdd4c5e6c28fc5001d4c5620b84cf0a454c4e280850707653f065b88d851f8a0c94737800f1b920b7c12f8fc10ee54c4612d82c4a61f21f46fd528191b64a042cf52afa55e0a0a986c2a5261729f450e530994da2baa983c7790b414c1671c9303882e134429153018a4a1484211841725ff132c71c52fd8c5e18b297dc1cd038619ac0cf52f985663aea97bd2cd16854bd60ed8e38a5e72e5c4c64f5d90fa3d72978c081085a3bda977cddb23854bb65a492e99d523c827e9c8ab15593d7621388dc9d470b3472d42b985723d726f4cd1115012d9e04090aa85732d9c7518dcb0b9e37a415c92e9024613dc070884d220638545c8805b05be3f4a975c1f10e654ba604082bd215521d63b78874a5cf062c39f823ea5cb15ac00752e3830e003a968c7390e7e18b294cc7d10a6d3d7615c85cf1bd2020495589c11eba1b4c855521b9382420e871910d09e6435a7a2cef116013a8e15c85cf01022d9c09c8a1d19f229f46fb859f0b423a8c21882a50546412c0d881af048e011431c83f30cbe486a751c2b90b9e02046f48ea3220e41ca751cb671bd2173c15c8081027228746fb85a10a8642ac36985f50b92441c4e090e324a244341ec8d2885732d9c6f485cf21064a6475182b9057a1d4c5a18e1d00fe3d12751c5cf00fe372c75184f718de21b495d4ea38b9e0af43a98b4916863aa470e813101ea306c293886d1d46167a94ccde921062d9c2e7844f25ae4a6403192d105722dc415e8d290ea614dc59f848b1cc630740c481c30396053c32281ff0d36073c332823aa5a3113c0748dcb181a1bac0c38b3f0386072c60e814f0c8a07f40b5869b039e096c33282c500ae08e294ccb671bd24b5c84185cf25c60ae415e92d10ea5034e06880d325323982971c44f01c2372c60686eb1cf6061c59f8b490386072c60e8ea9029e191409881fd0d3603d40e7866504714b8643e92df920223f471052dd898614da7b7cf6f0ea54b6e7b4830ea5b3213488146e38dc61b5c31252998bf217ec323878ea10737a45b385cf21064b5c6068b491d5204d407a8b670b9e3b248d787b90a4e21b42e49112a1074a642e78b4916863aa470e813501ea1f1429385c91bbe150c2cb884521054b5e4e08e5ea5ab1b8c36b87150c494b4e4078b24a5a32d0c70e8f44a5334a6429352cf8efa46026f4c5cf259637a2966ce1d0b3d4b2e2168081027242ac50e8d4f14fa37dc4cf8ad916860a942cf88dd0a4a1d441df877f0cae310a964c657256f156c5738cfe9bd3173c5b38de9256e372c01b92c9057a1d4c8558b4900ea351475492c7026a128c24d848f01f23ad461a84d7155a105c29152c9850e048c961c3290a4d4ade2e792b725863ad4962c4a1258a01a403a92c716923032963cd451d524acc09a80f918694b1609c90ab143a353c36b86e31bee2b645a1859f25661d4432b8b38a5874adc2e784d7258601a403a92c5093e3e02962cad915b6353c68481350ea61d4407c871518614b0e24f8ef4a56f173c5b38c6f10da1ee429392b71d6a142437592c30ea54aee14381231d754ade5b3886d13a20b0c711812925754ad62908525099a134c2118e38a54b08fc23f8238a52f203c72d4de9973e37a274dc4110a4937a65b392971d3637a49528ded13a20b0c7114de9a52e1f1429392b50916173c15e875316922d0c6a28e1d0a423d1426b8de91d694ad66c28325100645762fc915d0bf537a62e79297057a1d4c5a4852709463aa45a18e1d1bd201d495b80f902694a5e2e78b6718961ee43e28527256a4a5c1618e2325324b0e5a48ea9026a03d495dc5c91416444a94bc9d1257603d494b52bb8a12385475d82ef05da200c15982ab050e36a400785f9076600c42b4889d09820f8294bd29721214ad62e792bb134e127c95a8f80a583342438652bba5764afa95ec137257a355295fc13921564af650e86d31bee48ea95dc4a100d201d495b80f9059640dc09a88211436353c7b48ad9060a148429284cf0992108c95cce3914d2095a95bcc3525664ad656d8d09253140de07c82cb206e04d2959c5210a4a0f9426484231559))) (q (q (ReplayFast.packedGroup 6 0x3e0456c92699a9e04bc7afc0f501fe226c30c4ea1859a203c47e8b2495bb2b5460e8f5f08223a8456e520b847208fc23f939e9ebf2b5c67c8ad5183a1b4c3a38201039e08e40b681af03152b7636987470eb208140c5814f1cf91fee82881c715ba26fc3808f5f18961e8493487fa95bb2b749058d9aa5a717dc30985691ff9482e82885cf1532020421684a11ded2b7682881c7138a173c54c8081085a12847608ad714fa0a8c1388ad91a9e2b4c6798ad510da2b7443a8b991fba00349054add854a092412282a304ee09cc96f8adc973303d40974add825e0a9412382a301f20cbc19d8add26ba16d496947fb8e02333c3fc87fb17324e8e01685f4a4d31f6c43a9268a7432ba42ad515391fa250a54cc1c713963b246258d991a3e211441f87850f0e454c54c870124a1454e0e389cb22d52a662e79051038e272c879807f2466312c41488450eea2a6485ed1530ebd2a6687986d30e8e1bdc25590c3217a1cac3358667098e13b49cf80f5025e451454c8a18a73f08e49cecc4703e14e6e4e58c4d0ec61cbc3a353998da612ac77053978aea2d8a9c9c8ff0d5a250a89cd0290eb941469c981c71b2a26fc25089c50b9e223c4f2886d1d82172456c8d4f2196018c2d59051025d432e89c90cb22413ff63958ffca72b171c6085393838e272c6ca538f9c761cbc394874718221d8a78dc9f7026d0ae605b89e8838f071c78d884b0572480c4d3938f13ca35c4835539182523e329c7c1c70572480c4da89a70942173c78d884b19a2223c4f287b71c6235c476085c90dd6377c56a8ad715b22b6c9c48c1d19f2267c6a78d0901d60804008938d1dde0744599807d25063af2528c5b3038a35b4528538d82523e0a78dc5cf038e0ae490189b5134e334443689e50b92304c6b8906b1c62223c2508ec115aa2b5c56c8adb183a267c6a78d0920763c6a6b8c9e50b9215742d18d709e3727942e485f50da62cca609c0f501fe3e0a599c9e50b92304c46d874d10fa21ec32c870f0c3203d41008205025e1acc0098b1492971c8c319cab91665071e15c86331e36071c4e0886d216627946e48f1b10da1f0c2e4894b26ce0c9430b81271b954e2e8da8dcaa713003417780c71d4a38549c3c40305254e16369849f24a942ce4f28e310b92127c9b393690a4a185c56d81270242342400785611ff61d320e3c2b918ea071c85953839c2a015c1b453818016003405550b3857218cc78d89d1109a223c4f287b71b92172483590b326ff158484cc1272131071e15c81c718e94df62159204a6f710ac03e8ef6a6f32cfc5a48c1d1a8a3aa41028525034e04e20e3c6eb057218cc42689e50b924da42e7888f0956071c03e84310e9a2cfc5a48b41183a2a0c0568ea9133e080415182a5035e04bc9ac80b903b601041f99354838f0ae44f285c90c6621340e38ddf187616bc6d141c78956173c15c8633109a27942e493691e361edc44789d1235e071c07a81290242003c0088de1025e019c447874d167e2d0460e899f04023bbc0e981d126b235cc213841b1c714dde1008a0914a9422674788d4838f172430b90890b4e0bbc176800f0fa200a40e353698e1e1c6409486188c670ae463a89e50b9e223c3e193690c660af46ca88450b9227049b384d713e6184c697cadb0e1e34ba9bac23926e708fc9b8c47f03e14dbe26e936d92022ad29b5ca8316914da615c863313ca3654436906b0aba17242d186130e1e185c2d785ad0ac231d44e885cf111e4da415e8de117d238146e5812f00aa01f48fd506b8b92377c2fa8dcb0b12185c3098e810d7a41aa9b4c2b90c66365407a89e510da172430b85890b46372c6ef536385960d0a994c4e7130118ce15c8c7513ca1f0c44785cf1b2a21142e493631382135c71889f315a62b5c56c8adb14b6267c6a78d0926d24d9c309870f0e9a304c46d86d30c6622ac45485f50aba04bc81d92d100ce3a249948222a6cf16149b3536981ea03fc30b923f26cf168c9b2cdad0be94d8e15c82990b9d4d8672d935f02fe38e29afce5b1dc638e4455897ca6bb0a9415182491e054d4e4b68e3910fa25025e6ca5f179925be72d8c4519fe077c61a496980e604ba14cd35113ca17243e1884518ea223c4b7829909c6137425586eb1bc204bc81d8073199a1bac3a68b3f168230744cf820512d221f443d8bb79af228940ae4969928225a4469429989561bac3f08bb7106e33349a78c451bc601cc0338c3505964d4c14c935b067d33363758ccc976f2edc9a78de1025e01cc7ac935b9a5e2a825dbcbc1176e27e4679834512fe0b1c47d880492df4d444f28c750fc2223c4b78134a6b327943f08c7511b63c34609496f8e2a1c4438c84ab0dd6286c50c8c1d19d634c41028201269e25bc41b896b1cb64d5e4a0887b19fd4d464f285c90f86211463a87e1111e03d407f80fd01f2185c30c85a30e1e4b442fa862f0da612ac9a884dd09c60ccc9aa9353a6a60c129aac247048a30b29a8cccd26a24d4e6978a94a6a312ac9a780f901fa4d447488d2f17994d4641b8335188a0c141238c34a69f21e441089469b8f1bac185830f040a251c16683c70efe18ec6e3534d81ea03fc968861aa69716143008dad23794d268e1875292df39a473384ab0dd61c4438a8edb128225bc7ac800302ae34aa9a3c6eb21254cf60c38294a47f1cfc6c65149a506) (ReplayFast.packedGroup 6 0x35ca944c0f901fa135c24f8f811bda3bd456d86e50db201d4936cd091ae648263a8871519fd40be2158d389f873fb43b94ea19a9e2d0c6064e1380ba08fa6f6d0ab0ea601d49638b4897330b34407830a953f20d47504a658eea1dca4fad0050ea121d643d863c8ff70924187478f8e1e08ea171c2cb1869071e1718c4b038e21322e7c70112c115be39a91f90ebd071e3fd82e3189620fc42287870f12071c93685f8838f1fec6e58037038e0b8c62588450eea36542e78c1b0102347c6cd90f3086215bc709812f1432287452d8cf914fa06c492184c524b20a940aa825914da1894273871b232d15be44d812524ba1d7c2c6874686bb02042b742e38f1e21d417181c71396271421785cf153e01fc4d984d9137e128c28f8ad719f206bc0b8816f248649644cf8a7d06ba1fec46e88db10f2229c4fa85271f8637246ef8033064527d615182a5050609645328a7090eb2e640048a9f06ba0b8c0e389b3138a272c3fd902f109a049c6f689f50eae21d475f87870ae61dcc04d864f0f4e35b47528ebb05be143a817ca9f06ba173c9d18fc3838e149c3e28e051bbe1bf42b94b99a05e2a7c2e78ded01022e626f6c35d05c6071c4df89b313961fec7e18ded26864a242874b99838e272c4df87fb205e21341ae85cf05c626cc26c89c5085a27cc56b8ad914fa353c15182a504e2090c1918e6f05be12fc1d6850f17323aea817c5cf05c603fc0e389cb153e0d744d984d9137e27143fd8cb7241240bc9d1c081274540be0e38a9f06ba0b8c2e785270f8a17247028ddf22521bf4817812aa747173c0e389cb05c603fc4d984d9137e355c65b520995ae29f45698d31105221141a282c70646090c9d6825e953f0d749d78a9ea26b15cc2fa49dd838a072c1e8816a86bb1e3c1ae81c7139626fc3fd84a31b96173c17189b309b22714426812713ea44d42e48527010210b44ee85211d3a3c2c56a8ad715b2054460e8cf91a9e3bbc09780f71d7944d6093884d0ff6185c2fa858f00be1e1c194877293bb071c3c7884d0ff6372c0938757139626fc25185cf05c626cc26c89c50b92171c293842d0a422b545698ad715b230746798a7d1a9e0a8c152812f04e203dc7528ebb058e0b7c28783e3031a0fec4ee861b00c21cac04d862c93bb00dc2c7858d00a61dcc31681c90eea18bc0a7913503f6083c74887970506277453849f58e8e1d542c6861a8eaf1d5c9d1478f838e272c4df84a30b9e0b8c4d984d901fe359a1aec35d0ff6372c0e3884d275e049c4f285c913e90d760e389cb137e128c2e782e31366136407f852115b2353c0978063038e21b486542e3a7520d743c781c7137e27144e585cf09464edc75f8543241201fc17152098ff615842af89e5111e372490453b78b9e1e3c0e389cb137e128c9db807f138a4ee62178ef6a76f1e3c2e78add27521fec6e58123038e272c4e2878f085e279444783291d8209c49dacad7276729f415153a9838e272c2e789c50f1e10bc4d984d70a462b5c53e835d27524ecc03f87fb0bf638142e58b1b04860a9470053b386ba2a7c9d4c1c70ff6372c01b89cb0b9e27143c7842f1366135c2918ad91a9e2b5c4cf8cf9275201fc92c812f035e03e46b98a33225e236c4558184a757196c67f86df0d6608029d4c58910da3e9a56ec07d111d0d760e389bf13961fec3a386f70eaa2b749d5835d0f1e071c4e293a90b9e01fc4e589bf094610bc0b681af19f22b5c29253a98ff6071c3a386f70eaa2b749d589bf13964ecc78b93a8a7672b740e387470ff606540cb886d13ca1edc4478dc905260ca41178368a757372c0ca93aaa74f23f43f4894295bb173c0e387fb0f1e272c3a387590eaa26fc25189b309ae14849d38ad7133e37dc67c89c5085e4ebc03f9259035e05b446d88dd114a229c43c86790aea16742a191811bbe2b842938ac9106a2b729d7c1c70eaa1d1c4368ce0a74b1e9c149478f838e1e3c3fd89cb137e4ebc9d253b1948617d29d7c7470dee1d540c593ab06bb4ea417082df03e208e41ae823aa75703846e58123047e08e427e81f0a5534aa461e478f838e1fec3c78c3d0d2a2f4c25e85c70bea17ec0748a428f1f071c4e589b309ae26fc65b8ad714fa21b43fd81c70e8e062c3aa87590dfa26fc4e289cb0b9e4e9c9d48ce1275639bc121878f1bbe149c9d6c42d01020a929d5c477097e0f341eb8e7c99c3161467089e4a7530c8c19283d5097e11e423a823aa74f372c2f881250b1a185256ec1c70eaa272c4d984d70b9e26fc65b8ad714fa2b4c69884a3138a1fec2168081054a090c56e83231cde0b1c23b834505f203d406a823895bb071c3aa87fb1b96049456e53a58252213444d8c3d27471864954c5c717a540ae8158bd2a1c3226c3af4a999ed22a6a3fdc1c70ff626cc7fc47fb95321fec764417593d205d46ed4d679ace04d2171c42f05c61492828c2ef10064e8c0074a999532071c4df84a10ff6173c828886d0a4e1f142e493a500c601fc87092a90252049c09084d9001e148456a8c1d274e4e8e9d185faa5534aa489450e189ae3e0456a8ad3183a296c7af93a70bf617d40168573097a193c61e875d038a1c3c87053a78da61d1c3ac8755040a184c0a7867503894e9696f93a501ea04a409784d91acd4e965f586170c32282c2ba8755098e17d4290854315ae4e7e6fb859ca5bf)) (q (ReplayFast.packedGroup 6 0x1f0463a8b450735261e667890f038e21bc73a8c291182237c6d689868737243c2e491771b5a0e6a5a2c49f1f023de45698cf309ae172430b86190b1a01746d68b450bea23ec48b86c7239e15cc320897d03e21d14452873311f20fec28646fb8df624444ab4f8582da40bc0c34d2f8282071c18d8391073246a409e83850dd621bc66787c11f0a17245b786191a5e47f27c2c6eb093e3e047bc8d0c8283071c18d83910732127c8d480df072e04f41c293bf085a149456a8ad315ae2b6c7b48a5b133e34247c2886f0282236c46e8c3710ee22947b390b30e1e1d0c39e874d1b5a1b944ab896112260bec1da8c43111619844588b8d043e074c6ed50b39852186430d8e35122617c402e896126e20bec1d6850a8283071c437831b07320e4424f8397085a149456d8d0915ae267c5698cf315aa3da460e91a901be050409e838509ae44bc7cc88db11ba30dc94693a91e9e3d2c38c85f100ba4e8a7c2c1c706360e641c8849f072e10b42928adb1a122b5c4cf813d277e1bac7c2886f11b61d34452870f1c6a30a430c84810b9244227c2c1c706360e441cc849f072e10b42928ad519d61bac9a783851ed22e6456d8d0915ae267c7cc93c3219d2cce4cf8f9c8637071c18d8cb1235e0dfc4268f85166631d49558ccf0b92243c5f5834b1fd92cce7c2831b109a071c6588383093e0dfc21692f10a4a279456a8ad715b22b6c6b885c9183a33e44cf8d4f1a1217d49c686d3215e2ccc9ec873d1b5942be10081d103aa01f494190c11d793e1618d884d038e32c48d78383093e0dfc7c28ff518ea333c04085c9266604a45f54ff5838e0e0c4268cb106fe4bc48594f85838e0c6c1bf86eb1f0a2d9c63a4f858dd6071c18d8383109a32c424f837f1d824bc456d8d0913ca17249b4874c9b6b250446a88a71dc5294628b862c91272304461862d11260eca4eec1870385247648f86c70766230c71a439b92ae2234448895d05f636d423b88bf100a1dca18dc9dd123a4efc18d8c1b093e46bc1cd8d1f18d6149c2e492c518264f5c6b38743098e3ada1cdc91d277e0c6c60d849f13ba135c6b3928918d50c6e4ee891d038e0e6c04083131b964b2c09c8a1b183a0c6c68f8ccf0b923fb448786eb09464cfc77a82010e1e08447fa431b923a071c4ee80810272353c56c839b259603a418d93bf09ae32dc4378ccf0b9229442fa91cf12c1294636990ae93bb247452884d713ba3e14447506b844605bc8cb4f85838e0e6c215807d1b96148c2c48ad91a9e04bc07a8f47a266071a528c91d038e29441cd888e94a3347c0e3831313ca35c47f6906b121d2776447891d09ae071c1cd831301c203a46e58e4714a23e142c4871900aa2d8c91c93db27b227947f686c70d06277263dc7411c69247663d891d1e8e071c1c7839527be01f468f907b143a37dc2cf85a114fa33e48d793c927ae17242e58ccf01d610c400881b1035e1314151904b02aa05bc13b8ae38ab62b8c2c153c9a77e347c2cf857509f61d0c73a8e351f22244c4888dfd018e4f22996c1c710de27949ec85c927b94cae0e393e7265a14a486b88c327da4cac4ab53ed929e2234421899aa7cf114c0e38dad0d0a230447c886f129a303a87ac41b21e94f8624381f0a38f22444b04c7b923a4efc9f093e721da347c0e3838f1872353c5a18a1d1bee286452d8a1b1ed203fc1ca8081235e4f5c2f885c90b8e172c667812b18f603ac00880290b42167c2ba861b0e1e1cf43a5862d0dca1b649f6852f238e1f429f6d3ed12c2122c86b83e3038605b410e81d127d22b842ad87650ef227f29f6c7850c861f6c0e4879102da067c10e83e303a207dc4fe877927d7156c57093e99a7a15e44eb53e7923a4efc7a38d1f09f61d0c75b8e751c6a333c48989110f46300411d80c903e13d1e48e93e11e8e071c1ca93e3810227d27a3c70f038e0e3c1ca891d27c2020409c8a1d1bee4efc9f181c710de333c7a3859ea7cb15d430953e38e2a1c4404081391a9e2d0c50e899f1bee286c7b485a10ea6150c36986e5238617d467f85c90b962b9c92880eb10ee004446e855b084e106c3bc90231bb54f860e3838f27bf4f6c9ec89e50b924d9c9ee8617018e46bc09553dd8e7e4b446d6913aa7b721bc0e353d993ca17249b38612923b4f4c48e53d797d64f56063812aa7a7071c9e7d2ab072929460928f84923b247463a49e38b8e46f2410ca5319f206aa3c1c87910421e0a48ec91d01fe071c1ca838f095646bc375886f053227946b885c90bea43f49e98a5100fa40ec8a28a1b143a307467c820103a2278a528d3cf14a14f4e325802917d203ac0638618a1fb16ac87e53d1838a35b40cf53cf8b4e1a2c8d9cbe90c2544ce43791329f0b071c049886f236524760e3838f072a4efc48e843110de0a647c284fb0e8640ec71a8a1d279b22949e5c99f11b524769df81c7071e21bc14c89e50f6e13ec3a185c91c6a39d48008c01123a246c9e4c1f104754d467b48b989f0b03d40e3838f26a221bc7c289e4a78f00840554d578942355c76053c59dde03dc61753c390f623729e0c3af1252257a9dfc873038d0b8e1718aaca77b135c2ee53bb98d2433a9dbce91275f20dc62253ad860a0cbc14f478384921e0a9d4cf990e9a1b947478835248d4e8e9b885ff25a217d4327864103894dc630c8239047e171c9b8534380ea) (ReplayFast.packedGroup 6 0x29f450d8c1d070621bc439829902824cac2d0859f0a8615d475f85f90da636b4a0a874b0caa1c3c389861b0b9604ac01b93f90926129487a8aad28422ce431c81fca84330fc556854d16714fe6100820503a24fe431c941f803635d29e7c1c7279e3fd2a0ec1511ae5506e2458960a83322fc3b94f119e222572a0bc18921ad505627d8dad0e82493c8c98f1192263c426ddc8fb1b75504e26389a28fd7071c1cc8397085a3fd41c884a1070a0a647608ad515ae3da467c8a7d133e31a446d87eb010606bc15183f70cc209dc45e8b8f17322c5a3f5c1c707320e5c216839109423b0456b899f27860e1414c81410fd635466a88b6e8fd710b42508ec115ae267c46d8adb1a121bac3a6865918d22b4c6988ad519d63da460e84d50e262ce45b987eb28260d1c13b93a8a827083c100541185960cfa9fcc24507760a929edcb1503b235d295ecff5053205040e3838b1962020495e80f501fe304c3a185c70b92172c7c885751eea167c75f8df70da62d043a94ded80d237b21b5cdf706d54f660c3823a99731a144608cb8a73f21ec5f7532d8c961c1a362c6c526594cee05281449ab710bc6ad8750a65b1b2c614524f9cea19bc4cd522b80fa35527fac2991ae3347c0a08d711bbe2792660c6d310910a6666081c705320e0c1c28cb106fe4efc0a0884d1876127c7fa8c75199e02042e4933aa3f705049154cc18532071c1bf838525560a64426814119824dfa8afc153191635cc4828e389f37092414f4f47891a2ab2788c7d10a75389671683b29aa324ac407c5cb19a50a6614c81411c0a333c14c81410bf616d49df8c3b101e071c1cc83910942135c1cb842d0a3a2b5456b8adb153e267c684925f0e221b5c3a64c3b82823afc2fd8e050b8e2ad43c5864d187622846674c3b956a0ebc1ec892912b92ad64ab924f12c1203e14c81411c0a27949558526865f01a407e81368533071c369829907320e4424f832f1f022b6c684886f199e17247a7874c865f0a6461d81c707320e4424f84d7072e0504216851d15aa2b4c56b8adb1a6233e453e899f1a12236c455880f1b5a4e14387871912ce25c408c93ff054a0a8c1248247048a09d47ac8f9b065e24ac0c58cd3047202dc0e78ab527d9203e0e38397073210b41c8849f0a3a2b5c4cf88db115644bc56a8ceb0da64f0c770880f27761c449c24c3b82824f6c61d93d91b5a27943368ddf1e223d1a61dc14127b627946ef85c90ac2462c61d4d4b811e457a14cc141038e0a643818d4b18ea21bc6358ccf0f8202046ef85c90ae6150c004800b17d604ac07a92d1026e184c50e8575273d352e14c8dad0e061b4c0e38d5116ce352c1ca4d518282223c2c293db27b24d344f2932d0e1e377c27385af0ac235447188d7c9aa31c3c6a886650ce247ea6a8c74d1aa240ea14cc29918ea1b4c0a093db18d6333c3e080811bbe17242a186470ae600240058beb02564b443a98d55168603d470e8e250c294f4e8a385f885330a646a5c4d727f10a669e986d302820a6426b888f13e62b6c68493db13ca377c2e485a31a96184a14cc1c705320e3a9fdcb0918893dd69fd862d0ad2159c7ba800ea6771b4c2fc93692676191c6f1852101ea1364a07d2d10c314dfe2fc937f18755036093800ea81734347c0540991fe075435d54078c8e2fa28d9c59123653f0e2e585f90abe191c3168be918761b0430980d10b0e3f0aa02c71902523d0aa01c12121f5500696881190c354ffe031892aa7fb127c6b353fb8b161634972d2e50ee54fe60e386d30ea62d246a2852113e6127c1c553f78222061c11c53f59436287454f93f3933e497a9f8c8a71cb54db626e82c9092a4db29f7c90111fe2aba93bc4dd24ed4fb615282a304ea4d529f3c68f0c594f7e1a88e34a7af1a3c4b053c983a6136c11045b1918238d20a0c1c70b6221bc0a093bf218d4ea62558b991dde387a5a3cb470e5a1f6c3b0876f202d431e398916b27521d7a4b7d0c71c761cb43a345b18b62071c09e8385073221bc0a093bf12de0c6c8b58f6b255e1c3c39293bd17a516c60a093bf0b624aba9d5c8a711560a0a85dc7a521754abe380916b0ebe1cac392862d0c8619044ab85f50ffe49422d8c1c710de05049df85b11ed745ac34493a9204d25be0e3886f0282279486585c921f916c60e3886f02824efc8b585b127521d7c44d872b0e4a25bc26c8bd30c5a01fc21786411d3a148c2fa8ad715b2172467c8a7d133e353c29381af054a0a8c46d812f007e05c400c88a701fe03dc957496f82824efc0e3886f22d64ea43af872b11361c3c2d8838f072a0e0c879843117ae139c07f86a1025e3dac3178a19143a296c67c8a7d133e088411181b1098a0a941518c6902de006413b896ea7531d1c2f8872b0cce184a2d8c5b121954e8e72d8b94a67f320c3a3872d0cfa1d82965c5c70d114a3603a8c34a51342943af87630e5a1a82930c083217149762508edf0a4a10bc2b75239986a2ecc622890d239f21e449f50c79c76431c3b1519791f621dc4ab50bd8e0242f4739513389ae359a884c245084e0a92859ce9112fe260478786f1120222ac3b5820502b6376a817c4d700fe3a742179259035e04bc0aa93ab1ef303f4697c0f91ae52d168b59261063745ac3af925d0cce1d1a0a0d3bf038e0c6c1cc8391070a04f407280df23520504697886f199e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c33e89c522d5071e16b85dd03922b8c16b85dd1876072417d90cd0736071c1cc8385277a1c3c3af42d783921d1c38085dd0736071c17d839705ae347c5a342d78392071c17d83990bba1bdc3a3872b0eaa0e6c1cb80830caa1c041c8849f0da610b41c284d70a3a2b545698ad719d633cc67c8a7d133e4d3c9de82a321ea236c16b897104ea09dc9cc929714c11d565e987608bbb071c17d8385039226fc4d98399072212841cb842d09ae14740a085dd1d7e150c56b8df707361d5404185a08eab07240a085fb0b8e172c6698bd30eba181c0a245dd839226fc0e382fb07320e442508397085a0e144d984d70a3a2b5467586d3269e1d543ac874707362b5c4cf912f15a634c47b48c1d10e205042ee85f90c32184c07a813f0232462c33a801100623d640e28837010644022eec1c9038e0bec1cb839b073210b44d98391137e12841c284d70a3a2b5c4cf912f14fa33e456a85b5153e31ec04185dd054643d40d7864705ae09d48174c7b838e0bec1c281c9137e26cc1cc839109420e5c21684d70a3a2b542da8a9f0b9633ac369934f15ae267c5698d310282334c49581451bbe03d48c58e5b002220dc7ac439ba77e31ec1cd51b383a20802880cf0b275140be51a81849feb2e64812830b059648e27b3c75f0d0e40a2700c055001d300e61a84d3264d29865198c69035e48dc32d8184931b1d7c530916a85f7263417d81411c010bee4c68c03109a4efc1cd8f67038e32c417d81c9028217ec75f8e050b96171c3c38f750fb61e8c7fa8c3b0e624f7c7c84ff5893e02042168ec11aae2b5456b80f501f6307453e899f20d20a949e1912f048e4f121cdc1c907353d9e601884d131a07240a0889b0252186c30c85c90b96171c6cbcf751d7d300e0e48141131a3afc9df8b65180630ec8ef4c03931a0bec0a081c9277e2d940408d9701fe10b46014ddfa78644bc3f58cfe9b2f07244c6889b277e1d7a6b8cceb183a3bbc100820503a607446f68c35128e25045d98d96931b26340e482fb0e02128c0e38d7125160dfa6b8cc7b131a07243a3865505f61c0425181c7085a3b0456a8ad7183a29f44cf8d711962020415293c31aae091c07d93c498f707243a3872b18f535c617d81c90e02128c7608ad91a9e1d1c395898d01fe38f463d4c5f80fe223a5a5c72f23ed28de33b8240931b4efc17d81c90e02071c4c6837f0716223c51b856f1a3e497403f852715b217249344a37a77e263444781c9038e0e2c1bf87470e5e0bec38084a30da63e0456a8c1d19d608149a7814f146e20a429382c10b924b7c309807f0cea199c0e24a3789463e0456a8f6917322b646a78ad719f22b4c6798c1d09ae42cc81791f6931b07243a3872f277e263442681290c36199c8b5498d85f6072438084a31d822b5c4cf8a7d19f210b43a3872f277e195463d8081054643d413a8b4b0ade06bc4c68a3703092d2e0e382fb03921c042518ec115ae29f43a393bf0e5e31ec040842d054a090c0a0886f22d61d1c39786f70cd6199c33f920b0c263e9c5a580b3023e17b40a78c5e9aa31854670c125220131ee0e3886f19c1261e0c28a3514d50bee17d89870392272c571c7310ebd261e17d81c707060e540e489cb071e05048798c3b21c217ec2da80ff086240ec50d93f50fd71b7c383c71b28110e6e0a08b6485f7072417d81c70e8e1c041ca89cb1a3e2d1c6b842fb83921c043a38655038e0e3c25586f70da60e0c1ca89cb21e61cac03e843105f64e6c33586671e16482c07a91452076286c50e8c1d1ed229f44cf820117324d740ec93ba85f701f425584e701fe451481d8a1b143230747b48ceb1a6208149a781551eb220dc9d4429989f631ea0e4c1c710de21cc14c898707320e440e48ccf05f60e6a323c2a3054a09dc1248c4485f707243da87c1199e071c4378ff5028247ec6ef85c90c8e1c1c2b9862b001246ca0e4c1c7130e0e641c88397070a21bc4398ff5053205043f5842d093e149456b899f11ba21dc37d88db1bee29f467c8ae30bf63afc4ab89610b96150c3c389130fb60bec3c883ad076a0f341eb81c9010606bc87a82a30b3a198413a8583243e22f20e4c42d093e149456b899f11b622947b388dd15b6342453e8ad314b62b547b4920d1aa2142c71a870f0e7a1d3431686410ad20724007816d006e088c10f810103a630dc9d68c4311624d52571c42d093e149456b899f11b6229446e8a7d19f21b4c6d693850caa1cf471a8c2912262b8c0419243036226341528155171e0924576888a95c710b424f852515ae267c46d88dd14fa2b5460e8d510e26142c1f18ae300f608146f6c63b07922c52571c2a3054a09d413b8247048a22f461f8b8f03fe18ec55b47eb838e261c43787ea930f071c43788731fea0a640a08ae3258a37b46358987199e1c3c487932f257a0e6c65852bd810203fc09b8a1d1a9e37dc5a18f3f247537b65718ff5038e050495e837f0716149c24f8e05257e1b4c6f652bd95c63fd40e3886f010210b499292bca58b2b8c7fa81c7258a4aac63552c5894630345a48d451d820dfc962838a95c73fd40e38873053205041ca8383010204e450e8d4f19f229f46fb8b43279e4cac2d0859f0a863afc3698dad0e961954387898708620a8c92c904b036209d413b863915c54cae9e78ff5038e0e54040838f0272353c5a18a1d1bee) (ReplayFast.packedGroup 6 0x1e143eb5397a7f21daa8dace751b860d561aa823e888b216411b837b07020acc31a84f7236e14ec21c84450fa204a497391b50e1e08fc11e845d030e06e40da8487090607ac0078dc30c5a373c9e793f50ac650b414980ef0eda09a401a51b58252216411b837b07020acc31a84f725ce46dc29d84390fa24f8c8c4874f10522d245a18ea91a4a04e44358063103a45f46d691b51cae25742c38485285546de42c823707020dec159863509ee26ac29a812925ce50bc399823d02da1c3c96893e30d164e5c8c4874f105220ac4178b3f16922d0c8db8c1d1d5234940e68139026a4fe40a7806700e631140fe80b918694e5e9f186d30db21ba4a0488a90ea227d459e8063272e2b02a04c62f167233fca1981391f665024774882b28523112a19c55d0d16018c0338073039a3afc6b98161016e03aaa17d4250312073ca178fb310d247a4031807316ee2de45bf8c1d133e34246e786d90dca50cc0fd8493094a1d448fd8aad286b22ac20d88daa867053c0e686830ea207ac38a83b3076a2c52a18c6e90ea550bea128189030e08a409493cf1f1650b641486190c3617242c38e2528570a4c9fa53cf905e20ac04093cf02723114774942996fe4fe2a13ca5917014f3e04093e321561b948fd51b780c604e46a78ee916862dfc435881d279e36b48db917ca84b073c094823f0e1e4b449f1868b039639f40318e47029e04e47d980d51436287477493f5183a29f45bf827103f621ac18182a09d9f4b4411e4635886201f483d929721561eb47678a1d0cb61a9c1f980451d2a33e431a81b0a84713dc3d6870f284304a411f489f84e24a5a159c237113e09c41bd838109ee26f49df807d0a761044159541580fa41ec6a78ee916862dfc9ee93df27f2502462291fb0f5950264178fb2a7f3205c43553dd8dca1d4a9ddc89b04794eb644d875a913f4eb427b89bd277e08dc1c0837b10b24eec9ee841117aa23bc4898485090e4fd4040907b143a3ba453e8b7f0546227c432881d0b9d4fd6414812906e14f7e415880b10c93a4e1f980451d253a0e0d78e6d07e60114741489fa0f6353c5a18a1d1bee33e4040889f035e16844fa86a70c620fcc022865b1d294f7627b89bd0a754f3e0408f9910d221ac4fa8753105620bc40b87150dca387a9dfc4530a754ef63ec8857117e266a9ddc4f7137a2564477853aa75b26f427b87bb0a762f54477891712b14ea67748b7f10c928de3378a36a74b22344ac4a15826a04e401c810900e22cac50a539b922638b29ccc4311d9d4cbe79087bea6571624007532794da095a96fcd4f16861d4c36986e911e94a660318fb2a4fb19244504edd8cea0672742c7cb10a527de032807118690ace4fb907a846f016c27b8537082208dc09482b31d0a08fc0b683ff1d9e1f440c384831da30d9c7db91149d9f01f409c81af19f22872742c2b3025208dc27b8eb1137a14dc02d92bf0d921c3c27b87ad0fa210e42418367222a3edc9f1805100be1a0c8a842b3825208dc27b92bf00b608f438782b325321eb603e89f4856713dc094823d0e6614dc1ff805b046e3ac44de92bf075e116c0c381b909ee0acc41493a51d750ace968870f231247a43748b630bfe4f7211bc12909ee4afc29b844f086e1eb4159823d046e1c3c742882923590ace61384f705651eb661384f71d9d016e27b81170a6e016c61387ad1d9f0acc39947ad886e113c613811709ee1eb4159c48305660d9a3d6c1171d1a013c0a5405b89ee3ac44de8537022e21643d6805b1d761ff4712873307fe3b3c17b9299001a3a32767c3ff022e0ebc175845b1771016e3d684f70a6e045c1fe805b2749389606a927c80b7003402d8733047e120c76747ad89ee14dc08b8367222a0ff43d6829300a2052a42cc12906ea216488a882909ee38941b3886917022a0c13884b90a6e104414f82430641216609484f71da20dd442c87a71d753b4627b84b906ea0b7c94c82e11c4a04a47688ebb25be0a4c02d8edca61b1c3c3a85297886201f494b82a2a5bf0dd425c84f707fa14da8e4c07d21553b466e482e105be3894094837509ee472476883b29b6310446d887d09da312e429b83ff1da1472641487730972099473785370fa23ed4071800f239212e429b87d110523ed40a552cb815a06ba8e4c04f1da33b443994e2582520dd425c84f71c4a0b7c8e44fd783e20902712cfd706ea12e427b8367222a36a41448287001e4af43b987f91e82389295ec25f06413f5e1ba84b904ba0c8427b825d259600847eb8da9258a00a425c82df1b920d6c1d98773112e4af27ebc3751fae0d9a965c375097239ba962c28906ea0b143d0904ea57f270c75852bda68a309c22f529795023ba409c526989b227ca931c17102de3a0a92ec725182148e635f85d69a5f0cbc2478139026a01d46978e38a46f02042d0520d80fe42aa8fdc7110e2a2ce28fbc4c71c29477e0398c2ca3b732c40a0888f0f6e27946e4832506424e24885c02b01d9440624f8d5ca05f04748854f27885e35fa6efca7f174531ee0398247261a04ca61dc7491e4e31a25a3cb0b0b8a179a571d0f527d9259e4b3893c94c321ec59c43f984e60fe22eec63f0d3d0b5e20d82731156283a0e4c42b0549071e121832682830b5c0e481c7138a05048ed85fa8737226c094875b2596186217dc75f24c61d8a16bc1c70392)) (q (ReplayFast.packedGroup 6 0x7ec6fb8b7702ba21a443593f9144a28a43f1916915ce156c2cb41f78dca1ba40fb92b1184a0c145488f691bee2b545bb852110d221ac9fc846d0fc62ab471c8ae91cb6156ca234d1194aa318c1828c2581ce24aa4eecc2500f601bc209841f13ba4ac40e78b2f085a0a6c14e80810106018c2088f6f28b6123c28c8aad186a02dc68880e3001e061c9fb873928b1344603d806f186a02e4040806328c60cfc6888aa0a8c70ddc0a1545b840a053c6e081cd0386145c0c387530c5a2d243528d450a4211b469580b7001e038c4954f6fa562127c7b7830493bb277424f946493bb1c8c597841f085a104c040806f00f6020c031841128b60ddca32848f09462ab461a89dd14aa34944348833134a518c9ff49dd816e24ac07181fd001e053c4ee545ba8b651966128200a0df0374837545b8822123c5568c35016e516c0c3800f28c3038c08c8146a8b7070c0a78c5491d72574475895ea8af061c112800f01c6051a391cb2f0102020ca2b872328c21d4c5a48d450a42127ca2d546381ba038c00781870386072ca2c86451222374c0b55461839e1d4c28c8f3b967e30741004723810601ec0378081053a104c20f8b2f28ae1c8c79d945aa8bf307462b82050bc615140ae545d822e050c39980dd01c64b8a79dc519098e3cec661874f167e30747b4820125620c1279dc4c70e862cd608c823c8e47018c041807b00de020414e829b0826107c597945728b6127c79d82e3060a2a3454a8f691a62295c6848ad5067e08141008f81017235cc6ba8b350c3e1884391874a9e770e1479d545b87224462a2cc1c303961914342862ca8af1ba40a042e385920b8a699cc351672040416587171a652cbe041807b00de104c20f8b2ea56311bc05f8c2c88cf136438c874f167e2d2459e8c571c523514679852108ce2ab46ed8a35186a2ed405c81df0182088c2f381830cc226044be87e31266242a6a3c9431833318c5de4b2f965e050437494550282351c62b8c1d02821ba460c8c3f0402123c28c8aad146a391461a815d0c3e18e40c185e3017a086a6a3c6e925612cbe5978d472561515659f8752a89f2d243a952b1987e31526a3cb2f187e1d4c59f8b49168630746a28d251c3a21a46a385190401351e290848f155a3914579815d0c3e18e49588596965f1b9436c8b2f03f22c540ae8717144a1d446bc8b490996351a597c6d90dca30fc59784cb0a322ab459c87170ea2513c59f4b2f8db21b9437586e9187e514c24f848f155a38e459c8b2f0e2e1d445a48b431c52349470e821f10d221ac32f87e3104e1de42cb54538a42514656a944f983a07eaa26c7170ea1512e0ff8cf7983a33daa24c7191a3d511e3ca8596a88b0ecc0078461016e30b2a21c795054201242c154418fea17148f382dca87f1b54312543d8e621d6aa12cea91a8a04e409a930100d201d4a11c0f71ae5502657e8238a5bf131c77a4d4d9a9a04d2927d2f11a321a528dbc869236b48145c04bd9858e227e5bb8f69061521664cd924f11951eb607a86359df221aa222c32306ab3724898434d89f20dec29c42b3906604a2118c4f710b20acc25890d7113e08c44de89ab0a6214cc1a6811706aa1024399823f0e1e1b240f880d5195246b21aacebb06ce20a43fe8e25198646b21a6c4f7069a18d40948da91d760d9c41488531c56474496f82f7016e28521a6c4f703120d546d4812909ee0d321aad425236d08c615990d70962122c27b823106aa1f440c481cb004639f4a1b8063029e04e450d8c1d03f6073ca0443558462227c159885909ee0d541bd83810a5e505431a91d710a22f621aac89f0566435c42c835509ee111429f83ff28450d5627b8117286e0ff41ff834d9d760d9c39987fd1c4908c644f82b321ae08c43158629069a0e04853869f1cb10d3615990d7113e08c43d686290c5612c442c834d236a1ce41aa51b58d3e1a74a0a87d286ab13dc3e8818906aa410a3d6c6290c5613dc39d891119be230c34f91b520e50d3644f82b310b208c486b834d02521eb21a6c6290566435c27b840907fa410c1a692d1047d1eb627b8ebb06f650f436786c9047e1eb44cc543d847a1ccc39d87ada82a0622118c89f056612dc86b84b10916216427b87ad07fe065c0c48409081a18b431f8641286e1114a0a907b1926286c7b4885b192250ec1188370a8770bdc16380cb01b20c2c40e85f6a86f13dc9f1c3810a7d1eb615990d7096213dca1b82b3096213dc3d6823f047604740f847ad8566435c222889f0e1e1eb438793e30d0550e603181c2913f226c44f5437822e0e04399853f03e20ff406a8366a8671a3c47c489f8566435c4e1889f032e5086652875e888b0dec72942b3888a226c159889f89ee5082159c237088a13dc4e1853b06f60acc1ff889f0012002c44d942d08b606741d7862b03e250be094823ca85b062c0de8df3994a1d6a44fc4451136111427b89c30a760ffc11b837b05660e0442c942d001a047422e823d0fa2035403e819d0cd61d6c380881d0272227c774837116fe37caa16c3ff001e048c0c38195047a116c65283af07a607c4367895aa857226c11f542991365082a04d02f0e654f3e08e800ea36f04a43994445846e0dec1c082b30c6a13dc8db853b0fa2111436986e902524b9c4ae848712321ccc11e862d037a06e40da870f27c615745b186530b0e) (ReplayFast.packedGroup 6 0x7dc14d829d00de01ec208946f25120e041c690d30dca1b64223883310d251e45bf82cb24d9111e4cb90d30db21bac3698595010207dc2089289071a0e04a37808305360a74037807b00c62a3429d8d811552111c448899312b52aa60fb84110106020403d806f053a0a6c4cb946f25120e041c6859521a61bac36c8a8d0a7636041da84fb098e1b9420d82e31a6651dc8ac9478951b104424590d707c632e421382e328ee51e4418882d22b2396c5848c35176238e42df890703ae0c1454689fb067a2aa2a3cd48b10d1434e2ca808103ee1044944838d070251bc041829d00c65224a4888291066111c29d848b21a6206c7b94447871a14a46c084f529260514a3c8d811122111c4b05491a8de524443444479b5a17c422354938232462c08a919f82be4bea65cd0d3233e213c65c8daca92337344cb548fa33618242b585f8a91b36b44b0548b970227e45bb8f690682131c29d848b0609522604081f708224a241c6838128de265c14e806f00f6106c21382e328ee52246e754178a76505c11f5477902e51dc9fc5489905a20c417191591cb630d471c81d709260c1454a8a570401165604081f708224a241c6838128de265c14d829d00de01ec40e86e90b2a36fc40e8f6918ae0c242f582cb0a8e521e61a91588b2b20744328b7716f23da462b8309061e17ac16582cd094a151c2ca8c3505c631141f5879ea90b0b8c1845483877a0edc4a354818dca33faa3ec5451ae951ce1dd8c3e9da717ac7698596820b001c509810499db33b44354dbd868e36f4434546f810207dc20883992513020c040853f0a82018c8c8814b20ee51ac202822f00aa0f5c97d50778386072c32283d7005205aa4cbc083010207dc14e80630822265c0e181cb0c8a1a5c20d842728fa4a241cc9191005241da944d46f0106018c0e181cb010651f45e986970c8a51cc944547d810201bc03d89cb138626dca37881b28fa0e046dc947f85c651daa3ec08100c646440a58029231551be0418081255f0e348314997810602040fb829b053a018c20889970cfe1a5c20d8427255e272c4e189b728de0e348c8814b01c60374700546f810201bc03d881b28de51f41c08db905c620cc2738b8113f20d02a3ec08100c6052c02a819f07620eb420292dca8df0204031946f022e51d61c0814aa8df01bc03d82e3106651dc43152af810612f40db8bd30d2e0204031946f28ea50dc95783990a7e08bc0a552af80f601bc171808315fa12f45e986970ebe4a2437c92af103651de8d08308a8eb0204041946f00c651dca3a9288a8f70e048535289a5121be4a3cc81b09563dcaa3bc3990a7e052c202805525f551d60419473a55e2ddc7b490bf28e3206c54c52af90d6207440d92aea8df0e342a084b528d52a66255830e932f020c0318411039a265c0b08a9921f31d8c87c8760a8d7150429f847528a310141d94a99810602040fb8063082207344cb802902c2057c14d829d00de01ec4e589c3136e272420d842728a22a648c854518316062469490290c5a0ecc0f58b349a23398c29b4997810602040fb806308220734037807b132e062c0c38111001e34440b190290c5a07a411e87610a5a052a688c187001e06240c584111a520ecc0f3823d20521cd43288d11139223e489cc7a31191344620d84272271265e04181f700c610440e689971a22109c4e487630ec2192c87cc67121f151165ba8864932f020c04081f700c610440e683e3083627244cb816b0c961d8a4cbc9c9075e0f5c1ef853b28da23e44cb87609a23020c0fb80630822073414d829d1a220ebc1d6816307ae0f7ca28862d031e19c4007876100f601bc04089b71386272c54c8063288a031c8c85451810201bc03d80630c56067c02a94510df21af43b09445939651144db5451a8a251aca369445139551b62a0853b0a2a0e02a35c9c30eb61b1c4ad4d11810602040fb806305360a74037807b1a21514639389b70eb5344620881cd02d6192c68891eb28a2272c3b15451a31651160a58a9987020e34171883309ce12ac1828a99068134464e1876283ef0a74037807b0106018c2088413085a107c0fb8697039607340a78d1102c2192c0b1913915f630fc64184a328a217f289cc189030e51127b7c00f03de061a688c08300c61a5c0e6814f0102072c037807b28d244e41d683d707be057c6888697137623e43d1867711921f64316891127493446a34869709463dbc6888c251b56039c2fe881b10720c3a7b7c4a328d21a5c379881910d62ddc60e8ceb1ede250c8148187001e02dc61a8aad120226bc3b054698d2e05044e288a315f61d8435e870aa273020c0318697039a05ac014814f0102072c037807b2271519ea13886aa8b726ec6f954538de6206443585e7288f2c445bf51399a222bec3798819094621ac6928a5512563dbe61f81fe95f71a5c4dd8fff15f61d82688c16d0d2e051407a8b2f184a34446d58c3f13b936ae89c818b0e8d344626c84d7022d30964d791f919052cbe4dd87011ffd277610d8dab196d228e4e287628e4723e43c288a2859f1cec989823c83ef1c8c597841f08260a74040806f00f6020c03189dd0dd21b9436c81f7184a127c68882e3059e2ab45538e45159a05740fd8a55183a349456a8b3f10d214843a8897709d10b3e24f82cf08d635d4a294d11893e0c146888a911ed2))) (q (q (ReplayFast.packedGroup 6 0x30746a78b3f026208543a5487580fe1ba451d8a3f19f230746a78b411de604c43a58d8b01f6083c3898c8b03f913ae383807f02821ba40d881af24b2054c0b8816f187e13ac4e08753167e2d2460e8ea91f3a0802275c70700fe06c40a99259035e05c40b78c3f02821ba443a84eb070603fc6aa44eb9d6215045ea84ef09d60db46ee8fce90eb1c1c03f81af02de05c40d8815324b2050437488d110ea1d4c59f8b49183a3aa48c88f9d9de6125c85c48d18e0e01fc0d8815324b206bc0b8816f187e05043748395071e0e0c5ee80ff05c6286c50c8a1d1a9e4a5c60e8f691a6229f46fb8b4304ee42bc46882a490eb01fc0d7816f0362054c0aa92590dd23ac42a084c710ea3e7438c8c3323322d0c5a080ff01ee38744cf91e11ae648dc5c4854724fd3e766c084f918f30f3c1e98b1d864239bc4ac80cb1fb521d61fd807f0362054c92c81af02e205bc61f86e910ea0ebc2218139213e286c50c8a1d1a9e4a5c27c8c1d1ed234c453e8df7168603fc13b82e3215e36c4468d23709264d541818b1d13fd21d66c083b3203613aa383c141251242c48f9948b0e0e270443a94891682267c46883e31156139486b897d11f63e72468c14110ea23448589489169202b463c9259167e3074374927d09160814100815303a2074c61f944980da42e293ec14107324a248f98707138221d485894891682267ca458f9d11f6312c414884d09ce25fa7cecf9d12b13b4e4ac895d07ba1e3493e4c798e0e27041cc8d9491a321d438389c1251242c48f9948b02821ba41cc947b21c6139ca3f8981115631e4a448b3f16922a0c60e854109160814100814f03a2074c4684c7993820fec86b944891a3438ca3d85410972435c20281c300c64fb463848758e0e270494490b123e6522c0a086e907321044a448b3f1686307470e887528f6438c2a084e728fe122c86b898107c6101445482050402053c1dd81d303aa070c5568b3900c642dc0524875a51247cc38389c1086221d42738c6e90eb4a242148431083a05048589489169238a438389c110ea06940a8821f044630fc0818c6e90eb4a2420e8429216247cc0a086e929161c1ca448b3f183a2d247148875155a02b44e081fd11a2088c0d5803918f230fa468c1d508521074a448b3f183a1ba40b9816f187e2ce42a9863d250621dc468848b12b223ec4be487593820e640e984df043e06940ff846928fe25fa383d289216247cc0a086e91da61c1ca448b3f16922d0460e8e29133e527c20e842910ea207c6ed81d309be125ca51c1ff034a087a43ac14119d61074214843125c2125c6ed888f10ea24f443c876b0fc2149a43ac49711fe23f4498876b0a8e3f540aa8874a93f42c494491f30e0e3b4c1cc814129122cfc67586e9293e31c420d90632943209425592e0a93f33ac208814d0296462c004802901c64bec41284ab07c64b82804c1cf201138060e681cb018e00a4700548b99e6522a383d28921623b4c8f981410dd2522459f8b41133e31a460e870711ba21f446d88ab293b376ca4dc1d32933125c100470799d6050440f876b11fa24f443d8707292f44bc31247078b6e1c1aa4ac87d11b9524641a8e90a5c30dbc4a192e1128d3e3e59f8b3d19d633cc7c789471e1a2602a3fc829189551261fd839928920ebc1e985151d8e30846255449876612044ac895d0c921e1445051f3873247ca858c3990e3251244da8c4a9da742c49448399028251fc4538799115a41cc4da844724061b9c868882509161d2459f8ed3183a33ac2a482051dde37b44a3547fa1624a241cc814128fe41cc4da844724061b9c868882509161d2459f8b3d183a315c675820504023bbc2f5894724ae0f240e885491bda35d42bb817d1581522ea458140a8ff0504a3f948b967a5226374874ca8ff42c4679947f138251ec41b9328a8ff0504373874919e642c41cc8b431c3a51fc4c088370f2a046c0a580630b3e0292a3fc399098e139c08d884d16a238540658bb8a1634a241cc8141216227044da86e70e321d3459e8b41133e33cc453947f10524ca4426547f99e6229c46988db10fa21ec218841d0a4e223ca3f93ef12f225f441b84c70236282c70a880317d551fe0b9857715813ca67948750a1634a241cc81410dd23b2462584311a3e512485854798a8e1682a3bc7e1199d207e40f880d0ed5402647d9008a07b114c2a08e7d039a013ca358405033e0f6481e547389260802a37c4530a7d332e60e8ccaa5130e64919519f840251cc10251918de630fc1004cdd89be2ab24cbc69719ba3ffa223c38f136a39320fbc063010601ec0378081053a07dc4cb8447053605044e08399136a271c373841b084e434c3a48b3f183a3da48cf808100de01ec03191910296045c63f80e3187e49b62558200a33f050483188252909434e38c8d338232052a554c2c706412a3608d81468b2b31fc089919e853702040fb806305360e0408d814a8537020c04081f7255e111c0fb829d00de01ec14d89ab1362206c20d842728fe21aa14dc997088e20cc4348b7f1a122dd46798b8113f22ddc7b481f705360a74040806f00f6020c0318a8d137a106c21382e30682131c7cc8594951b21a43758dcc8b2b20cc4de841b084e0b8ca3b834106120d0c27384dd1016207407a8ddb028a2ed43b591a91216229c0c389790e1e08fa223c9970102) (ReplayFast.packedGroup 6 0x249c341840b0ac2268c2ff85b2aa2713e41ba813701ea3aec138951185460a841dc8258a9ff204c43554e7936213e41ba85390916398c461899b11f223ec43b89409bc353fc460873d22ee38d44898d8109f22f5470b94e70da6378482f550f883e1492a86c76b260f1d445a18d251c3a4c1c435540d8c2e500ca06550b9c561eeaa84c6eb2311541e25983b2aa0b1484a81cb7b15b1540607f885aa9ff12e46d691e512ba1a3c8ce54fd8fd20b6a0e3c2c7038d53ee41494f9a35a0502a7bc7c9233553d609b8a1d1dd229f45bf82a1054621ac1dc877b04b153ce3ce80491c8153c62459316a9df0eec29254ed81020db4a75ca1d1bee167a5aec7190e1e3f0c2e385cb0b922d743418e470f7e53b4a7585890b0a161c007862d29de1dcaa75c61b0b66049c5fe4b5d8e1e3f0c2e48719028253ac8bf8b5d175953ae38c81410b0e1dcc3e58b5d0f753f0e30985890b0a17e48be85fb0ac23f0c00745a58c2653ac2d285f8a9db05042e385cb0b92391c3dd94ed0b1216142c3800f0c5a1f5ca77c16104cd53b62e58e470b8e1a0c2e4861b16c616cc095862d0abe063c3b988c50cf153ae30c86130bf6368c2c28daca9d3060c10d54e79c2e374c4488dad13221a1447c54e5840a08040ea81d103a633fc0ad81591c723c0c2708346a9c7055456e54e187163ad2a6fc84b1962312aa6ec63900362c52a6dc42d08561a5aa6cc201043607ec3778e0b00022c523fdc8170ff54ef639a875a821b215c3ec93bd29ae1dc44898ebb06d2043417b54d78f4e1f6288fc0e5223d535661f82010dca1b6495b54d38cb21e4c70f532b80c6167c6a54d478e32216a4b3cba3177a259c4694495920212546a390249eaf002c1348f568bab186430d85d52655534696886190c3617442c2862c9eb7435c7ad54cfa5a208cc0b18e7c9fcb00342c48fe4a99b161c14954cb8dce20942f554c9814a34caa63c1b30ca5531682082009247047c2e981e90da208f42768922a987128c77a54c191361d822b2c8a90cb62602133c56504ce00d2a5dc60b0c1e52eaa5fc42b0a493d1e24c8f46a97b10bc29154bb8472101411e54b9847208f4202819ca96f0e5496b54b59a2627ca199c3330a4152ce1cc814aa963488c81181e4a95f1c1c1cc8d32a95b15642e28b0315c152ae0f28a4d949a1712663ccc7128521064208ad495cb2b9452346c58d961b144cc88ca9fd33fa430d54a99ce226faa53c49f0a41529620f849b0a3d415e2599056a42b0ebc90a4aed95da2e3aa4fd18b0289119e0d38467293e269c26c9249a49227caa4fc1a7094605040d38467085a527c2924d0d83a62ce45d9890c88cf05044dc89ad0dce1c646868466a883408461b88889c934d541874467935a069c26c89b908ce148c290842b0942378e1c8906288cf069c0a09441137226b437384d90e321d3c5a48ea91c52351484985230a42104c20f842b092238e4a118e491bc6019c2335441834e10b4a2089a7291713649248522a883069c21681412882522c10c8523293f2b6c6849084a91705047b6947396924212a20c1410dce069c3a78b491d5235144f98ec109a2132c24e927f9c72476e84994230269424e0398138a0bf01f41b64e459d6215041fd94409bbb407461c4d3f8832417a5f1c24910460c225a3d09b0269069e5f181a70c422d1c93f8ddd0e321c1c0a086e901fe03ec07b83830e9e27a44268b3f168248cc6258c57133e27044f2887b0fc2234c80f88a7103e179a0d3cb471bba1c6438381410dd2069c5f180ff07061d3c4268b3f189630744e082050956122c8ed4be39bba1c6438381410dd2424a0d3d27f1bba1c640d3870717c634fc512c15d1c8a33745149423044608840e881d31aea05f45124d3f9bba1c640a086e91a7d33762728cdca84703eca114be39bba1c640a086e907920eeca398be30e9d52264cf88dca8e731d45a3cb471bba1c6438381410dd202044244a2582ba2c545128a2903aa35e4272821f044205eca11545f84d60f82a20c47d0a2949fe5a3870700e6377438c814124fb1ba4424509590ea27925a3cddd0e32050437487070e9e2d0c70e888f212a2d1c03a90b18a92168284ac1410e0e42c46ee871901ee42525a3c1410e0e1ba40d390b11bba1c643a78b3f183a315c4478b491d5247cc29387e113d22c2c5a3820103fa12a46ba86210a8a17142f14b478e0e05043748ddd0e3242c43a78b491d52223c8f989e9034e2cfc62b8c6b0a4e1f845a0899f03aa2d1c40f88a711a624dc43e84eb02712d1e0ea89e9168d47ce07d8069026146461ed816aa16327041ca8ddd0e321c1c0a086e90e9e2d247548527189630e461050af9da60c8284fc6bd0e09406e06194409f9f160c2a3859a945b28b44f481d1040207f4252815c9f3b074ca394ddd82821ba46ee87529de70eec58a4ddd936a1c1c5a48ea91bba312461c87069bbb30e41c144eb80ea01a44eb8b2b144a2c142e2945e834f1c1c0a086e909d610440d38719136a1d4c5a48ea917ba14fc61c84f895bb07f410581aa834f3774275870702821ba456e8065034e01c43a58b3f183a08140fe83b7187e10746354ddd8e0e0504374807d109113ae2758add8e0e23460a086e9215513ae38384eb15b921d66e48e1489d71c1c0a086e900fe21d40d881af24b213ac0a9817102de122c61f820114aa)) (q (ReplayFast.packedGroup 6 0x28746fb8d311436315c60e94e90186088411181d102fe05ec1f995cf19120d1c19f8a89106a20dc16d8c452112208c2f595d38da64332061c1411bee53a427395870e3a5744ae9820b07e608040fe833f29ba17ac2f183010186479aae9c1411bee53a4273958704360744ae985e70bd6151476b8cff04fa2c1c1a388350b89574e0a081d12b9e2a247048ed729ba09f4102833f060254aaae8c1410de626fc85f94a71835573e5848b390dde15142f585e32b971f9c2e254e989ce561c5568ddb1c722c2451a8a73150e572c38e8b390dde15142f585e30fce171400281d129d1572e27395870442088c0e895cb068e54ac41a88370b8a1dacae6c54710461792ae5c0451cda0a02ae2c4e72b2243b407f81371a9e2b64ae395c5183557261ca8ec8ab8f27144e584230a455716ac890ed01fe04dc6a78ad909ce422476494a7072942269fe89ca84a309441e39088ab87108424c851a83bf077cae0d0b71671077e0ef86ad0d6e30d42a485e2ab7f32242d055bd986a2a22addcb2b1e062a14a9555b98de620944a154a18de65282ad9c6f30409538e1c784b918961ff43fc90ae98f71294187455381fe04d46a78ad92b2243b42738553111e31d44f289f3107e272c1c78c4a8aa7154c38e80ff09ce04d450c8a5b2b0e353c56c8a1d133e29f467c8d311436315c7b48c1d21da56440a091fd111e31d44f287e118f620dc4b895b3188a2ce437795b70bd62094281807d29c556de31b88d2ab67208c124830f061212ac19892970a0531ee7348345068e399c165827526aa56cc411830f0956129428182e3086231eaad9c2771e061dac03991091bb5154e07f81352b6656e4adb80ff1432296c273822103a24f241119587143a29f46798d3114363da487695910282223c63a89e50fc2154c41b95bb0a0601f4218817127d956ee50c8cf3143633ac7b486f306de2094810925726c141fe9aa83048aa739a41a38981008a09dc9aa907f10463c0c747807302b2154c4ed55b7ab2243b4ad995b6ab73564487695b3139656d4adc95b301fe04d450c8a5b09ce43b4ac884ab094a223c63d906b0a0556e6ac890ed2b6656e4255888f18ea10c428155b9ab2243b4adbc9cb2b6b0e3c6ca55b381fe04d42738d4f15b256447188522ab63417c6bdc42b1af556be40c85e6ab5b22a438e8980ab5720543b555a991560f9c46d55a7902e218aad2cb8110d1568e43193cb16f1497656c8d251f2538ee71d925d22d556865508ee90269235e49b88dc84ff558c622827f0f36235c55655558b12372caaa559f8e02270c8f2559d90663beaacdc07d0fa556660aa8153155d565e736859f162e2bbc2c155958d261d6c7fe855d0f76564e2e485f4ab2320cc07f8efaab1f0eb40b18d1aab1b151c2f05139880e44e27bdcf7b10cd45568aa8866ab17219ca2385eaab13509c1024bcbaab62f2aac3c1d50e3608825e6c8a9179956160ac86ef03f9479e3fa82db23ce171205ac0bf016a04d2ac1c8332b031c648d64f7b930233cc5ba491da30620cc7bd450593762474282557f90d620548ac49e7885e01fc4f34bff9196268a3c6c78d17fd55f6030800ea3db328c8f68cde897f0c8c73782df097d4cfe4d7933eaaf7122c4ae557989163a6aabbc4a3196e53fc29284cb09a2396c20f8e38aaeb1dbc3b887d8aae71c044dd91cd0bf555c665b8a039a06219a044c9d714060222ab7c7bf06e63724191825b0556323c1b4556d8996134471c556b95d23112640d30319024c02ab4c3732a3e415c1d98da9087a0b12ab3c86910d6204c8ac4fc1862a0da43d087d48c9f113ca8a838701521a541628fc10396073412e8e630322464432787471d7d559636f86f11671558e20e842915595586675814101f6508c2e18cff0dbe454aaafc16f044555765de955b9a4a219a5e6c71d02e626045e682229d2f495c74b552984e20b121eec701138612e4a9483dcaab305bc0d4c1530351550e2b085f6aa8325e44bd871d2a91170e59589e9160a170c31252798d2a49e47239540a4f30484aac8e470b96550c93c8852aab35554aa99557a2da3042aaac5850e8e31cc8655541aaa616143a39540aaa705048a890caaaa3201c4158862aa9f29f44cf82a327562352aa6c76b2a9720bc434409f8ac2027c2d945c38b861faaaa4cb3919b9551e12c8a6d0ed5551634a8e470b66161c3eb554382424482aa0d11d0eb954fe2628b3894cb0504414882f1056186430d8c450b92162c532553d84c6003aa9dc615228e186aa9cc37505be32aaa9bcac91e06298ca88552593923d82a91cedb11a90f76a9283dd2a4554d68a087470b0a54ce8bf95318f96466aa97cb7d026d54b61ba844f04b63f8c29b552b867e0d1c3f782daa34f050441989b721e53f6e8d38a3e96e30e1c5b843dd8e02270c8f2895d090a0ecc1ee8e6f1fb60dd2a94c95d2a463f6e7ed80d90bf5548e4e1870123ca0c941939523070d549e24b84a9155954961ba8701138639bc8f28ad12a470a5c0198ebeaa43123c24d8aacaa3f096c25d8e6eaa3b018c6c9551b8dd6339aa8cc411184e113c23090b8a2a7201c8a95517900e2182a8ac373050e36a47319316aa2708841f7821c86b30974162835906450a361ba814129fe13e4a898063010201f443587e30ed61e446d1937f1c2a3aec14685c70b96172416f8293001e) (ReplayFast.packedGroup 6 0x27d21b1c37b06c6429c4e18fcf8e32307e4358c1f16fd3d169b3861686c73f8c278837b089e12ac1878243170a018c162828706ca0d8c97d814f02c6057c007886b16ee307410286eb0de63ff49424f1980c62e12735c2430589399e09083669c1720bc6224e09905631126d3c5750c29329e82289cb06ea14dc208844f0fa2020416f886b17023aa45418133054603d41388366944b1cac2c2915110be2fca2a9c9cb0aa524e66c6862c8fcf02040318bd70de617ac2f385430b6a16cc8e5858927a2053c255820489d717942f386310ab10b466b189f2830702d40c18467138a26fc4e5842d0942209426c851b1d16359c9bd924f15aa2b4c039806701ee3da46758cf316560c2c1878a8505a24d5416e88ab0fde23f44bd42d1904a24041688943127e1b4c36d8f0d0eba1c3c4be4183816a21340bf87e71ed213ac0c182491046127c18744eb8fce307426c83a7091a24e42758ad91a9e04d4849907b284628a47ce81d30dde05740fd4939891a20de04093328fcf286c7fb87e683073da40c147e789b22b5427545998a8e09244118b1f0bd60c3c43b86d31272506a2a9cf1902fd0d76123854913b5060e05a884d030605fc26c835d0272353c56c84eb93e631d21aec18306ba2e9c05a884d02fe13649fe806700e603dc61a8c75085a27943f0908f1889119631b855886bb02d4426817f09b2093e6a294a6830702047a280b5109a05fc26c8081016a21340bf81391a9e2b640c180f701f6127c16c851b08260eac9aa8e49150a0c1440882dc8307020405a884d02fe04e450c8a5b0306127c6d0418398ae107c20981dd155905fe1c18c4a816b03fc27395910282154c0618081026e286c50c8a1d1ed2315c52d8d3114fa37dc05a818302fe39a41398835106e0a84124824e8307050427382c91cce20d441b8be3049d05feac88553018602040a080ff09ce02d409b8a1d1bee286452d8a1b18ae3da40bf82cb1b6620d441b8be308c905feac885530186020480c814101fe139c0bf80b5026e28646988a1b18ae060c387871d0e360d74ae684eb0bc61b4c3af435d83061c6c38e870f2b22154c0618081028203fc27380b5026e28746fb8a191a6216d41ae85a109d715242a28f59167238221aec1410eea151c42293e50b35060eac88553018602040a080ff09ce02d409b8a1d1bee29f450c8a5b1436315c110835d106a20dc2328547049257342cd82a10092060a232c24f02810d7627380ff0aa6030c0409591028204dc50c8a5b044202d450e8df71a62286c62b8db3068e0b3413a827726aa060cae6824f83ba31120c1cc570d6e17140ee8b05155a3114595854702ae007a0bfc9c506ba272a05ac55301860204ac8814101fe04dc6a78ad9143a267c6fb8a191a62296c50d8ceb18ae307480c84e7016a561c0ee8a89030605fc0028da704ea077ca9583a708ca11bca6c418389ce1c74948822282ff139c0a081dd1512561c0bf81df0306074c556824f05b20e3c85f92330de63b6443e8427278636d216cc41f0a35093e24d9527217d060e10d81831c1628c4ac2800683bf0ea4139952a82ff139c0ee958703a2086c85b8e0b02fe39a20eed58703ba570438e82210446074432f859883bb561c00295cf0e3a439205ac55301860204ac8814101fe04dc50e8df7016a1c7438d95c103be02d438d871d2b22154c0618081028203fc09b8a1d1bee286469884e703ba0d1c13a95be83bf02d438d871d0aa6030c0409591028203fc09b8a1d1bee29f450c8d3109ce57040ee8db3068e31f416c8277188a09347348aac83bb56442a980c30102050407f8137143a37dc0bfc835106e51e462240b58aa6030c0409591028203fc09b8a1d1bee29f450c8a5b1436315c2738221044605c40b78173016a20d441b824f02fe07740ef8aad188a0936212824d0549093e0b9816f1bee02042a481df188a093c65389da82ff30d44f48c4515ea3f3a05ac4e701fe154c06180812b22050409b8a1914b6088c0b9816f044228746fb8a1b18ae36cc05a846f02fe13ac35681df0bce2a24a7e44eb844205fc237822302e605bcae08c8915120b6c3f485e482ff11bc35b91e6816b03fc05a95a10689030e2a980c300fe564407f90ed026a353c56c93af2b2205042a980ff026a353c56c90ed018601fc0bf86f31f0242fa0bfd59121da154c061806900ea03fc0a081351432296c273807f1436307462b8d4f15b2561ca74822103a235cc51482231ed20814275861f02fe289478a919f2b8e146c60d8e6b217d13aeac881410aa603fc09a8a1b183a081450c8a5b09ce08840e8958718ae01a403f807522f23b5c0ad85eb0bc61f9c27554e982821c74ae893af0402074476b89e90bd6178c58595caa75f122c86f85fd093e42264df8c1a818756440a0855309ce03fc87681371436286450e8c1d14b634c46fb958701860ea41d381d32792086c38e908929b2122c24790df93960e5486f5089828205bcae085a10a8e322463e8e09906a4eba13ec6ef02aa07f2061c0ff09ce56440a08553026e286452d9587143a37dc6988a1b18ae571406190890e3a09f410d81712b822ab213ec71d0282139c0e8820b2b9e2ab470485471dae09f44f883470af620d462250898442088c0e8817102e6573c55640c3ab2243b4ae280ff09ce05042a981371432296cac38d4f15b2)))) (q (q (q (ReplayFast.packedGroup 6 0x571603f90bf00c615b40e58697113634be3078be5194a20a4156836590d22e047548d4506c9217624d8d2e86cb4c543af89a906ca135c2118d2f0a41183e0c5867f039515b644d808100fe018c208843d089e11541d9856d01ea18243078d4d2b8a053c0df8c3d29821b4cae384a3194a26a433c87a910b9571e2928ad5183a0812ae2c1c50cfe2f4c0f5823b098e12043688ca52b83128c6b34d4d8822062c0de8c3d194a128c6a6456d913601fc95281bd036a0ab403f8081089e20a444d8063038a225411e85010ada115422794c12b7f273c43648958822226c0e7856d0946149456a8c1d187a1b4c100456d882250b41b2c9a9137e135c1a9c8691a06148a156c89b00fe0204031812906a6388c973823f047a06240c383b308ba120c0f5800f17a618b40b081cd0822113c1568829109a214c2b68869170235147388ca5112a194a156ce15055a0dc21a9c129113601fc040806308920d940e18239047e072c1ed835317a61b3430c4365913604a403f818b030e0d94ad0cc870c290d9603f818b010211240318365039a4b8c0b185d30c590d9603f81870316020422481291136018c5e985d30d9a003c11e8261190e186c1a9c36506a60b12971c1cd0396057c9715589882e4d029a1c135027200e49a152b5905e20ac24f92b50ea61d4437291fb12ee31142908d0327f14ad6417882b16922d0c6a28d25256a4fe472d51b196922d0c7548d2527be552c9fc91b118894fee7148ea901f604dc01d8222a36346c49fd81350272030c01c80f72b0b01cc61a53fb816a136484e8c33167e2d245a18f691d5235146928135260614849ef80f7091a126471c8ddb150e508c16e80150612205caa651b18e3202d48d8875127f62d2426c8d452979154e0d385528d531aa435b81fcaadf2ffc0f78488aac303ec0328130a467096c12f8fe32465550e09a813900e2508aa7ec4f929fa266aa96c1210c06550c00754fd89f2420475d80d110020bdaa74c07f17094fee9fd8c0d186653661bd9060a7f72d24754813501f603dc061813900e227a45a18d2510d6206c40588170ed60dec434882f20c14f96184830b077e095a9d7cc65061d4d1e40d8b7ca49f407c2e2855527f52ffe315873717fd48ce4298df4a3cf1b9436c8d52a3771dac4558ddaa34f002400680ec9e4b3d048984dc78dd61d3a528c81b0956371c41888668d0b1a145284eaba1ae2562653cd810a5222444ac461d80ba015430e42078d2e3294325820686c71cc43b040c386c6030c75589b701fe329c2278c39143630747b48c571e4a05041ca888f20c214fc25586f3104a360418782050bd63b641da80190c7242de12b8a2b94560572792c36301fe030c6538c391dd22dfc755886917e2469a755c36301fe030c65381a71ccf30e46a78ee916862dfc713d44d27ba354c38986d90e9d354e59c886b102e34de8ac88688daf1b5c69b4ca7826a353c5a18379136e30344d5464f8f4e0a521b1c44f06f60d8c792864f194e018c73d82e11aa645c485b8e6706f6398c29586eb1b52460c1b38b4901ea3aaa6a9cca7013a018c22783631e4a3c6432791bb1cc614ac25c8e27139a3034a808d52a377329c1b18e7b05c20dec7334ca78c9e113c1b18f251e320dec18e8ca71e6a36a41558e631f8214da653c363089e3c94327837b22e242dc4799131039a37240a78ca71ccf54b41904ca789161bac5f39182863b1f4c2278f2506f60c7429b952d1f820b1218ec37b1cc612e46d489cd058a097c18e88572add193e22783631e4a3c641bd90e51cce329c8dd837b089e545432782c5063a54b28ddce67089e0d8c7928f1906f643946538695039a053c4e188190de646ec29b848b1cc608146d48a55058a349418a886110520da28ddc44f1e4a3f8c29591799e821efa653c44f1e4a270c1bd8f352a2a36a440c8e63194e54b47e0c35706413cd61bd844f058a096c12f952d1fc63f02733c44f06c63c941bd8e7b05c23cd429b8e631b52399a79ace7b05c20dec7f1852b1e6942a68588c349e33069c4e5436386f60d8c0d38e0b93963b221b1c37b089e3c6429f8e0b13860d8c7b48b771c8540661d683d721513c6670583631ed22ddc78c8bdb1c86270a78cc44f06f63f8c27890d707ae0f5440d90191e320a1c97d50e593921a5c2a0853f207a0f5c7f14e0b86c63da45bb8a951a12382a85bc9bd214d382e1bd8e43186641ca1b1c37b089e0d8c27c90610a6e14fc40d848b136e0c3c78c8243058a1bac6d4828725f621ac0a7958886c70dec22783630a6e14fc2458e0b1392270c40d830f0616090c16390191b520a1c78c92fb029e2e14435801516ee2e045ba8c1d19d63aa4679820503f6495c09a86f30172083407a95611c2a20a4ad65019889e3c641624e0b86f6113c1b1853f0a6e122c38c8e0b139a3fdc86b8da9058a090c18282c721364a4c1b34e0b86f614fc29b848b137a206c18582c7268e03d470a8cc19c5644c21b1c37b089e13c47f18363102e207440d880b21ae429c4e189bd0e323fdc660800d050e46ec1628f3907b607340e1866b00aa36b4429895f1d4a20047ee4cc18e323fdc26392fb07be0f6c0af82c5001e0d9405b8cc1213604d407d901900ea30d470591aca033172c9b3940299831c6409c8cc11432353c4af8cf3168623ec8c1897d0db21b947474ff780c6) (ReplayFast.packedGroup 6 0x924aec827502de06ac51d8a3f1ed229fc50f82a3067e106417e82ff13f9576637281552bb657644f48c350ed645641668eff10c9576e16581d1141229540fe55d990160c0c17f876b250627a452781d113f527fe0aa80832bb6202c40b8b17188a2bbcaec8583186a167c16581d113fe2be2aecc27502de576415055db82aa020c9608b011702167c2d088650a96456457985832886011caecca81148206aaaebc3b52bb2567607a808302ce0044ace8e1d0c26167c2da95db04e6575aaedca1f14fe0a8419f824905fe4e82aecc0f5076a020c1f0824304d6004430985b52b3a29fc70e82a50542167c20c95d784ea53cc1718c3f141157464d2948cab3b28fc52e8d3f20d643a43898b39155a0b2424981d315614e860a08d251c3a21942d093a122b13f6e2128fdb24814e9619d833106720c248358a5f15294b060568a97150634fc150827529094976614895b226719946d64d2f922613bc4cd4c979a2a05044d28c9711f22f54aba8913096213bc9d2899b0f421dca68ac9a51186230486b948c992f269422888f9118244c46d6889490e323040a089a51a5e21c447c8d15182a44c44898c97112a1c3c4ac93850965345632a80831942148c29284c708c6122c3868e350e1e1d043a884d516922d0c0568a831c3a06c415282a3078a3a0a386c82910d22dfc684870d12c121c66978141118219544d2866510e2020c65085230a4a131c2318e3510523df443491ad077e2e040568a83035e0a8c10b8e929943020c56b8ad919f229f46fb8d25035e0a94151886910d601143bd87e32b2d325e46089a51226325c66f8ca108ea148c4ad92c115b521c64d288712262131c487889512b21b4c2458d149a5f23044d28411085623e44389131098e243c44a89590da6122c6a44895921e255a438c9a50cca230471a8cdf0ff244c22b6c62b0c521a7223fc9111e650d966718750855b1e9c162422b84b60eb41d784b5070e0b143d387d5052a1dbc0068f94837f0ab403f808100d201d4031856d037e073c115844f1a5257045ff862903d61b0c36683b307c606240e581c30d2e053c0b58031005217dc1b288190de621ac5bb8c1d0406122c43843658d4a270c64a8ea70a7620cc40e848b10d22ddc5bc8c1d1ed2267c101830b061e1bbc16682e304a30ee4128422b837e15b4156889b00fe018c23f860f112a08ac1b24bff8c1e2f4c31681cd039605840c48f6f03ce0eca115c4a300c601fc156856d037e11fc44a860f11362ffc3a392a90ebe30f430c86130d2e2f4c092822b0b22273c36787af13452ffe0e788190de62e7ea338200912b183c44d814117ca22545e986cd09463d7c5cf86c30ebd2e7e89989b2912b07343ae864b0d861c2a23fc1bf0ada226c03f8081087a0ecc0f58bd308fe0504697875d2982192c38589be88ff01fc0df8081087a0ecc0f58bd3090e11fc22a8411055a073c2b6889b00c62254ace8bff1cee268c0e289a9114a053c251852515aa2b5c56c8c1d133e34940ff88d5126a21aa44ac07f010206fc21e83b303d62f4c243847f08220ab42b6889b00d201d407a80f9047e30d444a8833067a456473b852313522b644098cee837f0ab444d807f010206fc5cf8411089e57445ff80f5047a131c9898d4da4ba148a5ffc07f010235342274b9f97fe01fc0318b9f03992ffe15681bf0ada226c03f869717a657440c483b32bae08f407a8bfeab5f16d42e386f32b5d2ffeace891f13461e8c5ff55d7898e4c4c694883310d22e047548d450a42575698a885caba308ec11c93132b8f03d4ace52c78c9e0b120dfc07f010257042b681bf1a5e19fc34b92c717a557064e5844f1a5256fe1ca853ea58f050444d807f17ca1bcc156806900ea128c9638b132b7e03d46b384c709ae26cc3af86c11ced56fe11c823d0c3618640c384c70b2216d46b387910bce03e44f4881e9a5f0504156889b00fe01a403a8063038a0734626875d2982062c0c384110da626fca548d4d15aa03d407c8f5f18ae186c4f485b50b22179c3c8881e837f226c03f8081173e113c0da81bf047608e4a6084c701ea57044df4b9f80c601fc30782ad11362e7c5f28365994a571c85f875f135220cc1b24b9f80fe226c69781b7173d34be031807f0c1e15b444d81cb030e34bc316875d0d7e321c309487189560e1c29b456d80fe018c2b6860f10e22f4c31681cd1a5f192c61e487180c601fc2b68d2f0c1e0ab444d862910e2073c0f586c30d9a0ecc0c481c3029e05ac0048031005e00a4ae687a10bee1bcc30a875f01ea20a4adf89cb23d621a41958b770ffa307473084ab040556fe25181ff208204d2438cd2f113621c45cfc23b0472131c69480f52b8121c6314806300fe15b46978b9f039a05ac6d5807f00c6073401794c10102018c03f818703120ab43d08295058a21bc40c86f3105221945bb8c570bce16d430795cd1136185407a88290102018c14a82c51df621c25cfc06300fe15b430781872b9a0204156889b0d2e56fc35f86c10eb218541178dc30f422e7c195876f0fa957363d58590ab7f01fc34b8189076634bc44d95cd0da218243af82cf047a56fc27655cd80fe226c34b82ad0ff2247c3af95bf139657163d0832a9a5f018c03f856d0c1e226c65295c503120eccae38d2f2b97270c72855c79b4a26ec3ad4d2f80fe226c031856d1a5d)) (q (ReplayFast.packedGroup 6 0xa443dd805f134a1bec4ab86890d0a21c46d6429184c6017c4d2890f112a256437d8dad0e02230466288f90d0221c43424263934a0a4414c8263110a1eea131c9a505220a6447c82fd1d5e017c2b68411028221c46d6941b04c52216487884f133515b64d286fb0e0222544d2856c8f7b0b8407083228adb1c045af4337a1de0da217ec9a505220a6447c84111226337c387891300be26944ac895709664e143804299934a23046d688950df625844ab891319390a46473805f134a0a4414c89110d121a04342887129190a464d282fd112a122c02f8141222e24443448685021a098e2928ad915b6349468488690ea220a4798410d885644c202fc9a51a2a017c487889512b212c486b8bd509ea0bf447c405f9a2a26943de826321ae13d417e895712221a144d28d1504c612c43dd87bd21ae13d489882fd12ae244434484b90916020c02f810d1a9e318c70e85a10a86216c0a08f2128760e044ed410d828208c425c91310f76020c34490d709ea0f8c2588bd509162954086816d02e6103ca6b877525060a440a890c103f61b640e9888485234a0c0b7817301060c041f18291187e2a041008aff0db24adc2d0410d934a12c486b8bd509ea1eec89883371686297451f8a55010606ac0aa8151028208c425c91310f76020c3448301134a435c27a82fd07c612c4245856d070204343ba878713fe2b842ad85a115f23da4a1d89fa93ff35e47ce86d927d202dc85089fb90b6276e08d8e148adb050404183010272286c50e8f691bee1fec2d0885b0ab638d4570870f1af21d2c0e986d9043a03dc9f443378106167c5808ea91e424f8a148c3e302da05bc2078c3f04e20a8c0ccc1a503f5017e4d28d1504c612c45ea87bb2262020c86b84f50f7a0bf425c814107c6122c180805f03320004001824702a20cdc52a8a3f21824a0c0fd81ab0db234ac74a82c90cbe0c142cf8aff152906662b6808309ea06646a78e1d0b3e15d43a18f2102324e7459a41998106050427a8a55168606643a5870f1c6a1e843ec8775250608040e786b3166a04e450e8df70b3e4b242d041998ada13d40cc87730f423d920ccca3f010613d41f187750eda1e1c0cc81cf03ea06ac0b6840f0522015c39941998db21b940a08083060227fc5848ae90ab6168457c8b0115ee3da44ed8c352446202c0cc82e30b7e27ea4edcea9065e276a4ffc6d90dca05040418301155a456416489ff10ca2ddc5bc8f691bee488c2cf93eb0b4127fe0a091590db21b94041880b188a09dc4ff855b0b4237dc56ecb7910d127fe0a0880b01062b8457591690b3e2c0475489f906863c840cc89e913b700dc47bd1a91d7d066607a80b703e21d0c11e405f934a44c40a087bb01060c044ab88fb07c6017c37286d90d3a06643ba89db11ee2ab416481d313e3136c55849db828238749d0859f0b42202c2ad916915c106660a083e301061a7437283010ee6535c3c887a1081e38d40b6866b03321c3c01b8c3f05c6276c6318e1d0b421fec185855b101655aa4edca5d11ee087c26d8aac91ef297451f86d90dca2ce40b98717035607d410e8103020230d234ec301048e054419b8a55147e07ec0d581d302e64bba19bcc6314fe1fec18783050542202c164908c80bf44c43dd808306020f8c02f824702a243045298a55183a276c6318b3f0a9e1534182874b1b160b243898884860309147ed405f934a44c43dd81410602017c47d89568603020c1f1877329ae1e842078e3502da19ac0cc870f006e1d2c61f833680bf1eec898808307c626943ba805f1c6a1c3c332874b0d3a2cfc5a1862f183a38742d0855b15c23e746bc405f8eda1dd4041814107c620a4180869d0c5e017c207816d033200dc7df91d900ba30fc17189f111ee27fc52a820093ff050470e93a11016565a4f8cd8b0e2e0cde5a48e29043e0cdc10e405f8eda1dd4041814107c609c4148805700be00dc7df8c3f05c623dc79d8d8a91ef00dc56e84db192e22141a1871326b50c061f186550cce19ac20782710522015c01b8fbf05c62b7464b830106860a8c54d8c1d233d0bf66d689510cca337a131c7bd1a2a05044d288f704c62f543ba87c90df625844ac87bb0f121a2434286d30c7e36b447d80830caa199c332853b098e13ec27c8d8113260ed41f08d4102ce00a430d800b002203d45fa959d05fa20c413b8f5913fe2a740b7857b13e1350613984191a8234fa19bc337192d0c0653d8a79150229f460e8d3114822de41a1924110ca0c0486082e2992f136c080821926aa1d2c9b582a095bb00dc4ff810115ba21945c080ad150627e492082a10682091c1714add806e2b745298a9d16820d043a583010e26452256ec03719f229f49208fa50542091c181935505fe30fc8cf8a57156527fe1a3918f15362a746988c1d14fa2dd41508865048e0c0c8cf47bd992e1eea131c77304c61ef247bc91309de0a664ad913319bd098e3b987911a2a05044d287bb11ee1e843d2925d11f6244434486850106574431386550cca0a6471a84c709f236044ff89610da6186c07a82631c7a378450d8a1d1dd253b43898c1d19f229f46fb8b7f15ba16840a7863907c233fc6d9824315e2510a6d9cdb310ca1fa43bc8e5a84c70e34087918b01ce098c58d49ff8c360ed43b987912bae0bf40b3945e85fb055407a81410106004430985b513fe) (ReplayFast.packedGroup 6 0x25fc4c081d312162ebc2d6cab911662cb22d2c341068e0b2405d82ff12160a845d780771655063e2d2818f0b5a3622351d3f11c7116b60c78ded0b8e46a42c486150e6e18a4968916d1fd2169405281410d4609bc8a885ad0be91a8e0c78ded0b8e46a42c486150e6e1b1c31492d10e1e3fa4414916d01ce037c2d287d30f961efc42987e10d460e4c5dc46a389ce050424f91fd13a62b5456986a3183a33ac67986eb269e42ca0c7c5a51bda02940a0868311ee157c2ae862d0b0a3cec8d480df0bde395c0c7923f1b1a43548cd806104de45441578bb891ef169405285b30b1223da2d2c0a50b4a1a0c79d91a90be63d962c485b29e7737b499d4f2d8bf218042d949398aba17b449c45a59bda171c37b86bd0d86186430a8589235217e42b0855f001e214c2d280da9bdb462c07285611bda027c79686829bdb462c2b080e50c0617e2440cded2896074c4868baf157222045964f31988a396c59c8b95273d1eae5b1861b0c2e3fa4341862d0ce205045d685cb001e162403085b30f4e157c3eb45a58bf2157c0a085a50c2a466c3fe87ab06553cb62e385f8951b0ddc5464eab8dce395640c8d26919b1c3c8cd8c28901f244c757426f9f9e1c640c684d904de206440488150dd2346c8c18d7d105e2d2459e8e5b0ed638a46a28cf317622afc2908ca7076e123c21a83eb07d225f410f81d5121509beac1811b1f9e0634137829b0f7638ac72a8bc523510a6e38c84d9101e46248c18d7d105620bc5a4829b1a8a329ca86480f82361b4c925837701ce17ec407814684df046c0c6845506fa31c46ec88cd2352039c14391310f920b14715826f242a3aea72ac7bb175a185c30c8585253a38126dfd50323f9346e38c9188994f4cc429194a5091e329a65cc5890b0a46a48be4ca78826376a4aac10304ea36f2337cce31ca906360698381073206344d88833137a272438c9508833f03d40a2418d81a60e641c6818d1036067c337491d81162fea0cfc0d30732067cac183808e4720cc8d6419f81a60e641c6818d10362074229805f1122360465c853a831b034c229819f031a1a143918911194e14ec86b88c3110b1cdc66f472381a60e643918955070106360cf80d307320e4c229818d0396008c73e80a5110a12dc86b816b0c521a3c32588f92aea2ad4461488581a60e4c1cc8453031a072c0528723033e0e0429d872d0e3220cc4338b7519e64ca445288f911221a3c801472d9b022244aba85cf91f226442e7418d8e46067c06983810732114c396818d21ae346c29d83af112251b447c899112b5063622980d307320e040cf87230e5a10340c88405031a23e429d868f0c5a36fc374891d110a475a6dfd1a91b11346e86b83b30a7613bc4aac71910660d92396c6d30e5a435c29d89551b0220cc671918292ab435c29d83af112251b447c899112b11cb6206840511f2255429d4723833e19be34b845315f61d8c3b086ff194a19bc8018407912223e20cfc0d30732378434b840708a6346c6df872320061034801872d02d600240cf4dbf88a6101c34b8d1b040e1d8a68dc6270e4619dc801472d9cfa346c31390f8880f034c1cc8453075a101c29d83d907ae378434b903e8e0f114c34c80a50399101e1d683af01a60e041cc85151bc2114c34b87630ec21cb435e958f0c59034e22980d31b7e1c1c203946f0a8212d41eb881b1d55101e38380d31b7e114c4e489b10e32101c29b84b50b2b206c60f44079362101c38380d31b7e0eb41d784530a2a16540a38f7f01a626c44e487190e0e546c6df44078e0e034c6df83ad075e114c66984071e5a27244d887192a353cb6383845301a60ebc1d68dbf19a6101ca37854107ae3aae81e86971bc31bac693470781a60eb41d784530e0e272c872946f0a2a3342203c40702821c1c4e588251cc61502203c81b1032398c29b85411f8a14544d840d3880e3c644de8de110362064073814d014a334c0a480e701a5378620389c913621c644de8f191bc23cb43738ce69bc3101c4e489b10e3226f478c88332a11265e40d881901ce0c92203c45328de15047f18d8108ea1454203899710663784ac086969bc351bc7f184530a8211d46c08515080e51ac81e88f90ca2400a4cbc4530e0e1a5c3b1899712aa23e26dfc3ad075e114c83990d7137a51b26d9c30f207217aa6a4c27304ee485a68ac88b192f2ce45c543a98752519c10243a9992e0ea4268852115aa2b6460e8f6918ae3494100830f061617ac2f3886703aa07443f78781203617145849158992f325c64ecc571b7d325e2f586390036358c290852509960eec5db842b1ee6317600d83c50f024ae25afc6e916be332c1024b5f8c72317257bc41313ff133c28d49fb840a08040f28d2b148e056c55c49db92b2374ca8348958c3203d47ac882d106245643b58b091bb61714139941090e301ac20c8c3e8b9f230c4d28eab134a017c46184c712b2122c23a83b30976341c667436b9ac6148217ec07f29d604e2148c4151c71098e3748d4880bf2694131805f118226447c3405f8522098c263805f02820bf4488836b0d021a1408691310adb020c2918ad7194233e46fb9291035d0dae13182fd1226244414889a511f210441fd8cc51d5e30543dd83b301060f442e78263098e017c43885231b5a18b456b836b0ca50bf613189a505fa23e4662895885fb))) (q (q (ReplayFast.packedGroup 6 0x9a62e48e050bf24e142b0870f231617520cdc0c5140216948658d6102821f5c3c885870f4e064c09e8a1f04d1064e062818f0862050442f85a5219605147f486170c3646a406f85b50bde17c4387803700c216cc0b686710c5a18bc321819b0e86064c1198f9b07020dc429289d3058e2b5455a8f6910360c2a7cdc431073a20cc2ee869d10c6206c86b895f11f647044058f2d9cb61dac67f86d91f322cfc60e86bb218207644f4469d97022de45bf80ad133e34240d688dd225e1d340a98c428bbb1fec8d095a6833719c4316862f02da1c3c218819b0e8a0ec41f1840505ee0dc41ce869c8b4b04fc7e74269831e050406287d70b0e1e8c3c88d61293e05142b0911f01ea046408d85f90b661b4c2da86070bba19542188d43002216947e58269076a3cb26a1c16f1a853cb62188c3513d2322c3128b2303fe30fc0b884e104e606b48cc8f05947e3c1453f8f9b22b109a6134816900692c8e2188a53183a33e44cf8b3f035a237446d874d02e23cb443f8b229f970b2c0e89376943f15747e58ebe940348a48b0469d8b5e27f48628a91152a3da467c8a5716ee06b479d886302a63f6c50f824922b116be40d880b102e26ac3b58c4512ae23ec2d78ee50d3a287c4f4815302020b2c0e881ad19f22802772c74d167e2d2460e80ad040243047724d6181ce35848b050399e9633964198ce49ac3039c062818f07120e34215903d2072149456b8adb133e34246b0903f175a185c2d185f8a07f3f3c06281410fae23742c387a70c2e186c2e5870f0e9a1b4c49a911f22fa003c33880609ac3063c8c58561223e17e43698d61175940f6865813f224140e61c6818f071210ac6b28140943f2ce40b98a1e9fb743147ed886316ee2e047b48a8325820c1c14f806b04e60b8a7edd3a5053e4b6c53d4fd7848e4ebc8604fcf818a352c2d590fa943f0b8c61f8a1f18693efe10f81f3035934360ea8d0c9f0f16143094f7f8e8e421c2c285b29ee7131c27389ab1c693cb6419882d117a2e3c55b887f162d169638986d903aa1d342d28b4909ce38a4ac34ee583a230fc51e8b1982a606b22d2c6d90e9a2cfc5a486bb1c5223eca098220818b03148c5860901ca141e2b085f8818b16943c387c71632031428385f90b96352c0a24aa1876a0f840a7816700222a843a68b3f1692307405681ad02e205bc61f81fc95432a8459181fc98e7422c14f4b23949e294c6988cf91e5a06b2550c20f0422082c5508f588a0f063c8d485f1011e472c2d985dd0e8d03160c785a50f961f1c2188b190f0a1e1c3b787a1105205042fa8c730b8e033430280e71a9616cc60880c50a0e216ca3a849f0a4a274c56c8ab51a4a47c2283c14101ce46a42188829065623dc2838b230a02540c292870d166a1bac40d81cf10c6509c1004b2383e2052c11e839d09f5141e1d881930a0e3f5a47bc48b093e12ac4d589608e1b26ac147d0d712c103162d287870bea31cc0668d4b029605042d287c70f0e17d42e38b1918e603346a585b318221f2c07391a90b6a1e143b787751052063c062839d1a8e216c47b89d324a103160a08c11006e10c43d0882907020cac147862d0c5e3dcc47b89ab12ae258447d848b21ae16bc1f18ee502e6031413b870d035a28ec51f8c1d1ed229fc0fd89fd03a2074c40593ed00ee3c0a386c15302a230fc171870d143f04044f8c21d14122972386c2e31e0630d44058aad164627c2062c0c50aae1c340a981511c7230fc17184db1562287c1a0470d835a28ec51f8c1d14fe07ec14f81d326a9155e5738d730aae01dc0a8870c9dcb05042188b3919fe1fdc57382770aae3b927b9c14108621c5c3898b3919fe2e5c57385571dca09cc13b8c45117a202cad14ee5818a322c6b980770e1b091c00f8a7b05450a3e3d0832b006e10c441486550cd60184138828f018a0f8c772871319163c147b981fb230e122c4d5870c9ee7293c5298d3119f229f47d281ad00ee3cb610a82171eb13c16107821104160d1c550c1ad14822a82772c43111ee26ac4ab896111f6122c2d78c8b0ff24a0c0fd8b3919fe074c5568d7300ee0c023fcca53183a29f44cf8b3f237d16be0ea86d9158a3cea2d2c7a1031e05043b985c9163218542d791a901ce023c796814b07261f5c7b985f50aba4b4486a814123361e841c987d710a61dcc2e486150e1e1fe441484e711ee26f42d2895d0c46075436c848b1dca04047824f738d7a17cc34085b29e77075436c82009e0b075436c8f051f313cb642985af01ce466c4148141093e540c7c045af8f421dcc2e485f90ac216bca4f4f05967e2d2459e8c1d1c5233cc10f897f02e205bc0fe8ded82a2457a58cc5ab0b12168c2d391a91e5916960a088290f421dcc2e485fb01ce46a4429919b0c2a1c3c47b85f50a861fe43f087d70b4a29e61ce814a91ef1bac2dfc81b19c916960a089bd12ba255c24590d710ee0f8c58c84e7028200dc2df8a4f14a6295460e8d3119e629f46928b3f12fe218c3a685a50dca09c478288f68b7f139c0a08037250616fc47b8a79288916fe9418141006e05b40b9806119fe09c458385bf018a28f48a4869d80ee1a7253cd28309ce23dc51c8b3d0e9a29e45e78e29043e07d40d581ad00ee109461f4a7989ce23dc53c897f130216b45d7890b08e207ec10f815114ba287c2d28c7d1e0523de52d8cf3043e) (ReplayFast.packedGroup 6 0x46a403188290e02128c2928ad715b233e453e8d25054a0a8c431881b100e1dcc3ba814906ee09dc5648a63248209623c5c8631a0617f237dc78b235217ec03188290df603140a086d310d22de45bf8df71a12167c3a485750e1e185237dc0c5235217ec37e91a90df6290c2fc478ba352459237dc0270bf11a7602680530c29180e38791ac8b5f1b4c6e64557911a017a134c3d104d218a406285c701ca18ac3a393b084d30f4407280e70b8e18a43158829018a09a42d7869d0c06155c429467190d219c42cb469da35203948c585c70c524b4430a805d105218ac073814104d2466c2fa878b043a1bec4c5823e8b5f20a431583d101ce031407282690b8e18a42d786030aae466a338caff16fd180e0a08829065609a43b791348b5f050441485a59a8e46b22abc7870be90876375821c87a3171c3158829028217ec3698dcf0e8d0a2e26a8cb684d305043698dad043b1d4c40d8ce2841724e436185610abe003c3b987fd01b507d621594bf19f606c20e3c43119ea218a0c9c7f31219063e0568bce82d326c46c08e74827b296405681ff041606b443881aa818b031409e90cb19d2462c7e7413d827a1f2c3e387890f0e1dbc062818f0282064c0738bf70bf2087436985c70b96003c6a580350c9618b42c285b32802199430d811b16360e349088adb1a121d3438c867102d20ebc25d8bf4832704f43c48787018a064c0fa85f90b8e172c6a5821d001e00d4325862d0b0a500409e8787018a064c0fa85f90b8e1e242e58d4b043a003c01a864b0c5a16142d986650c36046c3ba8141038e00440c787cb0f8e10c46a18c3522b21b4c3c2816907ae0f44550421d827a1e1c2fc85cb1a96171c06281150b12287c2d98cd50c3507d607291a90be2462c7cb41c7832604f43c48787018a02dc6a581c70e1e07d42c48cb92352003c2fc80350b8e4cb20fac6d30c26186c2da85f101ea462c08d8035029e576a0e3c1d1016e352c0c781930da604f43e387cb08621e1c3ba80c50e9a2cfc5a48b41183a38a44cf91b303fa3e7446e84ab094a18ec65c8dad111616cc5c186651af2186c07a9512833720b44188e20832704f43e5818f0f8e10c43c287870eea031488f85f517ee462c2da85c723523f3c01b85890c3616cc38786650c5a18bc0cd874311ee071c375826902e607d446e88db114a22c40c981d1043a0a2c2928ad515a6307452d81fb043e054c2658aa4843b040416589f0832704f43e38141031e03143ba87850f96447c8c58bf723523f3c2c4861b0f0e17d42e385b30cca18b4317819b0e8609a421880370e1e23dc0e3817303ea236c45688b1114a1bac2da821d03260a2e4d5828b0e19064e09e87c7031e03143ba87850f96447c8c58bf723523f3c2c4861b0f0e17d42e385b30cca18b4317819b0e8609a421880370e1e23dc0e3817303ea236c45688dd0dd614940a58ad7032633e413881ad0aae054c5c4888a843b23dc10e8a790b5d087686289fd186a3da48ac8b7710c507d637588f70e1e00dc5ce8ba71ed202b47148a831a8a3e940d6852500ee054c0fa89ab0e1a087c10e895707c6263c145810105c6136c83f428b87620a2a134c431006e1c3c47b81c70db21bac8e18b3917162e5c13488db173a2e9c60e80ad1c522a0c6a28fa50a4a01dc4d5870d13d2255c1d883e303a2263c0fd81530346376c10f84db051509a68e186eb11ee00dc21888a504d2301c46e8ba7015a2a0c4fc8d451f4a149403b89ab0e1a27a469783e3117a376c3c98c7d05170e0414594fc84d310c41d28153060222f403b879b13d21fe40e881fa838f1d3459f8b41183a267c79d82050402236c77281d11162322a0cdc13d0f0e17d42e3911f231603145fb91a90b12186c7e785b30cca18b4317870f031e00dc2da87cb02821f1c21887750e8a066c3a68b4916862d040568d451a4a267c46e88db225e22ac45381c72072218c4b2882b12e63cb429184ab0461071e40d880b1cb628cc5c481851632222a0cdc13d223e462c0628bf72352162430d87870bea171c7e785b30cca1d14316862f0e1e00dc0c787c702821f2c21887850ede1dd437586d9156a274c118814b106614b4299895f11f63f248e0848719fe1ccc578816d0afe1a746dc880b1cb63a3c13b8b6120a504f6062818f028204f4245819b038e03948d480e72316023c2c484ab094a127c24990cb0c2e3fa430d85ef0b9217c438785b30f7e1dcc33284310f4e18b4030864302da23dc4af874511f608c441991c104d207e48e181ad1bb628e4271827311562832134c74d20722d24405881706062a0c63941c7833604f4062818f04d204648c5811b002233a42b0911f219617e42da85c90c0e180c3df8773143e16cc34f91610caa10c436980f5091616941c684d524222b4c56b8adb1a6229f44cf8d0911ba236c3a683c31e96123c6a4829f038e0cfa338c9d5202d16962188d430f461b4c24f85a50e9a2d044cf88dd078612ac7b991988b4b127c32a81410f461e443698f4b0e2610c46a184ab094a124c4d58e35098e16940aa8b232bb607f461a820b187e06b41398f048b4b33fc59c8d73155a0b2c0e881711412297410d42699f9e05120cdc0c5033504f6062813d03372eb45e291a90bf215842d1918b0c2d04f60628a010b4a432c6b0818f03361efc1c985c9085e09a48d4813d1f2d)) (q (ReplayFast.packedGroup 6 0x280696991270c2527ae0a2811522b60df426b814110660e24062860d13d627c62ce870093d742ec3ae428182820e241be8833050127562e387250c31262e0cf89650c32186c7bb800e92cb067c08792849273050443588690eee20c48ac8ae915e646045f6490990363782467ce05226121c640d87f78d1e017a37dd1fd15b22b6c6928d091c4d067e3d0819e8d4f47ec3a846058726456a2cec81b0942341443142818282135c24f852115b23494431880b102e1dac4f58ac915c22b5c4cf8df719f22b4c698842f24b2236c46e88ab23021674041806d050227a416583408b4b0504255881b10c62ddc5ba8b791ed233cc4cf92230b4917068b789c90e4a1bdc3af45a58b4a12ac0a0881b19d649bc27395ad24ae33fc59c8b072ac6170454f925e8b4b12ac0e982c926dd0fbe38089c30ebd0d3e0248043068d09a626b8cb6833f0fbc0cf85a50c0a03140a0811904d220a473f81452352037c073849f069e061c02e821d12ca233c3b986a70aae0cac1be94bf19f63e12353c49f085e46da1a7c49f02324dd4387860b0e8601841a78dc51f0118161f7819f023209a444d814501be4dd42d283ef033e04640a280e7093e46a473f889b063609a441480c50282061c02e8195119e1d1c3ae8689085e149456b8ad919f234947c2886306fa206c19589a88b4b067c08c83ef028239fc0a283812352169444d863306360cac2968e13119d16be22994588b4b03140a083ef033e181413488291cfe21a45bf8d0916f237dc08c814501be46a40728381235a1d4c38786d30d4e1b942d2808327ee061c9b945a5828216842cf85430cae564c195894a833f169406288710282067c13483ef105216bc07291a901be039c8c580370c0a052c1c08869235a2e045bc8b7f0e1e1c5c38c8713150627e46fb8d092336213c3a98c0d0eea1b4c37291c319fe2ce457886fb0b6a1fdc30481011ae601ec123859f054209dc2c147f79766138426d8ddb1212109c12287f704ee0a7a304c347068a09dc75145af90e205041f78829028a182443485af0bf521c61f7819f0c0a05042d2882910e20534a4f8145071a0e0407a86090bf61b4c3a387010caa12ac40d8aa3291d21c61f7819f0c0a05042d2882901ca46a4073918b006e052c4f8838110c62ddc5ba8f6919d633cc319832b09ce56b43f08b45138612ac18792572446170e12385c28c671cc44db831a8c0b0e4c0a691a92356039a2d2c19f04d245bc0a0882910d246b45bf87191a12466c3a986eb0aad067e0cf8141105216940cf8633028220a4302832b1c0a1b4c68d46058c0a0504414919b0aae1fa64348b811a8a0a2a319c1411052039ca81849f23fa148426c885a8c0b067c0a088290c66181407346338282067c1f788290c662a3426a91ad10d21c645c0919b1a8a4844290838904be4c62319c141033e20a4302d1ad10d2351c8ff8b80833f0fbc0cf87010c661814414814101ce127c26c95048fcb18ec102478b83aa1aac100419f8c0a20a40a0819f0f16039a0cfc60509b20fbc414814109461f943f485fd15a62b646988d2510c655444098a8d15aa30740a083ef10520cac70286d30e8e19540cf834704ee396ca7247e987de05046ec83890656051c3fe921d23151f96302882902821e2e40d878a8df718547ba85f48c0b28040a0885b07de20a43028a03051518ce0a286090bf518160a0881b01ce527ca47814487df18141f7889b131518163f486fb011a01341f78269011618cc062814100a600dc03188290c0a1a7446787730eea21c43f2832b09aa148c56b8ad919f229f469288631272018c0d8814113aa263c4038a01935242f24eac39d02911f96414885b09b2148c5698ad715b233cc67c8a7d1a4a26044bf8d3f0546218c3cd87e50deb0a0c4f5876a8c0b1fa437d808d009a0fbc134808b0c66050403188290c0a3ff4398862f0dfa17ec07383010dea45bc4f8886316ee2e045ba8c1d015a2a0c67984c5054a09244ea8e9109563bbcaa449f18282206c4eac9c316891bd6180814109b2127c29181f515aa2b4c56b8ad902a230747b48a5b19e633e453e8d2520d61fec4c0897f035e0a8c43182090f361f9440d820115921aac59886f48fd31c3c3f4898b8df6014c026804f04d2482a3f4c6fb00a6013438788cf0ee61a7404683ef04d2022c03188710eea1c3c31980c5028220a449c814913160ddc26a852315a62b5c56c8d3119f234940d781b110c608541a287e914fa263e15182a504ee0f1400c954693170504414839d10b61c6c26c852315ae2b6467c899f1a4a06c4431881b101655cc69a90ce927305042f8875d0fba1a22438c6fb011a0fbc13480c510e20502319c42b086245ba318c6330e3d0fbe0a086fb011a00dc006806310520fbca7d87170e321c4c6a3919b10d21dd45c08b7916fe2a0c6fb8d0923a64cac3a9863119fe2b9c578855b0b06007413b82a087df050406288290df60fbc029804f009a24e44b2c70f29f124e60a088cf047e13ec19584f687df022c0468037001a018c21591ad10d215b45c08b7916fe02b46fb8d09035e06c48e9932b0ea6197c10b83ef0c721a9c74a46fba3521bec5fd48f78dd6374237dc6fb0da61fe60a088291b9d1bee37d85cb028234b413480c50ff221c63ee916e8ff346a45fd86fb0b96334c696842b0282003c00885c90c12) (q (ReplayFast.packedGroup 6 0x36b2320d18b018a067c00785cb12ca185c33685910eda45722d2c0830ead0fbeac18381085613642b641dfa316067c4b2800f00a6186a025c19f07de012c0ef814519a6172c89441df83be067c02589d515421694251814107de03140bd842b010652fc56b8cf91102190437e87471ffa259430c861b0b6a17242c686730b1619d4007877300221dd49ba879b202a1f744d7479b8856128ca5f8ad714fa0a9412182a315b2349456a8ceb2aa213643f58625167229b448e8c450b3a09dc12c8377076a12fa320c5a502f62a8425194bf15aa30743208eef154205042d284a302f652fc56c8d25018a220caa886410856020c56b8cf91102267c53e8ad319e62b5467581df033e012c4ea83ef24be1e6a440c15503611e6e0a080c502f6554426c808308560a8c0cf8b3911021c3c48e898107ea1e6c45d491d88560a8c13882a5106620bc6228813049a09243bf8377127e3aec75293ef05be0f8c2874881833e259430c88810c35220e0cf804b13aa0fbc398906912ca1864440c5c91b2d190655085a5094605eca5f8ad719f20314041842b033e012c4ea889b12ca357c9ba41df833e012c4ea8aa10b4a128c1f7817b0caa1d1c0ef889b27fe05144b2875d19a64dd4a6d94bf02da33f20efc5a50caa1d1c0258aa109460fbc0bd80c5123a05f62158083297e05cc67e404b95421694251814107de03140bd80f50232462c08d89eb0516004456a8ad315b230747b48ceb14b634c46928ab515ce20cc41888810c46012c0be864113b905f60e981d113d230d43b588130ff6077a025c06f04ea05f42bc804a83bf2ecc544890d03be24fc4418aac9103050408d817b07de2a842d284a301ea04648c589eb05162b5460e8ad31a622b646928ae7106220cc55a8a5b19d6004444086df0de255943188bb3188a088c9e48221121a204c0e8893f147a21e461248818282046c0bd80c507de2a842d284a301ea04648c589eb05162b5460e8ad31a622b646928ae7106220cc55a8ad714fa33e4675801115fe0744440881b10264564a9b806f186922060e881d503a6128c4a38943110210ac9304aff8b4a0464550811b05162b5460e84a304012b9e0a08ab50022218c1a3881304ee3c0c5529125188a074432a956504012ad64169516954b171c37b85fa9547046c087918b071a484a2d2c1410b4a1702550c17b02820fbc06287dd2ae5268e445825914da2e3248ec91d02890fbe07383ef093e05ec0a091a9006e03948c580df033e28042e1933f1ed613644dd8cb70b3a206c56a8ad3105e20ac60e8f6914b61fec185830f188a091c61a81d1236602ec321c9dd2aca190632d82208c671cc418d45c38282169606287dd02f50fbe0cf80e52316037c8d485c10c6628042d285c30e020fbc4e186432b263ff4320916a8b870e042738141106605ec07391a9006e12ac40d8db916ee2dd47b48ceb19e6488c5cc830f24ae56b42e1464381ca462c319870107de270c7fe916b0c82190c92845a5833e46a4072918b01be280431985c10282039c932814b00a6014430b861b0b9217bc2f88ffd1fba20cc2d289c324a2190c8b5417b82f60e4c4d18605235646a254fcb9517da2fbc31b8cfe94f3100c2058e34943f1dbc3b887d48eaf4bdc3a8417b8282268c0bd8a1f1a5a037c4b2915b06fa1bec3ab4a1f82f6268c0cf8141060e1bec08c81452352037c3ab89f193e2186a3abc70f05031c8c3a1417b85021cc44b28d2d060e268c0bd87569347039c1c4915a8eaf067c08c8a0123520512183c11b06fa052a0bdc2810e622594696831b0282287c65b8ad719f22b546758f69183a268c40d849f267e20b4418875701ea462c008817b082e108c18382c91c72376c72d8bb514bb21e49a7893f0d562432183ccb715aa3da440d849f061505ee418882d103632dc56a8f69093e488c56b899f18d23794418882d093e206c65b8ad519d6495c56b899f15a6296c7b488dd11b631a443e876b1cb629b412b8307059238e46b7817b29a607544ee4a4382de06ba3abc141134620c4398831b1036127c99f819f018a051430c91a9218e17c477780370eba3fd43ab842f24b1287e140873112ca34b40cf89eb028a052c8d4837d09aa28024f5c11909aa046a4d1c1410e620c6c40d849f267e067c431859d16ee2e042638ceb1a8a1494208842f134642943ae8757023247f408d49a386361b4c3a391f90eb2250c0e588fb0cee268a18dc9a90e021d7a140c19f028227ac07291a901be039c8c591ab093e0df441984d7140247f456a8ad315b230747b48cf31a4a0a0430d870f1ffa25fc317878b14863dac2ce89ba850327ac0738141235246ac1be819f01be03948c58a0123fa2b646928ad319e62b547b48c1d09ae20cc4ea849f018a15d42c6862d0c5e0c6c387897f0f160a048b58a1f1376290ead39246943f135c419859c85030df426b814110662f4c3448f0f05010c6e4f591a90b1a1d1c2ba80e723560df40cf80df01ca462c50091fd15ae267c4ea80c506361d743ab8689085e423c1404a019f4e226c4f8c05d26e127ae4f8814513d604624f8c2c122b527ae8ad819f028a527c00889f113d628024f8c0f506fa135c0a08833071203142e3860713e21d745e98689085e2f34a5e8ad315ae34c44cf8347068a236c165879b29e60a024f8c37d09ae050441989f10711) (ReplayFast.packedGroup 6 0x38d46148c91121e2444489850b0ee618b420283ee8b87269447090dd0d0916c640e8c1e87532074374849f07511636035810302de09d44f644e19fae1fec2ac43f9894a0a6e0a98204833f138420c817107f105ee1228c7a827b376c71c86250d5216e4a0e40e5934a34bc5ea88f881bf0504062819f02f6012c01980e52352039c8c58037027a037c14d870f0b86063460f870f0ea22d245a18e1d010602b469f8a8314b2050440b880b10360c042cf85a10aea3fa42c686552b2e0a84181824729a9163631687450fed162e0418431098a15a6acb82a285370314025813d01be00cc0bd814101ce03948c5819f1316186c2ba87dd031a020c2cf8df716f205042d2886b0e32206c2ab41df83be050206fc14102f6012c09e829b0066039c2b4842d01be077e387873d0e6e307c438862c81bf00cc09e80e7093e05040bd80c5033e03948c58569085a104406f81df19a646a430c861b0b8e0174a2c45698066039c24f814102f6012c09e829b01ca462c2928ad515ae2b6456d8c1d1ed2267c6928d091e761fec43588690ea61d4440d880b0dca1c3ca69898b11b6155a0efc42b297e05f4650413d806603948c5804b02f6067c062814103be15a4041813c8ad300cc07381df093e012c0a080e52316037c8d4819f19a6061c4f8870f0e861ce48d68751256a51645a484112409077e0a0804b033e00cc8d480df01ca462c4f887430e1e05ec07380c503be4444391838083bf020c60f858b103608c2019c0c50282012c0bd819f03be0024019811927fe15a409e8149028a0e040a0858b0e1e186c2ba859f1bee2d043a986d317f5162e3ab91ad0aea20cc7c64569812e24aa09ec42b0ada04f42b487570ea215d45a49391015a2a0c6a281b1035e0a8ca5f83c10cbe011475c456988561c3c30d85750b3e2c040568a831a8a06c40d782a3297e0f0432d84631d2504f621584d709921d0c30d85750b4a167c58080ad150635140d881af054652fc1e0865b1d2500ce019804b027a077c00586eb0f361d4a019c17b027a15a421680328ad3077c09e80c5009605042c685b1012e1c5c326858b15ae2b6456d899f1a4a342443588690ea61f8c36980330ad2236c46e8aef0f261ddc58b458b8a46149426a858a8c9b1634387819f0096077c09e800b160237dc6a28b410a461d4c4f586d30c32186c75f8e050b8e3dd22d8c04b0e2e1c3c0a0817b018a067c041842b1942148c4f582170c3606bc2ba92cd147d1636062804b027a05040bd8c1f235a1d443f18b49168602b45418e1d0b1a020c21585a50b4206bc15187790cbe05bcacb458d809604f40ef817b0ea22d246a28097006610b490885250b17127c5464033828203140bd804b027a0a6c0ef800b0012067c4d2805f0fee15ac2c6862d0e7a23048bb8c91121e244c4a6894f05f21bec75f8033064d0fbe2c586788537136438c8d0b085a10ac137413d8282012c14d83ef027a16c4ac1811b0c830e040a445b1818a067c0ef8009135616342d8873d1b5a448a2d8c0c5033e00244d5858d02f60504025874b1682267c5a18e1d0022307c8c485b1114a190473a89130c9a224c02f464d8282236c469843103ee1ddc2d0947b255a4562320c8a5135613d46c0899121ae15ac4ac887711a516c64d581411c6a36043ee856b9122017a2b3c73d0b6104f602580c503be0a6c1f781410ea62d044cf8b431c3a34945a48a830e261c5c008817b1a4e21a43f18567010616842cf87790f2a31145968af316722da4a218827060618e4122813c8acf03140a0804b10d21c644d58717255e0634a3d93f9127220c472d8b9517dd0fbe14d80c50096077c00580090282067c36983ef245a4abc1c086e50db2560c4d5858d0ace1c5c67f91e715e22de46fb85699d7e38142a1856b253e1dca2b3c1410da61d4475f8b430ad23494316865523cd0fbe14d80c503be00240cf83ef1356159c2c6c7370c56171c488861318521ebc2c84567818a012c369817b0106077c0a0856722c60e341c0923b0caa37dc5bc91e687df03140a0804b02f6560c1f7926a8acf18b42b48baa8537012c375829b16fe34243a9804a85370504721838d154605220efc04b0ace1bac0a0829b2316527c0a481df071a1c3c40d8ce68acf0a6c8c580c50282012c0bd8567131616342e1864d0c820632326c29b0282012c062817b0ace462c4c5858d0e1e1c8c118458d82821cf439b862d0fba1fda2b3d18b028a159c2a1918b0096067c0ef870f0b1a00342e58bfb0c2e19b46d6458d801e474c6fc87508acf159c8c580c50282012c0bd819f0bf23afc2e58dad001e163430d94010e7a0514045864187de05222b3c5670e063afa14dd18b033e1904006829b1316186430d876f0b8e16347ba864d0eda36b475f476d981a012a326cebf0da61e6c6d6429b80961c3c14d87508ae71cf439b93e700bd0a6e320800d0282012c0bd918b018a067c5a48b431a8a349470e886b10d21f8c3b685c70b920a6c75f85430ae618b432685670ee61e4445d93ff0b4122ee0a087452aee017c9088e1b190115ce313873f0e7a15cc26c882f0eea220e653876a853703140a0817b00962d0c69288690e1e1b4c3cd8dad0e7e1cf426c88331afa10ac14d479b82f605040258b431a4a21ac5a48d451036128c7d18cd312560a2c546476d8c2e17e42fd866d280e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2e5bc8df7216235ca103c6970ec1034e1c680d32231070606283af076207041c680d31cc641620e0c03319a60b9423080dd04de00240e08413083e376c5568207081612cc192813f05162d0c692886910d620b441895ab01bd0a2e3a8828b0e2e4d22145c70f075e079c95280db047a062c98991fb0ba64bf2103c0090382104c230841f1c720ebc0198cd301ba09bc05280c5012e081c2208b811a8a0a2c08884411702351414581e705ca037406d85b50096140418b404b88822ddc62b804b10321bccac682da91df1a5c419853c88832ad4a7f88691062396a103c69715f626ec65990031ffe189c10341c18066334c06e826f0012018c0e043178e6a08f2137c37716a1070617280b703820c5c29285230916128c26384d7273507062308ad715b229f469282a513b6090c2598326818b00cc66980dd0116025c00484111d5e114c0e08441037223bc1378391027e031406f8b19132a1ba40f392a50f9a1c3c6be4b19937639ca137c03319a63abc06e82e5064a122c22980090066025c669808b1d5e110447781b9198a11e447884d50822146c56c8d2515ae29f42598461016e018c13789dba9fe21a455a82a5054620c4845824b2a6d23c6088873291df0b9406e837718fe23bc662832491df115c7db8e14806700cc13747fd91de25623a0c4d91af909be1c880090e4e44640a6c467138900ce019814d0d2e09bc06f881905321d0456c8d2510c620cc4d783628e83114c25186970822147414584d70a7b26bca60429986ee2d44797814a84df053434b89bb0ec2053434b829904de05340b08ffc84df00cc0a6826f029a1a5c14ccafb038909be4dd844d02d6192c7ff414d8066114c7578411029a14f407380dd01c641bc374826f0222061c952870f1afa1d3c2638b3f0e6630740e781eb03fa1a1477e426f88a63abc2598441089a09bc4d28913053223c44ac42999226269425984110e82148c6be8adb0e1e342414c8b1913b6323a3a0c913134a12cc26384d505320b7c24486c903dd14f60198eaf029a12cc229844108222654a3187fd16d22d84489850105321d0439d862d0d1e1fdc29e895a85333ccc66f88e30a7a0a625b4c453082226945b0c4d71a992d1647d84870902330c4bf49db911a12cc64689db0da6244c243848109ae330c6be499588a63abc2598441082209bc4d28913132a148c56d8d09163222344ed4b19934a25744ac86d311c623343a7499589aa0ddc82b48a3901245ca18bc4d50a45053601980c588a61044251852515b234943ec403380660534451826f018a0c5c4d248ed9b9a1f6658c886a818b05344518033031a09bc06284a30dd6037c40c886b16ee2e045bf8ceb1a8a34244a18cb70516371c47d84c710b61c3c73a45cd99da251a062c00900660534451826f16622244446868f11be23b420788cd018a26543b985cd0dd2462441487d88b9b039c2e649958f421f6639b8c28818b0024019814d114609bc598868f0c5a223446f889111da103c46689950fb203143749189105245da4cac7a122ed103e487891112261eec3b9862d0766535c3d28191190a26542074b3180be1ba4598890f1222244c3dd868511f21e8c46088c30fb218b41d9878902c612ec1f04b31964623e43428753168634944ab88690d7a20a46144b2380be230c29e895691470534019800908ce1c9e1c88d9a829b1a5c0e581cd029a228c3259468829b1a5c0e6814f039600cc0c68afb029a26bc641933f0ec2192c393870a829b128c2fe8ad515b23074692814d2b66039a0a6c14d06ee20cc4318b199032037a019c0330d2e072c0c3906f12550b6e251883309ae1bcc40c886b16ee2e0467589f91a8a454c4a1851d1202104c20f8e3921162a1c6de834101760b6a57fc78511f12b9ea818cb6954714f44d2895a95431a144c5c62d0807058c0e640338066044420180df0dd200cc4c5800f25c6061c34281c30e72053c9fb81cf18a9262e0198111131527c60f4862c8807100c0c3800f131703740a2403381c6518c019848b1bc651841c68119131627744f6c4d7106654124eec743262644144b2498b881612ea4b2d313076611e411e4235933608d461440338066378a4a7c9c720b5246e0af81c28067038ca31800b0ffa07340e592e302c2062c0c483b3006618b2167cd252acd00ce0f5840b059e2dfc68480328ffb1a1420580331686349416786c30d9e23aa019c7530dd200ca167c869106604644d289111ba60b3a205c6eb1a4e206401943179d56037a02bc949064500266358009062e0374007845518e20e248238e0100aa015c28b81c323220b12201c1c30396145c0b543599b7a21a468185230a420edc1f3848f1ad50c5e0048c710712462c0a34009862e115463883890012038c12e82ad058a09c414a840b080610241ac88330046051c47980f50a7e135c6de435998e211541c4825d2262038c011945911e6246c19187fd13350c5e22a8c7107120c5c0a3835918fd0c5e22a8c7107120374071800f18fe0a1c1629131062e38ac7524939830e062473185371a52096c963491d92ba258448a93e691772054765489390524264752487188060aac190847509760eca29ec9591ba614f41d947af85f639cc37c86888f37466c4d28e351d6e50623b6c4c71a0d1bee32583e08cdb408c6328f9c8c9b3e2c06f43efa336) (ReplayFast.packedGroup 6 0x3aa47c2ccff1ef204d27bbc753167e2d2460e8ea903fa080409a832f0272129407a80f900ea35d47b9d2e725f93d2e276848708f23dac04088d11e5e3d2a7b5c53b089e02048558f5b8da61bac4ae4f4b870e0dd45b386eb13563d2641991e8815f39ec7238f6f015e013411f47238e1e09bc375872313553c3e0108f0e9e5f2e1c796c39f04613c46723868303993c3e0128e609dcb189c7724f058e8e1bf4772c18b20053b2e6708e3f26e93b1625e86ff0eb5254e4b089530a753ae64338ea39de22e0273fd5bd05b939ae4e595be9c9b0e1c68844038c5a2f4c2014e278766079c0f58e7b17fd386e414883309f639da526c4ab183a3da462b82031732488c2f38a4d2961384e44d8c5f089e07340a781cb1272183c62690bf0ec21d7440d89b713921b4c3258747095632e43168bc316ee2de43528c1d1ed2315c675899f040651c42f585e722a6495c12880c11c03007466cc5c504ae299c5824c5f889e183c0e68c3d0c9618b435281cb1272140c44d84ab189a206ca6089c90e8e1b4c0a787bf10d61f845bb8c1d1ed2315c675820328e217ac2f3836f24ae030400e94ac95cb209425586f31942080c80485e693f72b940f249398312113c1c38e63127213dc29b4953913234a239fc753168634945a48a8300fa10c4915886906760a8a0c8c6d3091612e486b84b107c60644700873f1b5a386c4a98231103a339441990370e221c544338b77183a3da481189fa92a7384c86b819109e6254c62f8a551a9e04d407a910520f6572262fd0d709620644700848b0da6080410281cf029e336485591c918bd386e709873f1b5a435c0c883e30972122c36991931052347c118881d206e219c5bb8c1d1ed2315c1008205061e408c2f383c51d89384e0c887430e1e1cfc6d690d70962064470084b912a6122c3698ce5213e192c38786d310921d3c59f8c1d0402073c66c807d2b913396118881d19c91cfe86b84b103221cfc0cb862b09e637e2700c4f30df21bfc6529029032e37e611d823f019e07c20c8c4b70962435c6fc8e010df21bfc0c88ca49c0338046fc80c321ae0f8c24586d31c26080410291b31e76407409a813901f601cc4f48c3f02b61892709c6d314aa30746a78b3f1872460c42d930d2325380625c8df90186435c1f1848b0da6195430f8623194a36b40d3881d145a29546a78b0f18c604d484985e706161fd480f4a2d9f3a08145168a1b1ed20c3c0bd8247176d28b68d982051f3a04e409a90930102019c5db8a2d26aa05ec5758db3152a156458887650ece493c2f34df9a1ae0f8c25c848b0da637e432a8ca51c021c5c7ce82050e96054c5a48e391d52550a6fcd0d707c612e424586d31bca29546a78e01187237e2700cc1d167e29546a7918317ba41ec8304df9a1ae0f8c25c84b70962122c36987010df21bfc6528655032237946fc8a550aa6353c631881d17ba41ec09c830f086e36a40318e6a83232f4c3e88191200537e66f28a551a9e3c826f2cf9d040208140ea95989b631cdc9f34d9b835a06c401d81849b2f0bfc2f54d6f87320634694946e9073129420f8525107205ea6b0c39120e9357e6d483b28a2737247ec832100562522079c1fd02aa08041e08aae81df03bc00580f28a2314441d885129a9b0ec4ab741df83be1cc2105c20b0c3116665898598932b047c4ca450591221412491c73912453526012913e9a6b3d6c1d94d2f93563c4268ec6df229d346e4e094e29a0b0164a96435d80f60d72681c4d52b611b1631586c499fb0dcca784cf5a952272a676cdb1184d339e1d69492997321ac4e54b6b870e2daa5abcb570281233638c88cc994312acadc4c918cce3d22642c9af23d93206419947e85af138c16b405b8702016a63dc83327e931ce1b9931698cb269499c4bf78ee24e225fac37b23892f1626c921896d326ec8e64b5589423b0259dc8f316a9253e1c7894e966326ac697417f9e3205fa58cc4af2a712bee4db922493e326dc72649db90b64e32451c85b2721224e1c192d885d30dd48f1405786fa481a025c02f232100ce24e8d1c801300cc025839119a6037404b800911260ba402b489384960ba61748cce8f9b388c125c24b0649102e1708e1485171ce434294ce84df1c3c8c488330e85092e1ea8322838320cc44940d3929239ba062c23f1c2a0d9c0c48fb68097034c01980a50012031466980dd0116025c031826f0382418c09f824b1146012c4ed87cd0516102c24d80df1bb61ba46e682da8f9b135c4d28b310d1e22441d9816b031237044f887cc93b7128c14584c709ae26569738743047a035c7c18721ab9a1852025c00900660294669808b01a603741379063027e092c45180b70d2e32cc477853d094621a426b8b8116ea3514679851d0826107c6ed8e3916162cec025872111fe23f42e2472192fe25ec35786590e41228e24784c90517148456c8d2510d220a44198f830e86035c30d82390cea321a125c0d30066334c06e826f014a002405b806309aa102c125828b091e148456b8ad914fa37dc692886910d620b441880df102a42c4a9b424b89aa107ca528ad715b229f469280df05460a9416d8275049627a2205c41304e60c5e9da85228517034c0198cd301ba09bc26a80a5001202dc0318ddb1c72037c14582db90d221ac45188312b550a2e5438b8113f20a2c08182752a55)) (q (ReplayFast.packedGroup 6 0x16fc08b8381222a0d9c11e8fb705c916fe2ed83b121ae1bac731847901a613b408c823d0e1e1d0c41985be8bb7034c27684790732176c29f8651295d247e08c87328ca3025c0dc88f08bb70ec486b81410e12398c06983990dd6206c23c848b09da26d46618749167e315c67585eb128e150c43b8119166a1ccc968814b0376531a28bc0d3075e145c4e38d6e8a2f0ec486b86eb08ee398c23c848b01a613b41d78119166a037c39989dd25a21c240c385170bb6046427683b1070244541b38e2b1f6e44c22edc81b1066219c5bb8c5719d617ac2f3926f0bb6053c5264595861e05ec10182471ae912c64d893be862713b448f4169921208c2069c0d302d2050432884ed0962113c2ca89211ca20c4c4d5498597022dfc7548d09026a03d4986823c927b564c3df49218dd6373440d886710661d0c11e80f5268e04d22cac4ed046204a41bd881b047a14dc38784771b8e44545a188292ab512c6276865102d2034c0a0893d047a1c3c3a184b10b2a08c2258c1690282034c276839f12422dfc6848dc70e9e12c47cb90e2927b034c0b4814101ea04a409a839f1dd22dfc490934720e524860b48f930281247e2588efa85eb03d440d846110d62ddc5c08f6919d63aa44fc90210266019c040885f05ea122447d893d10f621e41408ae115d235e44eb915904e64d8a412cf791c710b9e40d84a7204230644a3428198ae33ac2f5893d10f2156211bd08b054505a6069865109da1ba4140881d02d22df409a80f5047a1c3c672874282d3034c140865109da0ebc11b85b10e1e08f407a81351eae286c41482b319d605a447d8ca0846f034c140865109da08dc9a3813501ea08f438782e50e8620cc33742e5889e13b41bd90430a6e273423b898922290a0637480d30ca213b423082e500220b9c140844f072a14dc29f8477136a20944244917948e289c0ae48498252213488a4825903612ac37490371d4204e409a80f500723de411e808914921c3c39c8751167e3ddc675939303c90b9e27684b124363bec1ca8b67138212c41d789e50f86245c4128fc712b10b96069865109da118417384b124363bec4e08395070614ec208891f05ca208c4088ce10dd208f4399870f02da061c3a78849001e2d245a0806700e602dc54182d71e064d5414f491f89da0b9c25889c124363bec1d8891310de3dac3db885885cb13b417384b101a603bc3748651123e04d407a823d05ca1ce42428824923f1ba46a78b430e9e1c3c301cce104790b9e06980ef0dd21944276881b0502113c1ca853708ee3384172c23d0e661c3c0c3874f001e2cfc06d8c5721b50a06069865109da08da136ccbd03c908de11b8ea10956206c1878249048e0c2c3748139026a019c04080f5017608f44f4870f15d61d445af855918b508de9508a9481a7194427683af095e0a0429b8eb1089e08dc0a089c1088e1b9c17280d3234e09b2172c4af00163e341738b6713c909b61d7800f05ca031c2448321047a1b1c136876f124108de27684af050214dc2298eb1046e273432886eb123e08f427684af050214dc3288eb1089e114c11b89cd0dd6247c11d81b927b203d431a8dcb1e96180c5cf4635903218d248fc98504de4a9a301c8291b4508de27684af050219448398237062720cc4348b811d52180c949823c85031944276838f06ea0c4c140823d123e571c4894f119d524a4a77dc9bd277d30067d88e3c923f194418984ed050208ec9ec823d01ea12bc1c7848506ea0e1c77d88291066247c6708fa518022df471e4c01831618b46708161023e3c4429a84531c6a1e8c6004fa58dd620646e58327004a2d9c6d14efb8ca213b4140823d01ea3bec1c74f5790324ea409a466f903219ba77ec6e91df3372c8be42818e1e0dd4140838e86270dd41c3838f095e1944276848906263be477e865109da09bc11e80f521213d2e0408d549dfb194427686eb0dd226ac419886917023aa477e823d047603d40c58e3d22f93bf64d588330c053be62578f5b09da19441c7837504de2c3c11e8b9f90d203d477c465189da0ebc24381e703d611e47a58efd1dca14d4328838f06ea3d6c1378dcf161f20a44198e748ca30ebc0f381eb1e963b942278efd0ca21bac3748f2d028119460e781e703d63d2c77e83af1dca113c3288f2d0956206c5cf4651875e079c0f58f4b1dca114c77e8535089e1a0c7238479090e073c27683830ca218b40c581c5029e07f452a8d4f026a03d4973465182821a0c72381cf0c5e3d5c7b7800f038a00dc0a7864b0ca207f44ad8a5514ae12ac40d8d4f161e2efc1b79037212641f42f54f57828205842b187c31ead3b963418e471e223b940e5862d02c23dba412c141138225744ac86490e09206e412881b02813bf627684791d6214dc22781cf1dfa3e5c7d284ab28c93e9683989c1046e3e6e4198dce9f2f1bac37286d920e6270411b88331f6621a40398b8116fe3aa468481351ef2482277ec4ed08f214dc2278483090e3bf436986eb0dd20c94190895f052f03a414b4efd88f2079c24181eb1e96391c34181cf0ea62cfc1928321183a00ac0fe8f6f1df93e360a0832522160c827a5c47909da3d2c29b8eb1089e020485586eb20e627047a482369e9711e40f58487039e13b41d88f6b0a6a3d2c1ca8e4d06f63ddc37586e50db226ac4198fb310d246b403a8b810e2a) (ReplayFast.packedGroup 6 0xbc276813f0e66079c72387dd1cf504fe017803d09da06e429b80d388f24eea057c03d113613b4017823d007a07ac5e9876109da00bc11e803d03d60ebc0f38cd317fe14d45dc402f805e046202dc6d30eb900be01e805b03d62f4c112822d03ce073c07a84ed01a6272c4db89c913860acc0da802f089e12ac40d813f10c62ddc60e8f6919d605ec187926f24ae091c3ae86d30e8e080c32a8b14805f034c276805b03ce07ac1168225007a2f4c0da8535139626dc15989c308f2120c07a813f015e071467080e9005e32aa057c22d1d0202bc0128caa836b008c05781ca82c3113c726413f90322f4c4338b811d5204cc03181c50eba192c38540d380b600f40f58bd32981016e07a803d09da0ec41d7805b0916398c86b847b1036034c57e86970cfe1a5411d816d037a046409f853f1b8605840db82b3036a219a0dbc6f3007a1a5c34a881b075e57041c18bd702663b5450d8a1d0a923da46758df705ae0c2c0bd859f05c652842be8ee082c31d1c3af413f81a60ec402d8e63007a2bf45e990d7103611ec4e587590da232e45bb8c572b5d034e08c803d298213b401e80d3205208ec1d8805b1cc6435c40d848b01ea0ebc4e58531136e272415991f116ee2e0460e8f6918ae33ac754830b061e495c099801500c607340a78dab0de605846cb82030bce0dbc62f85590182019c6f840d38762016c73190d701ea00f409f89cb0a6226dc15991f117023aa4099806301a6073209fc03d2981016e01e889b023200f4276823b00b604fc01e875d007a272c4db82b301ea0ebc34a8869036b2e04754816083674aa42fb4161837e04ca09fc53b037a1d6a02dc05b09da08ec0c5803d023204fc0b0853b037a53020b0c747194a03d44e589b702c22064159806322a904fe01e84ed0476062c3a38119194a1b4c0b680f50a6e3ac42278453037206f44e589b710320acc4348b771702315c75485eb12d204cc2a180810b661e943eb87890252047c17a8aa9027d058629a87590399016e276823b031605b401e83af036a06dc0d985370a76572c4e589b71392016c36987470c962064316816b0d82002c008803109120b1c1a5813f071a36e4255889e827f206415980f5007a11844338e1316ee2e045bc82d718ae33ac75489f90bce04cc1a18067010209dcaa292e10eea12a4a93908b0b7630d2069c16119c1016e01e84ed047606dc3ae403d89da0b94069803d073214dca57865103ce04645dc403d85ca034c276805b007a114c0048313096214dc255881b0dd620cc4338b771ed233ac4a188fb023204fc18582c7091238b40f5822919a6516209fc45309da04fc0c5818703ee025c11e81eb0d0a18b40b081cc827f13b411f823b027e07ac2d7403d80b611dc073803c83ef044400781e7047906063d188ca81cf13b441989ab12261d0c587403d81a6039c1c9838d08ee016c27682e510d22de45bf899f1a1200f44d589130a76104446d88dd114a21dc66f895b0e1e3cfa01ec86916ee3da4230803d04e646b408c80df030220740bd8aac807b21a45bf8d0916f2267c5c089f915061184196842708362ab401e834301ea1d440c0ccc323f607ac7b9403d88c221a45c08a8313f22de44cf8b7f1a120cb420d84271bb62ed45568af3146a2dd46798b7718ae0b3416585db0b2a060443f803d26aa0a840fb857f0c461c544858978807b247c01e41818302247c01d82a08b2b22a44ba859490ff34244698b210ed621fc8fd87490cc6470a48fcb8d133e09243b588a70f3e234c2be888b1886037c31b8d968bb70b2c163841110d22de46fb8b7519e62e045418461075e2d146de84891c5a07ac77281f70542167c0219354865b236c46e82a3053e22ac00a85bf078e1dfc7ac834100720b8a073c47700b613b417280d308c241cc29b88330822113c4348b7717022dd45bc8b7f183a3da462b8a8313f233cc6fb899f1a12039c46e88db114e22ac19682a3053e00542df83c71b7a2ab405d803918690cb616384ed05ca016c069907310660cb45a284891c5a07ac669811901be532497386e90c5a1d2431788bb0e1e47ec622823f059a515a073c0e706820a7c27185bf91ba236c1e388a912ea376c2cad1c30e91039e13b827301ce2ab46ed8af311b622a48e1874923f6037ca64854517d9039e08c88dd07860f241e382a500c6051c18280e320de039c0c386e911e2145e0e7820288ef034c08c80d308ee0e34255881b0fb22ddc7b48517058e0c2a28bc6eb09da0b940698477071a206c255805b07261f645bb8ceb128623ec4a3887d24ae4d3c5bf8d0917022a0c7b48c1d16f2118428b853b139a1d24358830b059a422c4868baf15722cb41d588b10cae20c43cf451781a60b942768e2d19a612240f5838d00b60e4c23084110a6a0c2c9118ae3039e0b34845829f048e1654101803b00de053c5db868305ae07141148dc288ef1bac02d84ed05ca034c23085371d62104422789cd0fb22ddc5c08c1d1ed233ac5418477132e145c25592231286495c57188fb0912073c2ca806f2991145e192906f030e1d0c11f4477858e120c3998651030e051c83784ab10360c2a02dc4ed05ca034c08b838100b614dc758844f08a6273423b82c705be12ac40d8f71061511de27683b1222a0d9c4c48fb7030e08fa172c0d309da0ec423c90d708ee145c2ed891f030e))) (q (q (ReplayFast.packedGroup 6 0x26f44d5823101aa06d417a8833103a219c5bf8d0916f2267c5bb8c571ed2009c3e884c709ba138c018818921ae14dc1c986e902f617ac5568ddb0b2a1d24adb91fa820b20cc40e886716fe34245bc8df7170227e45418063014a334c638910921ea02dc2d0859f28f215242a2810509ba2ab46ed8c3523f615e4a1f8748820b0d3c0828f5885eb03541c6911884d718ac9ba41b79116234a0dac0df01ab00bc4e08231135620cc43480d50316009c0c483b3036a058c316818702be003c0f4803d005e06dc2968984836b009c01789c1046226ac41987d1036a4a640e641b5804e03540c483b30fa2435c0c5826b0c5a22641f0803d005e06dc29689c1046226ac41981b50d061c8c11e80f519c23004130426b807a035401781b70a5a061c4e0823113561ce44198869235a2e045bf87151d52342409a875301ea03f407c91c3047a27a40f48011001d089e2b085f4836f00bc4e08231135620cc01e82f51d523db407c831316fe34240db8753235a3e64372871502d506de17a8ea905e606dc017803d01aa062486b831316fe342449c8f970ea506de01e802f138208c44d5883301aa062486b80270fa214dc113822f04660ecc0c58fb300c609ac6d681b7065b1a0c4c54313805e27041188f9313550bd601789c1046226ac41995a481ab00bc4e08231135620cc06a8b9f005e270411889ab1066009c3e8823905ea4a640e542f5807a00bc018852b1a52270411889ab137a009c3e881b50c5618a436786c303d21a6c72381c307be257a0dac83303e21a0c05b8869235a2e045bf87110e2a3aa468487530dca05ae9a18cfe8063035411f823b019e073c01789bd007a009c3e881f10c5618a436686c319c2008c34d8e470386053c01480310bee1ba462a40d58e1e00bc4e08231135620cc8d6803c805f00f401387d1210606d406a853b21ae062417a816b0dd200bc38786c90e961ccc7888b48805f00f401387d101aa05ac3749083036a14ec86b8189091600bc11d82b781ea073ca62813482d700f417a862b004e1f4406a853b096e435c0c4862920060adc34d9083036a064425c81411e5a02a483b81c302d6158439c823b0d9a17da17ad083036a009c3e880d50a76435c0c4803d1bf21c3c7fb81c30396191466a42f380c604e2178ce7d0396053c031820505cb410409c42b7a10606d401387d101aa14ec25c90d70312122c01e82b70d0a516473e8063029e04e41608a1b1e5a30740a086e904090ade01387d101aa14ec86b81890972122c84181b5007a036c17282f102823cb415b42f18dd209ac1ca8fbd0272286c6a78c1d168608043a581cf0f1d09ae118881d04d50b96461873b19bd0ade06a80270fa214ec86b8189096e18a459d900281b71b3c363823a81ab420c694852901b60f7c06a896084d71ba40f540d59a52036c1ef90830a523eb406a41eb9066374206dd08301aa06d401e80db0d7e1af436984f709f6009c3e8813f038608bc3a98b431a4a3e4c4378618827f018c85540db81aa18a43159083007a009c3e880db044e07a473e81c31c8e1a6c11440db804e1f4406d81eb0399036e01e90831a5214a406a86290c56009c3e881eb027e070c0c3822f01b61a6c8e340db807a420c0da80d50c5613dc27d802701b620cc0db886916fe342477e8752836f20cc11685c70da2186430a8915036d08b6374881d1ba1036e0a0838f01de036c17889e510de24542e8880483d700f484181b500c607aa114c529238e34a206ac4f709f6420c0da803d01aa1a0c0f5808100ea0e5441991ad10d21c4438a8b8116fe3aa468481350ea63de4a4041eb91a213ec0fb84f681ab420c0da852909ee34a427d80270fa203543168163113207341f08063004a0adc0f5838f03ef20cc7d941eb89e613ec135876f1a69035601e9083036a07ac2948d29004e1f44313818b1cfa072c01183df07b6018c4b08705028233849ba8239019203541938f2f058107ae84185291a52009c3e894cf0cca335c4a9862c83cf1ba469d41bd8ede3b1a0dcc22f123604420dbc587065504fe11986c7027d06d601e81b3873219341c6403d9136270c01e413f83860f7c4ad40db8ba6036c17986d081a739ec0dd81e9047102be34a80a918bd00f65a59420805f009c3e89416804f13b401e802f004e270cae5889b285a08fa013c03d01a604fc0138535005e13b41d7889b277608fc0f381eb09062ffc7878f6e804f06d409f80d30a6a00f44e581b7015e00bc2768461075e12ac40d839f11364eec973823f08ba07ac5ff8f6f0042009c65c8b771ed2315c675830b24de406c0d986f30bcd06ce3a381b2836b04fc0698535007a00bc27683b1075e06d2069c02f007a13b4069803d113613b429d802f007a08fc0de8760836f00bc01e84ed07620ebc39a89b712ca08fc11e93bf090e370a09fc02f007a13b41d883af036e04fc39a89b712ca43420dbc453139214fa09fc02f007a13b409f80d31d6104fe017803d09da0ec41d7813f089e06d671393ba827f06d40c3818b02da04fc01e89cb015e00bc2768461075e226c9dd81e703d6120c23c8bff1ede2f4c31680c508220044419886916ee2e045bc8f6915060b5c0db84ab10360c2c911817b15c6019c17141b7906621a45c08a83036e02042b195450f120c820dbcd49064106d601e802f09da50aa09fc03d1396) (ReplayFast.packedGroup 6 0x7340e5818907660f5c0dc853a8467035400481b5006200bc01387d119a6022c0dc853b09860f5c1ec83ad1b8223e43d188c9132906e65bb8ceb01aa0024119802f0956206c4e489b124de06e2119c1b500620354004802f0956206c01387d1022e0e0429b84c307ae0eb473e81cd030e31c41898ed0836b035447981b483731bac255881b1066219c5bb8b7f18ae33ac68489470e921c5406f8a4d079253742f541b581aa1a1401786970dd61a6401880090956206c01387d10a7e50dc29d83930732130c1da87d916ee2dfc60e8f6918ae33ac68492230e921c3c0da80df0dd6206c384831f0bd62b9403d806f28f900c601780d50012206c01387d109f634a427b83b50516062c0dc86eb04660bd429a8699036a05041cc8c81006106d6375881b1066219c0da80de85eb00bc0dc86eb09f6035427b80091036271c296883309c508ce01781b90dd613ec06a84f71a520024255881b10ee0f644a38483177a20ccaad41b981aa0a2c119818b004e1f4469481b909ee13ec004802f0956206c17a89c90d2e20cc433805b16ee33ac4a388770a6b44e447c428b9a520a2c0b180d50a6a14b42b1869720521d822b1c02f01aa002440d84ab09f634a414583d7090613dc419886716ee33ac937814f0dd6293406f453581aa0024017881b09ee34a414583d7090613ec419910d13921bac271c03101bd120e06a8399138e4432145c0270fa234a40dc80d5038639f4669868503d20a2c11c431f8dce20644358ed516ee2de45bf854518ae33ac6fb8d090bce32842cf87490d6a044632b894a81ab044406a80df1d5600ba189cbd910d5044618981111a650c4e06a802f01be20641c9838d07020c4c4db8db910662ddc5c08b7516f230747b48ceb13f233cc37984ab2446408c92b817b061e49bc123831f05ae138c7348565007e30ba18fcd2b176e080a189c381071a0e4c08880df0626035401387d10a76122c307802f10321bcc26183d70806070c0e6872902da1a544358b7716f233ac4a188fb1c3614d46e1411181aa00bc06f881900c602946388483037604441c6838110d62e0454190f5298200bc40c886b16ee33ac5bc89b710660892088c0970222334c189831f01924eea241c09702220c4ca1544778aca0b5a189c0270fa234a40dc84770626052a23bc48309ee035427d84c7005e0e4c1c680df106647c45bc899f16ea33cc5bb8ceb18ae3da440d86e70bce11dc25592570bba2e641878e9124be091c38a8ef31499120e01387d11a5206e427b80d509f620cc01784830c1e100c0a587290a5a0e4c1c6875f0ec2206c3a386c30d2a218c11c8b7716f205b4675853585ae0892241c4f701aa13ec419802f00c60294638886916ee2e045bc8ceb150643d4189852d071a2d2c22e82250e8d11768158762844b12ac40d86f3044a5282189c0d518e2018c27b84fb106600bc052886917022a0c87a8b7719d62de488891191032528437984ab044b3b8445382770aee1e7a0dcc10b19a606e206ac0270fa20e6411284fb1a5213dc06a831f05ea3a040dc42f59a52009c3e889cb073215041eb831f29662ee406482f5281239f217ac23303761d82112c399004e1f4429f89cb136a035408b8399004e1f4429b802f29660c7c88c8bb9011631c426180cb075a3b4206ac02f0732035440d911881ab378c01781410dce0e640188829023252bca648cd301160c7c01ec0cd17d500c601784ab004e1f4406a853f221a131c69483d7076a0bd4017803d0e1e434c01880a519a6022c08c818b04490bd60178707036a219c94441b589562ddc7b48c5719d62e6491185e70bd63b6493789470a8a0bd206ac02f0956009c06a818907660ed40da89c710ce2ddc7b48c5719d60c3c5cc92230bce17ac93789470f0218dc17ac88917062c0c2e241b5804e03540c483b3076a061c0c581b50e1e434c0528cd30232089618f80cd0e423d3a0dac02f092a12ac3a48b3f167a3da462b8ceb19e60c3c2f5925724de4d3c748801d09c604165db8a4c81ab00bc01387d101aa14dc26183d70386025c669811111e203240a440d5805e12ac01387d1098e34a429583b501aa271c4338b77183a3da462b8ceb061e17ac937894704861e0443b863707c222240a78b83040603c652294b081ab00bc018803d8e922cfc9a88f8e80631c3c8698cd3023208e4064831e805f009c3e8803d005e27044de89ab046220cc06a81b505ea20744338b7f1a12041411281c3006234a429681b902be051c37480f101921d243878238844b0c4c01e802f138208c44d5883305ea06d440e886716ea33cc5c089f916ee315c7b480d5137a009c0c483b30dd20ed481185e7044a14b423b848308ba2ebc5d883ab160e22ac4bd87f10b89117623b842708ba3f4c4bd4483817a399223bc7110d6a25fa22ec42712fe1c54ae794c8884f1fc4485422585ea06d406a803d005e270411889ab106620744338b7718ae1ba42f585e71ed2408c013818907660ed486b818b02da0c4c4de810516fe34245bc87d10a6e0e4c16b8aad044a042c21381cd02c618b40f48ece884f02dc374874919861c4438a81e92b9e1a0a112c3b502da20cc40e886716f20b5c71c8aad0b6a061c5bf8d09133e2e044fc800f00221d243878cc30e2247ec11285452b6e154444a88a70c2a396c2c387e106550c4e01e802f1382)) (q (ReplayFast.packedGroup 6 0x33c00d87dd02d106d641986f3036a3b642a485451ef23a4432b8cfe836b2064a9740cf82d2006c01387d1036a06e41bd81c3019e39346d48f3501a739ec08e82e106cd033e00d81c3036a009c3e881b906f614dc017881b098621ac5bb8b7f18ae34246068afd17a619fc13781bb1cf6034c067823a84df3cdc1438c87025256bc30a41c3836a009c3e881b906f614dc245801b005e05a4018869501521bac606831d167e206c5c39347098630746759257026a080410283b5007202e40098d74837306d40b48031003600bc0dc86950d0602a46068b3f16922d0c60e8f691d5234940e1881b095647c418583350269070e01786eb0036009c3e88ea7070e24e44e6853703861cec245814f0a2e08ea0dcc1b5003600bc0b480270fa206e4375810b04de24246fc822b831239320dcc4bd0cfe2f4c57e81b502d2006c01387d1037208ac1c389f1127208ec11f81c30d9a04940258c87143e0ab4195861284572f4c3528169003600bc018881b095621ac5bb8b8116f230747b48ceb1d5237dc4cf830f0616488c5cc9257065e09b45958d73148e28a4a588f1504061bcc87989b704a208aa136c075003a1682115cc3505c629ac45582570efe234a0dac01b005e05a427d8d2909ee13cc1da8833036a206c255886716ee2dfc7b48d09061e090c60686950af243cc2968169003600bc01387d117a619fc3a381b9058a0ab450f829512460cac0928a0083732f4c57e8e7b023e034a0dac4f309ee34a427d8169003600bc01387d11cc63a9c1c3825b139a2bf45e98695045639ec06980d1018e32aa0b4c01b005e1a5c3758753168634940b484fb1f2613da0b4c02f0d2e1bac018823302d206d400d802f0d2e1bac3a98b431a4a45c475388e51f260a120b4c01b005e1a5c37587531686349459f8ceb1ed230740b441b5803600bc34b86eb0ea62d0c6928b3f19d63da460e81b502d329440b441b5804e1f4400d8e630a6e12c47c9837482c30074187412d90f6251a082c70f183d03563f087be8037050401780270fa2006c1c782d513961b9c01880d5020a14dc694812d027e05040e181cd045e42145a48ea90272020434589e510da5342096c15f07b60c8473780cb01d9041601387d100360e3c16a89cb0062050401786e70916041473140d5804e1f4400d838f05aa272c0188141005e1b9c06a853702c2122c082c189210a2cfc5a48c1d1d52081409c814f2871035669484f709e614ac5b8825b234e0c8406582f9025a1dc488d401b828200bc01387d1020a0e0c82189cb0dce26d427b85370916206c06a84c3076a421459f8c1d18ae33ac10282010bd6179c92b926f1942006c0ae80c1120209b2082c031005e041488380270fa206e427d89b50a7600bc26180270fa206e427d89b50a7e0e54018808100c621bc29d83d7039a1a0c3458482820b009c3e881b909f626d429f83950a7600c40da83d7020a018c5eb81cc836b009c3e884fb036a14ea082c031037226d401387d109f614fc1ca853b01aa00bc1da83d7020a286c09c410582821bcc39a881b1ed233ac8128ca1020a23ec6e18e7c837300c40a0802f01aa009c3e881b9072a159486f89cb015e57042458e53076a15e450d82f307ab0f5c1ea8f37055a4cf40e145798de62f0c40d8f6918ae33ac911830f173217ac2f3926f1c0115960188141005e206c06a86e709563a8481b813501fa158c59f90848ac7307462b8ceb040a17ac92b89470792507a271d491276d0c7e09a90931ef106e601780310282035418f81b9103612548428b3f16923aa47b490932042138a17ac189076506e60dc82f4863f06e40a0802f0dce0bd64e594c08373050401786f300620504017881b01aa12540dc810510fa0b9a082c6950282206c5eb8ed50a8a15245e986a515fa0bd45808b130b3e179c2ba85b5020a04cc145c0f50c29041640d81411436287453e90f5020906e60a0881b092a06e4345828b1d522a5c810831f00e6138e842813516823de44cf94351c71120e4f292d10ba2169c309431f9d5204cc07a92d105ea2794008883f0ba90a2e0a081b910362c4c5a485e70e9216d438789e50b4e20fc30941b9903612540408ed50a9206e450d8a7b026643d488488248373206c0408ed50a92151c24a8f6918ae40842f381b905ea2d243a4871105150bd67548a83026643d4412428b8a8a020438a91fb19122ab407e90f5261604ca0dcc0f9059616ec099908b1432353c6988b43067e0d0c4bb8748821718ac84b40d5828200c401780d50d2e1b9c1198c6a81ab253c01880d51a5213ec0a089c7005e009c3e8810b07be12ac379853503160bc2085c9c7004e1f4406a84fb129e00c40178dc1039a14d403188770282206c25586f302723b3450d40d5828200c44e3802f004e1f4429f853b072a06e41d683d707b203543798dc1021608ce34b8b670d3106e601387d1138e14ec4a781b5898600ba085c8f90f6a232206ac031005e05044e380270fa214ec37983b5091614fc1c1894f103621bc06a80630272286c60e8f6918ae0814100830f0bd6179c35b94b1003a18e448b40d587ae37040e68aa10e76239c71a4031804e1f4406a803102160e644e3853e82170354004802f103621ac06a81b50062009c3e881b9014a072c0c5818907662a8497181e902161ce411e41b9836a00c401387d10466) (ReplayFast.packedGroup 6 0x20403180f50266034c8d884f91356216c40e8be10c4e1c0c34590f11a5e46bc24593d1029e08120ddc00b0036426c0dd41c38b0a162477c41bb8036353c5a187530016006c0d381831dd22dfc069813320e60dd49fc886910d61f8c6a78b43289a28744cf86d90dca33fc59c8e5b17162e5c3c98e1111b60ef444541838266034c22989bd030613e429d90d71186324c8eb8685122222120c1c0d3026626f4822800b0036069c061817f17022dfc7548d09026a04e48c180f501021ba45d687c710a63d120bfc71927f24f7caa58c45168e055c03989f482af03ec07b8c348267034c005801b034e030c3758133167e2d245a18c1d19d63aa46928135027253fc07d80f700c601cc61a88691052055c2298233039a053c10284ab29ce552c70441578016006c0d380c302662d0c6928b491d5204e4039813501f603dc4f488691052275c53180811506034c435881b103241144e6938b051904ce606801a81a704cc005801b01a6069c61c8d4f168602d40618c0d20e60e7c25c853b0fa2244c7ad87528267002c00d80d3034e30e47748b7f1a9e2d0c50e899f016a36040998c0d0ea61b4c37486d90dca15aca268961167221dc5cb8e10826702d46c08c391a9e2d0c60684b681a702d44d586eb1bb903466c0872d11221eec47c890f1645033e04f80c510524a648a840c5a806391c00781270f5502be8d88c32805f15ac6c040279d7603441b4401b8016030c00d8695005e006c00580b5004e270c4e480c5015e154a062c00b0aa61a5440c881b24f203846e58e470b12554a057c695170a21ac031807300ce2ddc5c08b7516f230747b48ceb1d5233cc4cf813501ee30d405795532aaa16142c484ab02f64f441879257278a33740a7829d29121c74454892f040902be4eb8ae1186a315c37985630bd6549c20d88ab11aa56dc4988280804f002c00d80b50aa6411405780270a0621ac5c287ad16ee307462b87e6815f006c71d4027903220744e18375214d006e005801b016a009c4e190a7208a0e0c8798081006320745c240278016006c040802702722e148f48a1b143a20644098807105e307453e899f0b82396c3b5804d1dde016c0188205040203ec07b81d313d200640ab82a1054a0f9c71c405b8de224d474788d2809b125c25489371c72106c45588d4806302045c28807102647a44178e5b0272286c6758c1d1dde081410081d303a2013401884e526a5013638e896b26ad00c60408b851026201c8f4882f1592298c3b58139143233cc52d881b044600c40ac815726c100c604094f5008a27a2013c00b003602d40a08f190306411200dc9b70e621d8400d84f5136e2f4c33f80271222329486b895c804f26dc87980810016009c1b68a1d1bee1a5c91b854517a61a9453e90f51dd22dfc50d8c1d197e111c37984ab103628b200dc0810016009c1b68ee916fe26dc8798731005e19fc0188cbf1a3e006c73a40318e6241cc5f28ca5073e12e4697402f936e0d8a013c9b721e60204005904510b604e47748b7f17e205fa00dc9b721e61cc485f91eb0ec218fc360870a8017002c06989b70e6a033c3b0400b81a6006c01880af019e00bc01387d1009a20cc02d806300e6019c0e581cd0c1e06e40c4800b016e0ecc4f4840302c62c2c43486a50e522ddc62b8dab10321bcc2f38ce10b6a171430c87e12b89016e06980af019e00c401387d100b618ac0c5860f0e5e008c76580c5004e034c02d87d10c1e013400d80311c8e04cc07a85cb247d04ce4199156818b013400d802f018a00c202dc01b009a00bc0698031019e08ac02d80c59066206475c405b8e8e1d72026c0d3015e033c01387d109ee013409980631c8e024c02d82e1023a0dd444d80c48267072c30781b9031204741d9840303d21ca411e405b805e206c02d886b0035016e7518030809b13dc00d802f01a600c405780cf004e1f44040804d076606ec40d84ab10d62ddc5c08c1d1ed233ac754830f061604cc12182c701ea070c0c3822b047a073c02d8ed107ae14cc0e6875b1c7e1b0c0f8405b80b6251c10188771e9908ae069889a838739f411f8163205106ee1ba8d10809b02bc0678031004e1f440c4804d1c7e072a026c0270fa2033c0dc83ad09e606240119003001e18a402692ea8373072c97182f481a700c401786eb015e033c01387d10ea62cfc5a48c1d1d5204e409a8063010201cc03381cb039a062c0c4814f076608140fe832d092e02e43528a76815f006c01780d303723a9c0579171139206d63758f9a815f00c40dd8063005e441c00d80d303720e1c4f888330376018c01880cf005e02bc4348b7717022dd45bc8c571d5233cc6fb813301ea226c02d81c31db208ac40c85e70bd6131c0da422b8372009c3e8822b047d06d62a288331d221abc0da859e8387226c0dd8e7b0372033c01387d101c21d745b88f04837706e406780270fa224e40e541b981a6033c01387d1037207340a78e13006200bc255881b00361bac1028a551a9e318c692813506160cd443341b98062006c0dc802e81a7033c00d8031005e009c3e884f706f614dc06984c307ae07340dcc063170d034e1bd84f7019e009c3e88e4d031236a406981ca819f006c0178031019e1a5434186eb181a349c5a48b4310323aa46928869105204d407a85c70e7218620b4c007186a284c8ac8108819f)))) (q (q (q (ReplayFast.packedGroup 6 0x315c6758eef1f3a46cc18592571942406c3f985e905ba13845748a88811f034c08d8381053200ac14780df011e16c438787191a8e186c7ef89b10b0e162453c8292811f0e0401580df13922f7c0478730833f390c14c40d38532206c01584ab0016037c379828f1fae19b40698a91152a3da46318a7d14ae34245bb8bbd236630340cf843106de2b8c431806b290d067e4e48bdf04661cc2069c299051e037c13f829900560a3c40d84ab2446002c06f86f31fae067c61a8103204219b414e883309ce034c4e4823303650a76015800b136e1cc45ef84311a85067e147802b0532037c0cf800a851f0e640c6419f8956206c187824917323114379866d20422ab45d9915910361bcc33684ab10c62ddc5c08c1d19d6067c7778ca1116a243213fc6e71f1100ae05383930056489a016c5c502a21aa2015c02d00561812016c0df0532223c40e80a707261f4c14e9161060e052c01680f502321f2c3df87e104fe16cc33d8c110d0e1a9439285d10c2620a48cd84e710c62e045bc89f9133e0d1c13882c50822110c21b925f1142270c652828e84ff002c07a881d0b4e18343b0875d136e270c369883309ce12ac24a8863179a2ddc5c08b79183a33ac4fc899f1dde495c1b78347167209fa14ec0df0dd23e2414cc38d039508ce387881d1066002c379866f1136139c43184ab1fae2ddc5c08c1d1ed233ac7148205236605ec3fd894720d640440818dd6811f458408d814b1a9633a404780cd01960a7411988290532070214ec4f106ce0ff429f4233a2c2046c0a58d4b0196033404782331d4a0a66a6686168467458408d814b1a96032c047870f039620744298e2b1f6e1dd41b384c7235a1c947fe8c110c5e39cc3dd822597963a420e5d16120da038c6a5922683672f7c3b0875f086219ec6088ca510c61a942558b7716f23da44cf8b9924bd063678c8d94822b16240ce410b936e25ba04bc42521d5021e22889c90a81006e124908a8017042c119881b010e050408586f300163c6400d8399034e312c3d08829031a3b246f18d1f109a211425584e7092a1dd43e18097029603d48c5861100221d547ac86a515362a747b48ceb133e2e64112841b24bd025e3798063012e334c045918b0292033408a81b30e1e1d8430a867f0b2106ce273932912fe3a4445388ab11fa21ec72d82e71c7104565e38bcf179233ac54190f50449043e0e582dc810f042c14c84ab1036021c00d810f070213e442d811b06263852087c2990036037c08586f30956206c043810f036626dc3988755197e1a945bb8f6918ae33ac81192231732179c650890d0b8a2c245d9410f8036042c06f8087021e052c5dc814900c602940668eab197e1cc45bc86151bee3c1a087c01b0532021c8c5810f245a00a408a87d109de0a74758864d136d0a7604387d109de1044005801b031a042c298847b01be3aac65f873116f24f3466f41158036462c04b81150532021c085800b19ce4bec6c083b125b90a6600d80df010e006c1c689f11d56042a14ac8b111b50a365a8829901ba334a137c81310c1021e00d808718e20c1c00d808718e20e4c227810b01be206400584e71066219c5c089f90c0a052c07a918b068e00aca94423380364aba043c01b255e002c00d818d0216037c40c886b16ee2e045ba8b791ed2315c67589f919e637dc11984e7106656b44aa808704de1bb436d8cff051a18240808c891ae601ec2d0428d8a8e1e0a137c4e71066255440c886b16ea33ccad68b8113f22ddc62b8d2504de1c6c4b3887910f633fc3048101191217aa137c4e71066255440c886b16ea33ccad68b791bee2ddc675932924ee25fc45388ab1dc2129c0698e3927de04045788d730a9a2fb2119c01b01be042c65084ab0de6240447f830b2036179a043c0df1032139c419886316ee2e047b48a8313f2408481280d3020604040438341061209cc9aa408781be3da48108233000e0b8c502808721e908ce7b482471531034e40c883310c62e044fc8b77068a0d1c73480d304ea422c17185550f0508aeac181a683d31e34025864b12bd041e10f822303a2041a0e5ca8b1769042e00d92af0016042c0d390be8217042c005801b217e1c640e5410ba0e606cc08589ab03d21d820d9c01b036507a600d907307320e343878731039716c406f410b803641cc1cc838d02161934851410b803641cc1cc838d021624443268bd28217006c8398399071a26ac085852903962f4c37c895c8397006c326410b803641cc1cc800b031a0e041c689ab161e337c73a86690f52232c21c840d0a76042c05286950d0641dc11683d08217042c5e9822d01bd042e08586f9219906ee5a18d25197e2d0c6928b491d5204d409c88691052020407a8bad0c2e18642c4818302fe077a0c1cdcb26fd04ce74085b281a70b34416834481873da460e8205061e053c12183e08037002c00d81a70186034c0998183037604d409c80f501f603dc03180730102055c4f48b7303961b4c37491c30caa1c5ca2691ad183e2cf441487e322fa395c2ba81c3236213e4839883b1a5e1e4c297907702da2b020e5c00b0036069c06181bb026a04e40398157010203d40c1813301a61d4c5a18d2510d621a43f181cb105241144d5954b188a20540e18fe90d06033a0e5c00b0036069c0c180c3037604d409c8753168634944358b3f183a) (ReplayFast.packedGroup 6 0x20b443446459a8a543c3224651826a04e407c80fd2b0919167548d45026a04e457b85d501f203f48ef45d1885a10ac20889a50ba22444489840f15fe22343c487871182230c31683b302c6194c4a883e08ba310b44d2841122ee191445f88c30ca2223434788910ee618b41d987370ba239d423e88048ca310b42088645134a45dc02f867f0ca2127c3b68e748cff2694591866f994a255a328c9a50e861cc41d48b228c8b26948bb88f91b6230a2207c90f0ee61e8c4d288f915fe1a3c448840e8c232d0c70e8b491a8a2a0c056842b0ada020c0d894bf05460f0423183391d0513d686b88c309ea337a306c49b02a610840d68cfb0a35182625186f3196e206466345e990361bcc60e8f6919d60814100830f1942251c35c863b296232f478a45dd937e2d2c652845c8bb711bc05f8d2a8667050440d86e70942407409a8753167e2d247b48d4506660c2a2e6c5cd18ee1b9c85545cd8016173420b83a7210a2d247548d450baa2ab42e98e308b9b1b9ca27800b074e3aa46a285d50b9a38e418f8d6a8bab124488945d3826a04e407c81b28b9b104c63545bd90660df465443bd89b20daa1d3c3a7083e108c63583bd076e206437985cc8b6f09740074425825221349a243a787720ef41db83a7076a10440058429084a16dc2de8c6b0dce20646bb45bd9a52272429f8ea71cd60dec1c9881b061e2a547b48c631dd22c445bb8bbd1b6e1bcc40d800b0bce25143f886b5121a08cc5d845b78016109421483b5082216f44e485b71fc60dec29f45b7801610942148c6b0822002c21485bd139210942db83930a7e0ed46c086f3103220ccaae94828b7b1bcc2de81a68b6f0edc1dc800b085210942db45bd90321d4c61194828b6f02d44d880ff06f2206c187903502691386ac484e10b5f148429284cd0846376a2bec97f0f2625f2299c4130a4514be40d84a1026a51cc115c039152e3514187830b0a4a14841dc80150176300a0f0ccb51cb2435a0c1c7110ea22d0c6928b491a8a3aa435281e10456307c8d6954b105220cc41581830a5e287c2988815103a311429982e105be175c2bc857d0b2b03d409a811a8afb15f41438bea8afb0dcc75d84c7297a309c91982c48af33fdc696453390660dcc4148d451d5215e4299811b195221c47524579906620a411882b323ee52f2297c82b106620a45a18d252a962d246a287bf0a5e205440e8c451b9215e411882b3297a131c1b98e148af33514754853300561364a5e4533826a04e403881568a5f2d2475480df0b924d9c9498616830708ac38891ad106620a460f81e10d4a206440d853106e61efc2e48dc903063fb49c18481124908ae0f086d90e221d445a0899f1692351429387e1045614bc18e842f1ab63cac63484e1114e1daa297c8ff0e22069c44781410ea22cfc6758ca1209201fc93e422b83c208ac21781a7296d08ae3888751168638740a081e1111e0f2429387e10db22d044cf8b49015a236c46e88a7115608ac03681af008e167a1e4c079216108ae0a08b49015a2cfc38886230456078c58b83c9078628c46ad81a71b3508ae5a18e1d167e315c31185470eee165c2f085b91c81078636c87110ea22d044cf8b431a4a2d245418b3f18ae3da421888db11ba229c45581e100ee01ac041853304560f240f187770efa1dfc435829f028227942f085b9000e30d453893ab0a5e521468d422b8e221d4436c8b41133e10c446d88dd03c2020c2b2853300d601dc4558b431a4a2d246a28a83015a2cfc62b862304561ddc3be877f10d60a7c0a085e10b7235cc0038a3314e2366c9d59211034d08ae38881e100d601dc45588a708622d2454180ad167e188c0f183c3078e356c14f8b17146229c46cd822b275515963f089e5105646b20f1c62111162e0c56489d71af2240c2de81e30d7514ce38887510db22d044cf843111b623740f0806b00ee22ac4538c3b1eba2cfc60e8533188a1dac61a8ddb03ae52620f0c8ab114e10c45a48a831c5202b459f86210c4606c40d782a3054a0f24022877f003215944458533162e1dac5188a7114da376c0c293ab04b207849b64565808a22ac3118b83145e29bc4eb81852756139c080906a8a672d0c6928b3f18ae55440a085b7101a179a298c0df25da1d42297c6d92a424952296cb7b147d0a4e4878dc91ba6323c4cd938306d222fc461829289630c747a384b08a57108420a8dda8a532a9c56684e88a2f4df45c04503991e37d2270c491093a376a261c25d279d12de7a0877289630c7429093230a49129e1b98bf910a5120e2158d7c88f70eb41498f4088a7466c4d29176804b0094055444f819a4c8493e444780c60b847528e150552131c7a9832088730484752441b8e1e1c646a8440d90a63a921f3d54b18890f6e151879710d10f464188868868f3e4c4a54345902a21aa1a0ce151d4a186c3d99386865f224444693130f350cb63e3879a863b10549a0431381be05048cd959110a50c26968861485eb1f1c3dd919b0b9217e46e590fd1ec90a5e192829706410bce8768f6085cf379c4de8bd50876244c17388e315450b9e4de8c0f01c90a76429877320a20dc2147c1bb1b8d09fe4299102846704e409a80711ef1006e04b82a500360a8a0d9c0692519067e21180d3a68638e2047c29900560a3c00580df0de6206c25580d3011e067c5bb8c1d1ed2)) (q (ReplayFast.packedGroup 6 0x1d2400587470dee3c84608813900c61dc23a4c6fd0e0232dc2fe84c7026a04e42ca80f72a02018c5f090cb135e4d0c980415b8e021ccc3a386550da6526c10082051dde1d240acc15919fe2ce40ad820d2846004c77a415b826a359c6a784d115b253bc55641598e021b4c100876d19d60504777820529361d1c32a815b02aa18ec0ac89471282201c3c08d71121a03ec5d783ab09a2359a3c0c7010da6080410286f702aa2f4c0e886fd0e8e17f456c8ffd1a9e349409c814100c61dc40d988690b2a29923b8c585219616cc2af88528edb286c56a8cb7041a04d23a4c7330402074477782052936002c39c815502a603ec0328cff16722a1c5d98aad07c61d2c0978a1b1ed233ac3a44759a02225123a5c3751cc639ba3a4c81b0616250c16e93a703251cee20c827905451ce610082051dde313a399c4ab09460dd4784472f88621cbc431955110361ce41518a7d15ae39c427b8b190e651ce6218881b0e762f3c5e08ba71e1609c439c8e7109462b5456b8db5183a29f4496887d21820a9412c8a631592229c13d897b099a35e239dca831a8a0a8c73882710e7313dc174873383e24eea397cb77170230745418d45054639c413884f72776073c0f8926d05d11cb606f87d30f7617242fc85610b46031430b959119c11ca69ef954b272d1c8e415882f1cb51a065d6862b0d02037c0a086270c2e184c07a870f1ffa1cf49689591024e500c00785612a3a16ca390c85b06e61c8473d82e1056a3a92390c85b0a0611541b9871f2262372470a850906e6096c15682c5203211ea38fc28706aa3a92384c2a91d491c1e40a8d268df73adc667456d8d6634aa220c269094614946128441077615b437594548d631ac4359894118a607fa220c1410baa09a465b84cf184a1bac71c8dcd088115b62518c1d0ad91bc64de8dea8daf002c5db8cb707ca1492364c6eb1ab91af605c81348adb1bac10243e9a54632da172c6eb07d20b9400584a317ce1d4a2b4ccc126890fa667c8b4118190b9637581ab05ca0854665856885cb06ac0d883e90dd60b9401f81fd040a02e424b84a92a4e34ac51a8623030915a610481fc805f00bc2aac5730aae1e6a23fc815103a09621cfc4d51afd093613a806b05450886110821b02e61c7a095c42b0ad900b6419882900161af413280d10e620b9c03e80ff025e286c50c8a1d183a315c67c8a7d1bee0e7c2b4847f10321bcc2f385eb293616d436486190c2615d42c4858d025602dc016824d2096155420c8c2c805b20a400588330d7a099406882e700fa03fc0978a1b18ae0e7c50e8cf914fa37dc2b4847f0de620642f385b50e621b2430c86130b1204ac05b8c1d143220c4416876b22b20164584802c8d93099441488330d7a0344173839f001601f407f812f1436307450e8cf914fa37dc2b4847f0de6526c62b8831105a3b6435dc76b0c9b490415ccd3f1bb5016630c86130aea01642c682b9025511fe4198731001620a4326847f0eb61bdc3a388c12aea4052326d14d0e8e2eb47c34569873e002c41488330d7a099406882e700fa03fc0978a1d133e29f467c8a1914b6286c60e8831105a10c478584c505460a9419c82750ad21b7c777949b095231a484545698c6249cc896439f801620a441986bd04ca0344173807d01fe04bc50e8df714fa33e4398839f0e021d6c23f914d182219ec48885c7185226643098587119511fe03e88330e6220b441485a10b3e15d430990690b96171c0958689006e10c4825858a873f099441488330d7a0344173800b105a0e7c32685691186230486b8ca508fe4f5c316464d8d7a0994068882910660b9c1cf87310c9a1a4c4608df28c9b1af413280d1105220cc173839f114a002c03e80ff025e28744cf8a7d19f210c426282a50c9a304492081b111b21a940aa877f1a2919364198731105237cc3158585144a2d4c834439f801601f407f812f143a37dc53e8cf910661cc44168829185238d448789111b020e7c32685691be616145f9464d912203922b4c07d01fe04bc50e8df719f210c4262929728f2350cacb439f905a1a246088431098a51e46a1856885cf1cc406f87610ebe0b9c6528c910cd2243c61442e78c7e037c005808f0e1618ac36086bf0d4230a430c8613117e402a068c0d101be1ba472a80d105ce131c32680d101be1ba4005826505321d4c0418831105a2d245a18e29150638741e494790b3e54dc8ac800502022bcc874858285cf034406f86e90d7a20cc41487530d7619341cf84b9071a2cc429c88e905cd1aee5a18e1d1a4a2d2454180ad01a2037c0058265105a10c41a28f8b1a86162c14c439f8c9a2f5425c838d0a710346005826520be353c5a18c0d00fa287467c8d3f24823ba45bf899f1bee29f407f86bd106220cc6c98d5527ba1c4c38b8ab70c4a2ce45c78ddb22b211849fc8b8509723d6c3bd87790eee24441528ced0b422fbc35d868101a1099635e800b106613ec30e40e790661d0c27d8b0f1222039c4148e35065e1e6c2b38bd5118618b486b83b30a720e7c64682650df51af60058833136e26ac4d886eb0e7e23b230ec8330e8620a45878e3501b637f4006861d024a1b2c9f0823c81b708ec06d84871bf11aee0058411086226c429d46af8cae167a354c6d71b264a6c6aa469b83a60802345d15902ae03e407e81688d0f53fc1e8876b0d0b) (ReplayFast.packedGroup 6 0x3ecc50e8339276509e613c831781ce4bc4020427981ce0204020842d1d1604a413c889b01ce14140208081085a0504231840f0936127c71c8a73062e372c94b8fb5006e1e5c1414317862e1c040a08aa50bf63afc70285cb0a863dd48ee861b1bee20a456e450581020c5c13c870102824aa444d8633032a3eca13cc0811dda01040738141085a02044f9840f08c6126c5538acd09d209e45c08b7916fe2a0c4cf8d090b7e0a92207c3ed07e20a8c6ef88da84f321a44f9808112ee562413c431781be039c02092f10946039a095cb4f104d010602080de80bf203c207404180820204073805f025603fc26a8d588257017c0958041043220dc073405f82560104040814101ce3bc45c08869105204e46a78ad9062e20cc26a8d0300be15cc29185c30ba10c5e0a080e7008202040958ef1170204e46a78ad910d220a424583170e0226ec4b0895d0d1e0e6c26c85231ffa536c3ad439b9122244c6478504862f04ac02080810272353c5a18c33043315ac647855483bf1344299412b808202040a080e70256128c09c8fb3170a3bd477b8ee91036201c40984cb083e2dfc0ef8e39028253fc391933e83bf020471c8a691cb61e5c3ca81df143a38f410c87568257020426887708083037c073831702564dec07383170c22010438089bb1936214c1cd461189464dea095c31701ce0504041842b025647a419e83391e350c9e5a1861116f50c5e06f8327062e05047a4858b8ad64c4c2aa4317864e2cbc193804180820504073810901023bd48f484cd09a602044bb82791b8a543a13cce39260e1c8a020c14101022e14073849b091e050404081090082001409c8fb3143a29f43c7882f1c7229cc2c58722821314242aa40418102042402084d3082609e418b40418936123c71c80410e4647a2020c0810ef21dec2d08b011d522a0c71e804105410426084878f89a61dc62098e8a8e931dec15241098936123ca908e39142e29cc08481371f662874417872314fa162e141877b05410c9e19380de8a6302ec18543278282039c955832708822b6469288ef10d10f5e34b89af27790c9e9558697113630f409487470dee062c9ba92a5064d077e53e8df72a220a8400e859a81cf037c0ef800b01ce10c4041814107ae350c82f8d41143228746988cf914fa37dc0d882a523ba09b41e2904b0c72156c5708ae913ae35e48ac8c7c87af14c40a0800b01060f5c073843103be1d2421880831e4253a450e880b102e33e453e8df71486162a3a4d59f10ee04e446e899f143914c60ef81410016039c21883d7010614c442d84f913561dc43c688db114a38d43878757235a307c3ca880b102e1d223c6cba716b62e923b8c3d70016077c07384310a6226ac0418b6702721b4c50e8b3323c9077e0ef80de8e97493444541df87ae0504118826523d1039e06f814103be0f5c0739591005d039e0ef83d7137a050407391e883bf037c2e0814107ae08c4005808302723ba45bf89bd1ec205fc27c855703be1e6a3a4cb2d16da427441d458395be160a1ebc3d701bd1cbe0118ebe87af002c1eb814108623c84a748fb5252e287440388130f2e33e46fb899f188a49648ee88dd15d24b3a320c0db19bd0f5e2e0800b07ae037a298c7190a610f7e139900c87af020c883435586f6398c1aa83208697008c1eb80230696002c37b874700c601fc60887708697090c37e87011ffa0d2c09380f50242003c097825d1436206c25592da87af002c12186fd00fa10c41528a811dd240ec7fe80f50697002c121870102820d2c03f94e91e42206c50e923314fa10c4152434b8e8e161430d878910a50d2606f87010946056452a8c1d1a9e2b543a441598e02128c3a386550da6526c777820102b208120cbc4a3045e4cfc0cb85fc856f5094159cb8110d508be251842f0a4a065e56a8ad9183a353cab08738832b20a4159861882b7128c2178e7115aa2b646758d25128e49bc92b887919fe1c8c431410b940652fa011c6fd0dee1c043a386d302b640a401181290016065427b87330caa050411f823d032e073c3a5881b0402295452b8d4f1a4a2efc790810b22864d3c74b882f10c5065608b864080471b4c3a387010dee1ccc0ad86fd2052037c0118129056e19ac11787470cea065c0ca86d30e021bdc37e902906923a340e7820114aa30746a78ad51e421494217953a845f1d1c36987010dee1bf481482b70cea0d240a084c70a1208bc2908ad91a9e45ac30d8f210c2a273c8a342b786920adc263852115b2353c094920b1e4216121a4c4c110362f4c0c5834906960ade11d82b7047d0d2e2638e230a42112456a8e7d07be030a1a4c18b17a6050409494c12416383c9ba92a5139e1614193ceaf1c7e183a011c0df0dfa056c81486f70e021d1c3978bd303161e340118e23097e08ec11f8df9069611e4193402383160ebc6fc8023079a0c9c1a48e6e8047062c5e9860f004639f476583d71c8e0b84193478d86e612fc3de83af089239ec0dc472f81be1c043c68ad91a9e1cbc1b983231b924cba397c0df02b63c8403e81290dfa40a43a386550dee1c0436981411b1a16142e58bad0c36228c41488530eea1cba3c6c7330a4a52fc217844586e611123c1c81b183a3da467582010616250c35c85da82b7056c06f4781885e35923b6d31d1cdd056e380873302b629546a78c1d15aa))) (q (q (ReplayFast.packedGroup 6 0xa1c2638cc11d75059e0b3825b088916fe088804100c601fc6d284550c1e1d1c61e44578fae219a088c1410222002c03f84570b7e3c848558a1d1a9e3ba436c86e51bee2d0c5bf859f0ea2195c6a945bf8282044422b85bf001601fc88387708b7f002c41991d089c303e44f444578222002c03f8141220e08c221ad0110409044608e8141022210d44f6845709c23ecc19e8ef489c304dc6aa8d93143a1b64372894b1bee1aba22bc45701f2359c09a84cf0992353c7748ad916fe4acc292886910d62bcc2118ddb0b7d115e0348075036627a49598af515b2349443485bf10d510d608884e1023a0a162c589ed0281044608e84350222048e03f93b8822310d40a0811d02460a1422b90ab02721b643728a1d1a9e37dc5a1859f02221d4222bc0750282047414284e108ae21a48d68b7717022de45bf8f691a8a267c68485250ea6108c36c86e51296196432b88d30d7a19c222bc07500d2050408e828509c2010422b87530ea21b64372894b0cb2195c3538b7717022de47b48d451bee267c292859711a6108c35ecc3724a51a9e0a08041023a01a403a84570ea61b9427093f90ab63aa409a8169017602e4353455b96022e9c2cb88db11a6156c211874a8d4f296454b81fb060a0f1485b4457967e2d245a18c1d1ed23aa46a28d25026a14949fc842302d21af405d80b90dca0c1485b81fa850b4ad43534123886a0504270804106e61e8c28481231f6620a495d8dcb2a3e216c09485028247142402083730282018c1428dcb050e048c95d845710ae10f48dc428580c60dcca8f90572ad20ecc12f8285118e1f523d1c04106e6050408e89d302521a9c4149345075e096c25d8f410f7a31cc7638e7b050e3ce2353c869235a2e045bf87151a8a342429085252b121d4c266842325dd10d6270811d021210d403f8f211dee3bd450d8d4f082a10842668c1d16862ab494186a68d5b12ec792443589c204240a0811d00821eac21a932502723bd41f28a1b1dd2133460e8f6916fe35ac9ef83b907760c140fd82050d5a02fc525443580d201d43e884350f451f5e3c78b808fa321a48d687150fa110d64058817105e1c8c3b58c45157e27a435e86e523f61d4459f8b49183a3da47548d45026a149429080b901760f940fd8305078a10d235ec753167e2d2460e8ea90d7a08023e8cb77170230747b48ea91a8a04d4292852107ca13346b583b907760c1410280bb186113860a0811d09c11ed66a78d25027201d4435886910261a2c09a44e18dd630346939107167e2d245a1881300d201d460e8ea91a4a21a409a8201098702e40b444bf86e64d1426184be81cf1bac6068d2716922d0c4098d451a4a1384aa580e68f5701043e4812910a64d143e4885306e61c7c6e591311b92092a3d1c2b30f1f3aa411581348e071a5c61e4569a36a219a299c07f170d039e073876a84f335140b5c5210a4a13342954167825215a208ec0df02d6059c08e87010a6504760b5800b0282059c03f848b008212ac75389b703ee09e4a8a8c2705d2048c08e8dcb001e097458c416782d6002c03f814102ce1c0c11881f70ee212942498def29d247448558a3f102e07e41ac81b1083a376a3b8c9ab00823a9a381c16b04ff1744005416782d6002c0b385d10b15059e0b5800b091601040a0827f0ba2059c7908d4f1dd22d0c5bf87530ea21c548f34167937a002c1c38deb1b0a34a42258e170e06059a2e8d2ed181909fe0b58041028208c41bd84ab2a2a1f2413f45339386438218dc4f7046204a49dd823d139a1d0a13cc4f706f614da0b5c14104f2127c251816b0e02122c299831b085e2d844d4896110ee23749748ba68637226c380814125520c6c2fd85f5106603a42a18ce11b4e19c2299c14104f2127c0208cfd0a660dcc03f842f0f4509e624f84a302d61c0424589bb12c21c04ab98b6901d22aaa0b5c78f0936123c13c814102d61eac3b895211bb638e457985d10b7e47423d5c78f00fe127c0b58141008233f41b987a3a3a23a2c41484c725751e3e24d848f04f205040b585330ee254846ed8e3915e617442df8869235a2de45bf899f1a12236c3a9865923851dc65b09315099e2b5c6858d7f133e1b6437288db0cb2252a299c49f008204a467e853306e60a1c224843d1c46115a1e1c3c10786279a2e1c3c311b910f621e8449076509e60b580410946162c13c8b61028105ae0b58417085e05041db8411091e54842998ddb1c722bcc2e885bf0b8621a22dfc8310b7e0d622e8c86b0b872e0475489e08b7f1de43bb85bf0ea61d448e186590cae234c74385968b7f2d0c5a08e1d133e165c5f6865d11a514ce24f8041028204a467e83730122061c14391b900c21e943ea4359905a20c43b5416b8946162c0b5841500fe548480283178ea24f748fd416b8946162c0a0804104f220cc28c886917022dfc7548d09235a1d4c388871506b21b9407c816a84f304a424f87c906e633f4429871e81cf201c96a882b19c5010606f831701be09e40738041085a05040408ef1170221a443587e302723a2c50e84d1099629f415283db077e1dec710427984f2037a282c2e3068509e60738041085a050413c85050677020419d85248a0b09e404080e7008210b40a0850506772b5c56c8a7d1a9e34941518e3d067621a2282c2790102039c020842d028227cc98a95210ca2) (ReplayFast.packedGroup 6 0x4c407a92332a2a0ba461382c518e6014c7f3841d2ac6376c0ab8151031e10141af8536880b186c30b8ffd0b6a18bc68e8624831f05ccad6818f03550fbe50e8ee9133e2dfc430826f100e24dc46e88d3083a1a8a1aac48b0282010408480d3070e002c03f8159059e125c25495151052393c61382e501ea0c4c91982c5062b014c63942e580fe04c41728a1d09ca25cc4cf8e3911a621e43914313905620a403f80f501ee186c30b8ffd0b6a18bc18990b9147629043f58ba524bd0c4e20e95631c72055c391815110f2153c68e91dd1d0e3f52172c82b00fe04c450c8a1d14b637dc4cf958723ba497c20e8e390e4621e42a58fd4859f0104069951502121f244e4831315a2393c1d9825b06a9056624b848b001630345a48ea9015a38a409880f705ca546485c81f30a6e069426384f90e32087a069c0d301bd04de1c4951f20ae0ecc6d48411085e31c4ab491b904ba1f543d08c7f0f4a3a9475d82e1080a55f2069c10902820fbc09b8159059e0c546a280d31dbd0c560a081092b222c045a48b81174e4fe48ba886922b218cc4188af3289a1d4472d8713153d0566084813709aa0fbc7f88109026e4a2c0a08109026e56441f7848b094630e450e8d4f1dd237dc4cf8b4316fe21a4435882d106204ac3bc877702b21c044d487310eb625744888bd282b351345f6921f1c2104de0a083ef0212056418a844100fe10bc09b8b0117022e9c8ee859f27f221a443588dd0f2a1f8c31b8ac91706222c24c8ef688830fbc0848441088a50945c0444582820fbc43588690fc60c549fc810908820ef40ac91850f2a1e4c2228ad715b235146fb899f1a9e04e403a85972b6e156a222c14107de21a418a93f910d61f8c0848441077a46143c9882902b24c0c2908525098e132c2118ddb171a50945a48ba7088a1c044d48731192a2f4c3ad43bd89b20ef2220c31502b205041f781090932034c5808b4917022e9c9fc886910d61f8c22084468aab38e456c9302888f04248c287950f2618cca2687510b2e111438995b7192d11163a98c0711a5034e246849901a5110618a848d093205041f78109102e202c2208b8101a73aa46a28135260603dc069444189b2123424c872907ce376c981841715b23a2c6a78075081b055c09a431582820fbc0848315078701fc21791d1027204dc77b8e8b143a2c045d383c319f2167c46d84c50f2a2f1218ac159021201041b9814107de103424584bb096650941d9843d170236a443488290872323c1b48027062a39ec18c95688873122c1b984d92666359c03180f5058a0c54752440d808205040488c72845f11249884091850e0dcc0938061087a0b7c95e840c80c3049c048828706e646e41628a1f10a61dcc12d8a0b1d4a163c16f945100c105660a083ef021208bc0ac84a110360ada117c07f085e04dc5808b81174e167c43588dd11b6197449a822e826f10bc75480ad1a8a04dc0d7821329790566251804106e605041f7810902b2216c21c84410a42131c5058dcb0692509415b8b811026201c4348e051d7e17ec8c285cb0f224b92220c73110b6010456c8d4f02721654031850320d2275430c844904b62f4c2e485cb1726003c7ba8dcb02be00d221cc4a307de4a54084415982820fbc08484d9139e148456a8c1d1a3205644c642cf89aa03fc25085211ab22b642b782ce87df042421c81412b22010422087f70aae15ac4d285730aaa4a2c2458445169a0fba222c9a5118226446d6895c888310e425184408873111c10c84390282042426c8445077b14841de8ad9102e202c692868707cd111624f8439888e0104356837302121f2418986711b9631cc82b83b31b52111412e83150872003a338c373024e1c7a223c6710282042422384a110360ef499f4687a66615be03a81571acd111e338933f088e128c08484d900fe3bd2223c0410f92042418983730ce2111c02083730d0e049c0908dcb0add1a1e02087c902120c4c1b9871f1b960d244674671828219c42998141021219c440d80410d0e21aa175cc8f1c2a3aec1758d5e8d0f206c2508b7717023da46a285250a4213442658d6b07720c3a087c7f3021d19c62e88109008249142eac3730e42049c0908dcb1cf615be007825d0ed9111e73d8121088d10d65c48434825b1b8c09686248213042406f41679036409208ec3f11c722a9c72d8acd114e13a2088c41713fd04260a0811d02220424020816710d20a14419863282cf04240b3800a850b21a44358833050904760848041023a0502142c9b710363a9a08ec4f70462002c094811d02cf4ba45c0411d90d221ac414881b16d50426088811d0282042414289ed02ce26a422e8b01170221a4435882d106215bc03f842f23ba4c943bc812a88bb3aa46a285d32565059e3da8ad90baa4c5429292b30846174c6ed8166850b042408e812302220a143808141113604a431992a90c2a06542ba8f550ce10a16084811d02460444142845c8b7f204c8e7445d8a1204a44ed92e70e8e4aa2142c141021204444e78b4b0e8e1172084c109023a0a14220c1410f6a2b642ea85210a4a110426784210a562ab42e981679dd22dfc34341098282044408e85bf02ce4c9409c8ef507ca3ba45bf886b1036205c08484cd0d4e3ec421086af8e4638e2353c7010e0505ae680816a82cf01041b985bf023a04a40b38dcb1dea)) (q (ReplayFast.packedGroup 6 0x1d1c380889b175a36340928ce10b3a372c283427980b602d40a0835500b6135c18c86d3020a09e42158d7e84f3010418c8141017e372c39682790aba15842f692d119c2003c623858704150c6606f831903ef002c082807d00b607dc0a043198282016c26b8105066e0c641aac49f13d902fe02080be866f01f42158e8a8633016c05a8309808237fc6e580bf824a024c2c48bad16c60c2200fc151003d016e02d8041017e1d1c2c2950b0d0102fe05f805b00822724aca428f99e6296c5ca8e3903a6240410f8173199108662728e388377206c26c84a10a422b547b4830f048e1fec56c8d251a9e2b4c52d8c1d0b3a5544417876b188a055c097806713d2074432191b2817f010402d80bf0f76172471590cb21fa0d24702405b81be05040dd805b00160a3c4de8219282a1144189c37b17b614fc27890d6851f016c00580410dd647243e941bb817e016c0a080411ec226f460681bb0fa5016e06f80bf00b605fc10c948b085604120bfc6eb09464de460640c583be1484a8792fe80b7050405f804100b6127c062885b04321bac40d8b8702122eb4082828f00ce1c3c38b86191ae2286c2ca40c5817e016c24f8041028213642908ad91a4a05fc3e9409f8082027c062405b80820c4c02d8218862702fc0208141248a216c2ea828f27162d72172c071027105ae62887528213004c00a93af0409041602087d2817f02fc44d812900820c4c5d68618817f01041898109028202fc118816b1036010408282e506c904160a080bf046205ac40d800b09ee04a40828315808205040ca861b047a08fc2e485850b1238940ce840918f505ae0b583138082542a0b5c0bf06ea13dc09480411f56385205fc0bf02d509e602093d282d70104084cbad13b502fe0a080bf01be05ac0848fb282d702fc0a08041105220bc415827902120c4c0a080df102e1dac24f816b027109e64148129008209e40e18bba84f302fc4148141008209e4189cc1f05cb2eb49b44279828220ac41788130ed6303425182791691042606f80412b3502fe0a080df017e3ecc08480df028204a40208bad247e0b3c6d691bd0bea214c2ae940e859f128440d8456817f04240a080df0252127c1678ef502722e1499284cd09a625dc50d8d4f102e30747b48b430e461d3c5248e390db20eec1dc81fb060a02fc0f242cf82820104414872d00c62eb472b819992124d9a084c04100b7542c020814127161cb2020c0410332016c31940d39bb61dac2bd879d0a0901060208109016a037a02dc14105ca0b3c069800b0212016c02080df00fe03fca97915720260db440b880b10621c4c38b8a1d22b2396c6fb899f15e62a7a172c199059e034c01742cf82120504ac1804181be010406982e50332270c005805b1e4228746fb870106f647742a19593059e13e442d8c9f1226309c5fa8336859f066417287010282034c00589c300b604247908a1d1bee0b3c8ee85432b2601fc2cf857519f2490c7748b7f133e286452d93f91f664f7c41483e724a23afca018877235e003c469801112e225cc0ab906a859f0b3c172c0d3001601041bd819902123c8484d90608333066406f427f8226052a137c0ff2a5d066602d881b01a605040c7d4e90015016e06f80d300820e1c084814100b6564483081410212016cac880d30082063c4db8378831f050408480d3001601fc1b68ee916fe353c5a180ff0d52559a0acc9c323c1016e02080d300b612e463983871f8a5454093923305d23f9c6138dc9058a014c0ac8701138645b44ae89290699056606981090082418438c857880b701040699515070e09fc0c78e63095e13c402d89b710b6327c840880106322a94493405b8082034c0c78e6309e20f8c25a814104fe0b3c08481592a2a0e1c00582e500b603d49198df506ce214c18c87870e5d016e03f81311436286450e8ee9183a296c67c8df7133e2dfc77792430b3e09bc430880724be06647778e391cb6016c2bd85770e710b96414905505c9063e13f804101a654541aa814104fe0b3c08481590082034ca8a800b00fe0e1c18983ef026247cc07a80f724660ba461382c5062a063c10982c71fcd084e48081d309be44dc2398a57179e3bbc0fd95ad1915063e07b807f031e42e451d8a3f148230746928ba51dde2184403925e831f01fc214841d2ac6376c0ab8151031e0834109882103f5063e0ab815101ea01fc0c79565080a43044298a4f14a61dd46798cf91bee06ac8ee82150a9a3a421f7c313028209fc167810902b20104069800b143628747748c1d133e2dfc777826f10c2201c639925f006e107402d90c1233d0c4e0a0827f059e04240ac804101a654541c3800b105220ac7278c2705ca03d49198ebb1d4a0b142638fe3058e0ed418a83130c36074c480913708e61c3c52b8a5f174e3bbc0fd821f034a497a172c82b00fe04c450d8a19143a307452d8cf9133e3bbc921925f05ca066626f81d30332086a167c0d30b8109fe069827e82b3010408480d3070e002c03f8159091654541678355936e216c1a68e4f184d0b3e069800b091605040208109070e01fc0ac82cf092e12a41aa83ef026203dc222956302ae0544220820d042606ac51d8a3f183a34940fe893b10c1111624b90b9147e29046928ba511ae2182220c04101a60e1c0a08109001601fc254849709160564167835507de) (q (ReplayFast.packedGroup 6 0x10404980ba843b024c01780412aaa554a092c09301be02d439840eb812601048a040cf8b12049430a40bb9b123042049c0cf0282024c05d802f01be03ac218807d0f1a237418c8b49170251343a993f90602310a075c0df019e050404980bb005e002c21680eb17022e9c9fc886910d6202c133821d230a1e4c46d4267805e02ec0678199a50e4842075c02f017610b406780931d5235140ef89f30a4a132c24c927e819f037c0a080930176033c0178909086201f47da932501a208c2067c141012602ec017800b085a033c24f852515b2353c69293f910d2456432880de819f00bc05d800b085a0504049804101be04a41d1849f264a1494039806715aa2b6460e8f691a9e34943fd813510d220a40cc85c90b8e172c0b48fdd0d0602e43d380cf03f608043b985851eea053c36987851c6502ee06f80eb0176024c733814082c746f48cd40eb828202ec049802f01d602bc0b194d9085e127c2928d5b15aa2b6438b8713183a353c941954319fd058e0498909028103ae0058093017600bc05f849f043a216c1b2826701d603d42ca93fd1a9e13442658ad916861494a2684231bb64d22075c85b017e010405486191cae1cdc39e85870d0618b49e8802902c6192c0758c8f0f960bac157829c84cf02fc42d8365008202a405d80930282099c30c917f0b2a16141f88d0484cf010439b873d0d0618b49e8855d0c9617da10ec093028202bc01740bb81be099c05d82e5017e010410e80f519c204d42b08d4f16863fec3a9421d8e86010404981411f061854414821d23350b96049814107de2d245a18ea91a4a0b9409a81390e5200e427043ef8ea24f747cc871507dd11ce02083cb8c320f2c30a40bb817e276c094804101260504133923f08e61c3c96887510aba2cfc5a48b431ed23aa469282e5142a04d439493f9017629b49f2881b26c911ce09480410126050430c8615032a214c10ec21d2695111e31581f1146d11061058618880b1724715861887df05040498cff1aa63bac119426781be0fbc1338041017e1d0c20283ef008254c405f804107de3e0c204cce10ac224f2202d531012601040a0917f1826161409a83f1a68e36b21f7c2670282024c1aa800a8797182c8a5426784ce01041be9166866f56242d74309899a376a167c015061d099e02080bf025248fc4ed81410126002c0cc8fb3059e36b4133828b808223d44294267825202fc0208f44833304a44148617012605040208198813f34fc04f41f7885a27cc29283f108c613a445e8b29159d060e26a8352827f3c741b4412b8846149204fc4c51179024e0a0804101be07dc04f8dcb0b1204ac0498267027e20a44348b81235a3aa4387828b026904fe0208589027e060a133c0411c0504ae017814103ee037c03e84311f6a4a5c8558139170a1f8c3cb86eb143a04ac53e87488307037c02086130c2e1c3c39b873d01ea3a043168cf116c504fe0208589006e00bc06f82f50c36185c7f48f430bde3fdc2d98e570cca060c03e8431252e4e6485587451e520fd433086e51d29027e0fb8041013e04fc8cd855f17561fe209fc141005e037c41480410416171c300813f22a23ed4341413fa532050204fc1f700820c242e38267027e1a0c1e581f7005e010418485c7027e1a0c21880df00fa027c0a08b5d0f1a364c8d68c1f1e52237407f87e30f261ddc8c2413f8612099c2e585c70b92027c09f80410aba15842af862d001e1dcc39e88c50c36015433c413f8612099c06f80411d7e16cc369813e8613027c0208308813f07dc19b85c70b96099c017814101be010404f868300fa10c41e587192b2210121e5c0df005e05041e58ebf0da6335c39f81290c35027e017814101be0fbc38c9591013e01f42188405ab021d446788c1f0f1a3ca4415882f169203ec46e88ab15061ddc37a82a287df00bc0a080df00820f2c75f85b30da6391c218873f03061d4c09494051682186c2b2899f25a2497c87843cb808215742b092d119c2186a133c5cb0b8e172402085850b0e16247ba862d0ee6003c75f864b0b56099a19bc14101be01047e185f90aba15849689591281a4b440208585253a45ea0fbc04103ee0cdc6e580bf2a620d96020858901be45fc30b870f0e86049c5498c38866f07dc020953103ee010405f83099f861cdc39e862d0aba17e20fbc04101be050401781f71b96162417a80bf0c2e18541848cd70cca0cdc34f92d10c5a002c36389d31a324914abd4337808244ea184c0410b12025406f85b30f7e157471580b525a10bd609380b5024907de0fb80bf0417010406f85fb0bf215742b0855f10a602d49688ce10c2a161c2c4820a83ef01046c1804101be3f0c2fc85fb0aba15845f492d1038643b4a064105885e2d8205fc0411b0500be017830880b7054c1e5402f83ee02fc0178141017e016c6068b431a4a04140688868817f037c02d80bf01fe13549fe82f4861307dc99f42f5817e016c02082f51a061f4a17ac0bf008207dc02d86990f760bd442785c90b46184c2b9817f89464a2a05fc1f7267e07dc2c5830902fe1b4c08291c9017d0c66754907a817f07dc3a180410d3202fc3dd82f5109e168c5fe417f83ee162c0bf830990361284082814100b61914159417f83ee162c0bf830884f301042c3885522fd07de06f81f701be016c05a84d702820c64419804104f2) (ReplayFast.packedGroup 6 0x206c06f8141005e025400580a100fa10c404984f7285205b4026882910c64b2c5c0404d8126226c0948405028202540178041271e0c6c71284f70016037c050807d062a0dc413881c68047024c02081330e561d1c86a80a10082024c0998725182208743878023012a0dd40a0802f0016037c03e804d02c606840b28dcb1d0200dc2c480510c2e3a9475d85b5058e131c51081bb035620bc4538f7a837720acaa888fd1dfd06ae04a800b005e037c050843100fa07b46458f0b167229d4622912d10f20a94aa78a8114a6287452081fb225640ea0d0c02f012a002c06f8141014210c403e802303da3c2c0b18b390082024c0998725182208741ba84a92a4e3374455817102ca372c74080370b12014430b8ea50b6a0b1c5108c8b035628fc51c8d2514fe2834aa882a504f644b20b2c041012644740994163809a0284020809302661c94608821d0e1e037c011809506ea00bc005807d0862075436f88ff01d2125c0b18dcb1d02162402886171d4a16d41638ac3144228e485c41638082024c88e404d8142010404981330e4a304410e8ffd0aba1cac3a3870f005e025400580df028210c403e802303da0dd47858813100e17d475f85b50c0e372c01b80511d4a0b1c026882f0e463114771813919fe559450c81d5158504ce0508041012604cc429855f02c6304410e81a11b961a742f8875c809b050406f80a1012a002c03e8a21005e10c40f68f0b0082201c026821303763a3c59c8ab719fe322c53a8c4515de35cc2bf81f5044e294c5e48164844f0254005802f014210c44cf879f04f6548a0fac02f012a002c06f80a100fa10c481d9145143a24d4aa741ed898a36bc89741bb83aa1c6c77786df11fe2b12026c141100e025400580df014201f401784311e1612a449b8933009a3a3caa08ee711a90136499893b005e028404a800b03aa1c6c5618d1d173605446b9804c8343037c04a8093005e0d2c75f41638126058c552413381be0254049802f032e0d2c05d8133032f02fc0208dcb1d023c4a099c093012a037c017834b0eb902fe05080410126555410e93950c25008e05080950016037c04984f7025250a405f804f1b9600940118bfa817f028404980412aaa555c10e40a18266037c0508093008202fc60887250dee02ec0b191af03d9038640d8f6919d60c2c49f887d05c5028605f80930082304437b85c701c202fc049804118221c9437b80bb014216a47408c468267010404980bf18221bdc39280bb0b8e11cc1138ce0817f010404980bf032e1d1c39585851b1a45fc099820b2a6504ce02085f30265065e05f804101260bac89d8ffc82cb07ec106820f1d21047e0e981d11cfd03a67778c5324dd03860498041237a214c865409581be02540d080e1235e03a49e38093032e03a40208ffd0aba1cac3a38e470b9617d2074c141023e037c04981970e6200bc04a80e1037601043928c112aa617fc9b340e18342037c08f81970e1e024c39884d9005e050404a89f315a6296c18c8ad7133e29f456a8c1d00823ff42ae862f0e561d1c3928c11024a10b410e8dcb01d203840318037225e0a8c3b1885f139e059443b954f11aa29c41fa8ab7000e07d40ea815103f507d6247849b154d05960b2865283430104049911d032f00bc04a842d023e037c0498041032e1a546088bd70d4a1bdc05d8163093e52fc0fa8ad715b205540a88cf91a9e3af407b903a82c7171c04986f701be01046e5858922da184c17a8162832f025406f811f005e010404982eb0da61d1c38086550b0a128c76081972aa62b640318e471a9e04bc07a8c4681c3010410e80e11c8d03ae74090ca812b047c06f8093008203ac60887250dee02ec04a91af034207b69ea829c8343050406f802f0082024c0758695085e025424f852515aa3da408f8c110dee1c943af828b1352206c18582c7061e33ac92b84c104f22b646a78ad7133e02ec2e386a510b6186407a80c7025e01c40f688fb127e16fc43e82570342298c69e88ad11b507b62e380930dee1c9436882e503d90a2e049804101d6304437b872501be047c05a82d3051616a48bf409581d6024c0208c110dee02ec2e38dcb012a432c169816281d7010404980bf01d61cac89e431981ee49ca075c0eb017e010404982eb0e8e17cc2c281331b190bae049875c85cb216c01784ff1a990b4e08f80df0126010405a828b219503ae16980930e561d1c07542d3823e050406f8041012603ac3a383490b0a5644a99429d8126010460886f70176171c1e5411f81be00bc0208093023e1a54217889b18221bdc05d85c7019e372c24f852515b2353c23980f519c204bc2b0959323a90686038806504ae298c4eb82d31591047e0208093005e047c14e82e50e8e17c42c2923f1d02554a0b2c16503424f0214ec11f0082024c05f829d0e8e17cc2c28133247d033e049889b0082033a14ec0410126226c05f811f081211ca08fc0931136050406f802f00820a7421682e50e8e1bdc37e87010b0a128caa98ec100c62b5456b8f6914fa0a941218023074240b487a82eb023e4e0418c8365103627f21b2c0931636008a18cc5c9109e184a08fc093113601046d58e47023e482a175c02f0282024c1728701139e5302172c09318790a76049889b008254d405f809311360104220820b023e338405085611efe17da133c75d0177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14405f81a103b2133c26481b90916127c251849b009638e46ed807f041606aa0dcc4c9099e135c0dc84550d2e0f5c36982f1031606ec65241b98992008c03f80ab084206e20ecc1a1017e01440ec848b093e128c24d848f0426012a0facddb03e9012e4dd84550d2e4eb437f8ca51b82183c02582c11cdd084e011807f1d1606e629581b9041720541ac8fb283eb008c432947906b107660118d6706d63bd429080f901fa205403a8ad913d2070e1ac8b7a8377008c40c8cef15b214941d38d6b03730a440d5cb7d0465068601180bf00a2068426784c90372126c0d541b9804611745c0886b10d220541ac8ddb076a108c0df8ef68343008c05f8051033e126c24781a1082e06ae42e8ddb1dd22dfc16d41a18046148c1a98ad91a9e34942e9957e833f008c22e8ef51ace2e0403a886b10d2205434540bf98d602fc4df80511136306c24f85dd033e131c26b8ff2833f3c842178d9e831f1b4c6528201039e288a0b1cdf90c5618a437c86a10eb502fe05f8c6a8257271434b94c0817f008c02880bf0942058c09589b31a3e530485285e917a61afc50d8c13026904ae01180bf02c6128402885e915aa09a205fc38b017e028402884d72986018c0df83ad04b611241ea8e6e81d7008c2a385451c3d02fe217807f00a23a2c26b80a19366306a028c0510142008c05d881d031d02ee1bd92d70046206c005807f01761b9c8428b3f16922d0c62b8ea91c3a532c0988549017e010c2cf40bf8046179c05e8e36817713dc1bd89cb1cba14fc6138479026502860118051017e3e2c011819f0f92028405f805101762fc45c0849f025502ee284873510ae2682050c023017e0144250853317e203ac5bb8c1d01420b040cf81a100461a5c05d81cc814302fc028819f014244c20d0c6e70f9d0286011881d09422fc45bb8f6906160b1c5c08d45014204ac428419f80a2050405fc37f0a4e308405f82c31c4604a40af419786fe26fc764415f9c2a3aec1768d5e817f008c2938c2106fe014440d84a1017e1b9c84290ab167e2d247b48ea90f1e0c2c09a8509058e3cf205fc02318d60dfc02885270fc2065c05f84a1103630843e286f3098204a40af84c7196e530c9fe8ad500d23da4298856282bf4aec70a8ebb05da0bbc6d482b5055606e400783b3097a057c44e83e0832f008c03f8f21085e287417e8cf91bee267c0d785a1008e197c2a3854502c605943cc88da82cb31145648a35170606141d283f71ec5058e21784a101550506011849f103a2fc45bb8b811ed23aa46a281350a421494185853108d60f940cf4133913650ba095c023103a1e3c01841258d2e26ec9d68ca502524b9a075c02300a22fc45c08d45093e3a6a06fc4990255033e5f88022817f0144250881b087a13f474d8ad515b23da46a7830b058e4a4c4268e148177053cad940ab80fe3bda04ac3691d4a388c130902e80a3014404a823106e6547c82b83b31b5202ac1918e6f05c2372489880bb15b2353c7908e7b2ad102ee24595790a4a0b142178e7a8157097c12e902f10a64d1204ac023012a13dc028881916e202ac6e482df22620ecc6d486f3017620a43d0836110c223dc3ea8b7704be30743998201039e4eea05dc373220502860118819196e1eb48fb40958046014440c8373012a1e840558dc922621dcc0508bf881570dcc191825d055640bc3e68366814321ac5c08d452af2122c3d083730f021f5412f832305c20d6c73d82c4812b0dcc04a8e6f04b609748179344812b008c028881910d62e046a28ea916ee33ac60e8373091602541da824b1b921bccad9913129d208044a181390026495c23886d6812b0dcc71192bb097d024e011854718d23a1c2d04051a63e0dcc98d404d885a2d82020c86708ae3a8a017cd4b04fd009645391ba80470104049814101be0254011802513861c049c781252b2202ec3ad919b13c63042012c1410142025406f800b004600b403e802f0862024c0208f0b009a00944db938f01fe40ec50d8a1d1dd2307467c8a7d16fe1314152902d10c62ad43bd8c45131e2ce4ab281d503f901360a0802f0142025406f800b004600b403e881b0956071c431827304ee468a012c02301be02d4012804d019e372c105404d804605042e495c4804b024c04a802301be02d444d8041271e002c050807d005e10c40a08f0b005a02fc0cb9381009a1b4c3a386fd0caa16149a68fa70c2602ac01285b50b92004473082c705f21184075827700a2204c4038e5b1dc604cc67f40518282028404a80df0016008c016805082670284017814101be0254005843100fa008c01680eb1026201c8458f0310fa12a40a981d914121ac456340eb854646341a1404d8126226c13340238126008c026873110b602ea026c09300461c0404a89c30082013471588530abe499a026c04d01260254050800b01be0104099802301261c04020809513862d9205dc0930e0202544e180410eb6304405d80eb13a9013604980230e0202544e180a100820dd4acf83dd09720a5c6e581c312ba372416f812722da3044494943c8047025400580a101be010404980230e62216c0268197026746bc9e390ca809b024c04a89b70e62037c017834b01761d6a011c0950016037c050807d005e10c40a08f0b0046206c25590c5151e092402681ed01d233fca11872300a34ea481d404d8046) (ReplayFast.packedGroup 6 0x149420b852908da11ac633820081533a141b98013025202bc020813f018e4d1405482ce82b3127c1458159183a3da462b82010616092c0b0c46f0d6e406a0accad516ee0cdc3944013815e01041d483730026216c06380a9027e0b3c64740c786e60b047938753098e2d2475481610b2a3aea009c2c10e32460c26c8d7d13ea2cfc5a48f27082e307462b8e291a8a4fec18c8521011254840098017161207f413c827f03aa0a442e240af808208c41bd9061015e0dec25c858b0a6e309c16f92bd10a612e41bd8537184e0584727404182b2031c020843910520abc4d4835b085e08cca8185a3a62a166429184c91c7108ce7d88232855f10e441484d71d5a540c15745998846126c2924439913610e44d4827b06b6131ca5e8ad91a9e04d407a8f5f0b32186a25bc6c5182110e644d883309ae3ab41578ad91a9e349409c81350d0a552c43380f501f203f4155861b188a161461a8ca500e20dc634a8c3c86b71a54a6042afa97a148c34a8c3d0822183c652427b935215fa09fc373027e05866d484b3096d010606380411d0a0582115c37306b505860948439268901060ac804110b6168a020c28b02b2127c0b08829008105861458159093e031c44d81290c3216d415784c71c464ff4a538ef5076a08ac56a8b1317023da413d93f90e520c3c0b09326855f226c09486190b720abc2db83708b7338542dbc8030f7d031e0ac80c70b6730e49458d4f1dd2126c2478ad916fe4c0c2d8cddb0b5f21a443582ab06b10b3e25d825b06ae08ba063c159059e3a14063435b9b520d6c95e84b38976541a063c0c7135215fc6478439897645e21abc3731f81031e26c8ead0b5e031c2598cc50a1e36a421c40c789b216bc1b985b106ae0dcc162825d0f7e37247ec8ea5018e03b22d8c4d906e610441fd85230a1e2b6416f8d4f0b2a3a9415383208b5f0dcc50585af0b6212dc01385b7058912de14484570f9612da22bcda906e60ecc22b90568b630dcc208852315b2353c2ca92f88b5f122c25d8d6701ea37d222bc373076637d416f80c70642097407642cf893e115c16785a393521cc42bf84c727fa03d483486190b3316142c386c5182237ca2bfc7311d6e32542bf42cf8516127c26c93330f1e4ff4a538b8101f603dc56a87291ed20b3c4f44457851620a442d8457266505660ac858f9386226c87084858ec21be46084159890a0dec0ac828b0b1e435c2788da9086e1664414885310ce46e45c080631de1166614587ad1d75163e24289c317b5056624281588b1712e48bc8fe286af0d5c438457b89720dec29c8c2705be0c8412e82a71fa203b21a6c4b915a20dec27c834d184e0b7c48992bd10ae413c42c4485ab2230e47748b7f0af6033c242457f982209842c28df2890b270c25c83872a3e39bc1928d811da612147f0457bab2203bc4e18378804717a40114579ab16008a2b9c70700450e9e1d380228ae356cc011456f8b9a008a1a2c345004514be29780228ad71824011447f88fe008a227c44f00451596a65802286bb0d7401141e783ce008a1e4c3c9004500c601880228ac7365c011422d845a008a2b0cf8b0045157ea3c80228abb22ec01142818502008a09ec13d0045156e2b180228aaf16c40114551a34e008a2a7d09f004503be07780228a9b32fc011454b9f76008a2a4c63500450ea61d480228a8f2f8c011427d84fa008a131c263004507760ee80228a8b573c01144eb89d6008a298c5990045141e6d980228a0b328401144fd9a0e008a274d0a9004513865128022897f3f9401144bd9922008a257d441004511e676c802288e74b84011445d903e008a220d4530045102691c8022880b403c01143f5a042008a1f8ced500450fbe5e1802287c3175c01140ed81da008a1eecfa100450f56780802287972c3401143c78ae2008a1d6c70b00450e8e2ec802287433b5c011438b96b2008a1b7c36f00450dae2ef802286cb1bbc01143618dda008a1a5c54500450d26370802286471b74011431b8db6008a18ac6d500450bbe2dc802285db154401142eb8a8e008a172c5bb00450b6e2a4802285a71b9c01142c18dd2008a15ec82300450aae40a8022853b203401142979022008a148c80900450a2e40e8022850b1784011427f8bc6008a13dc5e5004509e62f5802284cf1bcc011426197e6008a125c5e70045089e6448022843b206401142138e0a008a091c02300a203bc0919088831308f411f942d0312389a091c02300a203bc1c582130142008c02884a3024603bc8d384d72986018c0df822f075a193a109c02300a2469c094884d1136186c64386270c56199c3858c3c812b0e2c8dc82c51b1e35a404a41b980461bcc770880d103e31146ed890103b629844a040f18716363c70a40518046012c00580510dd24832028c04b001601fc02880f11e423ba45bf802300620a144e18ea681e3008c025800b00fe01441ca89cb1cbe3a9c379881b095604e450d8c1d1ed2315c860820504020c3c76c85e702a6095c35b80f114c5012e0118051009606e40dd8b432861082e2908525040a133c26483bb1ad5076603f81b08377008c6a78d2519de174c40a8d368373008c02586e900a206e4635875316923aa46a295d48373008c02586e900a231ac22e944e83570f1c18741a1804638e4534830f0b420f242a38256817f0e2c15e404b8046)) (q (ReplayFast.packedGroup 6 0x384084c193200e3c52063c01303ee206c08489b304ce0ccc4258509018e39dc56a88fb19d61412199c1f70026223c165c81b0946099c5aa8ad515b230747b48ceb0046353c1008bd10a0a40ec7bc86b9149252c20fbc1091366004c2518267111e3b0456a8ad315b230746758d311a9e0b2c100836f03ee074c0e880ff09aa279409787e100ce01ccadd42cb9366537a0fbc0130946099c2168ec115aa2b5c60e8ceb14fa08141b7835b00fa27943f0898e8213004c251826703ee206c1998ea1026a04e408492a3018e508c98041f78026128c165928b03ee223a25bc153187d07de216846703ed0b2e00984b7094615bc36440e190363da4187830b19d603fc5cc9025059604bc81d89f700ca01c45d98a6b14ba095c1d2887d01c2251c3558192896f1424182447f893a55b223dc4c709b24aea182ccb1109a04a484a42dd860a0a5c16e446da89a0f463a887530e260f420cdc28b091a4fe40cd446b90d60aac69b419b8336219a21cc35129790f461a48b3886a32b6456d8d251a120c5c09f434d95b234940674339817a2852194c75318b2092a115c37310a608ac8dc431f81ea540439890690c321d6c2c384b6827f552c09f4199aa9602bc433413f90d602be1558291188901064d5834c8027004c05782c1027e010413d944e8083004c02080af027e10b40cc89a703ef0b048808190833304fc009819904f62e041a2886907a207da13dc42d1d52351418f85a283ef10b441691591cb6194468085a2833302bc1608de90026010405782c1027e066421681f70ed21d9413d886906a62e045bc8d45133e14942cc848f023a0ca213dc013008202bc160813f033210b413d807300ce0abc09a81f70eca47243cb879302d20a7c05c80bd06522e745d38c1d18ae35140fe824b04fe166423f863914550ca6009813f085a236a0fbc42d03ee236c5d18d25068a0ca443441f783ee15cc19441f790d246245c086591a8a07da194d18505221fb4167c2cf10d50abe160901c84f704e45c28fb3143a3ba4155829114fa2dfc1ed9184833310b41608dcd068a21ac4348291230a1e5c0cc80730ea62d245418d45053e14949818c98833304e498583da827f004c09f80af8082004c4d480af055e06641948735135209ea194c42d06b601f494b8fb506723a2a0ccc013055e066405742af802602bc119804113521cc413dcbe50cf639ca119c00b00fa10c40168139143a3ba467c8a7d16fe2194155828b0522083e4c781b0815f0104009820f085a09ec42589a90e620644057849f098e146c56c8d4f04661a546f9858520d20d44901427b841e004c216804113521cc405784c71d16018c5eb875b1be61be4270420f808213e4057c85b04f501060098041015e0b048e4800b01fb135ca5a40af808202d4009820f085a135c4f98ad715b233e44cf8d4f1a4a3e4c2ee807d025e03e407e80af064606c48978c8a815f004c02080b5041e10b426b89f315b234947c98d4f0bba01f409780f5015e03f407c8ad7133e29f456a8c1d218208141008f7902a644bc87a92f5191502be4df889b091636544f2886f0c32534431380ae841f010405a858e8113346c4f24041802601041608089041e10b4157843902520ca221cc42d067b0b046ae43298916127c65889e50f6e0ca47ec85130aa211ea157c7190e81083e0098041027f0b048e4800a81130b048e4800b085a022409f8139212604d4033820f0a4a2b5456c8c1d1a4a08041a284c310d1083e16091c9001604fc09c8067026a424c216849b091e083ca908e39186a02f4157872305560d14167d44704950abe434918906a62ddc5bc897523f6315c4cf95b704fd083e26994b4827f353c7748ad916862dfc4f9874f12ee21a2020c013008226fc09f842d041e177403e9325032108ce81d8e7301ea30442d38fe8841f010409f89bf0322127c00984d913e62b646a78ad7133e2b4c6798ad51ed2307421681392126476c09a8bd7176203dc0ab89e50fc2083c369832306ca1d6c67f870f115225f48cb88d4841f2a247ce820105ba07541078547121615f462241919962365209fc9bf0aa60e0c27b8eb103223d9c3b1404180260104044813f0d2a004c216812906e21be465284e11d664b9a09fd37b0936123c216807d1f6a3a2c5c2882f1056134c1558e20815f32946f9895d0d963042044c42d09b20b444f98e8b06a60aac1488ad900e620bc6a7840d1889010600589c3046210c403e8fb5252e00c409c8b85105220bc415827106ea12e450e82ab162e2b247278cf914fa29c453182a504860c8473782e11b9203b4763801110ee11fcaac954e8027004c447401797f24af417080ec8027010416080130112344c00b82ab027e0b0405493150b3214842648ddb06b221a48c48b77170230747548201026a02e42b64017858202a45be8139026a03e407e8d632566148461a833d002e15e2044c2c1015202241558233099e02ba119c2c10152123c24d8ddb06b2373a044c2c101522df409c813501f203f41199315099e2b547938c570112005c13c4233aa4230d400b8c9d04f104fe16085b3015102be20b8d7e8153002c855875300e201945a48b431d52349409a80f913d216ba009c013015e010416080a9093e0a2c0ac80c715aa2b6c60e8f6918ae3424100830b04961d3c359846f2035031e24f85990a42) (ReplayFast.packedGroup 6 0xcb427c84fb0ea21c5c1e88d3683ef004c06a803903331a4c4d287310eb637cc37c85850f8e466c229890f04c100e6009803918e903e618b84b0818b3f3469486f0807307dc157803881732d0c039c2c10ea500e605481f7018a01cc09a8139212600e405c883301f230d40cc40b9807238dc1608d1305020a4415582c1017209ec100933114aa1dac692954a84f70a0414882ab0582123c13d8519194e09f2140c2c1017a0b3a13dc2c1017202f413d8ad515b22b6c60e8c571a4a34240fe827f0496552c3a7863923f602ba13dc2c10a461494269849b1bb609ec155829104fb1dac6e6954a84f70b04194421989764d120fbc0a901aa004c4dd80c500e608641ad419983322e046a2933503ee148c29284d32a41086603e842b26f604e4745848f0936287477484d31c7229f45bf83db038b0d1472d87230522219a062c07301aa002c11880c50152472403e8349062a04e46a78ee916862dfc3a88715068d031603980d50b1d01ce0548013038a13643dd87e100e60aac06282191a9e3ba456c8b7f194e553210cd0930819031603984d9015e552c4178b8106a603140fbc4132a4101ce4358b85170201cc7548d45018a04d40ef81d782ae54820e2c01301aa56443e9800b00fa00c400987d309720dd43dd8e2b1b92144c19283210aa22fdca9e419d8b6a092a0cac4a1061d064e169944f1d52351406291db03be047e248849d1c7103560098c75043a03540548193043a047a0c9c00b032321ac06cc4a3043a099c5bb8b81183a315c6758d450ae208041258943196e149401980c108e21ae406c40d5843a035400584a301520acc062cea91a8a476c06240d987ca34aa06ac21d023e02a600987d280e3003c14381c080cf20bc391821926bd0196090840a8027036403281c50026019c10e80a92ac2550c09a813901ee01c44fb80071656275c09f8aef160a2b845bb8b7f18ae03543b287670b0206442e2824b06c233fc51e88a90e3a198a0c8c621063623fc14040d5832203540328067038a02a4ab0813900e204d407b89d715c203644fb813f16ee315c009821d09d62de44cf8c45203e075c18d882f0af1045609082f5001d036608a8065038a019c009812f136e1cc40548bdd026a30e407a9501063e13e464f86191c2a1b043ff80d907c104560e2806700ca004c10e81932a86358c217852508fe52f2054c0130326019a032c1c50026099c0c88067043a09ec1658195026a04e405480f500e2019444d819d10ce15e45bb8b79183a315c675899f049616d405e8619247e185450a89f713d204542c38aeb039e0cac13e87e1050223fc0fb419d913620a4419861b06f613dca1485850b123aec6d4819c832b087450d8d4f1dd2315c5a18b7f0496303443385b511360652165c01300ce071413d8267043a1d0c27d82cb026a03d405489b727762bec3b082ed8d863042054c13501520ce419442cb89f6099c10e8a1b1a9e3ba462b8b4316fe092c60688670b6a26dc30e89da84f7099c10e842f0946149477b8ad515b201c40328c1d18ae33ac6a78d250402092c1b7813510ce03040b441f793d235cc57581d705da0f7467f9527083a44ba0ebcc450ab2229cadb41c58026099c0fb80670016004c10e84a3038a13642fe8d6715aa03ec07b855a838b07dc0098067001607140bf821d0e62216c22087ad03ad07de00981f70da60b4c1b841f780ce002c0c88013038a0d6c44d89cf0f7e1524220884f01ea075e2da8618838b019c009821d1a4d064e10e8b7c8323004c033821d023e002c0338013043a21ac5c08b7718ae04bc0c8837106b61b4c4e7824b0b6a09ec4ed4191843a21ac5c08d451d52476c168847f1d8104be10e8de0823f01f45c2406780ce223a063c6bf0d860452033c0c700ce04bc00580130862047a097c0b50aa5047e005811f139601f444d90e1189a304433d86a50d7e1b0c08a80f5025e28744cf9358822b186411c86152976045208fc00b05a64722033c067111d03860618ad480cf004c0c8881b09420384216819313ca1f840e2852515aa30747b48bd10616099c100811f01f6019c6ab41c593ca213444d81290c32186c40185890b4e0d0443994c08327004c0c880c7016a0b2a0c8c88f0026128c13380e1018e10b47608ad515ae3074675899f06de064477780c726b2004a0c8c89b032232c442681290c36162478b83408323226c009826709463b0456a8c1d0402073c102814f15ae29f45698d31085a135c4f287e1131e018c03e807317ae019c6b681cd038a11640b683af076a0b5c28692b1047a03d419f8f0303ae422a070c0c700260384750852f02710386063801313a20644063801313a20b4c2b784d70a4635f456c8adb0e221c546a78d0918364f748498f84818f004c063800b032603840fb888f0aa601f4218881b0956099c07f903b1436287460e8f6919d633e41008b990a0a495c2628d0c83ef002c57d84fb0e6a313460886c30d8208f411d899d00ab01546fe4193818e002c0098267034e303459f8c1d18ae33ac07084ab103643042b28505269e080494183290ab211c435c80c113f503864da95b4818f004c25181f7018e03840878ad516aa223a087c81b04ce30747b48ceb1dde46cca4d830b0a0a043c0c940e19036128c1338edf0cda2b5456c8c1d1ed233ac6a782051dde0c2c187850524ae))) (q (q (ReplayFast.packedGroup 6 0x33e450d8f69183a10c41e4824d098a168481682e3069630fc0f4820106d627f20f4c493027a288485c41358282004c050808106da353c56c9211026906ce0508141002602041b68a1d14fa10b41518275054a03fc26a8da1077e43d46fb8a1914b6548451a81b304da30fa0d9c4d501fe3a246ea821a826b0504050801301020db450e8a7d1bee33e40058431079209342af859f205a13140d882a5078a09642c18a628143050400180a1026a4a2c0d341358142050461c8d4f15b23b7c0a080b5000626ccae440a1828203fc00180a1034e04d46a78ad916864c5423687531e8e02fa050c141016a000c050849f09560e5483040a1828202d400180a0833f089c2d04141802607dc1608b67033e0504001837f1d69050600981f70282002c160875316923aa48f98b431c3a351459f8c1d09b206cc28f8417233e01d416d85a0836707dc001884d033e0b043a98b491d52165400181410016127c1bf82c31bea06cc6d492c28367000c0a0800b093e122c1bf82c307660b7c82b84810642211c2a881e905520a9c97d419f802607dc0a0800b05821d4c5a48ea923e6351459f8ceb18ae30742518eef293608040e8855b053a067c0d9851f074e105c8cf8e3905b62c1c2e2827e83670744251801323e61344106813100ea06cc61f8bb3261d07de0a0800b0006004c0fb8081085a04e46a78ad91d8649a467a800b109a537c398849f0a36131c64a8eb71c6a2f4c130875b0ce632920fbc003032e000c0cf89b318dd067e0a0800b0946067c0fb93328413004c1a582db0016128c5568bb702ae15c4820813083ef002c20b84d904ce128c009806900ea33dc8cf419f8016136413384a30026147c56a8ad715b2307462b899f1a9e080477791f303a2156c14e912f27860e846c8827e82830504218801300fe067c09c9297143a353c67c8a7d1bee2b6469f924324b20a942af8e831932305a0cfc00307063c646cc41418282000c0d3842f002601fc1608753167e2d2460e8ea9015a04c40d792590412055c0b89521040105060018141032d05a61918b388283004c03f800304ce001c21784a3264a306c4d984d90a3e2b5456b8c1d19f2526c86c8200800f3c646374003800e000c216801301024bc45c281391d160aac1488a1d1dd2118c53e8b7f07b60a8c152876b07da0efc6ed4003800e000c00981bb15b2166498a80d91dd22dfc2d78ddb0992123c0cf40d9a62a004c2e9885d2565000e001800701b2050409c8b851f6628746a78ee905560a44414899f15b22dfc2cc8169037e142408f873513523b1473b8e35192a036c33b862c837f1664ac4954b0e461dac71c848f066d05a6009842f01563fc446d848f02390506009800702820dcc00180510aa20364031807f00d201d40df82c10ae61d4c5a48b431d52349409a886901ea20a40b49345016e112425d825b1e82003c15687730052225c22f41bf802601fc031800301b206fc2848129031326a439a823f0312062ca168dc31222100a0dfc013000601442a8800702820364009807f00c60dcc09481bf075e112425d825b1e8208ac30782ad190e1dcc7e48ca5112e257a0dbcd27183e21ac1a483150e2e2e0467f8ea903ed000e0db8b8505220aac7d98003230a004c09c8a1d1bee3ecc0ebc7950b3d000e00981391dd22dfc50e8df704f604fc000800309d106066148999030106de0098075000e075c5c0827b10d22e9c580826f05220aac11981b71436353c60e8ad90b324c0c8c2801300d201d461f87950f26165cadb88db06d6467c0fe848f176d06de414826f05220aac0098007028203640fb85951712461428187950f260ed42cb95b7036d075e0098ea91a8a509409a930303ad09ee00384d904de0a44155954b027e396c0ab81351ace353c24d848f0aa909be0038013056e21ac24d848f17023aa46a281f7260908ce00383c300250106009807f027228747748cf914fa37dc5bf81b10abe2194416898e800f036400382310026002c03f823300a203bc25c83870082047e16090aa8083270c72e40078026002c03f8139143a37dc8ee82eb0b3e0f247748b7f19f2010411992971a7e39b402486f505060a445388865000e1fbc3f68a208083002c06c8041016a26ac08f828b06f1047e009807f04dd0106009800b00fe04e450e8df723ba0bac1e48ee916fe286452d8a1b18ae03641bd8b8500620a441b5804107ce42ac0ab89c3023e131c0ee411f897215ec29c84a7184e110c22b8e4e81b3035410e886b023e036206ac01301aa002a08fc2170016004c10e886b170235149818ea9056e07dc08f421781aa004a0fbc013026a03dc9a140d5843a53a202ac23d00aa08ea054c0a91e6632944608ca309de36045ea84068153435c27a843b118650cc8f7407d840a317413c405f8952549c84582e5186900e6185901b0495004e0098c75002600e40fb827b015201f406a821703be1d0c197832d0d32269426385011d5e1f1c47c805f118219fc34684fc83bf30e49458d4f1dd2126c2478ad916fe077c2d84217842e0ea43a185090659085e42d8217134a1eec632890f1ba619fc99b427d8966256210bc699134a45dc3e3805e80fb10ac03e91c902723a2c1a48315143a353c67c8b43035e1d4432d8217129509ee01c80d50026002c0fb80a900fa04e46a78ee916862dfc3a883450e1e) (ReplayFast.packedGroup 6 0x4e49998e8b1436286450e83b7082a296c6fb80a118ae004c03f803509b2123ca908e3903ba29a40ab825305b6007a050c2ab170901d610e803509b2004c1338cb70ad6128ca618ad511fa23fc6b3807518ae407c12540358026002c03f811f0069010616693e4806b000c01a8cb3000600d405080b3015203fc0208013001601fc63581391d5226f450d8f690a6228746fb8a7d143234c460e80d1052e031413b83df05460a84123830305fe0d0c3ca858d0b360dac8cf40c58082004c005807f0272287467c8ee9006a1dac72d8bb1018a0c8c483864d09b60b240e98493156503160208013001601fc09c8a1d19f2286c60e8f9d018903460018035014202cc05480410026002c03f8c6b02723aa44de8a1b1ed214c4a3b80410026002c03f813914363da4811817b01fe287453e8cf9143234c484580c507be0a8412380d10f2a034a068c00b05fa004a062c01300fe1aea054c84b015102ce00180a1006a26f405a83831b3102a64de84f9192a1a24054839b01ca230c4608ca50e19028600980410016016603f8030808b0ae43b540358082206c009800b00fe12ac13380d500a204e47eb8a1b143a30747b48c5719f20814100830b07ea092c0aa80c108de1adc01a81a71a56079420c8a47035e2ae40bb8b2a806b0104077881b0026099c005807f0956011406a80510272286c62b82790a8602cc60e8205029e3da41878243006a08040e7805909f61cd430140598082206c00584ab008a0354028801300fe04e450d8f690616099c62b824b0fea307410086b7018228647eb81610b6a1cc468f85c500b22c2a022c267008212ac005881b002601fc02281391fae286c50e8c1d1ed2315c53e820107ea0c2c12580c108de1adc0508d2b03ca291c39d8b2a814302d480d404581aa0142020c0450582002c06891c9071e028425c800300820312068c0a1008201140098231017f1d4c0dd8b42808301140d3800b002601fc00182c10082104405089bd09720bcc7b0853b1e420de407f80d1098e286c50c8a1d183a296c6988df70b42167c05f90e9069e0e82020c00b008a0b040d3801300fe000c05089bd05e63d8479083791436287462b8cf914fa01042ae81d90522263a050c04500161744009404580062724022904d071e028400180452a4a002c0098f211dd22dfc50e8a7d19f2272403f826510ca087425c81e101b2104429d95cb1a5213ec1148dd30df255d449440d985220aac107404580160284022905f1dd22dfc05a800301b20e3c66840d9805a21a205fc1fd034a086a050c0031392011475380b506f101460018c6a808b000c4e48044809335e455e8432808b000c7b0403f896a33046fa40038092047c0508013010201440778013010200fc03f800b0092000c05f875316923aa46a280d8807f004c02480a1007e0114078808125e204e421689f5091a126450e8e8b133e103c46d89750a5103c60228013014203bc02840bb9c46057c29340458092004c02280698102047a022c003196200fc050804505861092022c04905a642ac02482d30026303459f8c1d007e128c102820118ae11e4050800300d21424022406980060284009803f094602ec20b83a700ea01a403f8049181a2d044cf8b3d19e62cfc6758045098e03c40dc93db114e21ec46940f18c3e22a438a927b176d02ee0248c0d16923514292803e808b213409480f0807f004c0508003001601fc01f80bb20f6287417e9399252e37dc32f80451cda0fcc907403f8006028427b83830246270425c8539082200fc42581290e86212444980651c6a0b7c1fe87b1088e232a01fc01300920b04005807f0ea62cfc5a48b4316823aa40568e1d133e04c492181af24b222042af859f11b644bc46e803f07ee1e6468a81358e22078a091c00b00261744024c123009210b40ed81350026020409c849f143628746a78f6914fa2b647f790f5205a4424151851b13fa132414b908a8093002c10681230862004c02480a109f6000c4d98735026a020409c8a1d06020bf494b8cf9035e05b432f8e9308c2058a106c0a10026076c0918135010204e4255826714360c0494b82730f05076e09181350026020400180a10092076c39a884b1366142471a800b070614fc75890c30802435a024c123026a004c040804903b710b499241b39036128454790310a3a091456a8ad71ed229f45cc9025046d012600581230862004c0d981350102028409c8a1d1a9e0c0417e929719f20124139888124b206bc171865f1d2a3a4c48284dd0926076c55841b3844e000c0d98123014217749bd849b0419089e00181350142213444d81290c320e0c27b88492776200c71241b3826a206c0918013010212ac1338139143605067b48c5719d60c2c125926f0a0a240480d4135824604d42168013010205041138ef68283000c05081b3024605042ee4227894604d2106c013085a020494b81391fe228742668cf91bee3a0a0fbc31d11564f2c56b41e9996236620d9c0031962048c09a842d0026020409c8d4f15b233d46cc41358246002c09a81418862004c04080a11e424a5c50e827304ea33e453e8df7248606bc92c82a50abe167c12c865f130d04d6001838f24e1048e05080030026048c050801300a2000c4e580ef1d4d028609a80a10366002a050c013014202040a0836d143a29f488490f51bee)) (q (ReplayFast.packedGroup 6 0x1c8200bc00318d600c40098017003e04a401a804b0142154403f802900c639ec04e89f51dea0324066844f0e1e106c2638241015719d4ae64029803e04a400180a108aa08ac10c8028802f007c094848b06e600d4009804b014200c4251802900c639ec04e844f002e214a014c01f02520dcc00180a108aa00d4009804b04564d14225825b045e00a41ab806501d9028606a803080b3206c0ca4031803e00c40018059025502061a6851c806300d4018849f00263c846a78ad9003e03bca5f804a8063007c0018031025600d4050842b002602ac01880e50006034405a8035091e126c01880e5014210ac00980811e42287467c888114fa286c62b8c1d0172000c4e2801f11361d6c3698ca50caa333c12683df05461f8409e908b05d609fa05ac0b9006a135c247849b091600c407280a100263c8450e8df719f228646798a1b183a10ac00189c501021a2460480b50abe06bc35286f903e607e43c888eb1c2e23ec48c83b307c638e40798e5b0cb6198441a898281cb00d430880a08173000c01889c503d102d6344867d0df23ebc48e87728063028401880b9016a000c34b801f0026020409c8a1b1dd230745bf854d1f261cd41eb945b0da6063c0c59313089a0bc205cc031014202e401a80130102007c00181391dd22dfc2a692df024902e601880a100061a5c00f8013006a020425181391376049450d8d4f1dd24eb4263850918ae2b645bf86d32a9615741ea8882806300d40508013085600c419d8031014200d4215801301023c8424d848f143a3ba467c8a7d1bee2dfc06c83df03e900c601a80a10856004c04086111e42287453e82a304e202e4018801f0a121cd400189bb10b604a42b3879b1f723aec6528311191902e6009803501023c8450e8a7d08560a8c6fb8cf90936123c74140a1800631ac02cc05900ff00d400f821d032100c601a801300fe04e47748b7f1a9e2b6477a80ab014213342108030816b00d42518059803e000c6594051899e16c2018c035063a38e43918868803f007c00980810272353c5a18a1b183a00c401a80f11dea1d4416082110401007e0288031003e0a2c0db4031803e00c461c8d4f15b247f401a40318062000c02c8697016a26ec42680f70e621bec3ad80e5017103de078801f01fe004c04081391a9e2b6450c8a5b1436307400180590d2e02d44dd803509b20b6428d841301ee3e740e986d303f61d6c0a7870f1ffa381c18c89d900220f1a07bc035003e004c04081391a9e2b6426c851b08260b6450e8df71432296c50d8c571ed20eac5568a8503ba03ec07b8e4926aa0b72018c01f01fe004c040803081ff000c05a8c6b003e00d424f80ff2262319448789bb10b645dc33740ff803e00d41de801280b300d40098059085602ac078c01f093e00d202cc00318d6004c02c801e81cb243c8bb8ca4818b0d2c2d040b5806a007c250928b016a00d400f84a11036004c06280810272286c6a78c1d1ed2315c56c819506160fd4078851b0826007c133949b01c903c606280b5006a1344265801f0026020409c8a1b1ed20fd440d84a10616065462b826701cb08242b140c5800600d400f84a1002631ac1de80cf021e2dda05ac035003e128440d801300fe3c8450d8a1d1a9e3da46fb8ad9016a03fc26a90251b42570c20a842b034102d6009801f0a66000c635801f002600d47908a1b1ed20fd46a78ad9094210ac28d84d1099635e45c184c710360654124853300fe02d46758c1d0006271464f88fb0006099c3ac8570816b00d400f84a12665007e01a80c5021a107c2098013010204e46a78b431436315c60e80e50582362c00f82011e7607440e985451559007e07880b5003e000c667890f0f820394062814d006a004c040868d13ea237c466410d81e202d400f8003199e243c41e8013018a020401a81391a9e2b640a6810d09aa039428d848b12ba256432488df0a9e30a2086ccb110960a4c66740f1818a03940c9803481cb000c00f80c5029a02d40688013010207a41b68d4f15b2286c62b8c1d006a135407282670946526c777820115ee0b640e883ab04122c1413c827f053a1712068c0d1199d03960098035018a020426a8d7b06d902d600f80b5000603140a681e8818b007c028407584ce128c39c401f80ea00d400f81df002602045c2829123d2028409c8a1d1bee075c8c240b98d2e26bc647844d1122173a03ac075018a004c0dd80b8818b007c06280e500ea0dcc00189a508aa1c8409381211cf6003c8988c6504ba243c6e48b23058a21c464940c581ca007c10e80c516fa30e2072c07501ab004c03f811e80eb007c03a800301a744c4068c90f135e213c398899922ee12cc652891c80eb00d403a801f02fe0874062c0030f5a1c82059c73110b6268203ac01300fe028410b80350272353c56c8fb300ea135494583590a46123c2954075905200d4001801f0e6226842638c8f0a4612ec7a0810c803f007c0098081006a13649998e8b014247a41db84130e46123c71c401f80ea02d41b9803509b2000c009801f02724ccc0508a1b14322874774848b18ae296c6fb8b7f170a0a441f381dd01ea055c008801710a619c400782e10151007e001801f08aa01d405a803509b2018c00191311b920dcc01a822b015203d408a8d6704ba122c19040a986e63a944388e14803f00d426c801300fe) (ReplayFast.packedGroup 6 0xe5a089c00302890436001814881ff000c1c640fb80060e1207bc0031b3903ce001839081e3000c1cc40ef80061a42076c0031c5d039e0018f2281cb000c1c040e38006046a06ec0030285021600180848173000c06e40998006026205bc0030295028e00180e2813b000c0a340958006301203cc09d043a00a400b84a300060ddc004889b016a019c838906f01720252036c07900da30d204ec003005e027400b80290012087426c84a3012a0ddc54680631a5a026405b82e1014603945bb854b038216f46d482a90a1e11d471740e5800600a400480170842099c251821d18ae33ac93791531286251c480852b16162e342e2828505d60d2c44440a38006099c00b84a30052002426c821d0a3e2b5456b8ceb19f2250c48090b8813b000c00b80290012087426c84a300ce02562158d630a3d019e001906f02260ddc660871e8053005c04e82d30ea62d246a282690006027400b82d30052128c0728753169235140338d170a3e10442168c71014641bc143809480cf000c01480e50722446404e8017099a134c25182d300521d4c59f8ceb06de2d044cf842f1e56019c897811d053a3b82072c09d01ce005a06ac21d09ae20ccab8409d8006005c04e84d70946099c01489ed072241c4824911900c610b428f8e9d03ee2b5456b8ceb14fa0dbc816898f053a11ca04ec00301aa00a408b837704ce005c251809d20e241240a4809b085a41bc814851f009e210411c40d5802e00a404e8003022e0ddc8388149013641bc81480b9809e32ea04ec00306ee00a488c821d002e128c3c04037885e343a01ac1af0546236c0b68e988053000c014839120c6005c251803189b210bc28f8ad515ae267c6758c1d04ce44bc06888dd11b63b8443e88a7293a1172017c00306ee00ba014c003043a005c26c802920c60b441c4402984ce128c10e842f0a3e2b5c4cf912f02b5005e001800b006a0b4c00b838d006e027482689c7043a303459f8b43183a33ac6928e1d128e218441982990062020c014855f08690276001800b006a00dc16987531682267c03380d1002e2cfc675836f183a04648238431040244bc46d88a70371019e1d39494807f2d0447e88ff08624fca01bc03505a6069c10e81eb011e00dc005803505a6005c0d3821d02d6460c5a480ad11ee25b4018809d01064902018c0030062046c73184f1007d00de01a81a7043a005c169800b23062cfc675894702d6240447f88fd1682267c59e8cf316863494684871924ae0dbc43e8f0d0a9620bc033896d08e605cc20e95a9142100d6001838d001600d44e5803701420354838809b205231343af86a1012718ac1d64037800600d44e587270006002c01a838d1396312c41487a104ce005c04780bf0862020c3ed81ed1e161dd43b787891b32139c8368b1b006e293c5298a5719e6267c5df8e9111b6237485a871b053a3c3201bc00304ce41bc01b8738806b000c1c680350232226c0a5906d029241bc02fc04f0d3a4dd43668238806b08741338017001600d4a92808f1066139c05f808310d225545bb8b81183a2a0c1ef85790402081416d84b6806b00d405f402f800601fc06e802f20dd005e001800b00be0e3400b81a71ac2024c9478083181a2d044cf8b431c3a2d240568b3f183a125c25482d30862167c89793c311b623740d788ab0171024e001805f002e069c824401780be06d400b405f8006005c245838d0016017c05080d50126272c83890491d62312c3d087db1c9613b43b787891f29024e001805f01aa0e3405084970952005c0058833043a02fc0418869038e2de41398df71af2298c04940d580060e344e4904c8127020c2188093079209647be40d1883a42b202fc003002e122c1c6805f1e32150472283250642038c15d83cf1291017e001801709ce125c254826709160e340058833043a034404389c90a821044047808310d225545bb8b8118ae2a0c1ef82a308f209e412582db00bd0346001821d1066139c0058267017e10c44318b8116ea0a640568a8319e6020c440824d2b5a012a05fc003208e4194302408f8006023a05ac00324d501fe001925a802f000c245838d002e13dc29b8eb100fe54945ea89c705be08746068ca919c501fe001801709160e3427b853700fe104475884970952099c00580b5139a35843a98083167e2d245a18b411e1630740568e1d133e06bc2cf912f11b623741fb80b9808e24dc09e8328816b00d44e540a1800641d203fc003022e309c1748287056241bc66d40178006125c254848b0016005c009807f2a4a069c047809d84ce460c5a18e1d169202b459e8719010600a469f828e80ff000c1c6807f1e32007c62585411fc60d7c1e7832080ff000c005843104ce0e3410e82990236020c0a4814b03da3c2c837803700a6012c430882900d33fa41c5404b96ee2e0460e8c57015a092c69f813c806b000c3ee82988063000c228838d023648cc78f40178006002c24b84a904ce122c1c684c709ca38e400f8013002e54948c18b431c3a023c014c21d0106157c39188f6803f3c6475840178006002c047821d086212a424b84e51c7233740418f0b012607b459c872310c211145bb82ef0fd5004e001811b208d000e00180350026007c07780170095000e0018017806201a40094003800631ac01882c1002e02fc0094017802e028400f80030252)))) (q (q (q (ReplayFast.packedGroup 6 0x39c79380dd012206da075c829022e11ec0db80dc81cf045c21c818e81ab01141608dce801f033424d848f091601141609183167a33cc5a18e1d1a4a033426c80450e32045c071807101aa20a441580e9012206dc5fc8fd90ee60a2475282e105be003c21e825d01cd03a65a0899f1686387421780d11e5644bc05740d5ab5a26044558861052202ba055c2c1005602ac6e840cd800e033425c811701aa038c7f19233088603b41ab811b0589035625c81171052072c0328a0b01c6372408d81b724662fe49628772819b011400395810461032e21485c2808b001c022819680f33794191836504a22aba022c013000e011403c849f09f903066d48cc11d49028e55683ab16722ebc1a58365084e0a12038c0a7034202e40518070815f229c556802515e60bac5f640ab852202bc5798bed06d638640754099891e126c0124071822e1efc4348dc900e1011608b89c3008a0c4c6628bda80f3131c0038117008a136402bc117016a04cc0dc80c9023501164e1853f257e10dc86b402990362f441fa91f504f230dc232401d83560c3c13c877f0c6e0074014403f89a60c2201ec4c70b3900c617582490a0d00a612b93090ab1007e4e580f10016007c8338540802f139c218808314f62a6c57c8b9d05460f242cf912f1eb20404a794007802e12ac1338031000e00f4018826700ae5152003c0290062099c00b84ab000e206c00581570ea600fc0b540298062005c40d802901aa015c03c8b770156219a014c007002e00a401882670ea608b459f826500ad00a60188267002e12ac0148719034e502c6e38057167d00c613380170956001c40d8031008a046444d808d0132135c24a80c1025610b428e8ad515a62b5c7b48c5719d633cc1fa92231732092c93792570b6a17146c88619160a20a423b83aa8183005c40d8267000e00c4022808d0232226c04c8495095652fc56a8c1d1ed2315c675820124462e64125926f2955026607d884d016a02dc30c80cd0809023644d8119001603c4626810d016e10140668e4b0b521852022c03104ce005c2558007103601142fe84d915aa2b4c41c80e9183a3da462b8ceb00ae33cc8d9820517a22e6413c824b128e0f7431d85c51b222c14584871d144e2c9c271901102b9011613380170956001c40d800b011e03c44e581570106366421880e918c235040f6866d1db500c601880d500ae2ddc022405784ce005c255881b028101160678016806300a4003801704ce12ac40d800b0062125441988670af22ddc5bc8f6918ae33ac5e883f524462e64125926f128e171431b8b0516162c9c1d5817505ae12ba018c11909ee03949dd810d016e032420240298052136403c4029800e005c13384ab1036002c047808310d603a47eb8b7717022dfc60e8f6918ae33ac056820523663e741fa87fb0496251c8a9863b147a3644022871d116615dc331400781320b4c0038029006200f66898f80806300c400b80c1109a046402b81b9080a023401e80a6818302640ef80068157005c4b68977199a141204cc0310232226c00b8099022a048405b8405011a029c06480cd200208e405586148133099c00b80070052206c04c84d71b6e20cc5bb8b810af23da462b8ceb1a8a0f7491180591732092c937851d0772380204cc031000e005c08b80b5037210140648079098e04ca018c0070052005c40d826701d200c47c08ad5183a3da462b8ceb040a46cc02c8b990496251c019877f00323362018c00709b200a403c8c6b006204740dc4079802e206c6b18cb6800f00ac0058029002e206c133800702d61d4c19488fd11fe240459f8b41183a315c675899f250608041028479128e03040a985c5160a2c9c1d580d11111001e092800b002e064c003889b023202dc202808d019203349dd82390c2a13cc76e4007824a001c705800b002e00a440d80e904ce00ac41988670af22ddc16d82eb183a3da462b820523662e64187824b02a63362003c1930056002c0148017000e038c0dc8063080a023404c80cd019601e42638fe30382078422181250056021c4e483d905f60e8c29a8cd72b410786133801710360fbc1f8834b10c207845bb8b790e3a30744cf80d11bc907060718125005620a40e086170c320a2483c41e1802e206c11240798326005c0dc84050196038c09282b506cd00a62558017802e00a400481e1085601e46068b491a8a39c20f0c02918d6005c03c81df85a60874251816b181a2d0c692886112da0fa203cc02900f227140da407980f220cc00b821d09ae55c209bc58d03a230d203cc029024e01e491e4003800604da0eec0031669076e00182e683b3000c14c402b800600aa0ebc0030519072e00185bc820f000c08341bb8006072a0dcc003060d06de001906e836b000c3934009800600220d0c0031519065600189ea8327000c30241918006352a0c7c003299105fe0018d3282ef000ca1b41638006515a0b0c00328c5057e001945c82b7000c6f1415780064a2202bc00300ad053e0018b6e829b000c836414b8006418a0a4c00320e1051e0019118828b000c8244143800624aa08cc0030231022e001808a8273000c669413180060e22093c00306ed04960018392811b000c04640a580060292053c003014d048e0018cac8243000c706411f8006376208ec00318e1046e0018d2c822f000c1be41158006) (ReplayFast.packedGroup 6 0x14c1458003001610c4038808310d60c040f68b771702003c60e80ad1f3a2204002804a80e3001c4e180699ce6304437c9026801f000c0058b79133e034421888dd225e014c1458b771ed205ec003832306ca345400784930ff5014e00380ff0972014c4e08069034e0b5475884f718f234a2034c00700a6270425c80ff0016000c95f85410112312c1fd87a108b61f6c2c983af0379014e003805305821d4c5a18d2500d23e4c11840698006002c218805305821d4c5a0899f11b6229c06888dd225e2d0c70e8b49015a2cfc003871903b2020c92c855f248206bc4408d1502de078a029c003000e12e407f800b0862270c95f854107f6116c1da80530462028441980831efa21a45bc8df7133e16841e4855f11ba0d2c4d1405381fe001c25c89c30a82002c00192bf07f6116c1e983af0a2a038c05a81b7016e014c7158ec680a7014c071806880932b2c2564041800603446d78d3e80070124635804901560b04003811500824b5c00184d700e2344ca5340718092056c05580070092045402092d7085e0b0400184d70152028c38a87110ea62d5c5a48b41091e126c056899f1e5622aca90800f146a01c2051c0490156001c08a804125ae0b0400184d7006e1d34247849b014620d4074888e814702ac0038049022a010496b82c10e9a2d044cf8b3d19e62d0c70e8b491a8a02b400184d7006e126c247842f12fe260445588a92a42376c51a8d9b02aa525c48180a3111d02ae0248007015501c60aa8d9a8093000c4198041000e0124659807100120a2c4338b77170230746a280090016127c160820a80e3001c02080491966000c419822d009201040038071000e01040248cb30006135c16082630ea635fc2478b430a5634942d74071937a3a9a024c041000620cc024800b09ae01c41458867049e2e02038c131028d012602480af00e102ee1728b24815f0d540014071800620cc02480070082049472f822d138501260018105017d01060388049022a010400180071d9226fc9008c32815726fc054c1151d9101c6024807102b5028e46d851f225e22ac247849b015d01c6003804900e202764dc81b480e301040518719013a1d445a48d451c5202b400184e7085e147c0389259010e3efc247849b2329028e003804921110276024888e81231e644694049800620cc0208dbf009204c40a5405b8522240c051404980b601040018833000e012438e871b0fa62d84210841510d227b45bb8b79091e54846fb852b15e62ce45c6836502aa0d2c31e8bed0eca221a024c0030082016c02487d3082a108441984e710d227b45c08b79091e38a46fb8e3900e2021c1e48d72810f04049394079813a019e2c481b680b70104217804980062d84020c007024a01044e08ec8808b387451f4041800620cc020871903ce07640038045137a12e400184e70016010438c8751169238a44198b3d19e64ca459f8c1d0582019c02d804903a6528a024c3eb058201241dd820480e3040caaf405b8006139c38c88330ea22cf4679897f26522d0c6928b491c5202b459f8c1d1a120b04003925900e2016c0e993c9043e07fc080810302e637b202dd25911f62184155829112ba256443b868f04261a944858baf14ce0eac12a805a800b0014a2440718e32139c1d28171116e41ac0d6810102063cec6454067800e01144de84b90006139c02087191066002c3a88b3d19e625fc994846900ce0edc1f5804880cf000c273871910661d4459e8cf312fe11a447d9329168634945a48e29015a2d0416080071f7e05c443082ab052225744ac88770d1e084c352890b175e0eac2d683c106962aea022c0410e32000c419800b0ea22cf467993291156229c27395ad12fe2d044cf8b431c3a2cfc60e82c1005602ac6e884690522032c0574041800620cc0928007138601141458041010e122c86b83e310c62ddc60e8f6918ae408c187807d0da60bea020c04500060a2c005883309ce219c5bb8b7516f230747b48cf31bee267c81195ad01a20104187830b059a01e2020c00b000e270c01580d10792000c8118125091612942a08e39082229a446d80af0ece0102022c0071386000c09284b91c8a3faa001c003022e001c071884d008a4b5c16180ba808b011400181a70582045c003884d1ea21c6426c8067093e1d3c59f8b49167a307462b8d4519e63e7479d91b3040a147c1dd84171bb62ab45da888f0a4e15143f088a924e9019e42680e30a4e3724054406197022dfc6a28d0901f1003e6ed9496800701140018007001e08c424f82c105161d4c1318b3f09a6133460e8f6918ae01f4187400f808a0b04001828b022e001c1d49183001600ac59f8b4316820ca460e8f6918ae34944cf8f9d04f215741fc800f08a226f403085390916435c79d820507c6406c62e830c80c30a2c1d4800b0582460c5a18d25167e307462b855d07f209e416d8b491c520ca438c84c720d602f443083cb105e31140368c3500861d5a007c86101a21aba001c00300ce038c00381170342046c170800f018212ca007c11b05c2038c08b84a70e1203b2001c00f008a03341318045019a0b043a98b431a4a000c434897301d63cac08e4003801e011416080cd000e13648c18d1716922d0c6a28d250a3e01c42088061036e000a007c00f0252122c02282c1019a045c06a8829268a096c076811b01d6)) (q (ReplayFast.packedGroup 6 0x44db853f11d2321204cc08f0016024c015952501c6005a049c02b000226dca7b81da8113000427d8735136e2bec3b08ca50cd619a43204073800213e40728eb080e30004092906080c3000427d80e502ee04a4758823f079a0ffc4b24055800213ec39a89b700162bec3b0863f075a013600086c30d82015466f404b8002335c33d8cdf1cea1ea4465402b800226dc398875f0ec2013437c8ca50cd6012c0ed802b1a3d012e00084fb02324a946fc402b800226dc02680690e621d843af8ca50cce048c01586550016020c21886d303b6350c030828b060221941f8866d0696012a030c001109e26dc39887610ebe3294333812301fe12e40a692bf09de264c17c90ae809b00044db87310ebe1d84015863f0016013435086550cce048c03080f11ff1018600080830862087443481c716f209d413b82731bee267c94092210b3d013600089b70e621d843af800b011e304433d8119018d00ae000863f001600ac09286a101264182023c42b093e146c56a8ad315ae3da452d8a7d0036013c041808726b9006e0a8835c800f020c1ef400581fe4132001c0ff137a2e8425c854117aa12043fe4001800e006c0028003000200e40268f808073127c0044007803600140018009000e0124067803917023514a5380088073006c00080050006002424f82c1099a0a2c0678b771ed2315c2ab87110071000e000801b000610ac02384d70a46013656d8d0900e5011e0028007008e01340244047800a001c023809c809b0004145801b00c221aa023c0010006006c21582c10ea63e8c6bf8b43091e126c2698d251c72552c0e24001803600140018007196613640238001009a10ac91a808315aa2b5c56c8c1d1ed233e453e8d25019e0124440849f02fa013c1ef864702d23792027c2cd052e0c2a026c9bb0d2e39ca024c0fb24610006023801b000e001465984d91376000c0da8009085648d4041835316c22b5c56c8829105620bc071812719f229f469282a505460d14138876b1d763a94536847d0a1e0f8c37a800102de06a412c4047800e00144dd80688087126c14d4035891e1a6a00dc005000e055c00d8561004b26f43d7401b803600140ab8007004a000c0058007097200144de80ff196a1c642d2808318662cfc5a48b43058230740568e291c3a34fc92083c9006a104429c84c720d6010c61f821f034a07f201ac0030016020c00384b9000a26f407f8cb518662d0c70e85a10696157c5a480ad248234fc59e8cf31a4a2cfc62b8c1d05821c640d7817302de0e8401a8201000a001c024846907aa15f49d18cc8806b002c0d7817309be33740248f3b1671009625c80ff137a15047398e7917a9006e0038005137a055c0ec856100d10016002801b0582000c07e8025006a000c00d8005085a0b043a98b491a8a149424f815a804b009400d80050006020c216800705821d4c7958b3f16922d0c5a088ab114e22a40568e1d133e49640d788812486157c2cf88dd1a2a011c09a4035800a006c1608d270ea615cc1488b491686351469281bf10d1009601a8129004a03ec02680a5016d013600d82c1000a000c026849f1f45013600d8005004a00d41608f27098e0c12012c01b000a00d41608025031e05640934025800a006c160835108723cac6938599099a0aac1488024806b006c00284d92492000a00dc003000a10b4003801b009a00d42ee8083007e135c4f98e9d03ee2b5c0aa815319f229f44cf81af049a072489788dd030a1dfc620403f8bba04a407d80b7021a005c04d8e4b036e40a4027826b17c900d6026801b000e01c401a803f137e43da01fc003000a484456a8f691a8a127c046842d15ae267c60e8089225e001c041803f1bca0c0446e83231a2900d6002800300e2484456b899f14fa33e4288804d000e006c4df80f3189621143c48785163a12cc0ad842d0276020c01a408d857a092461b82eb163d02261b287e511b901c600d80fb000e26fc6cc404d8036001c4df8068807f05c416b401b800600142168007003601c40268089093e0a2c0678b7717022de47b48c571a8a267c0bd851d007e131c2668b8d0ff60a2c094889b25ce32943ae8bd321ce1a9460380388113006c029407180360014082805300bf127c145878080a7049c094889b029a02d40a4805f036d006e0018005085a13645b082d10516049c00d81d6809b000c0268004803f038c0d081b710be12fa00dc003000a10b49348ad7133e236c00d89711056439c56c8d2519f22b4c52d8ad5183a1364003813f068a285c391809917120104035801f020e0c8c1b28c0a80832204921888a803f01ac08381a30409006e001800509b2003e2168352800b001400781a70016014c0018431000e0b0400d80830ea6016c59f8b4916862d040568e1d133e49640d788810b3e157c89788dd01a2236c0238e950f3204d200dc00f000e27040788d94801f014c2b08005800a014c001800f0119005e08680b71c961012007c053000a03c400389c30006002c2188c4b10521e8400780830fb607b402087750ede1e1400d86d3109a007c2458de5183a005a02dd24113de0fe200dc9630ebd003e00280f103190016001800b0862014c1458007000a08c4419886316f2267c8978b81150609346fb8b7718ae3da4811817b001e020c1e48ae300360f7c171805b0175003e003858f000b) (ReplayFast.packedGroup 6 0x4007802b043a26bc251826710ce2ddc5c08ceb1a8a250c04785208023000412e825f04b6426442b8502801f00040158011002e00a44d4804b085a003c39a801b01e603ec2ee8be50ec2020c32a866b0cd2127c06684c70a362b5456b8d451ed233e453e899f011a013c0548881049a40b40b2401b800200ac02b8017001e1cd401489a9017d003e0008017009600ac21680291352004400780f301f643dc04184d50035003e025800f00af0044025802b10d22e046a2842d18da049a025c00100220454098828b005600a44d4849f0f0243da014c00100521cd401580170022128c025842d00ae26cc07980fb0ec21d7c40d863f075a18ac35286c30d821a8406084c70a3a06cc56a8ad700de01ec7b48ceb133e059c9118ff511b622bc7244057802e00ac0088029009610b4251821d0a961e045bb8b811a8a14742638067073a000439a80570272022c4ca40678002315c133819d13b5012e2518115022e02ec0984029805600440148117013604c200bc001002e00be4d48068803b42e400a8c3504ae05bc3064017800200440158017003a1a5401787350ec21d744d9854b17023514052842d09461474263804b073a015e08c8143047e061c0db404b800202940948113047a03244ed885f081100be0158011002e00a67618ad91a4a152c07980af01f50076000802b002e04ec00884a304ce3b0456a8ad9183a33ac692854b136603cc07d881b09820fe42828067128e1e0c47d873510ee0f8c04e876101864c4c0254019802a00640d840178002004408a8131022e00ac04d8735002e1a543ae8001014e1efc15f81cd0c96046442794d0802f128410e842f0ad100460008017002226cc0158029085a00744d4821d10c22e046a28a8316ee3da425181110a3a1324017922327da01bc724402f800200444d489b3043a00ac2518781029500a60008011136600ac01489a9043a21845c08d4516ee33ac7b48c1d005e128c08880b5028900fe05c8162805300040178056803b00040178011135226cc10e802b0142128c133803f003a152c5bb8b811ed2315c6758d452046251c0888028803b02840158267094608742a58b771ed2315c675801d128d00fe00087350a1204a403f823d016e03240c8402f800200444d989a900561fa400bc001002226a413389b3043a21845bb8c570e62038c42d819d0c310046000802b012600bc39a80ab00fa2f942ee80ef0ec218ac33586691b0e00fc065849f002e03d46708011019a131c28d8ad515a635147b48d31011a3d62066c0010c81032e00080ef0292312c7258843107a4dd43c48e811635031e576888a80fb0004049802b005e1cd4055807d017f43dc000886916f2267c5c08d45015a2ddc62b842f11ba236c1a993150b32149445284c70992337c6ed80db171a05b40d6815503f2157444540ab890a027203ec001012600bc05f85090e6a04a411e80ab047e05b4015807d0a5a02a205fc0010e6a1424094823f1d8a370c0c5919c815310b469c407d800204a4284807d023a062203ec05f028900be049802b00fa00bc05f90f70002480c04184d5085a02a400dc49f008e146c56a8ad315ae35147b48d3119f2006c04681af042a3d6205fc001189200be015807d085a060c017409d80024322007c02b09aa003a017c02f005601f4216886917023514292849f029500be015807d085a00bc0418f7d10d20d4c5c08b7909a202b46a28df724b252fc2af8c9881331b141f0402f805601f401780cf093e145a03ec001012603bc03e802b09aa21a45c08d45297a47f40a5407d805621a45c08d4526062ddc62b8f69183a0264009828b294e127c265830f2ba601f204cc02b085e149424f80128127000401580930e6a027404c87610ebe366405f863f085a0eb431586c30d821a840a380c1098e06cc031817e818300046e1823a817f000439a875f0da61d840508ec30d2a3044251881b09822b5409d804d017b33ac989894710ee030a04cc099005502ae00087350ec20bb43af409d8002024c39a809d0ec21d7c31f888f075a000431f87b90c561b04350811d016e149c3e2883d0fbe232c11a409d812600ac04e84a1015602ee0678b77170230747b48ceb1a8a044405ac4a1043a099c2828579128e1104811830b00b2317443e86b50bb6080a055c00100af142402b409d828a024e0158093013a366405580af9036019a055c09d0153000407b40a380020da44cd8e3505be443a04ec02b0126026610e88611702351476140938056024c04c8c1b01370004250881b04ce47f456a866d183a3da467582051dde2e6402c8505269e00cc00c8257121a2ea4531409980561fa4049cc6f005608744308b770126025e00084a1021d024e10e802b10c22e046a28b7719d6000410e81d70946099c21789430a3e023e47d84c7193d019e00084a1085a135428e8ad51ed2488c5e88ad31a6233ac60e82670a0a4d3c336878b17323d64486810313bd00c600080a70246019c08f402b8056009402a80010056002c64186d3011e00c407f80f101ca0494041881b10ca2e04541809707be2ddc60e8b7916ea12ac00d866d234a08046f28aad0aee04da018c001011e00ac64186d3136e002c0498099013a206c25580171fae03d4398815722861d8431486c10062219404d8b81098e27e47ac409d80022e848198e9e8137))) (q (q (ReplayFast.packedGroup 6 0xd409d801d0942206c4d987350ebe1d8431f86d309820eb4761804d017a2b52015c001003a003401280190942206c01a842b13661cd43af86d30ec2001c41486890982013436084c7262630a428d88e911c20382012c001001a26cc01e8025214a43dc369802d003a206c250866d005600bc7618ad5183a3da46758eef040a016418592570212250a017c025005d00ae0008025003a00b400689b321ee00f404d8c6a804b0004006803101de00b400e803d004a00ac24f842b09aa146c56a8f69009e2b5c53e8cf9183a02a4041817102e6191c02183231bc90096000802d003a00f4006803101de10ac26a849f0a362b5c67c8c75004a011c041888100e900c6000801d007a128440d802d09aa001c13380350cda3f5c215851b15aa2b4c56b8c1d1ed2296c77783f9040a46cc027830b061e055451e8331066a092411194d30c62195c5078031155900f6000800d1366001c41480f1189500d6000800d1366001c4148115189500b6000800d1366001c414802781f6312a00ec001001a26cc003882901e6312a006c001001a007400380271052053c2da8440803b0034005801d09aa009c01684a1005e00d42168080806b003400e802f004e00b404d800a805f000439889af040d009e0008026805b08740068009000e00740a58131001610b426a886b17022de45418d45133e1474248849d18d220b41ac908b14da0056151829f002a096200ec001001a002c00e80cf16ee025c013c9a921ed007600681270295003e2cc956d0a450036007800d00330154044400d8002003c003800d003210bc414814f023241a439a805f0aea04640a2801d0b0a16240db81130322035ca5c401d8106167c5808df7015a2a0c5bc80d910d5006600080071052053c29e8c830d7e1a22006c00f001a017c0078052801b000439a8509025208fc11e8007105226bc73b8e350d9e121c6fe800d03e1004600c8256801f000400780071052004400e89b7005a01cc27c80e50a7e0f3422d83b107fa100484080271336200417b80a309710076000800f002210c40038731003a20c4017921115aa2b4c56b8c1d14fa267c126803d006a000400780110862001c398801d005e484456b899f007a29f41268cf915aa315c60e8ad309aa20c4414848f0936128c4d4857f00822ab45538ddb15e62e3c1ac8581055601143118621117a04f446a877d050901160008b3714b610c40218077186a04dc080822080872204a9f4041800213541f1817104e6142c5078913185500d60208034807b00043988007105200f201ac4d50862010c1028201006a2ab40ea81d102e209cc64588b1141d010600087310862001c4148af30b0200c401ec6d304ce26a4a1e8c1111b624446154031840a08040a88136803b0004003800f00221cc4218882902460074263801f069a31b200fc0e30c32049c0328b9100363aec0db83e10f660684315859103210076003800f0022038c2188829246a2b5c67c8a7d069a049c018801d0916123c24d82a50546090c3cb80ed24c602a400f40318002001c41480e3024615d42188127003a0a8c1388ea505c200f400fc191003d00760318083006100460008007105200444db81da8023003c217801109aa52f456a8ad71ed2267c020849f003a30dc46e401d801e004402084d5297a2b547b4828b093e0c3c811922315ae33e4217800706b24564536801c808300043988011005e04c40dd40318002001c414807920d100be000800f09aa52f456c8d2515ae267c67c8ad314b6001c4168831085e20a4235854d10d6237446d89a90556229458b8ac91c6a30a45c78b8312260104285806d07c6021c32c88bc8023003c02f80010e62001c41480e30c32048c2ba8011006200bc263803d0916128c07689a9143e1e9404c403d800210bc28f8ad71bee267c2cb88db05d61e4c8c282910f0100be08b8a0b00ca06dc08d811e805700040174025800200944d78007105250f465288c10ace45dc489894d0a160fec47c400f801e012a00bc881008a0312007c001135e001c41481db0e62087443580010946099c10e8b77170233ac6a289431b7632da003c0010056003c4d78017000e1cd401e8cb30a7a019c641881b0946099c34486970d26536c03486a51fae0134041805b098e146c56a8ad7183a3da467c82012446408c0d788811a5605e40ba8624800f000400789af0e62081c000802b001e00f403484d50e62019c24f8017135e10ac28d8ad515ae307467c8a7d00de06640418047000e220403a875b0da6329432a8de480eb000434481af0d4a05cc318406f893e10ac26a851b15aa3da40278ad31a62307456b881b04ce3bbc02c902517a2488c10282491e0605547ac8a3d020601d461a8e49188a22e45074069800203ec66840678002015e0798cd0807b000400789af007a1a5c1b1403d802e00ac01e800f009700044d787ae807b0874251810a802f003c6358001002e1cd400789af005632cc08c8145195e00f411e4029800204c428481292262006e000885110e9005e0078c6b0056006c6df80168037003c00b802b09aa006c00080d280372b9c01540178002003c00b801b00560a2c4338b811a8a529c26380b2803700044d78011003610fc60a84b309fe0b7c48984891e6603b436181ee803700040088117012a046c16291311b52243c632827c802f) (ReplayFast.packedGroup 5 0x6600089a701ed005e00380010582005c3a98b431a4a2d246a280110936123c24f80030e860064284885b003e228a00bc0070002000c3a182c1001a004424584a3093e269419780670ea60c9c7d44011800e0b047d1800d8002000c00684fb024a1d0c08c8011136a3974729853f079a2592008c007001a04bc038400d801a005c008800700020b0424f84a3091e126c3a98b491686351469294e100334c542d84017802e127c00840178002045c00181290a12006c008848b10b64aec75d81b705122fe43b94011800e0034217833c801b001c0068c6b0582005c247849b000e1d4c5a18d25002201446bf4017800e003463582c104c61d4c2648b49168635146928525002314ac2d7400d8002001c00185090252045c160885b005231ac70a849f05160b1c87f87528007001c0018017034e0034217801108ce00649088ad515ae3da46758cf9133e009400e87130e2e009c01584a1000e206c0968bd1244627a2015c001000e27943e188db121e22944664027800e000400e8717001a005c0d380110032484456d8d0915ae267c53e8cf9085e11b4979401d800e004400b81a7003213549174019800e000400b8d1f0022119c01340118002001c00887170e26000c00b81a701de128440d82d3001a1d4c68b8b3f09961344675905c802300040038003002e069c07784a110360b4c68f8115001a10bc3a68037167e2d2426384d5032a3da467580ad1c2a0dbc4a382c710fa55b45348011061900360038001002e069c00189ad001a347c00c881b199e1f04487801d0e1e3484466899911be142c23a89588033005c63a8007002e069c001849f000e0064041801d0e2e1c4c00b81a70856000c00684d50a362b5456b8f6919f237dc9118025033d007600382c1000e006400b81a7001a1354241400d802e00640248007002e069c0068002803331ac00bc0070ac2000a006c00705a612847d140038002001c00c800308ce03da001c02b03b2001c00c8083000610c400682c1002e1d4c5a48b43168202b470e899f2482167c2af88db11ba1e64063801c8007000400689a5036a0034001802b800e006421582c1073e1d4c0938327037500760008431013d0036003800d003900960358a42801b00640068f9f000d0036000800d00ad006600c80710002004c00c80ef000e135416082630ea60e7c2478b430ae614ac0e14019800e0064009801d000e0b4c25184d51a2d007600681a6803331ac006c12f000f00040038829001a26cc01287350ebe1d8400c8b4b0eaa1a5c360818080330004006802513661cd43b08007105200645f286691852243c25e40198002003401280190056)) (q (ReplayFast.packedGroup 4 0x2442cb400f807e00bca4e862480130144033805300ae006c03480428007002c59f8b491a8a0024001804b183a080401281cf098e0772004c00f0012018401c8048801f01540044005801e001201cc0970009000e0028003007101ae2cc800480d3066c002406781be0012000c0012309008e0018022800f1594003403380660012004c0030011018e0008dfa80c300141d4800680bf0004798405d9e76001a02dc00329b90166001815a80af4c540024055a3fa0012029cedf000901469088004809f000475a404d8002216a025c0010e85011e0008508808b000c09c4043800203ba020c48f000900fe38b8006807b132400240378006021201ac423000900c620b8004805f1c4c003402d893e0012015c42d000900a61608006804f128c00240258a420012010c51f0009007e2918004803b1354002401b8942001200bc001000a188c4a3894310fa24345d783ab082e0a52008cec10009003600080030a1204a40b0812702be00fc11f400b8ea6001a002c00b00070004001800d002213ec3a18119047e00140788f91021a02dc02e85ab004202c2002c0070ac2004400681d9010600040038005001a10c40018743002213ec08c823f02da0b046914005800e00040088157000626c4002874300c213ec30e822c80230044251849f002e) (q (ReplayFast.packedGroup 3 0x33c5a18d251692004c1a2886b10d20a44000879700563514541806b000a29a400a400780162d246a28b3f19d6307402c800901f6000c0168f9d00220174102804f10361414019881b1682267c59f8ceb18ae001c125805b0fe2005a004c003003a002c5a48b431a8a34940048057004a007c01a80410b610026001800b169235140288b431a4a002470e8b3f19d6307459e801d111e0064013836f004200c401a85270fc2003ca4d8aad1bb6281c5da876b003600bc76d8062805f009c777401b8aee22b42cb859f15820b6c01d8036801f000c0138b3f19d60dbc5a0899f1686387460e802f007e017c007834b10f6) (ReplayFast.packedGroup 2 0x1480010006001408c804b008e08f40e7802d0402307459f800a800b011c026804b024e0034032804480070014001800b16922d0c6a28d2500d6015c2d8803d00820092002c00b0002000c5a48d45167e016401680110046010a000c0030012001c0058b431a4a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700171 : (runProg 6 (evenMask 217) (s700171,get4 s700171 0) p700171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2102 := (m.upC 40 1 [41, 44] (by decide))
  have Z2106 := (m.upC 40 1 [42, 44] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  intro h6 h14 h16 h24 h39 h40 h44 h64 h80 h104 h116 h118
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u33 := Z3905
  have u97 := Z3906
  have u103 := (R Z3909 u39 39)
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2725 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u14 (R Z695 u6 6) 14) u16 16),Z3345,(R (R u14 (R Z695 u6 6) 14) u16 16),(R (R u14 (R Z695 u6 6) 14) u16 16)⟩,(R u89 Z1371 89),(R u103 Z2015 103)⟩,⟨⟨Z160,Z2963,Z160,Z160⟩,⟨(R Z960 u17 17),Z3514,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u89 Z1486 89),Z2257⟩,⟨⟨Z314,Z3109,Z314,Z314⟩,⟨Z1104,Z3660,Z1104,Z1104⟩,Z1595,Z2369⟩,⟨⟨(R Z533 u9 9),(R Z3236 u64 64),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1235,Z3832,Z1235,Z1235⟩,(R (R Z1788 u33 33) u39 39),(R u49 Z2532 49)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2752,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z748 u16 16),Z3397,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1406,(R u41 Z2086 41)⟩,⟨⟨Z183,(R Z2996 u121 121),Z183,Z183⟩,⟨(R (R Z1012 u24 24) u52 52),Z3542,(R (R Z1012 u24 24) u52 52),(R (R Z1012 u24 24) u52 52)⟩,Z1515,Z2273⟩,⟨⟨(R u103 Z342 103),(R Z3152 u121 121),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1143 u118 118),Z3708,(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z2404 u39 39)⟩,⟨⟨Z565,Z3262,Z565,Z565⟩,⟨Z1252,Z3861,Z1252,Z1252⟩,(R (R (R Z1844 u40 40) u44 44) u52 52),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z776,Z3437,Z776,Z776⟩,Z1430,(R u105 Z2145 105)⟩,⟨⟨(R u1 Z212 1),Z3031,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u116 Z1034 116),Z3589,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R Z1550 u78 78),(R u105 Z2308 105)⟩,⟨⟨Z391,(R Z3181 u64 64),Z391,Z391⟩,⟨(R Z1170 u24 24),Z3760,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R Z1658 u80 80),Z2427⟩,⟨⟨Z611,Z3305,Z611,Z611⟩,⟨(R u25 Z1294 25),Z3879,(R u25 Z1294 25),(R u25 Z1294 25)⟩,(R (R Z1893 u33 33) u39 39),(R u116 Z2665 116)⟩⟩,⟨⟨⟨Z139,(R (R (R Z2861 u40 40) u52 52) u64 64),Z139,Z139⟩,⟨Z923,Z3467,Z923,Z923⟩,Z1447,(R u41 Z2186 41)⟩,⟨⟨Z283,Z3081,Z283,Z283⟩,⟨Z1071,Z3632,Z1071,Z1071⟩,Z1570,Z2340⟩,⟨⟨Z500,(R Z3210 u118 118),Z500,Z500⟩,⟨Z1190,Z3789,Z1190,Z1190⟩,Z1751,(R (R Z2486 u80 80) u104 104)⟩,⟨⟨Z634,Z3323,Z634,Z634⟩,⟨Z1340,Z3908,Z1340,Z1340⟩,(R Z1945 u40 40),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2737,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z735,Z3361,Z735,Z735⟩,(R u89 Z1381 89),(R u103 Z2019 103)⟩,⟨⟨Z165,(R Z2970 u57 57),Z165,Z165⟩,⟨Z969,Z3524,Z969,Z969⟩,Z1497,Z2261⟩,⟨⟨(R Z326 u39 39),(R Z3128 u57 57),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1118 u6 6) u24 24),Z3668,(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,Z1599,(R Z2379 u78 78)⟩,⟨⟨Z544,Z3245,Z544,Z544⟩,⟨Z1239,Z3847,Z1239,Z1239⟩,(R u103 Z1798 103),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z763,Z3417,Z763,Z763⟩,Z1410,(R u105 Z2102 105)⟩,⟨⟨Z187,Z3005,Z187,Z187⟩,⟨Z1018,Z3557,Z1018,Z1018⟩,(R u14 Z1519 14),(R u41 Z2281 41)⟩,⟨⟨(R u103 Z346 103),(R Z3157 u121 121),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1147 u118 118),Z3733,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z1634,Z2412⟩,⟨⟨(R Z586 u16 16),Z3293,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u25 Z1261 25),Z3865,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1853,(R u113 Z2612 113)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u103 Z2821 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z896,Z3446,Z896,Z896⟩,Z1434,(R u105 Z2149 105)⟩,⟨⟨(R u65 Z225 65),(R Z3047 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1044,Z3596,Z1044,Z1044⟩,Z1555,(R u105 Z2315 105)⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3185,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1176,Z3764,Z1176,Z1176⟩,Z1725,(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨⟨Z615,Z3309,Z615,Z615⟩,⟨(R u25 Z1298 25),Z3883,(R u25 Z1298 25),(R u25 Z1298 25)⟩,(R u103 Z1900 103),(R u116 Z2669 116)⟩⟩,⟨⟨⟨Z148,(R (R (R (R Z2865 u24 24) u40 40) u52 52) u64 64),Z148,Z148⟩,⟨(R Z931 u81 81),Z3493,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u25 Z1454 25),(R u105 Z2199 105)⟩,⟨⟨Z292,Z3088,Z292,Z292⟩,⟨Z1078,Z3639,Z1078,Z1078⟩,Z1579,(R u14 Z2344 14)⟩,⟨⟨(R (R Z508 u73 73) u78 78),Z3224,(R (R Z508 u73 73) u78 78),(R (R Z508 u73 73) u78 78)⟩,⟨Z1196,Z3813,Z1196,Z1196⟩,Z1756,(R u49 Z2495 49)⟩,⟨⟨Z659,Z3327,Z659,Z659⟩,⟨(R u25 Z1344 25),Z3915,(R u25 Z1344 25),(R u25 Z1344 25)⟩,(R Z1949 u6 6),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2744,Z35,Z35⟩,⟨Z740,Z3368,Z740,Z740⟩,Z1394,(R u103 Z2023 103)⟩,⟨⟨Z175,Z2985,Z175,Z175⟩,⟨(R Z985 u81 81),Z3530,(R Z985 u81 81),(R Z985 u81 81)⟩,Z1504,Z2265⟩,⟨⟨Z331,Z3134,Z331,Z331⟩,⟨Z1123,Z3677,Z1123,Z1123⟩,Z1603,Z2385⟩,⟨⟨Z548,Z3250,Z548,Z548⟩,⟨Z1243,Z3853,Z1243,Z1243⟩,(R Z1815 u97 97),Z2575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z768,Z3424,Z768,Z768⟩,Z1414,(R u41 Z2122 41)⟩,⟨⟨Z191,Z3009,Z191,Z191⟩,⟨Z1023,Z3568,Z1023,Z1023⟩,Z1530,(R u41 Z2288 41)⟩,⟨⟨(R (R (R Z375 u6 6) u16 16) u40 40),Z3165,(R (R (R Z375 u6 6) u16 16) u40 40),(R (R (R Z375 u6 6) u16 16) u40 40)⟩,⟨Z1161,Z3742,Z1161,Z1161⟩,Z1645,(R u103 Z2416 103)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3297,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u89 Z1277 89),Z3870,(R u89 Z1277 89),(R u89 Z1277 89)⟩,(R u116 Z1864 116),(R u113 Z2616 113)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z901,Z3452,Z901,Z901⟩,Z1438,(R u105 Z2153 105)⟩,⟨⟨(R u65 Z232 65),Z3056,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1051,Z3613,Z1051,Z1051⟩,Z1559,Z2326⟩,⟨⟨(R u14 Z470 14),Z3194,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1182,Z3771,Z1182,Z1182⟩,Z1729,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R u14 Z620 14),Z3313,(R u14 Z620 14),(R u14 Z620 14)⟩,⟨(R u89 Z1317 89),Z3893,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R u103 Z1911 103),(R u116 Z2673 116)⟩⟩,⟨⟨⟨Z152,Z2875,Z152,Z152⟩,⟨Z936,Z3500,Z936,Z936⟩,(R u25 Z1466 25),(R u105 Z2209 105)⟩,⟨⟨(R Z298 u78 78),Z3094,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1089 u81 81),Z3647,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z1584,(R u14 Z2348 14)⟩,⟨⟨Z518,Z3228,Z518,Z518⟩,⟨Z1200,Z3823,Z1200,Z1200⟩,(R Z1761 u97 97),(R u113 Z2511 113)⟩,⟨⟨(R (R Z669 u73 73) u78 78),Z3332,(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,(R u25 Z1354 25),Z1959,(R u49 Z2698 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2748,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z744,Z3392,Z744,Z744⟩,Z1402,(R (R u103 Z2027 103) u104 104)⟩,⟨⟨Z179,Z2991,Z179,Z179⟩,⟨Z992,Z3536,Z992,Z992⟩,Z1511,Z2269⟩,⟨⟨(R u103 Z335 103),Z3141,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1129,Z3701,Z1129,Z1129⟩,Z1607,Z2392⟩,⟨⟨(R Z560 u73 73),Z3258,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1247,Z3857,Z1247,Z1247⟩,(R (R Z1840 u40 40) u44 44),(R u49 Z2589 49)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z2808 u39 39),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z772 u80 80),Z3432,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1426,(R u41 Z2126 41)⟩,⟨⟨(R u1 Z205 1),Z3019,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u116 Z1028 116),Z3578,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z1541,(R u41 Z2295 41)⟩,⟨⟨(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),Z3177,(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z379 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1166,Z3756,Z1166,Z1166⟩,Z1654,(R u103 Z2423 103)⟩,⟨⟨Z599,Z3301,Z599,Z599⟩,⟨(R u25 Z1290 25),Z3874,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z1880,(R u116 Z2661 116)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u103 Z2832 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z908 u17 17),Z3458,(R Z908 u17 17),(R Z908 u17 17)⟩,Z1442,(R u41 Z2182 41)⟩,⟨⟨(R u65 Z239 65),(R (R Z3076 u44 44) u52 52),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1058,Z3617,Z1058,Z1058⟩,Z1563,(R u14 Z2333 14)⟩,⟨⟨(R u14 Z477 14),(R Z3206 u118 118),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1186,Z3778,Z1186,Z1186⟩,(R Z1736 u33 33),Z2473⟩,⟨⟨(R u14 Z627 14),Z3318,(R u14 Z627 14),(R u14 Z627 14)⟩,⟨(R u89 Z1321 89),Z3902,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1924,(R u116 Z2677 116)⟩⟩,⟨⟨⟨Z156,Z2957,Z156,Z156⟩,⟨Z944,Z3508,Z944,Z944⟩,(R u89 Z1479 89),Z2221⟩,⟨⟨Z303,Z3101,Z303,Z303⟩,⟨(R Z1094 u81 81),Z3653,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1588,Z2358⟩,⟨⟨Z522,(R Z3232 u64 64),Z522,Z522⟩,⟨Z1231,Z3828,Z1231,Z1231⟩,Z1774,(R u49 Z2528 49)⟩,⟨⟨(R u14 Z690 14),Z3339,(R u14 Z690 14),(R u14 Z690 14)⟩,Z1366,(R (R Z1973 u104 104) u118 118),(R u113 Z2718 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u113 Z2726 113),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u14 (R Z696 u6 6) 14),Z3351,(R u14 (R Z696 u6 6) 14),(R u14 (R Z696 u6 6) 14)⟩,(R u89 Z1378 89),(R u103 Z2016 103)⟩,⟨⟨Z161,Z2964,Z161,Z161⟩,⟨(R Z962 u17 17),Z3515,(R Z962 u17 17),(R Z962 u17 17)⟩,(R u89 Z1490 89),Z2258⟩,⟨⟨Z317,Z3119,Z317,Z317⟩,⟨Z1113,Z3661,Z1113,Z1113⟩,Z1596,Z2372⟩,⟨⟨(R Z536 u9 9),Z3237,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1236,Z3842,Z1236,Z1236⟩,(R (R Z1791 u33 33) u39 39),(R Z2548 u52 52)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2753,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z749 u16 16),Z3399,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1407,(R u41 Z2090 41)⟩,⟨⟨Z184,(R Z2997 u121 121),Z184,Z184⟩,⟨(R (R Z1014 u24 24) u52 52),Z3543,(R (R Z1014 u24 24) u52 52),(R (R Z1014 u24 24) u52 52)⟩,(R u14 Z1516 14),Z2275⟩,⟨⟨Z343,(R Z3153 u121 121),Z343,Z343⟩,⟨(R Z1144 u118 118),Z3710,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z2408 u39 39)⟩,⟨⟨Z567,Z3263,Z567,Z567⟩,⟨Z1253,Z3862,Z1253,Z1253⟩,(R u116 Z1847 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z2818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z883,Z3439,Z883,Z883⟩,Z1431,(R u105 Z2146 105)⟩,⟨⟨(R u1 Z213 1),Z3032,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u116 Z1035 116),Z3591,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R Z1551 u78 78),(R u105 Z2309 105)⟩,⟨⟨(R Z400 u80 80),(R Z3182 u64 64),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1171 u24 24),Z3761,(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1712,(R u103 Z2428 103)⟩,⟨⟨(R Z612 u80 80),Z3306,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u25 Z1295 25),Z3880,(R u25 Z1295 25),(R u25 Z1295 25)⟩,(R (R Z1894 u33 33) u39 39),(R u116 Z2666 116)⟩⟩,⟨⟨⟨Z141,(R (R (R Z2862 u24 24) u52 52) u64 64),Z141,Z141⟩,⟨Z926,Z3488,Z926,Z926⟩,(R u25 Z1448 25),(R Z2195 u44 44)⟩,⟨⟨Z285,Z3082,Z285,Z285⟩,⟨Z1072,Z3633,Z1072,Z1072⟩,Z1571,Z2341⟩,⟨⟨Z501,Z3211,Z501,Z501⟩,⟨Z1191,Z3803,Z1191,Z1191⟩,Z1753,(R (R Z2487 u80 80) u104 104)⟩,⟨⟨Z638,Z3324,Z638,Z638⟩,⟨Z1341,Z3910,Z1341,Z1341⟩,(R (R Z1946 u6 6) u40 40),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2738,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z737,Z3363,Z737,Z737⟩,(R u89 Z1382 89),(R u103 Z2020 103)⟩,⟨⟨Z172,(R Z2971 u57 57),Z172,Z172⟩,⟨Z979,Z3525,Z979,Z979⟩,Z1500,Z2262⟩,⟨⟨Z328,(R Z3130 u57 57),Z328,Z328⟩,⟨(R (R Z1119 u6 6) u24 24),Z3670,(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,Z1600,(R Z2380 u78 78)⟩,⟨⟨Z545,Z3246,Z545,Z545⟩,⟨Z1240,Z3848,Z1240,Z1240⟩,(R u103 Z1808 103),(R u113 Z2556 113)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z764,Z3418,Z764,Z764⟩,Z1411,(R u105 Z2106 105)⟩,⟨⟨Z188,Z3006,Z188,Z188⟩,⟨(R u116 Z1019 116),Z3559,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u14 Z1520 14),(R u41 Z2282 41)⟩,⟨⟨Z347,Z3158,Z347,Z347⟩,⟨Z1148,Z3735,Z1148,Z1148⟩,Z1636,(R u103 Z2413 103)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3294,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3866,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,(R u116 Z1854 116),(R u113 Z2613 113)⟩⟩,⟨⟨⟨Z113,Z2822,Z113,Z113⟩,⟨Z897,Z3447,Z897,Z897⟩,Z1435,(R u105 Z2150 105)⟩,⟨⟨(R u65 Z226 65),(R Z3049 u121 121),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1045,Z3601,Z1045,Z1045⟩,Z1556,(R u105 Z2319 105)⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3188,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1177,Z3765,Z1177,Z1177⟩,Z1726,(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨⟨(R Z616 u80 80),Z3310,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1314,Z3884,Z1314,Z1314⟩,(R u103 Z1901 103),(R u116 Z2670 116)⟩⟩,⟨⟨⟨Z149,(R (R (R (R Z2866 u24 24) u40 40) u52 52) u64 64),Z149,Z149⟩,⟨(R Z932 u81 81),Z3495,(R Z932 u81 81),(R Z932 u81 81)⟩,(R u25 Z1458 25),(R u105 Z2200 105)⟩,⟨⟨(R Z294 u78 78),Z3090,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1082,Z3641,Z1082,Z1082⟩,Z1581,(R u14 Z2345 14)⟩,⟨⟨(R (R Z510 u73 73) u78 78),Z3225,(R (R Z510 u73 73) u78 78),(R (R Z510 u73 73) u78 78)⟩,⟨Z1197,Z3814,Z1197,Z1197⟩,Z1757,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩,⟨⟨Z660,Z3328,Z660,Z660⟩,⟨(R u25 Z1345 25),Z3916,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R (R Z1950 u6 6) u40 40),(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2745,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z741,Z3384,Z741,Z741⟩,Z1399,(R (R u103 Z2024 103) u104 104)⟩,⟨⟨Z176,Z2988,Z176,Z176⟩,⟨(R Z986 u81 81),Z3531,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u14 Z1508 14),Z2266⟩,⟨⟨Z332,Z3135,Z332,Z332⟩,⟨Z1124,Z3679,Z1124,Z1124⟩,Z1604,Z2386⟩,⟨⟨Z555,Z3252,Z555,Z555⟩,⟨Z1244,Z3854,Z1244,Z1244⟩,Z1818,(R u49 Z2586 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2796,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z769,Z3427,Z769,Z769⟩,Z1416,(R u41 Z2123 41)⟩,⟨⟨Z192,Z3016,Z192,Z192⟩,⟨(R u116 Z1024 116),Z3569,(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z1535,(R u41 Z2289 41)⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3167,(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1162,Z3753,Z1162,Z1162⟩,Z1647,(R u103 Z2417 103)⟩,⟨⟨Z593,Z3298,Z593,Z593⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3871,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1866 u104 104),(R u113 Z2617 113)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u103 Z2829 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z905 u17 17),Z3454,(R Z905 u17 17),(R Z905 u17 17)⟩,Z1439,Z2169⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3073 u44 44) u52 52) u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1052,Z3614,Z1052,Z1052⟩,Z1560,Z2329⟩,⟨⟨(R u14 Z471 14),Z3200,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1183,Z3773,Z1183,Z1183⟩,Z1730,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨⟨(R u14 Z621 14),Z3315,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u89 Z1318 89),Z3896,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R u103 Z1912 103),(R u116 Z2674 116)⟩⟩,⟨⟨⟨Z153,(R u116 Z2884 116),Z153,Z153⟩,⟨Z941,Z3503,Z941,Z941⟩,Z1471,(R u105 Z2210 105)⟩,⟨⟨(R Z299 u78 78),(R u116 Z3095 116),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1090 u81 81),Z3649,(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1585,(R u14 Z2349 14)⟩,⟨⟨Z519,Z3229,Z519,Z519⟩,⟨Z1228,Z3824,Z1228,Z1228⟩,(R Z1762 u97 97),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨⟨(R u14 Z677 14),Z3333,(R u14 Z677 14),(R u14 Z677 14)⟩,(R u25 Z1355 25),Z1968,(R u49 Z2699 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z2749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z745 u16 16),Z3393,(R Z745 u16 16),(R Z745 u16 16)⟩,Z1403,(R (R u103 Z2028 103) u104 104)⟩,⟨⟨Z180,Z2992,Z180,Z180⟩,⟨Z997,Z3538,Z997,Z997⟩,(R u14 Z1512 14),Z2270⟩,⟨⟨(R u103 Z336 103),Z3145,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1135,Z3703,Z1135,Z1135⟩,(R (R Z1627 u16 16) u24 24),Z2398⟩,⟨⟨(R Z561 u73 73),Z3259,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1248,Z3858,Z1248,Z1248⟩,(R (R Z1841 u40 40) u52 52),(R u49 Z2590 49)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z2813 u39 39),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z773 u80 80),Z3433,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1427,(R u41 Z2127 41)⟩,⟨⟨(R u1 Z206 1),(R Z3023 u57 57),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u116 Z1030 116),Z3579,(R u116 Z1030 116),(R u116 Z1030 116)⟩,Z1544,Z2300⟩,⟨⟨Z380,Z3178,Z380,Z380⟩,⟨Z1167,Z3757,Z1167,Z1167⟩,(R Z1655 u80 80),Z2424⟩,⟨⟨Z600,Z3302,Z600,Z600⟩,⟨(R u25 Z1291 25),Z3875,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z1881,(R u116 Z2662 116)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u103 Z2833 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z920,Z3460,Z920,Z920⟩,Z1444,(R u41 Z2183 41)⟩,⟨⟨Z244,(R (R (R Z3077 u44 44) u52 52) u64 64),Z244,Z244⟩,⟨(R Z1067 u17 17),Z3618,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1567,Z2337⟩,⟨⟨(R u14 Z478 14),Z3207,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1187,Z3783,Z1187,Z1187⟩,(R Z1737 u33 33),(R Z2482 u104 104)⟩,⟨⟨(R u14 Z628 14),Z3319,(R u14 Z628 14),(R u14 Z628 14)⟩,⟨(R u89 Z1322 89),Z3903,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1929,(R u116 Z2678 116)⟩⟩,⟨⟨⟨Z157,Z2958,Z157,Z157⟩,⟨Z945,Z3509,Z945,Z945⟩,(R u89 Z1480 89),Z2254⟩,⟨⟨Z305,Z3105,Z305,Z305⟩,⟨Z1095,Z3654,Z1095,Z1095⟩,Z1589,Z2363⟩,⟨⟨Z529,(R Z3233 u64 64),Z529,Z529⟩,⟨Z1232,Z3829,Z1232,Z1232⟩,Z1775,(R u49 Z2529 49)⟩,⟨⟨(R (R u14 (R Z692 u6 6) 14) u16 16),Z3340,(R (R u14 (R Z692 u6 6) 14) u16 16),(R (R u14 (R Z692 u6 6) 14) u16 16)⟩,(R u89 Z1368 89),(R (R Z1974 u104 104) u118 118),(R u113 Z2719 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z2731 u118 118),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u14 (R Z697 u6 6) 14) u16 16),Z3352,(R (R u14 (R Z697 u6 6) 14) u16 16),(R (R u14 (R Z697 u6 6) 14) u16 16)⟩,(R u89 Z1379 89),(R u103 Z2017 103)⟩,⟨⟨Z162,(R Z2967 u57 57),Z162,Z162⟩,⟨Z967,Z3521,Z967,Z967⟩,(R u89 Z1491 89),Z2259⟩,⟨⟨(R Z322 u39 39),Z3121,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R (R Z1116 u6 6) u24 24),Z3665,(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,Z1597,(R Z2377 u78 78)⟩,⟨⟨(R Z538 u9 9),Z3240,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1237,Z3843,Z1237,Z1237⟩,(R u103 Z1796 103),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2754,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z761,Z3412,Z761,Z761⟩,Z1408,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z185,Z2999,Z185,Z185⟩,⟨(R (R Z1015 u24 24) u52 52),Z3553,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,(R u14 Z1517 14),Z2276⟩,⟨⟨(R u103 Z344 103),(R Z3154 u121 121),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1145 u118 118),Z3716,(R Z1145 u118 118),(R Z1145 u118 118)⟩,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u103 Z2410 103)⟩,⟨⟨Z568,Z3291,Z568,Z568⟩,⟨(R u25 Z1256 25),Z3863,(R u25 Z1256 25),(R u25 Z1256 25)⟩,Z1848,(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u103 Z2819 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z894,Z3441,Z894,Z894⟩,Z1432,(R u105 Z2147 105)⟩,⟨⟨(R Z218 u6 6),Z3042,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1036,Z3594,Z1036,Z1036⟩,(R Z1552 u78 78),(R u105 Z2313 105)⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3183,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1172 u24 24),Z3762,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1723,Z2431⟩,⟨⟨(R Z613 u80 80),Z3307,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u25 Z1296 25),Z3881,(R u25 Z1296 25),(R u25 Z1296 25)⟩,(R (R Z1897 u33 33) u39 39),(R u116 Z2667 116)⟩⟩,⟨⟨⟨Z146,(R (R (R Z2863 u24 24) u40 40) u52 52),Z146,Z146⟩,⟨Z927,Z3489,Z927,Z927⟩,(R u25 Z1452 25),(R u105 Z2197 105)⟩,⟨⟨Z286,Z3084,Z286,Z286⟩,⟨Z1076,Z3635,Z1076,Z1076⟩,Z1572,(R u14 Z2342 14)⟩,⟨⟨(R (R Z506 u73 73) u78 78),Z3222,(R (R Z506 u73 73) u78 78),(R (R Z506 u73 73) u78 78)⟩,⟨Z1192,Z3805,Z1192,Z1192⟩,Z1754,(R u49 Z2490 49)⟩,⟨⟨(R Z644 u9 9),Z3325,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1342 25),Z3911,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R (R Z1947 u6 6) u40 40),(R u49 Z2686 49)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2742,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z738,Z3365,Z738,Z738⟩,(R u89 Z1383 89),(R u103 Z2021 103)⟩,⟨⟨Z173,Z2983,Z173,Z173⟩,⟨Z981,Z3527,Z981,Z981⟩,Z1502,Z2263⟩,⟨⟨Z329,(R Z3131 u57 57),Z329,Z329⟩,⟨(R Z1120 u6 6),Z3672,(R Z1120 u6 6),(R Z1120 u6 6)⟩,Z1601,(R Z2381 u78 78)⟩,⟨⟨Z546,Z3247,Z546,Z546⟩,⟨Z1241,Z3849,Z1241,Z1241⟩,(R u103 Z1809 103),(R u113 Z2557 113)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2791,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z765,Z3420,Z765,Z765⟩,Z1412,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨Z189,Z3007,Z189,Z189⟩,⟨Z1020,Z3560,Z1020,Z1020⟩,Z1522,(R u41 Z2283 41)⟩,⟨⟨Z353,Z3163,Z353,Z353⟩,⟨Z1159,Z3738,Z1159,Z1159⟩,Z1641,Z2414⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3295,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u89 Z1272 89),Z3868,(R u89 Z1272 89),(R u89 Z1272 89)⟩,(R u116 Z1858 116),(R u113 Z2614 113)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u103 Z2823 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z898,Z3449,Z898,Z898⟩,Z1436,(R u105 Z2151 105)⟩,⟨⟨(R u65 Z227 65),(R Z3051 u121 121),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1046,Z3608,Z1046,Z1046⟩,Z1557,(R u105 Z2320 105)⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3190,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1180,Z3767,Z1180,Z1180⟩,Z1727,(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨(R Z617 u80 80),Z3311,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u89 Z1315 89),Z3885,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1905,(R u116 Z2671 116)⟩⟩,⟨⟨⟨Z150,(R u116 Z2871 116),Z150,Z150⟩,⟨(R Z933 u81 81),Z3496,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u25 Z1459 25),(R u105 Z2207 105)⟩,⟨⟨(R Z295 u78 78),(R u116 Z3092 116),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1083,Z3642,Z1083,Z1083⟩,Z1582,Z2346⟩,⟨⟨Z512,Z3226,Z512,Z512⟩,⟨Z1198,Z3821,Z1198,Z1198⟩,Z1758,(R u113 Z2506 113)⟩,⟨⟨(R (R Z665 u73 73) u78 78),Z3330,(R (R Z665 u73 73) u78 78),(R (R Z665 u73 73) u78 78)⟩,(R u25 Z1352 25),Z1955,(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2746,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z742,Z3385,Z742,Z742⟩,Z1400,(R (R u103 Z2025 103) u104 104)⟩,⟨⟨Z177,Z2989,Z177,Z177⟩,⟨(R Z988 u81 81),Z3533,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1509,Z2267⟩,⟨⟨(R u103 Z333 103),Z3139,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1126,Z3697,Z1126,Z1126⟩,Z1605,Z2388⟩,⟨⟨Z556,Z3253,Z556,Z556⟩,⟨Z1245,Z3855,Z1245,Z1245⟩,Z1822,(R u49 Z2587 49)⟩⟩,⟨⟨⟨Z87,Z2802,Z87,Z87⟩,⟨Z770,Z3428,Z770,Z770⟩,Z1418,(R u41 Z2124 41)⟩,⟨⟨Z193,Z3017,Z193,Z193⟩,⟨(R u116 Z1025 116),Z3572,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z1537,(R u41 Z2293 41)⟩,⟨⟨(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),Z3175,(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40),(R (R (R (R Z377 u6 6) u16 16) u24 24) u40 40)⟩,⟨Z1164,Z3754,Z1164,Z1164⟩,Z1650,Z2418⟩,⟨⟨Z594,Z3299,Z594,Z594⟩,⟨Z1288,Z3872,Z1288,Z1288⟩,Z1871,(R u116 Z2659 116)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u103 Z2830 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z906 u17 17),Z3455,(R Z906 u17 17),(R Z906 u17 17)⟩,Z1440,Z2170⟩,⟨⟨(R u65 Z237 65),(R (R Z3074 u52 52) u64 64),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1056,Z3615,Z1056,Z1056⟩,Z1561,Z2331⟩,⟨⟨(R u14 Z472 14),Z3203,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1184,Z3774,Z1184,Z1184⟩,Z1731,Z2464⟩,⟨⟨(R u14 Z622 14),Z3316,(R u14 Z622 14),(R u14 Z622 14)⟩,⟨(R u89 Z1319 89),Z3898,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R u103 Z1913 103),(R u116 Z2675 116)⟩⟩,⟨⟨⟨Z154,(R (R Z2890 u104 104) u118 118),Z154,Z154⟩,⟨Z942,Z3505,Z942,Z942⟩,(R u89 Z1474 89),(R u105 Z2211 105)⟩,⟨⟨Z300,(R u116 Z3096 116),Z300,Z300⟩,⟨(R Z1091 u81 81),Z3651,(R Z1091 u81 81),(R Z1091 u81 81)⟩,Z1586,Z2350⟩,⟨⟨Z520,Z3230,Z520,Z520⟩,⟨Z1229,Z3826,Z1229,Z1229⟩,Z1765,Z2522⟩,⟨⟨(R u14 Z678 14),Z3335,(R u14 Z678 14),(R u14 Z678 14)⟩,(R u25 Z1356 25),(R (R Z1971 u104 104) u118 118),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z2750,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z746 u16 16),Z3394,(R Z746 u16 16),(R Z746 u16 16)⟩,Z1404,(R u103 Z2029 103)⟩,⟨⟨Z181,(R Z2993 u121 121),Z181,Z181⟩,⟨Z1003,Z3539,Z1003,Z1003⟩,Z1513,Z2271⟩,⟨⟨Z340,Z3146,Z340,Z340⟩,⟨Z1138,Z3704,Z1138,Z1138⟩,(R (R Z1628 u24 24) u64 64),Z2401⟩,⟨⟨(R Z562 u73 73),Z3260,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1249,Z3859,Z1249,Z1249⟩,(R (R Z1842 u44 44) u52 52),(R u49 Z2591 49)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2815,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z774 u80 80),Z3434,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1428,(R Z2143 u44 44)⟩,⟨⟨(R u1 Z207 1),(R Z3025 u57 57),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u116 Z1031 116),Z3581,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R Z1547 u78 78),(R u105 Z2303 105)⟩,⟨⟨Z382,(R Z3179 u64 64),Z382,Z382⟩,⟨Z1168,Z3758,Z1168,Z1168⟩,(R Z1656 u80 80),(R u103 Z2425 103)⟩,⟨⟨Z601,Z3303,Z601,Z601⟩,⟨(R u25 Z1292 25),Z3877,(R u25 Z1292 25),(R u25 Z1292 25)⟩,Z1891,(R u116 Z2663 116)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2835,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z921,Z3464,Z921,Z921⟩,Z1445,(R u41 Z2184 41)⟩,⟨⟨Z276,(R (R (R Z3078 u44 44) u52 52) u64 64),Z276,Z276⟩,⟨(R Z1068 u17 17),Z3619,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1568,(R u14 Z2338 14)⟩,⟨⟨(R Z483 u9 9),(R Z3208 u118 118),(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1188,Z3784,Z1188,Z1188⟩,Z1749,(R (R Z2483 u80 80) u104 104)⟩,⟨⟨Z632,Z3320,Z632,Z632⟩,⟨(R u89 Z1323 89),Z3904,(R u89 Z1323 89),(R u89 Z1323 89)⟩,Z1930,(R u116 Z2679 116)⟩⟩,⟨⟨⟨Z158,Z2959,Z158,Z158⟩,⟨Z953,Z3510,Z953,Z953⟩,(R u89 Z1484 89),Z2255⟩,⟨⟨Z306,Z3107,Z306,Z306⟩,⟨Z1100,Z3656,Z1100,Z1100⟩,Z1593,Z2366⟩,⟨⟨Z530,(R Z3234 u64 64),Z530,Z530⟩,⟨Z1233,Z3830,Z1233,Z1233⟩,Z1785,(R u49 Z2530 49)⟩,⟨⟨(R (R u14 (R Z693 u6 6) 14) u16 16),Z3341,(R (R u14 (R Z693 u6 6) 14) u16 16),(R (R u14 (R Z693 u6 6) 14) u16 16)⟩,(R u89 Z1369 89),(R (R Z1976 u104 104) u118 118),(R u113 Z2720 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2736,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z724,Z3357,Z724,Z724⟩,(R u89 Z1380 89),(R u103 Z2018 103)⟩,⟨⟨Z163,(R Z2968 u57 57),Z163,Z163⟩,⟨Z968,Z3522,Z968,Z968⟩,(R u89 Z1492 89),Z2260⟩,⟨⟨(R Z323 u39 39),(R Z3126 u57 57),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1117 u24 24),Z3666,(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1598,(R Z2378 u78 78)⟩,⟨⟨Z543,Z3244,Z543,Z543⟩,⟨Z1238,Z3845,Z1238,Z1238⟩,(R u103 Z1797 103),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z762,Z3415,Z762,Z762⟩,Z1409,(R u105 Z2101 105)⟩,⟨⟨Z186,Z3004,Z186,Z186⟩,⟨Z1017,Z3555,Z1017,Z1017⟩,Z1518,(R u41 Z2277 41)⟩,⟨⟨(R u103 Z345 103),(R Z3156 u121 121),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1146 u118 118),Z3722,(R Z1146 u118 118),(R Z1146 u118 118)⟩,Z1633,Z2411⟩,⟨⟨Z579,Z3292,Z579,Z579⟩,⟨(R u25 Z1257 25),Z3864,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u116 Z1852 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2820,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z895,Z3445,Z895,Z895⟩,Z1433,(R u105 Z2148 105)⟩,⟨⟨(R u65 Z221 65),Z3043,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,Z3595,Z1042,Z1042⟩,Z1553,(R u105 Z2314 105)⟩,⟨⟨(R Z402 u104 104),(R Z3184 u64 64),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1173 u24 24),Z3763,(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1724,Z2435⟩,⟨⟨(R Z614 u80 80),Z3308,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u25 Z1297 25),Z3882,(R u25 Z1297 25),(R u25 Z1297 25)⟩,(R u103 Z1899 103),(R u116 Z2668 116)⟩⟩,⟨⟨⟨Z147,(R (R (R Z2864 u24 24) u40 40) u64 64),Z147,Z147⟩,⟨Z928,Z3491,Z928,Z928⟩,(R u25 Z1453 25),(R u105 Z2198 105)⟩,⟨⟨Z289,(R u116 Z3086 116),Z289,Z289⟩,⟨Z1077,Z3637,Z1077,Z1077⟩,Z1573,Z2343⟩,⟨⟨(R (R Z507 u73 73) u78 78),Z3223,(R (R Z507 u73 73) u78 78),(R (R Z507 u73 73) u78 78)⟩,⟨Z1195,Z3806,Z1195,Z1195⟩,Z1755,(R u49 Z2491 49)⟩,⟨⟨Z658,Z3326,Z658,Z658⟩,⟨(R u25 Z1343 25),Z3914,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R (R Z1948 u6 6) u40 40),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2743,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z739,Z3366,Z739,Z739⟩,Z1392,(R u103 Z2022 103)⟩,⟨⟨Z174,Z2984,Z174,Z174⟩,⟨(R Z984 u81 81),Z3528,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u14 Z1503 14),Z2264⟩,⟨⟨(R u103 Z330 103),Z3133,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1121 u6 6) u24 24),Z3675,(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,Z1602,Z2382⟩,⟨⟨Z547,Z3249,Z547,Z547⟩,⟨Z1242,Z3852,Z1242,Z1242⟩,(R u103 Z1810 103),(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z767,Z3422,Z767,Z767⟩,Z1413,Z2117⟩,⟨⟨Z190,Z3008,Z190,Z190⟩,⟨(R u116 Z1022 116),Z3561,(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z1528,(R u41 Z2287 41)⟩,⟨⟨(R (R (R Z374 u6 6) u16 16) u24 24),Z3164,(R (R (R Z374 u6 6) u16 16) u24 24),(R (R (R Z374 u6 6) u16 16) u24 24)⟩,⟨Z1160,Z3741,Z1160,Z1160⟩,Z1643,Z2415⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3296,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u89 Z1273 89),Z3869,(R u89 Z1273 89),(R u89 Z1273 89)⟩,(R u116 Z1860 116),(R u113 Z2615 113)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u103 Z2827 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z899,Z3451,Z899,Z899⟩,Z1437,(R u105 Z2152 105)⟩,⟨⟨(R u65 Z231 65),Z3052,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1050,Z3609,Z1050,Z1050⟩,Z1558,(R u105 Z2321 105)⟩,⟨⟨Z459,Z3191,Z459,Z459⟩,⟨Z1181,Z3769,Z1181,Z1181⟩,Z1728,(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨⟨Z618,Z3312,Z618,Z618⟩,⟨(R u89 Z1316 89),Z3886,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1907,(R u116 Z2672 116)⟩⟩,⟨⟨⟨Z151,(R u116 Z2873 116),Z151,Z151⟩,⟨(R Z934 u81 81),Z3498,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u25 Z1464 25),(R u105 Z2208 105)⟩,⟨⟨(R Z297 u78 78),(R u116 Z3093 116),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1084,Z3644,Z1084,Z1084⟩,Z1583,(R u14 Z2347 14)⟩,⟨⟨Z517,Z3227,Z517,Z517⟩,⟨Z1199,Z3822,Z1199,Z1199⟩,(R Z1759 u97 97),(R u113 Z2507 113)⟩,⟨⟨(R (R Z666 u73 73) u78 78),Z3331,(R (R Z666 u73 73) u78 78),(R (R Z666 u73 73) u78 78)⟩,(R u25 Z1353 25),Z1957,(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2747,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z743,Z3388,Z743,Z743⟩,Z1401,(R (R u103 Z2026 103) u104 104)⟩,⟨⟨Z178,Z2990,Z178,Z178⟩,⟨Z989,Z3534,Z989,Z989⟩,(R u14 Z1510 14),Z2268⟩,⟨⟨Z334,Z3140,Z334,Z334⟩,⟨Z1127,Z3699,Z1127,Z1127⟩,Z1606,Z2389⟩,⟨⟨Z557,Z3256,Z557,Z557⟩,⟨Z1246,Z3856,Z1246,Z1246⟩,(R (R (R Z1839 u40 40) u44 44) u52 52),(R u49 Z2588 49)⟩⟩,⟨⟨⟨Z88,Z2805,Z88,Z88⟩,⟨(R Z771 u80 80),Z3430,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1425,(R u41 Z2125 41)⟩,⟨⟨Z194,Z3018,Z194,Z194⟩,⟨Z1027,Z3575,Z1027,Z1027⟩,Z1539,(R u41 Z2294 41)⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3176,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1165,Z3755,Z1165,Z1165⟩,(R Z1653 u80 80),(R u103 Z2422 103)⟩,⟨⟨Z595,Z3300,Z595,Z595⟩,⟨(R u25 Z1289 25),Z3873,(R u25 Z1289 25),(R u25 Z1289 25)⟩,Z1879,(R u116 Z2660 116)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2831,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z907 u17 17),Z3456,(R Z907 u17 17),(R Z907 u17 17)⟩,Z1441,(R u41 Z2181 41)⟩,⟨⟨(R u65 Z238 65),(R (R Z3075 u44 44) u64 64),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1057,Z3616,Z1057,Z1057⟩,Z1562,Z2332⟩,⟨⟨(R u14 Z476 14),(R Z3205 u118 118),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1185,Z3776,Z1185,Z1185⟩,(R Z1733 u33 33),Z2467⟩,⟨⟨(R u14 Z626 14),Z3317,(R u14 Z626 14),(R u14 Z626 14)⟩,⟨(R u89 Z1320 89),Z3901,(R u89 Z1320 89),(R u89 Z1320 89)⟩,(R Z1922 u97 97),(R u116 Z2676 116)⟩⟩,⟨⟨⟨Z155,Z2946,Z155,Z155⟩,⟨Z943,Z3506,Z943,Z943⟩,(R u89 Z1478 89),(R u105 Z2212 105)⟩,⟨⟨Z302,(R u116 Z3098 116),Z302,Z302⟩,⟨(R Z1093 u81 81),Z3652,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1587,Z2357⟩,⟨⟨Z521,Z3231,Z521,Z521⟩,⟨Z1230,Z3827,Z1230,Z1230⟩,Z1773,(R u49 Z2527 49)⟩,⟨⟨(R u14 Z681 14),Z3337,(R u14 Z681 14),(R u14 Z681 14)⟩,(R u25 Z1357 25),(R Z1972 u104 104),Z2705⟩⟩⟩,⟨⟨⟨⟨(R Z61 u6 6),Z2751,(R Z61 u6 6),(R Z61 u6 6)⟩,⟨(R Z747 u16 16),Z3395,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1405,(R u41 Z2085 41)⟩,⟨⟨Z182,(R Z2994 u121 121),Z182,Z182⟩,⟨(R (R Z1011 u24 24) u52 52),Z3540,(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,(R u14 Z1514 14),Z2272⟩,⟨⟨(R u103 Z341 103),Z3147,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1142,Z3706,Z1142,Z1142⟩,(R (R Z1629 u16 16) u64 64),(R Z2403 u39 39)⟩,⟨⟨(R Z564 u73 73),Z3261,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1250,Z3860,Z1250,Z1250⟩,(R (R (R Z1843 u40 40) u44 44) u52 52),(R Z2600 u52 52)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u103 Z2816 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z775 u80 80),Z3436,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1429,(R u105 Z2144 105)⟩,⟨⟨(R u1 Z211 1),Z3030,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u116 Z1033 116),Z3585,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R Z1549 u78 78),(R u105 Z2307 105)⟩,⟨⟨Z385,(R Z3180 u64 64),Z385,Z385⟩,⟨(R Z1169 u24 24),Z3759,(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R Z1657 u80 80),(R u103 Z2426 103)⟩,⟨⟨Z607,Z3304,Z607,Z607⟩,⟨(R u25 Z1293 25),Z3878,(R u25 Z1293 25),(R u25 Z1293 25)⟩,(R (R Z1892 u33 33) u39 39),(R u116 Z2664 116)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2840,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,Z3465,Z922,Z922⟩,Z1446,(R u41 Z2185 41)⟩,⟨⟨Z277,(R u116 Z3080 116),Z277,Z277⟩,⟨Z1070,Z3620,Z1070,Z1070⟩,Z1569,(R u14 Z2339 14)⟩,⟨⟨Z499,(R Z3209 u118 118),Z499,Z499⟩,⟨Z1189,Z3787,Z1189,Z1189⟩,Z1750,(R (R Z2485 u80 80) u104 104)⟩,⟨⟨Z633,Z3321,Z633,Z633⟩,⟨(R u89 Z1324 89),Z3907,(R u89 Z1324 89),(R u89 Z1324 89)⟩,Z1941,(R u116 Z2680 116)⟩⟩,⟨⟨⟨Z159,Z2960,Z159,Z159⟩,⟨Z954,Z3512,Z954,Z954⟩,(R u89 Z1485 89),Z2256⟩,⟨⟨Z308,Z3108,Z308,Z308⟩,⟨Z1102,Z3658,Z1102,Z1102⟩,Z1594,Z2367⟩,⟨⟨Z531,(R Z3235 u64 64),Z531,Z531⟩,⟨Z1234,Z3831,Z1234,Z1234⟩,(R (R Z1787 u33 33) u39 39),(R u49 Z2531 49)⟩,⟨⟨(R (R u14 Z694 14) u16 16),Z3343,(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,(R u89 Z1370 89),(R u103 Z2014 103),(R u113 Z2724 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700171 ok700171)

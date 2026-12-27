import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s700175 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123709890977949) (lf 57349) (lf 57349)) (node (lf 48932092846103) (lf 140204310192311) (lf 48932092846103) (lf 48932092846103)) (node (lf 62125695688745) (lf 3326251) (lf 62125695688745) (lf 62125695688745)) (lf 125907840311429)) (node (node (lf 40134926016521) (lf 17248821469) (lf 40134926016521) (lf 40134926016521)) (node (lf 10551960982613777399830) (lf 139105067049149) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16443154581) (lf 3211601) (lf 16443154581) (lf 16443154581)) (lf 6241755149)) (node (node (lf 81000833945388945089052676) (lf 7449976939) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 56627600613383) (lf 141304359002361) (lf 56627600613383) (lf 56627600613383)) (node (lf 16845873339) (lf 3285391) (lf 16845873339) (lf 16845873339)) (lf 1794261)) (node (node (lf 1140973577) (lf 140203773452495) (lf 1140973577) (lf 1140973577)) (node (lf 26941055131661) (lf 3293455) (lf 26941055131661) (lf 26941055131661)) (node (lf 96114251527134608856891438) (lf 1966192) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 103971162662587912732344344))) (node (node (node (lf 78582687194285503361908741) (lf 53332690034767) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 32437673631771) (lf 13872528070710125068344) (lf 32437673631771) (lf 32437673631771)) (node (lf 97318524526737) (lf 3277107) (lf 97318524526737) (lf 97318524526737)) (lf 127007486189767)) (node (node (lf 110512261111941) (lf 7852564517) (lf 110512261111941) (lf 110512261111941)) (node (lf 12953313425) (lf 69827243532351) (lf 12953313425) (lf 12953313425)) (node (lf 16577454263) (lf 3178841) (lf 16577454263) (lf 16577454263)) (lf 7449862223)) (node (node (lf 112710479093893) (lf 68727060930667) (lf 112710479093893) (lf 112710479093893)) (node (lf 1035927981128999046) (lf 141303956250849) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738221977629) (lf 3211639) (lf 35738221977629) (lf 35738221977629)) (lf 14564368533)) (node (node (lf 29139004497941) (lf 17248952559) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292645) (lf 3227927) (lf 97318390292645) (lf 97318390292645)) (lf 140200551768223) (lf 136903761928345))) (node (node (node (lf 1543626759) (lf 105785658223678075989245982) (lf 1543626759) (lf 1543626759)) (node (lf 15944730714125) (lf 13946306041455445753914) (lf 15944730714125) (lf 15944730714125)) (node (lf 132503030800529) (lf 3178813) (lf 132503030800529) (lf 132503030800529)) (lf 110514274869385)) (node (node (lf 2885804043) (lf 1958119) (lf 2885804043) (lf 2885804043)) (node (lf 1008911880251736208) (lf 140204578889919) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 66524279119913) (lf 3318163) (lf 66524279119913) (lf 66524279119913)) (lf 1071970524325265550)) (node (node (lf 43433863553039) (lf 110016824881924623630630988) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416524455) (lf 3293443) (lf 12416524455) (lf 12416524455)) (node (lf 139100906021021) (lf 3219847) (lf 139100906021021) (lf 139100906021021)) (lf 7986667591)) (node (node (lf 117110136348821) (lf 13724936101521842143284) (lf 117110136348821) (lf 117110136348821)) (node (lf 34637770743823) (lf 3375389) (lf 34637770743823) (lf 34637770743823)) (lf 12953575609) (lf 104576584825608357357895706))) (node (node (node (lf 7305658333200028598407) (lf 9371954918371161194654) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684861581) (lf 68727732084797) (lf 12684861581) (lf 12684861581)) (node (lf 3825639461) (lf 3342661) (lf 3825639461) (lf 3825639461)) (lf 12175328519691929477130)) (node (node (lf 24740152582155) (lf 16175112393) (lf 24740152582155) (lf 24740152582155)) (node (lf 95119098552453) (lf 70927023808609) (lf 95119098552453) (lf 95119098552453)) (node (lf 7084382990303170461848) (lf 3424613) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 7584096333)) (node (node (lf 113811198713999) (lf 69826438291503) (lf 113811198713999) (lf 113811198713999)) (node (lf 58827026554891) (lf 3178761) (lf 58827026554891) (lf 58827026554891)) (node (lf 35738356244527) (lf 3473791) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769431)) (node (node (lf 10256777044238889312262) (lf 66528440148023) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105015105904783) (lf 3309861) (lf 105015105904783) (lf 105015105904783)) (lf 46734412128261) (lf 51133398229021)))) (node (node (node (node (lf 1106053) (lf 123709890928845) (lf 1106053) (lf 1106053)) (node (lf 10330428896601853558792) (lf 1117028512710705334) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737416605737) (lf 3457325) (lf 35737416605737) (lf 35737416605737)) (lf 47834058006599)) (node (node (lf 79791760605869319544422404) (lf 876645) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819095703) (lf 9445872513900345000124) (lf 12819095703) (lf 12819095703)) (node (lf 3825655847) (lf 3195219) (lf 3825655847) (lf 3825655847)) (lf 112713566560397)) (node (node (lf 95117487743115) (lf 8255299691) (lf 95117487743115) (lf 95117487743115)) (node (lf 10846928735012546469894) (lf 141304358969585) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12550758555) (lf 3441009) (lf 12550758555) (lf 12550758555)) (lf 6241853525)) (node (node (lf 79724190736521) (lf 9372026984762366017710) (lf 79724190736521) (lf 79724190736521)) (node (lf 59927477723179) (lf 3440913) (lf 59927477723179) (lf 59927477723179)) (lf 106115691372719) (lf 123709622509721))) (node (node (node (lf 13221568645) (lf 53332690001951) (lf 13221568645) (lf 13221568645)) (node (lf 50031738724379) (lf 17249018041) (lf 50031738724379) (lf 50031738724379)) (node (lf 132503030849705) (lf 3424565) (lf 132503030849705) (lf 132503030849705)) (lf 127008023109831)) (node (node (lf 110512261243017) (lf 1876165) (lf 110512261243017) (lf 110512261243017)) (node (lf 12953297049) (lf 69826438225983) (lf 12953297049) (lf 12953297049)) (node (lf 9076653869361651826838) (lf 3342681) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029271330887)) (node (node (lf 7527046286980976582794) (lf 68726792478765) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 22542605918217) (lf 9482770506747171700928) (lf 22542605918217) (lf 22542605918217)) (node (lf 68723839311901) (lf 3309943) (lf 68723839311901) (lf 68723839311901)) (lf 16443416773)) (node (node (lf 29139004465157) (lf 2007157) (lf 29139004465157) (lf 29139004465157)) (node (lf 103915728511117) (lf 3375385) (lf 103915728511117) (lf 103915728511117)) (lf 9371810785588751483038) (lf 9150593986187708924056))) (node (node (node (lf 4765048839) (lf 123710025162959) (lf 4765048839) (lf 4765048839)) (node (lf 51129237069837) (lf 140204713140443) (lf 51129237069837) (lf 51129237069837)) (node (lf 8855301943827497287824) (lf 3375425) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14564270277)) (node (node (lf 9597722763) (lf 16577847527) (lf 9597722763) (lf 9597722763)) (node (lf 24741763391493) (lf 9445881521099734106334) (lf 24741763391493) (lf 24741763391493)) (node (lf 66524816023577) (lf 3473761) (lf 66524816023577) (lf 66524816023577)) (lf 6510207053)) (node (node (lf 43432789794823) (lf 62129856929871) (lf 43432789794823) (lf 43432789794823)) (node (lf 11342749833) (lf 3391749) (lf 11342749833) (lf 11342749833)) (node (lf 106115557073053) (lf 3342715) (lf 106115557073053) (lf 106115557073053)) (lf 14564384967)) (node (node (lf 954862087250813060) (lf 139104664461525) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 61026049777679) (lf 3490077) (lf 61026049777679) (lf 61026049777679)) (lf 12953559217) (lf 14832853147))) (node (node (node (lf 40133315338247) (lf 1843297) (lf 40133315338247) (lf 40133315338247)) (node (lf 1302559) (lf 68727329366109) (lf 1302559) (lf 1302559)) (node (lf 7852171301) (lf 3293511) (lf 7852171301) (lf 7852171301)) (lf 113813212455051)) (node (node (lf 42334217674763) (lf 15369576617) (lf 42334217674763) (lf 42334217674763)) (node (lf 99517413499013) (lf 70927023611969) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094124075) (lf 3408231) (lf 4094124075) (lf 4094124075)) (lf 6510157841)) (node (node (lf 113810124955783) (lf 140203907735787) (lf 113810124955783) (lf 113810124955783)) (node (lf 10994736881380318601226) (lf 3293449) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 35738356211743) (lf 1179664) (lf 35738356211743) (lf 35738356211743)) (lf 66526426882073)) (node (node (lf 100615985488007) (lf 65427854778423) (lf 100615985488007) (lf 100615985488007)) (node (lf 8781505959783715651750) (lf 3309863) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 11953868503918762827780) (lf 53332555767837)))) (node (node (node (node (lf 1089541) (lf 123709890863261) (lf 1089541) (lf 1089541)) (node (lf 10330573028832560971784) (lf 66528440393785) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 62126769446957) (lf 3408175) (lf 62126769446957) (lf 62126769446957)) (lf 56630687948871)) (node (node (lf 92919001325703) (lf 1925349) (lf 92919001325703) (lf 92919001325703)) (node (lf 8191210140077751713934) (lf 2089087) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7986405415) (lf 3342675) (lf 7986405415) (lf 7986405415)) (lf 990904631520952460)) (node (node (lf 112711552835723) (lf 109412288176133265261412394) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218610196615) (lf 141304358904001) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548349) (lf 3539313) (lf 1548349) (lf 1548349)) (lf 7852499029)) (node (node (lf 97316511015049) (lf 70926084202605) (lf 97316511015049) (lf 97316511015049)) (node (lf 59926403915789) (lf 3178773) (lf 59926403915789) (lf 59926403915789)) (lf 140200686117039) (lf 123709622493385))) (node (node (node (lf 11074183301) (lf 69825364451407) (lf 11074183301) (lf 11074183301)) (node (lf 10404368998033204142090) (lf 69827377979483) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 106114751766697) (lf 3424567) (lf 106114751766697) (lf 106114751766697)) (lf 1035945575462789254)) (node (node (lf 7379454317793297612932) (lf 15369543845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15101075613) (lf 115457138711704186097745982) (lf 15101075613) (lf 15101075613)) (node (lf 66524816023607) (lf 3178845) (lf 66524816023607) (lf 66524816023607)) (lf 113813078204559)) (node (node (lf 17043571204107) (lf 62129722662957) (lf 17043571204107) (lf 17043571204107)) (node (lf 10920724719606218145828) (lf 3162371) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 68723570745373) (lf 3424633) (lf 68723570745373) (lf 68723570745373)) (lf 1761367)) (node (node (lf 10182981046451145187332) (lf 66528306045013) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 792728653582860428) (lf 3490073) (lf 792728653582860428) (lf 792728653582860428)) (lf 11806208975238779568176) (lf 8255152219))) (node (node (node (lf 11208302727) (lf 123710025097375) (lf 11208302727) (lf 11208302727)) (node (lf 10478020865789331144716) (lf 140204578791643) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 483383) (lf 3506497) (lf 483383) (lf 483383)) (lf 50033081294923)) (node (node (lf 11476787339) (lf 15503777959) (lf 11476787339) (lf 11476787339)) (node (lf 55528088969221) (lf 9445881518900173848766) (lf 55528088969221) (lf 55528088969221)) (node (lf 136902151184567) (lf 3162467) (lf 136902151184567) (lf 136902151184567)) (lf 7583948873)) (node (node (lf 87420906365067) (lf 62129856897071) (lf 87420906365067) (lf 87420906365067)) (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (node (lf 139100905971885) (lf 3441021) (lf 139100905971885) (lf 139100905971885)) (lf 16577716439)) (node (node (lf 30238650343447) (lf 1117027413064843444) (lf 30238650343447) (lf 30238650343447)) (node (lf 91277957943850287122169870) (lf 3440927) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 17248559289) (lf 14698504347))) (node (node (node (lf 13745036271621) (lf 8657838173) (lf 13745036271621) (lf 13745036271621)) (node (lf 34636696870927) (lf 114852675792889672658419772) (lf 34636696870927) (lf 34636696870927)) (node (lf 12416622757) (lf 3195211) (lf 12416622757) (lf 12416622757)) (lf 129207314800843)) (node (node (lf 24740957921293) (lf 16711753897) (lf 24740957921293) (lf 24740957921293)) (node (lf 1026919682362613892) (lf 70926889525345) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4228341787) (lf 3391851) (lf 4228341787) (lf 4228341787)) (lf 12396716473472877428752)) (node (node (lf 7600770206283894702214) (lf 132507192058063) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102815948431499) (lf 3440907) (lf 102815948431499) (lf 102815948431499)) (node (lf 69823350956063) (lf 1376296) (lf 69823350956063) (lf 69823350956063)) (lf 66526426865737)) (node (node (lf 963870386419859607) (lf 13798732086115580952630) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8781505959233624260750) (lf 3424553) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 117111747322053) (lf 51132995575837)))) (node (node (node (node (lf 4630585349) (lf 139103053717661) (lf 4630585349) (lf 4630585349)) (node (lf 14563877013) (lf 13872528070710259515448) (lf 14563877013) (lf 14563877013)) (node (lf 62125695639569) (lf 3522863) (lf 62125695639569) (lf 62125695639569)) (lf 12027736546106405347334)) (node (node (lf 92918464454789) (lf 7852630117) (lf 92918464454789) (lf 92918464454789)) (node (lf 15100797085) (lf 69827243728991) (lf 15100797085) (lf 15100797085)) (node (lf 12416639127) (lf 3359063) (lf 12416639127) (lf 12416639127)) (lf 1695823)) (node (node (lf 95118293082253) (lf 16846250187) (lf 95118293082253) (lf 95118293082253)) (node (lf 100617059360903) (lf 141304224751809) (lf 100617059360903) (lf 100617059360903)) (node (lf 33539064438813) (lf 3277173) (lf 33539064438813) (lf 33539064438813)) (lf 102762974726248130400518164)) (node (node (lf 11879456905) (lf 8657969261) (lf 11879456905) (lf 11879456905)) (node (lf 90673421184014633310388236) (lf 3293461) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 140200551866527) (lf 119311307448473))) (node (node (node (lf 1105927) (lf 52232641437727) (lf 1105927) (lf 1105927)) (node (lf 981886983952629915) (lf 68727731871803) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 132504104607917) (lf 3440955) (lf 132504104607917) (lf 132504104607917)) (lf 4899512329)) (node (node (lf 1006739467) (lf 7986798663) (lf 1006739467) (lf 1006739467)) (node (lf 15101075601) (lf 141304358953199) (lf 15101075601) (lf 15101075601)) (node (lf 35737953542185) (lf 3162463) (lf 35737953542185) (lf 35737953542185)) (lf 131406606491847)) (node (node (lf 25839664226311) (lf 68726792429645) (lf 25839664226311) (lf 25839664226311)) (node (lf 10920724719606218129416) (lf 3227907) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 106115557187741) (lf 3539321) (lf 106115557187741) (lf 106115557187741)) (lf 5973401623)) (node (node (lf 99516071190661) (lf 68727329300533) (lf 99516071190661) (lf 99516071190661)) (node (lf 1433647) (lf 3244315) (lf 1433647) (lf 1433647)) (lf 11806492703664705568816) (lf 6376087579))) (node (node (node (lf 13355835527) (lf 140202699579599) (lf 13355835527) (lf 13355835527)) (node (lf 10478164998020038557708) (lf 1135045110511911098) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 1532087) (lf 3195205) (lf 1532087) (lf 1532087)) (lf 50032947060747)) (node (node (lf 13624500363) (lf 16711999689) (lf 13624500363) (lf 13624500363)) (node (lf 10773348923201055662084) (lf 70927023841393) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 136902151184565) (lf 3309923) (lf 136902151184565) (lf 136902151184565)) (lf 7583948817)) (node (node (lf 96216999387271) (lf 69826438324303) (lf 96216999387271) (lf 96216999387271)) (node (lf 32438613270539) (lf 3358983) (lf 32438613270539) (lf 32438613270539)) (node (lf 9298023808194401697948) (lf 3359103) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16577650839)) (node (node (lf 47832447000599) (lf 69827109511255) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318524510351) (lf 3178789) (lf 97318524510351) (lf 97318524510351)) (lf 55530505183301) (lf 53332555817037))) (node (node (node (lf 40133852209157) (lf 141302345490649) (lf 40133852209157) (lf 40133852209157)) (node (lf 52228882882575) (lf 114852675792886373586534460) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058197) (lf 3342667) (lf 12685058197) (lf 12685058197)) (lf 1679437)) (node (node (lf 42333143932933) (lf 1117019166727536808) (lf 42333143932933) (lf 42333143932933)) (node (lf 25841275035655) (lf 70926621089857) (lf 25841275035655) (lf 25841275035655)) (node (lf 94905178124558541550600218) (lf 3244397) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 745557)) (node (node (lf 1187857) (lf 132507191861423) (lf 1187857) (lf 1187857)) (node (lf 129204361715851) (lf 3244301) (lf 129204361715851) (lf 129204361715851)) (node (lf 34638307647519) (lf 1638472) (lf 34638307647519) (lf 34638307647519)) (lf 53332287234073)) (node (node (lf 31337759301653) (lf 136905775440087) (lf 31337759301653) (lf 31337759301653)) (node (lf 26941189365777) (lf 3195179) (lf 26941189365777) (lf 26941189365777)) (lf 117111478853765) (lf 105180088500219139439820828))))) (node (node (node (node (node (lf 90117) (lf 139103053766861) (lf 90117) (lf 90117)) (node (lf 31337759285257) (lf 135805189939383) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737416622097) (lf 3375405) (lf 35737416622097) (lf 35737416622097)) (lf 1026937276696404100)) (node (node (lf 40134926082057) (lf 17248821465) (lf 40134926082057) (lf 40134926082057)) (node (lf 10551960982613777399822) (lf 141304224522429) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9002857885867424645268) (lf 3244369) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 7315496973)) (node (node (lf 81000834017446539126980612) (lf 8255283307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 30239724199943) (lf 141304359002353) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819325099) (lf 3309935) (lf 12819325099) (lf 12819325099)) (lf 1794263)) (node (node (lf 1140957193) (lf 140203773452463) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 3326223) (lf 24741897609229) (lf 24741897609229)) (node (lf 96114251522628260181950494) (lf 2031736) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 103972048106303450790821912))) (node (node (node (lf 9463472261) (lf 69825498701915) (lf 9463472261) (lf 9463472261)) (node (lf 50029859676187) (lf 16712130805) (lf 50029859676187) (lf 50029859676187)) (node (lf 132503030849709) (lf 3309875) (lf 132503030849709) (lf 132503030849709)) (lf 113812943986823)) (node (node (lf 92919001391241) (lf 6778560549) (lf 92919001391241) (lf 92919001391241)) (node (lf 15100797073) (lf 69826975227999) (lf 15100797073) (lf 15100797073)) (node (lf 12282290327) (lf 3211609) (lf 12282290327) (lf 12282290327)) (lf 6375989263)) (node (node (lf 112711552835717) (lf 62129722712141) (lf 112711552835717) (lf 112711552835717)) (node (lf 1035927981531652230) (lf 141303956250817) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 68723839311925) (lf 3228023) (lf 68723839311925) (lf 68723839311925)) (lf 14832804037)) (node (node (lf 46731190542357) (lf 16175194289) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390292621) (lf 3277079) (lf 97318390292621) (lf 97318390292621)) (lf 7084410014100092207262) (lf 9150593986187843240088))) (node (node (node (lf 2617368583) (lf 123710025195727) (lf 2617368583) (lf 2617368583)) (node (lf 33537051025429) (lf 13946297033705294348346) (lf 33537051025429) (lf 33537051025429)) (node (lf 132504104607889) (lf 3244349) (lf 132504104607889) (lf 132504104607889)) (lf 14564270279)) (node (node (lf 5033287691) (lf 2023655) (lf 5033287691) (lf 5033287691)) (node (lf 1008911880251703440) (lf 140204578824415) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 66524279119897) (lf 3375457) (lf 66524279119897) (lf 66524279119897)) (lf 1071978770998050958)) (node (node (lf 25840603750411) (lf 110016824868412175078228012) (lf 25840603750411) (lf 25840603750411)) (node (lf 11342766217) (lf 3318163) (lf 11342766217) (lf 11342766217)) (node (lf 106115557138605) (lf 3244411) (lf 106115557138605) (lf 106115557138605)) (lf 7986667543)) (node (node (lf 810733705035423876) (lf 139104933028069) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 61026049810447) (lf 3391773) (lf 61026049810447) (lf 61026049810447)) (lf 12953575601) (lf 14967087323))) (node (node (node (lf 1122313) (lf 9371954918371161129118) (lf 1122313) (lf 1122313)) (node (lf 14832345229) (lf 68727732019293) (lf 14832345229) (lf 14832345229)) (node (lf 3825639445) (lf 3211591) (lf 3825639445) (lf 3825639445)) (lf 12175328519692063694858)) (node (node (lf 42332338626571) (lf 16175112361) (lf 42332338626571) (lf 42332338626571)) (node (lf 125905692598437) (lf 70927023808577) (lf 125905692598437) (lf 125905692598437)) (node (lf 9150449853405433495704) (lf 3457381) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 6510190609)) (node (node (lf 113810124955787) (lf 61029808201775) (lf 113810124955787) (lf 113810124955787)) (node (lf 10994736881380318609451) (lf 3211529) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 35738356244511) (lf 3506559) (lf 35738356244511) (lf 35738356244511)) (lf 53332287348761)) (node (node (lf 10256777044239291965446) (lf 69826975162455) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015105872015) (lf 3326245) (lf 105015105872015) (lf 105015105872015)) (lf 55530505150469) (lf 68725718605853)))) (node (node (node (node (lf 1138821) (lf 139103322218709) (lf 1138821) (lf 1138821)) (node (lf 10330573011789929414664) (lf 1144050110474928310) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 26941055115281) (lf 3506477) (lf 26941055115281) (lf 26941055115281)) (lf 56630151028807)) (node (node (lf 84122371432583) (lf 876647) (lf 84122371432583) (lf 84122371432583)) (node (lf 14966579351) (lf 1153060609606779068) (lf 14966579351) (lf 14966579351)) (node (lf 7986421815) (lf 3227987) (lf 7986421815) (lf 7986421815)) (lf 121509793849485)) (node (node (lf 112709673787531) (lf 7449960491) (lf 112709673787531) (lf 112709673787531)) (node (lf 10847144912192706764806) (lf 141304358969569) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 16845856939) (lf 3457393) (lf 16845856939) (lf 16845856939)) (lf 5973385285)) (node (node (lf 9731956877) (lf 8855513644349823500462) (lf 9731956877) (lf 9731956877)) (node (lf 59926403964941) (lf 3457297) (lf 59926403964941) (lf 59926403964941)) (lf 106115691372703) (lf 136903762043081))) (node (node (node (lf 10000375941) (lf 69825498701903) (lf 10000375941) (lf 10000375941)) (node (lf 50029859659787) (lf 9445854497302812229816) (lf 50029859659787) (lf 50029859659787)) (node (lf 106114751783057) (lf 3506485) (lf 106114751783057) (lf 106114751783057)) (lf 118211393151111)) (node (node (lf 6198790635083801870468) (lf 1876133) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15100780697) (lf 115457138711704186634747998) (lf 15100780697) (lf 15100780697)) (node (lf 1515577) (lf 3359067) (lf 1515577) (lf 1515577)) (lf 100949364644899552838074382)) (node (node (lf 7527046286980775231620) (lf 59930564993069) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 31338833174537) (lf 9482770506747171569856) (lf 31338833174537) (lf 31338833174537)) (node (lf 33538661785629) (lf 3342711) (lf 33538661785629) (lf 33538661785629)) (lf 14295802005)) (node (node (lf 46731190509573) (lf 68727597867109) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915460010125) (lf 3408153) (lf 103915460010125) (lf 103915460010125)) (lf 9371810785588483047582) (lf 1794139))) (node (node (node (lf 79187223900077411688054791) (lf 140202833862871) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 51131384569883) (lf 140204713140411) (lf 51131384569883) (lf 51131384569883)) (node (lf 8855301943827363070096) (lf 3408193) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 13490495625)) (node (node (lf 10403029131) (lf 16040911047) (lf 10403029131) (lf 10403029131)) (node (lf 55528357437477) (lf 9445881521099734106302) (lf 55528357437477) (lf 55528357437477)) (node (lf 66524279021593) (lf 3490145) (lf 66524279021593) (lf 66524279021593)) (lf 7583948877)) (node (node (lf 43433863536647) (lf 62129856929839) (lf 43433863536647) (lf 43433863536647)) (node (lf 12416589993) (lf 3416479) (lf 12416589993) (lf 12416589993)) (node (lf 139101174472877) (lf 3375485) (lf 139101174472877) (lf 139101174472877)) (lf 16577667287)) (node (node (lf 954862087519248516) (lf 134705544077493) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 91276186993368266130636814) (lf 3522845) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 141300197728433) (lf 14967070923))) (node (node (node (lf 22541666164743) (lf 6510338141) (lf 22541666164743) (lf 22541666164743)) (node (lf 17044242358287) (lf 68727329366077) (lf 17044242358287) (lf 17044242358287)) (node (lf 7852171285) (lf 3342663) (lf 7852171285) (lf 7852171285)) (lf 129207314784459)) (node (node (lf 15944059559941) (lf 16712081609) (lf 15944059559941) (lf 15944059559941)) (node (lf 125906229502117) (lf 70926889590897) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094124059) (lf 3424615) (lf 4094124059) (lf 4094124059)) (lf 7583899665)) (node (node (lf 113811198697607) (lf 132507192090831) (lf 113811198697607) (lf 113811198697607)) (node (lf 102816082665643) (lf 3326217) (lf 102816082665643) (lf 102816082665643)) (node (lf 69823350956087) (lf 1245208) (lf 69823350956087) (lf 69823350956087)) (lf 53332287332425)) (node (node (lf 118208171532423) (lf 13798732086666477748310) (lf 118208171532423) (lf 118208171532423)) (node (lf 8781442908838841073806) (lf 3326247) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 11953940561512800755716) (lf 68725987057741)))) (node (node (node (node (lf 872488965) (lf 139103322218653) (lf 872488965) (lf 872488965)) (node (lf 10268893333) (lf 66528440164409) (lf 10268893333) (lf 10268893333)) (node (lf 62125695672337) (lf 3440943) (lf 62125695672337) (lf 62125695672337)) (lf 56630151012359)) (node (node (lf 110511187370119) (lf 1925351) (lf 110511187370119) (lf 110511187370119)) (node (lf 10671595673) (lf 70927023726687) (lf 10671595673) (lf 10671595673)) (node (lf 7986405399) (lf 3391829) (lf 7986405399) (lf 7986405399)) (lf 112713499443340)) (node (node (lf 86321394720901) (lf 16846282987) (lf 86321394720901) (lf 86321394720901)) (node (lf 127005338443943) (lf 141304358772929) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738222026797) (lf 3178869) (lf 35738222026797) (lf 35738222026797)) (lf 6241820693)) (node (node (lf 11879456911) (lf 7584211053) (lf 11879456911) (lf 11879456911)) (node (lf 59927477723149) (lf 3195157) (lf 59927477723149) (lf 59927477723149)) (lf 140200686117023) (lf 136904298930389))) (node (node (node (lf 13221666949) (lf 52232909873183) (lf 13221666949) (lf 13221666949)) (node (lf 10404369013426366930954) (lf 69827377979451) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 97318390276241) (lf 3506487) (lf 97318390276241) (lf 97318390276241)) (lf 1035945575865442438)) (node (node (lf 7379454317793767399558) (lf 1892455) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12953264273) (lf 115457138711701987074490430) (lf 12953264273) (lf 12953264273)) (node (lf 31339772715033) (lf 3244381) (lf 31339772715033) (lf 31339772715033)) (lf 131406606491851)) (node (node (lf 25839664226315) (lf 68727060930637) (lf 25839664226315) (lf 25839664226315)) (node (lf 10920688686960707141640) (lf 3187075) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 95509714830349899919687724) (lf 3449251) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 6376071255)) (node (node (lf 10182981059645284720644) (lf 66528306044981) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 846773498580123788) (lf 3522841) (lf 846773498580123788) (lf 846773498580123788)) (lf 96718788228421268288241712) (lf 6241869851))) (node (node (node (lf 13355786375) (lf 140202833862815) (lf 13355786375) (lf 13355786375)) (node (lf 10478164980977407000588) (lf 140204578791611) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 168229171806260) (lf 3522881) (lf 168229171806260) (lf 168229171806260)) (lf 58829174317131)) (node (node (lf 13624270987) (lf 16712081639) (lf 13624270987) (lf 13624270987)) (node (lf 55528894341157) (lf 9408965512754617893054) (lf 55528894341157) (lf 55528894341157)) (node (lf 136901614297257) (lf 3195235) (lf 136901614297257) (lf 136901614297257)) (lf 5302198289)) (node (node (lf 96216999387275) (lf 69826572574799) (lf 96216999387275) (lf 96216999387275)) (node (lf 32438747504683) (lf 3490053) (lf 32438747504683) (lf 32438747504683)) (node (lf 139100905971869) (lf 3473789) (lf 139100905971869) (lf 139100905971869)) (lf 14967038103)) (node (node (lf 47830836387863) (lf 1135041811574325428) (lf 47830836387863) (lf 47830836387863)) (node (lf 91277957943850287122137102) (lf 3473695) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 17248559281) (lf 16846119067))) (node (node (node (lf 22541129293829) (lf 12987084341976450695256) (lf 22541129293829) (lf 22541129293829)) (node (lf 52228882915343) (lf 114852675792889672658288700) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416622741) (lf 3244363) (lf 12416622741) (lf 12416622741)) (lf 129206509461643)) (node (node (lf 42333143965709) (lf 1117024664420122824) (lf 42333143965709) (lf 42333143965709)) (node (lf 1026919682631049348) (lf 70926889525313) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 3959775259) (lf 3441003) (lf 3959775259) (lf 3959775259)) (lf 12396716473472877395984)) (node (node (lf 7600842271574581174410) (lf 132507192058031) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 129205167038635) (lf 3457291) (lf 129205167038635) (lf 129205167038635)) (node (lf 34638576082975) (lf 1409068) (lf 34638576082975) (lf 34638576082975)) (lf 48933972287513)) (node (node (lf 963870386419851398) (lf 140204444672231) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1450033) (lf 3457321) (lf 1450033) (lf 1450033)) (lf 125907840344261) (lf 68725718556701)))) (node (node (node (node (lf 1409392645) (lf 139103053652125) (lf 1409392645) (lf 1409392645)) (node (lf 7969822186296669536392) (lf 113643749955258445950812216) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 62126769446929) (lf 3162419) (lf 62126769446929) (lf 62126769446929)) (lf 12027736550504451858438)) (node (node (lf 110510650499205) (lf 7315693637) (lf 110510650499205) (lf 110510650499205)) (node (lf 10671562897) (lf 69827243728959) (lf 10671562897) (lf 10671562897)) (node (lf 16577405111) (lf 3424599) (lf 16577405111) (lf 16577405111)) (lf 6375989323)) (node (node (lf 112710479126669) (lf 16846250155) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005338427527) (lf 141304224686305) (lf 127005338427527) (lf 127005338427527)) (node (lf 68723570860077) (lf 3309941) (lf 68723570860077) (lf 68723570860077)) (lf 14832836821)) (node (node (lf 792713258540826760) (lf 7584194609) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 90673421238059478307651596) (lf 3326229) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 105015642808479) (lf 136904298930377))) (node (node (node (lf 1006706695) (lf 69825364418591) (lf 1006706695) (lf 1006706695)) (node (lf 981886983818403978) (lf 69827243630683) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 132503030833297) (lf 3473723) (lf 132503030833297) (lf 132503030833297)) (lf 5973286921)) (node (node (lf 1812045835) (lf 7986798631) (lf 1812045835) (lf 1812045835)) (node (lf 864778000343957648) (lf 141304358887615) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 35737953542169) (lf 3211615) (lf 35737953542169) (lf 35737953542169)) (lf 131406606491791)) (node (node (lf 43431850270727) (lf 68726792429613) (lf 43431850270727) (lf 43431850270727)) (node (lf 92919941079177) (lf 3252619) (lf 92919941079177) (lf 92919941079177)) (node (lf 139101174472891) (lf 3162491) (lf 139101174472891) (lf 139101174472891)) (lf 6376054855)) (node (node (lf 117108257235077) (lf 68727329169461) (lf 117108257235077) (lf 117108257235077)) (node (lf 61026184060967) (lf 3277083) (lf 61026184060967) (lf 61026184060967)) (lf 11806492703664571351088) (lf 8255135819))) (node (node (node (lf 11208417415) (lf 122609976598687) (lf 11208417415) (lf 11208417415)) (node (lf 14832345243) (lf 1144052309766652090) (lf 14832345243) (lf 14832345243)) (node (lf 12483739828) (lf 3227973) (lf 12483739828) (lf 12483739828)) (lf 12175328519692063703115)) (node (node (lf 7453250302387237781643) (lf 16711999657) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10773348927599102173188) (lf 70927023841377) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 136901614280873) (lf 3342691) (lf 136901614280873) (lf 136901614280873)) (lf 6510190665)) (node (node (lf 113809185431687) (lf 69826438324271) (lf 113809185431687) (lf 113809185431687)) (node (lf 58827831877675) (lf 3383707) (lf 58827831877675) (lf 58827831877675)) (node (lf 9298023808194401632412) (lf 3383707) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9076798002144061472918)) (node (node (lf 30238650327047) (lf 69827109511223) (lf 30238650327047) (lf 30238650327047)) (node (lf 105015240155279) (lf 3195173) (lf 105015240155279) (lf 105015240155279)) (lf 42336097181701) (lf 68725987057755))) (node (node (node (lf 40134925950981) (lf 15101321433) (lf 40134925950981) (lf 40134925950981)) (node (lf 52231030431767) (lf 141304224768189) (lf 52231030431767) (lf 52231030431767)) (node (lf 16443220149) (lf 3391821) (lf 16443220149) (lf 16443220149)) (lf 51132458688525)) (node (node (lf 42334217674757) (lf 1117024664419893416) (lf 42334217674757) (lf 42334217674757)) (node (lf 56628003282983) (lf 70926620958785) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819341499) (lf 3342701) (lf 12819341499) (lf 12819341499)) (lf 745559)) (node (node (lf 9346855575561) (lf 140203773485263) (lf 9346855575561) (lf 9346855575561)) (node (lf 1053944578930204810) (lf 3260685) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 69823216672815) (lf 1671244) (lf 69823216672815) (lf 69823216672815)) (lf 66526963769369)) (node (node (lf 48929945346069) (lf 136905775308983) (lf 48929945346069) (lf 48929945346069)) (node (lf 62125695688749) (lf 3244331) (lf 62125695688749) (lf 62125695688749)) (lf 125907571875973) (lf 105181121517887267174711324))))) (node (node (node (node (node (lf 90119) (lf 121510733389981) (lf 90119) (lf 90119)) (node (lf 48929945329673) (lf 1144050661371723990) (lf 48929945329673) (lf 48929945329673)) (node (lf 62126769446959) (lf 3391789) (lf 62126769446959) (lf 62126769446959)) (lf 1026937276964839556)) (node (node (lf 79791760533807327459983364) (lf 1153045214564942040) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10551960982613777367054) (lf 1153060609606975708) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1499191) (lf 3293521) (lf 1499191) (lf 1499191)) (lf 100344827939107644646129676)) (node (node (lf 81000834017453136196747268) (lf 7315742795) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 56628540203047) (lf 141304359002337) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819325083) (lf 3375473) (lf 12819325083) (lf 12819325083)) (lf 14631485652)) (node (node (lf 3288473613) (lf 131407143362735) (lf 3288473613) (lf 3288473613)) (node (lf 59926403964965) (lf 3375377) (lf 59926403964965) (lf 59926403964965)) (node (lf 106115691405487) (lf 2064508) (lf 106115691405487) (lf 106115691405487)) (lf 123709622509769))) (node (node (node (lf 10000343173) (lf 53332690034719) (lf 10000343173) (lf 10000343173)) (node (lf 32437539397643) (lf 17249018103) (lf 32437539397643) (lf 32437539397643)) (node (lf 106114751783081) (lf 3326259) (lf 106114751783081) (lf 106114751783081)) (lf 127008023060679)) (node (node (lf 110511187435657) (lf 13134604257418382180388) (lf 110511187435657) (lf 110511187435657)) (node (lf 15101075615) (lf 69826975227967) (lf 15101075615) (lf 15101075615)) (node (lf 16577388711) (lf 3277145) (lf 16577388711) (lf 16577388711)) (lf 7449731087)) (node (node (lf 112711552966797) (lf 62129722712109) (lf 112711552966797) (lf 112711552966797)) (node (lf 1384489) (lf 141303956119745) (lf 1384489) (lf 1384489)) (node (lf 35738221912093) (lf 3252619) (lf 35738221912093) (lf 35738221912093)) (lf 16443482325)) (node (node (lf 29138736029701) (lf 17248952497) (lf 29138736029701) (lf 29138736029701)) (node (lf 95119232770189) (lf 3293463) (lf 95119232770189) (lf 95119232770189)) (lf 9371810785588751548590) (lf 9150562459341049888920))) (node (node (node (lf 2617434119) (lf 140202833862875) (lf 2617434119) (lf 2617434119)) (node (lf 51129237069845) (lf 13946306040904549089338) (lf 51129237069845) (lf 51129237069845)) (node (lf 7084346957107568115856) (lf 3211583) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705)) (node (node (lf 2885902347) (lf 1892551) (lf 2885902347) (lf 2885902347)) (node (lf 1351717) (lf 140204578824383) (lf 1351717) (lf 1351717)) (node (lf 35737953443865) (lf 3408225) (lf 35737953443865) (lf 35737953443865)) (lf 1071978770998018190)) (node (node (lf 43432789794827) (lf 1957999) (lf 43432789794827) (lf 43432789794827)) (node (lf 11879653541) (lf 3326211) (lf 11879653541) (lf 11879653541)) (node (lf 106115557138589) (lf 3277179) (lf 106115557138589) (lf 106115557138589)) (lf 103367511432038939215052822)) (node (node (lf 954848893111279748) (lf 139104933028053) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 34637770711055) (lf 3440925) (lf 34637770711055) (lf 34637770711055)) (lf 17248559295) (lf 14832853195))) (node (node (node (lf 13745036271623) (lf 9371954918370892693662) (lf 13745036271623) (lf 13745036271623)) (node (lf 14832607389) (lf 68727732019261) (lf 14832607389) (lf 14832607389)) (node (lf 4094074901) (lf 3227975) (lf 4094074901) (lf 4094074901)) (lf 120410416455883)) (node (node (lf 24740957888523) (lf 16711983305) (lf 24740957888523) (lf 24740957888523)) (node (lf 125906229469349) (lf 70927023743073) (lf 125906229469349) (lf 125906229469349)) (node (lf 9150449853405299277976) (lf 3539301) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7583932433)) (node (node (lf 113811198697611) (lf 69826438094895) (lf 113811198697611) (lf 113811198697611)) (node (lf 10994736874783114616842) (lf 3227913) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 69823350956091) (lf 3539327) (lf 69823350956091) (lf 69823350956091)) (lf 66526426882121)) (node (node (lf 100615582834823) (lf 69826975162423) (lf 100615582834823) (lf 100615582834823)) (node (lf 131403384938639) (lf 3211559) (lf 131403384938639) (lf 131403384938639)) (lf 55531042021381) (lf 53332555767885)))) (node (node (node (node (lf 1138823) (lf 123709890928797) (lf 1138823) (lf 1138823)) (node (lf 10330573028832560988180) (lf 2039929) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 62125695672361) (lf 3522861) (lf 62125695672361) (lf 62125695672361)) (lf 56630687899719)) (node (node (lf 92918464454791) (lf 194620672491620) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819095695) (lf 1139548161054572732) (lf 12819095695) (lf 12819095695)) (node (lf 4228309015) (lf 3277139) (lf 4228309015) (lf 4228309015)) (lf 121509793800333)) (node (node (lf 95118293049483) (lf 8255266891) (lf 95118293049483) (lf 95118293049483)) (node (lf 10847144912193109417990) (lf 141304358969537) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 16845856923) (lf 3482023) (lf 16845856923) (lf 16845856923)) (lf 7852466261)) (node (node (lf 97316511015053) (lf 9372022478413690945710) (lf 97316511015053) (lf 97316511015053)) (node (lf 59926672416805) (lf 3490065) (lf 59926672416805) (lf 59926672416805)) (lf 140200686117047) (lf 119311441666201))) (node (node (node (lf 11074117765) (lf 53332689936415) (lf 11074117765) (lf 11074117765)) (node (lf 50031738740763) (lf 2056315) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607919) (lf 3522869) (lf 132504104607919) (lf 132504104607919)) (lf 127007486173319)) (node (node (lf 7379382255801213173892) (lf 16443547845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953297041) (lf 115457138711704186634747966) (lf 12953297041) (lf 12953297041)) (node (lf 35737953558569) (lf 3391835) (lf 35737953558569) (lf 35737953558569)) (lf 122609439695047)) (node (node (lf 7527046286980976582788) (lf 68727060930661) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 31338833158153) (lf 9482770504547611443392) (lf 31338833158153) (lf 31338833158153)) (node (lf 68723570810925) (lf 3375481) (lf 68723570810925) (lf 68723570810925)) (lf 16443416725)) (node (node (lf 46732801187861) (lf 68727597867093) (lf 46732801187861) (lf 46732801187861)) (node (lf 6936768500368374268044) (lf 3424537) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1581121) (lf 6376104027))) (node (node (node (lf 9597689991) (lf 123710025162911) (lf 9597689991) (lf 9597689991)) (node (lf 33537050976269) (lf 139105067163867) (lf 33537050976269) (lf 33537050976269)) (node (lf 450613) (lf 3440961) (lf 450613) (lf 450613)) (lf 972888033719779464)) (node (node (lf 11476770955) (lf 16040911015) (lf 11476770955) (lf 11476770955)) (node (lf 29139809902597) (lf 9445881521099733975230) (lf 29139809902597) (lf 29139809902597)) (node (lf 106115288719529) (lf 3514795) (lf 106115288719529) (lf 106115288719529)) (lf 5302231057)) (node (node (lf 43433863667727) (lf 69826572574823) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416524425) (lf 3424517) (lf 12416524425) (lf 12416524425)) (node (lf 139101174472861) (lf 3391869) (lf 139101174472861) (lf 139101174472861)) (lf 14564384919)) (node (node (lf 1237015) (lf 1135043461982748884) (lf 1237015) (lf 1237015)) (node (lf 91277957943850287122169894) (lf 3359007) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 17248559293) (lf 16846151899))) (node (node (node (lf 40133852209159) (lf 6510338137) (lf 40133852209159) (lf 40133852209159)) (node (lf 34636696870935) (lf 68726792364093) (lf 34636696870935) (lf 34636696870935)) (node (lf 93091568025198314593222676) (lf 3424585) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 120410282221707)) (node (node (lf 24740152582149) (lf 16712081577) (lf 24740152582149) (lf 24740152582149)) (node (lf 125905692565637) (lf 70926889590881) (lf 125905692565637) (lf 125905692565637)) (node (lf 8254890043) (lf 3539303) (lf 8254890043) (lf 8254890043)) (lf 7584096273)) (node (node (lf 113811198828687) (lf 132507192090799) (lf 113811198828687) (lf 113811198828687)) (node (lf 96218878664843) (lf 3358987) (lf 96218878664843) (lf 96218878664843)) (node (lf 35738356146207) (lf 1277980) (lf 35738356146207) (lf 35738356146207)) (lf 66526963769429)) (node (node (lf 118209782145159) (lf 13798732086666477617206) (lf 118209782145159) (lf 118209782145159)) (node (lf 8781505959783715651726) (lf 3375401) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 11953940565910847266820) (lf 53332555702301)))) (node (node (node (node (lf 1409359877) (lf 139103053717709) (lf 1409359877) (lf 1409359877)) (node (lf 12416393367) (lf 66528305946681) (lf 12416393367) (lf 12416393367)) (node (lf 35737416572945) (lf 3457327) (lf 35737416572945) (lf 35737416572945)) (lf 12027736550504854519879)) (node (node (lf 110512261111943) (lf 15705358564) (lf 110512261111943) (lf 110512261111943)) (node (lf 10671595665) (lf 70927023595583) (lf 10671595665) (lf 10671595665)) (node (lf 93696104730989123407757334) (lf 3424597) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 120960038027404)) (node (node (lf 95117487743109) (lf 16040943819) (lf 95117487743109) (lf 95117487743109)) (node (lf 100616656707719) (lf 141304224751857) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738222026781) (lf 3195253) (lf 35738222026781) (lf 35738222026781)) (lf 7852433477)) (node (node (lf 9731940489) (lf 8657969263) (lf 9731940489) (lf 9731940489)) (node (lf 90671650296583557193433100) (lf 3227925) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 105015911243935) (lf 123709622493337))) (node (node (node (lf 13221798021) (lf 69825364451359) (lf 13221798021) (lf 13221798021)) (node (lf 10404369013426501148682) (lf 68727732002907) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 132503030833321) (lf 3359035) (lf 132503030833321) (lf 132503030833321)) (lf 1646665)) (node (node (lf 7379454317793767399556) (lf 7986864231) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15100747921) (lf 115457101795695841518534718) (lf 15100747921) (lf 15100747921)) (node (lf 66524279136297) (lf 3277149) (lf 66524279136297) (lf 66524279136297)) (lf 122609439694991)) (node (node (lf 43431850270731) (lf 68727060930605) (lf 43431850270731) (lf 43431850270731)) (node (lf 10920724715757726105608) (lf 3195139) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 95509714816837451367415836) (lf 3473785) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 5973401671)) (node (node (lf 10182981059645553156100) (lf 66528305913909) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 846771849111306380) (lf 3162395) (lf 846771849111306380) (lf 846771849111306380)) (lf 11806492703664705601592) (lf 6376087627))) (node (node (node (lf 10134610055) (lf 140202699612367) (lf 10134610055) (lf 10134610055)) (node (lf 10478164998020038606868) (lf 140204578660539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1499317) (lf 3547567) (lf 1499317) (lf 1499317)) (lf 43435877294091)) (node (node (lf 11476885643) (lf 16175128777) (lf 11476885643) (lf 11476885643)) (node (lf 55528357404677) (lf 2105473) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115288703145) (lf 3228003) (lf 106115288703145) (lf 106115288703145)) (lf 7584096335)) (node (node (lf 113809185431691) (lf 69826572574767) (lf 113809185431691) (lf 113809185431691)) (node (lf 25841543503883) (lf 3514795) (lf 25841543503883) (lf 25841543503883)) (node (lf 139100905906333) (lf 3506557) (lf 139100905906333) (lf 139100905906333)) (lf 16577650887)) (node (node (lf 30238247673863) (lf 2023543) (lf 30238247673863) (lf 30238247673863)) (node (lf 91277957943849737030778894) (lf 3490079) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 9445602264933595545776) (lf 9224371956933029609626))) (node (node (node (lf 40133315338245) (lf 141302345490653) (lf 40133315338245) (lf 40133315338245)) (node (lf 52231030431771) (lf 114852675792889672121417788) (lf 52231030431771) (lf 52231030431771)) (node (lf 16443187381) (lf 3260747) (lf 16443187381) (lf 16443187381)) (lf 1053962173263995018)) (node (node (lf 42334217707533) (lf 1117024664420122792) (lf 42334217707533) (lf 42334217707533)) (node (lf 1368103) (lf 70926889394241) (lf 1368103) (lf 1368103)) (node (lf 8254873643) (lf 3457387) (lf 8254873643) (lf 8254873643)) (lf 12396716473472743178256)) (node (node (lf 7600842271574581174406) (lf 140203907735759) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 129204227498123) (lf 3490059) (lf 129204227498123) (lf 129204227498123)) (node (lf 69823216705583) (lf 1425454) (lf 69823216705583) (lf 69823216705583)) (lf 66526426865689)) (node (node (lf 1253401) (lf 140204444672215) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 3506473) (lf 26941189365801) (lf 26941189365801)) (lf 112713432342661) (lf 68725718491165)))) (node (node (node (node (lf 2483134469) (lf 9298167940976811344028) (lf 2483134469) (lf 2483134469)) (node (lf 1269787) (lf 13872496543863466033208) (lf 1269787) (lf 1269787)) (node (lf 97318524526761) (lf 3195187) (lf 97318524526761) (lf 97318524526761)) (lf 12027736550504854511622)) (node (node (lf 92919001325701) (lf 7315693605) (lf 92919001325701) (lf 92919001325701)) (node (lf 12953313433) (lf 69827243663455) (lf 12953313433) (lf 12953313433)) (node (lf 12819292327) (lf 3473751) (lf 12819292327) (lf 12819292327)) (lf 6375989319)) (node (node (lf 112711552868493) (lf 15772246187) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531660455) (lf 141304224686273) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 68723570860061) (lf 3342709) (lf 68723570860061) (lf 68723570860061)) (lf 14564368581)) (node (node (lf 1220629) (lf 8657969201) (lf 1220629) (lf 1220629)) (node (lf 90673421238057828838834188) (lf 3162391) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 140200551833775) (lf 123709622395033))) (node (node (node (lf 1543577607) (lf 69825364353055) (lf 1543577607) (lf 1543577607)) (node (lf 981886983952621706) (lf 69827243499579) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106114751733905) (lf 3506491) (lf 106114751733905) (lf 106114751733905)) (lf 12101460469257547055112)) (node (node (lf 2885787659) (lf 6912794663) (lf 2885787659) (lf 2885787659)) (node (lf 1008893188419813520) (lf 141304358756543) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 66524816023605) (lf 3244383) (lf 66524816023605) (lf 66524816023605)) (lf 1071978770998051014)) (node (node (lf 25840603766799) (lf 59930162339885) (lf 25840603766799) (lf 25840603766799)) (node (lf 11342766245) (lf 3260675) (lf 11342766245) (lf 11342766245)) (node (lf 103916399599773) (lf 3187075) (lf 103916399599773) (lf 103916399599773)) (lf 7986733143)) (node (node (lf 99516339626117) (lf 64328208916533) (lf 99516339626117) (lf 99516339626117)) (node (lf 25841409253391) (lf 3293467) (lf 25841409253391) (lf 25841409253391)) (lf 12953575613) (lf 6107521051))) (node (node (node (lf 13355901063) (lf 140202699579551) (lf 13355901063) (lf 13355901063)) (node (lf 10537312397) (lf 2072701) (lf 10537312397) (lf 10537312397)) (node (lf 1482805) (lf 3260741) (lf 1482805) (lf 1482805)) (lf 12175256455500821782538)) (node (node (lf 1155085) (lf 15503794345) (lf 1155085) (lf 1155085)) (node (lf 10773348927599370608644) (lf 70927023841345) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 106115288604825) (lf 3375461) (lf 106115288604825) (lf 106115288604825)) (lf 7583932489)) (node (node (lf 96217938927759) (lf 61030076637231) (lf 96217938927759) (lf 96217938927759)) (node (lf 32438747488267) (lf 3457287) (lf 32438747488267) (lf 32438747488267)) (node (lf 9298023808193998979228) (lf 3408255) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1777753)) (node (node (lf 47830836371463) (lf 66528440279127) (lf 47830836371463) (lf 47830836371463)) (node (lf 131404458762415) (lf 3227941) (lf 131404458762415) (lf 131404458762415)) (lf 46734143692805) (lf 53332555816989))) (node (node (node (lf 22541666230281) (lf 17248821471) (lf 22541666230281) (lf 22541666230281)) (node (lf 10551816850382935736334) (lf 139105067245789) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12148056213) (lf 3359055) (lf 12148056213) (lf 12148056213)) (lf 59928551710733)) (node (node (lf 42334217805837) (lf 1117024664285675688) (lf 42334217805837) (lf 42334217805837)) (node (lf 30239321546759) (lf 70926084087873) (lf 30239321546759) (lf 30239321546759)) (node (lf 12685107371) (lf 3211631) (lf 12685107371) (lf 12685107371)) (lf 185823505596500)) (node (node (lf 26939175854093) (lf 140203773485231) (lf 26939175854093) (lf 26939175854093)) (node (lf 1053944579064422538) (lf 3293453) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 69823216672799) (lf 1687630) (lf 69823216672799) (lf 69823216672799)) (lf 66526426767385)) (node (node (lf 31337759301641) (lf 140204310323415) (lf 31337759301641) (lf 31337759301641)) (node (lf 35737416622121) (lf 3260715) (lf 35737416622121) (lf 35737416622121)) (lf 125908377247941) (lf 123709890977997))))) (node (node (node (node (node (lf 141837671120900) (lf 139103053766813) (lf 141837671120900) (lf 141837671120900)) (node (lf 48932092846101) (lf 1144050661371723958) (lf 48932092846101) (lf 48932092846101)) (node (lf 62125695688721) (lf 3440941) (lf 62125695688721) (lf 62125695688721)) (lf 1630279)) (node (node (lf 79791760605864921497911300) (lf 843877) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10671546511) (lf 1153060609606975676) (lf 10671546511) (lf 10671546511)) (node (lf 4228325431) (lf 3162451) (lf 4228325431) (lf 4228325431)) (lf 121509793849541)) (node (node (lf 86321394720907) (lf 7315742763) (lf 86321394720907) (lf 86321394720907)) (node (lf 56628003266567) (lf 141304359002305) (lf 56628003266567) (lf 56628003266567)) (node (lf 16845889723) (lf 3408241) (lf 16845889723) (lf 16845889723)) (lf 1744981)) (node (node (lf 10035244958226898321416) (lf 140203773255855) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 33538124898317) (lf 3408145) (lf 33538124898317) (lf 33538124898317)) (node (lf 140200686117051) (lf 2080894) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930391))) (node (node (node (lf 11074084997) (lf 69825498701911) (lf 11074084997) (lf 11074084997)) (node (lf 50029725442059) (lf 17249018073) (lf 50029725442059) (lf 50029725442059)) (node (lf 97318524493969) (lf 3391797) (lf 97318524493969) (lf 97318524493969)) (lf 118210990497927)) (node (node (lf 110512261177481) (lf 2007269) (lf 110512261177481) (lf 110512261177481)) (node (lf 10537345169) (lf 69826975096895) (lf 10537345169) (lf 10537345169)) (node (lf 16577388695) (lf 3293529) (lf 16577388695) (lf 16577388695)) (lf 61029271330891)) (node (node (lf 6346382602072256233604) (lf 68726792478797) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 31338833174565) (lf 141303419248833) (lf 31338833174565) (lf 31338833174565)) (node (lf 68723839311917) (lf 3277175) (lf 68723839311917) (lf 68723839311917)) (lf 14832803989)) (node (node (lf 46732801155093) (lf 140753663541424) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915460059277) (lf 3326231) (lf 103915460059277) (lf 103915460059277)) (lf 9371810785588751548574) (lf 9150593986187843141784))) (node (node (node (lf 4764917767) (lf 123710025195679) (lf 4764917767) (lf 4764917767)) (node (lf 33537051025421) (lf 140204713140459) (lf 33537051025421) (lf 33537051025421)) (node (lf 8855301943827497320616) (lf 3350935) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 13490512009)) (node (node (lf 80396297311661228071944203) (lf 1892519) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 29140078370853) (lf 140204578693311) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524816023593) (lf 3440993) (lf 66524816023593) (lf 66524816023593)) (lf 5302231113)) (node (node (lf 25840603750407) (lf 69826572574827) (lf 25840603750407) (lf 25840603750407)) (node (lf 12416524453) (lf 3350935) (lf 12416524453) (lf 12416524453)) (node (lf 139101174472885) (lf 3309947) (lf 139101174472885) (lf 139101174472885)) (lf 14967054551)) (node (node (lf 954862087519273109) (lf 139104933028021) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 61027123585063) (lf 3473693) (lf 61027123585063) (lf 61027123585063)) (lf 141300197728441) (lf 16846135515))) (node (node (node (lf 22541129293831) (lf 9371950412022486253726) (lf 22541129293831) (lf 22541129293831)) (node (lf 8117414155484147122316) (lf 68727731888189) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3557072917) (lf 3260743) (lf 3557072917) (lf 3557072917)) (lf 129206509478091)) (node (node (lf 42333143932939) (lf 16711983273) (lf 42333143932939) (lf 42333143932939)) (node (lf 125905424130181) (lf 70927023743041) (lf 125905424130181) (lf 125905424130181)) (node (lf 1531963) (lf 3359079) (lf 1531963) (lf 1531963)) (lf 7584096329)) (node (node (lf 96217938911367) (lf 110621361578709332567834702) (lf 96217938911367) (lf 96217938911367)) (node (lf 10994736881380184383498) (lf 3260681) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 35738356211759) (lf 3244417) (lf 35738356211759) (lf 35738356211759)) (lf 48934106505241)) (node (node (lf 118207768879239) (lf 69826975031351) (lf 118207768879239) (lf 118207768879239)) (node (lf 7010555477762724118670) (lf 3260711) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 11953940565911115726917) (lf 68725987057749)))) (node (node (node (node (lf 9262121092) (lf 139103322218701) (lf 9262121092) (lf 9262121092)) (node (lf 10330573028832560988168) (lf 66528440393817) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737416605713) (lf 3359023) (lf 35737416605713) (lf 35737416605713)) (lf 47833655336967)) (node (node (lf 110510650499207) (lf 1892581) (lf 110510650499207) (lf 110510650499207)) (node (lf 14966841503) (lf 1153060609204125884) (lf 14966841503) (lf 14966841503)) (node (lf 3691307031) (lf 3293523) (lf 3691307031) (lf 3691307031)) (lf 120960038027460)) (node (node (lf 112710479093899) (lf 8255266859) (lf 112710479093899) (lf 112710479093899)) (node (lf 100617059377319) (lf 141304358904033) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227824150619963546) (lf 3506545) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 5973385237)) (node (node (lf 9731956873) (lf 1974385) (lf 9731956873) (lf 9731956873)) (node (lf 33538124849165) (lf 3522833) (lf 33538124849165) (lf 33538124849165)) (lf 106115691307167) (lf 136903762043033))) (node (node (node (lf 13221601413) (lf 69825498701855) (lf 13221601413) (lf 13221601413)) (node (lf 10404224882845128286218) (lf 69827377979499) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 132503030849681) (lf 3359031) (lf 132503030849681) (lf 132503030849681)) (lf 127008023044231)) (node (node (lf 7379454313395251101828) (lf 16443547813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15100780689) (lf 115457138711704186634616894) (lf 15100780689) (lf 15100780689)) (node (lf 35737953558553) (lf 3539291) (lf 35737953558553) (lf 35737953558553)) (lf 131405532717255)) (node (node (lf 1171471) (lf 62129722662989) (lf 1171471) (lf 1171471)) (node (lf 89462576903014139050622984) (lf 9482761497348356702400) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 68723570810909) (lf 3408249) (lf 68723570810909) (lf 68723570810909)) (lf 9003002018649834291348)) (node (node (lf 10182836931263069331460) (lf 68727597867061) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 846773498580123812) (lf 3473689) (lf 846773498580123812) (lf 846773498580123812)) (lf 35738356228145) (lf 6241869899))) (node (node (node (lf 10134560903) (lf 140202833862863) (lf 10134560903) (lf 10134560903)) (node (lf 51129237020685) (lf 139105067163835) (lf 51129237020685) (lf 51129237020685)) (node (lf 483381) (lf 3473729) (lf 483381) (lf 483381)) (lf 1663051)) (node (node (lf 13624254603) (lf 16577781927) (lf 13624254603) (lf 13624254603)) (node (lf 55528894308389) (lf 9445881521099197104318) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115288719513) (lf 3539297) (lf 106115288719513) (lf 106115288719513)) (lf 6510207049)) (node (node (lf 81605370723237347941498886) (lf 62129856897103) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 103915996946589) (lf 3416479) (lf 103915996946589) (lf 103915996946589)) (lf 14967038151)) (node (node (lf 17044108140551) (lf 1135043461982748852) (lf 17044108140551) (lf 17044108140551)) (node (lf 91277957880799342247591950) (lf 3408159) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 12953526449) (lf 16846119115))) (node (node (node (lf 40134925950983) (lf 6510321753) (lf 40134925950983) (lf 40134925950983)) (node (lf 52228882915351) (lf 114852675792889672658419804) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685090997) (lf 3162443) (lf 12685090997) (lf 12685090997)) (lf 129206375243915)) (node (node (lf 42332338626565) (lf 16174882985) (lf 42332338626565) (lf 42332338626565)) (node (lf 1026915284316102788) (lf 70926889590849) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4228341803) (lf 3359083) (lf 4228341803) (lf 4228341803)) (lf 12396716463577138528272)) (node (node (lf 6420178585566483398790) (lf 140203907735783) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 129204361732267) (lf 3391755) (lf 129204361732267) (lf 129204361732267)) (node (lf 69823350956079) (lf 1294366) (lf 69823350956079) (lf 69823350956079)) (lf 53332287332377)) (node (node (lf 819742003801809030) (lf 13798705064517816729654) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 8781505959783715618958) (lf 3408169) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 11953940565911115702276) (lf 68725987057693)))) (node (node (node (node (lf 2483101701) (lf 121510330736797) (lf 2483101701) (lf 2483101701)) (node (lf 10268876937) (lf 13872528070710259515480) (lf 10268876937) (lf 10268876937)) (node (lf 62126769446953) (lf 3506479) (lf 62126769446953) (lf 62126769446953)) (lf 12027664488512367419398)) (node (node (lf 84122371432581) (lf 1876069) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953313437) (lf 69827243729007) (lf 12953313437) (lf 12953313437)) (node (lf 12819308727) (lf 3490133) (lf 12819308727) (lf 12819308727)) (lf 120960037978252)) (node (node (lf 112709673787525) (lf 16040943787) (lf 112709673787525) (lf 112709673787525)) (node (lf 127004935774343) (lf 141304224751841) (lf 127004935774343) (lf 127004935774343)) (node (lf 68723839311931) (lf 3228021) (lf 68723839311931) (lf 68723839311931)) (lf 7852433429)) (node (node (lf 11879456909) (lf 7584210993) (lf 11879456909) (lf 11879456909)) (node (lf 90673421238059478307651620) (lf 3277077) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 140200551866543) (lf 136903762026697))) (node (node (node (lf 7231862348606289805445) (lf 69825364418639) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 981871590655615114) (lf 68727732002875) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106114751766673) (lf 3391803) (lf 106114751766673) (lf 106114751766673)) (lf 4899528713)) (node (node (lf 1138699) (lf 7449927719) (lf 1138699) (lf 1138699)) (node (lf 15101075609) (lf 141304358985951) (lf 15101075609) (lf 15101075609)) (node (lf 66524279136281) (lf 3342685) (lf 66524279136281) (lf 66524279136281)) (lf 131405532717199)) (node (node (lf 17043571204103) (lf 62129722466349) (lf 17043571204103) (lf 17043571204103)) (node (lf 10920724719606218145800) (lf 3219847) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 106115557187757) (lf 3506553) (lf 106115557187757) (lf 106115557187757)) (lf 7986683991)) (node (node (lf 117108525703317) (lf 68727329300565) (lf 117108525703317) (lf 117108525703317)) (node (lf 846773498580074636) (lf 3195163) (lf 846773498580074636) (lf 846773498580074636)) (lf 11806492703664705601584) (lf 8255168603))) (node (node (node (lf 11208351879) (lf 122610245034143) (lf 11208351879) (lf 11208351879)) (node (lf 10478164998020038606860) (lf 1144052860663316666) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1532085) (lf 3178821) (lf 1532085) (lf 1532085)) (lf 58829979623499)) (node (node (lf 13624369291) (lf 16175128745) (lf 13624369291) (lf 13624369291)) (node (lf 55528894275589) (lf 70927023841401) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115288703129) (lf 3260771) (lf 106115288703129) (lf 106115288703129)) (lf 6510206993)) (node (node (lf 87420906365063) (lf 62129856700463) (lf 87420906365063) (lf 87420906365063)) (node (lf 58827026571307) (lf 3547567) (lf 58827026571307) (lf 58827026571307)) (node (lf 7084401006900703232156) (lf 3539325) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14430036119)) (node (node (lf 47830433718279) (lf 69827109511271) (lf 47830433718279) (lf 47830433718279)) (node (lf 105015240155307) (lf 3522847) (lf 105015240155307) (lf 105015240155307)) (lf 1613893) (lf 1810525))) (node (node (node (lf 22541666164741) (lf 15101321437) (lf 22541666164741) (lf 22541666164741)) (node (lf 34636696838159) (lf 114852565098911132447113276) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058213) (lf 3293515) (lf 12685058213) (lf 12685058213)) (lf 1053962173398212746)) (node (node (lf 24740957888517) (lf 1080990369708572840) (lf 24740957888517) (lf 24740957888517)) (node (lf 30239724216359) (lf 70926621089889) (lf 30239724216359) (lf 30239724216359)) (node (lf 8254873627) (lf 3178861) (lf 8254873627) (lf 8254873627)) (lf 712789)) (node (node (lf 7600842271574514024582) (lf 140203907735727) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 129205167055019) (lf 3178765) (lf 129205167055019) (lf 129205167055019)) (node (lf 69823216705567) (lf 1572928) (lf 69823216705567) (lf 69823216705567)) (lf 66526963769417)) (node (node (lf 13745439023113) (lf 140204444672183) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622125) (lf 3522857) (lf 35737416622125) (lf 35737416622125)) (lf 125908377215173) (lf 105181121531399715726983244)))) (node (node (node (node (lf 2483200005) (lf 1826911) (lf 2483200005) (lf 2483200005)) (node (lf 17044376608779) (lf 13872528070710259286072) (lf 17044376608779) (lf 17044376608779)) (node (lf 106114751783085) (lf 3227955) (lf 106114751783085) (lf 106114751783085)) (lf 118211393167559)) (node (node (lf 110511187370117) (lf 7852564549) (lf 110511187370117) (lf 110511187370117)) (node (lf 15100797081) (lf 69827243663423) (lf 15100797081) (lf 15100797081)) (node (lf 12819292311) (lf 3539287) (lf 12819292311) (lf 12819292311)) (lf 7449731143)) (node (node (lf 95118293049477) (lf 1126030764498567338) (lf 95118293049477) (lf 95118293049477)) (node (lf 1035923583082487942) (lf 141304224555201) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 35738221977645) (lf 3162487) (lf 35738221977645) (lf 35738221977645)) (lf 16443449557)) (node (node (lf 15944596496389) (lf 13577380161132323242032) (lf 15944596496389) (lf 15944596496389)) (node (lf 90673421238059478307602444) (lf 3211543) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 140200551833759) (lf 136904298930329))) (node (node (node (lf 2617319431) (lf 105785658228184424664186958) (lf 2617319431) (lf 2617319431)) (node (lf 1286173) (lf 13946306041455445885018) (lf 1286173) (lf 1286173)) (node (lf 132504104607913) (lf 3522875) (lf 132504104607913) (lf 132504104607913)) (lf 13490512069)) (node (node (lf 1812062219) (lf 13208400242012120989734) (lf 1812062219) (lf 1812062219)) (node (lf 1008911880251736216) (lf 140204578889951) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 31339638497305) (lf 3293535) (lf 31339638497305) (lf 31339638497305)) (lf 999912930287337614)) (node (node (lf 43432789811215) (lf 68726792233005) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653543) (lf 3285391) (lf 11879653543) (lf 11879653543)) (node (lf 139100906021037) (lf 3195259) (lf 139100906021037) (lf 139100906021037)) (lf 6376054807)) (node (node (lf 117108525670533) (lf 13724918087123332661300) (lf 117108525670533) (lf 117108525670533)) (node (lf 61026049810471) (lf 3326235) (lf 61026049810471) (lf 61026049810471)) (lf 141300197744829) (lf 8255135771))) (node (node (node (lf 13356032135) (lf 140202699514015) (lf 13356032135) (lf 13356032135)) (node (lf 12684861589) (lf 68727732084845) (lf 12684861589) (lf 12684861589)) (node (lf 4094107701) (lf 3293509) (lf 4094107701) (lf 4094107701)) (lf 12175328513094859710474)) (node (node (lf 15944059559947) (lf 16712081637) (lf 15944059559947) (lf 15944059559947)) (node (lf 99517413531813) (lf 70927023808625) (lf 99517413531813) (lf 99517413531813)) (node (lf 136902151184553) (lf 3391845) (lf 136902151184553) (lf 136902151184553)) (lf 5167980561)) (node (node (lf 113810124972175) (lf 69826438291535) (lf 113810124972175) (lf 113810124972175)) (node (lf 58827831894059) (lf 3490055) (lf 58827831894059) (lf 58827831894059)) (node (lf 1564735) (lf 3441023) (lf 1564735) (lf 1564735)) (lf 53332287348809)) (node (node (lf 47832447049751) (lf 66528440279095) (lf 47832447049751) (lf 47832447049751)) (node (lf 96218744414351) (lf 3260709) (lf 96218744414351) (lf 96218744414351)) (lf 55530236715013) (lf 68725718605901))) (node (node (node (lf 40133852274697) (lf 15101305049) (lf 40133852274697) (lf 40133852274697)) (node (lf 10551960965571011592206) (lf 139105067245757) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16443154597) (lf 3178833) (lf 16443154597) (lf 16443154597)) (lf 7315628109)) (node (node (lf 80999653353768227677749252) (lf 1925227) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 56628540153895) (lf 116061638510497148122693696) (lf 56628540153895) (lf 56628540153895)) (node (lf 12685107355) (lf 3260783) (lf 12685107355) (lf 12685107355)) (lf 1761493)) (node (node (lf 1140973581) (lf 131407411798191) (lf 1140973581) (lf 1140973581)) (node (lf 1417261) (lf 3211535) (lf 1417261) (lf 1417261)) (node (lf 69823216607263) (lf 1835104) (lf 69823216607263) (lf 69823216607263)) (lf 103972048137830297584173128)) (node (node (lf 48929945346057) (lf 140204310323383) (lf 48929945346057) (lf 48929945346057)) (node (lf 26941189333009) (lf 3309867) (lf 26941189333009) (lf 26941189333009)) (lf 117111747289221) (lf 139103322218715))))))
set_option maxRecDepth 524288 in
private def p700175 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21cc57289950daa26646c38deb1afa35d421589870b22066c1f680dd06a20e6a6f5c35302860f34003832905f62d046dc8b43126224946f4ccd91119379e4a2882f105a09e46c38d7d130e35d46f2c35307a1378e3f78dad1b36321c6f0cd3d1a25373e15c8d7f0a3236f42218dcf105e20b46c38d7d1bbf25d44d34dcf84420a0c47088d5112a269c4b6896b1aea05346be4dcd8ac610242d8439d8a322e741ce88ed1b0237346bb8dcf057235a403f8ddd91e235e26edc84f110937663fe87049b9f373c6bf4dd790e637564178d869b9f23c43738d78873b14641108269007a07d411f8d83073a05e4078807100fe0aec15e82511af22f045e18bc717922d6c5a58b5116aa2f346078d2f181235546e78dd391de36026e7c3250826373c6e984251aea04f42b98353132e0f426e9c41300c6374c5758adf1b0a361c4cc84e7099a0e7c1cd82c506a60d3c6ba830f0b22116c2a385d49ba7104c43483251ba60e541cd8937126a24c44928d7b1b0a0b6c46e88e9101e2f645108a1f112a2ccc4d48cd1150a223452389d71b0d374e209835906b613bc0038b31166a2d045998b3716862f646898cbb19b2288450f8dd105b622341cf89d703021b6449a828313821be441f4dd1913222841cf4dcf95aa2c4c58f8d871b0a24d45198a7113560e7c1cd82db06b22f846d4c00716862d021cecd83064a146411084e706fe00f40318d691b5236046e68d77057235fc57b8dc917822f0c5e38bc916b62d2c5a88b55179a303c6628d2f1812355421e839d1b9e21cc6e5882f04f609e44128d751b0e0fec1a98b0707a236144c98a79135626b46d08a1e9b9f146411087ef1b5a36146438c89160e2ccc59b8d8716c22dfc2bb882f05061b9c36a80870006004c00b814f07f60d4c1ca4dcd8ac610442d8439d9b060c9428c822104d208fc4348af7057e37245e08bc3178e2d6c5a58b51179a30d46628d2f18120e7400b8a2111420b6c5ed8b3716c628fe3738086873b35a428c822100c60e742b983fb06a636e427c8395126a249406e801301ca066c003812f16720a0c59d882f104a350c51f439d9b062bdc6b483250a320884273837f00c635d46e58dad190e32245998b3716c22dfc6e686e70daa021c0018013029e0a0c277839d13360e526e6c81f105e20b46c38d7d0b22261c0b083ef15a21b14189830f0eaa28226e5c8730dc21b5440f882f1af635f46c3898702c216440cd86c307da042c333837a9b730fec6dc4dc984a2095400980e51b5a001c6e3cc8d1b8b340459e4dc393aa13565648d86899b133426a845a9b83353c6624dbd84422b546de82b91aee158c2da4dbd95aa09a411f8d7f1b7a0afa6d4c4410a3208846d48d77057235fc6d98ad51b7b2c4458e8d871b0a20bc3f78dbd10e536fe4b68d749b7b09546ddccc51b6b353c5e14db3934e23bc47188d71af222544b586cf1af936a62b18da90b6a35d456a8ae3134e36c64bb8d8687031464108820d173a0884273837f007a018c0fa823f1892312c6268c4f16b62d2c5a78b51179a30d46ac8bc317e234c4685825104aa037400980e501fa03c43eb80071af635a45988b3d16662cfc5b08c8d1b5a35fc15c8d770ac60e0437e87070fe61c446c28db1010635c46da8695123224546d98d83070636042208b1b134d36d6273837f1b6936e61a9839689a7136c269845a9b6b35dc34a8db50e0a36e46c083831b062c5c6d9878714b6212c4424db988822c6c0cd89a70d6e36326dac6350e061f3c3e58db31b061e944428ad5144136c66b482b91aee0844106803d1af2021c1928db51b6e36c46c788949b6f19ac34a4db58e0a368c34b85f31aee36c444a8695123236cc6c188f514422c6c57188851096361a6d9cb17150a2a2c4e385569b63235446c8d811b060e0e57c8a20870303c46b480fd1af6004c0728007166a2cdc5f28b7f0fae037428c822100c61eac3d687b1050613e4097838107060d4c1c5819b1aea053c213842f1ae236040418d791b460cc4186894f11762ad44cf8d8715aa22144258daf8e0a36962f886969b471e143c88704973b00f46b781e3173a2e7c5998b3717b22cd460e8c8908a614646d18007002601e40388d791ad20a8c6bf8da518962d2c5e182591b5b1f743f486fc9b4b0a846bb82a31afe36ac6d28d809b572bf420885ba9b47146400180e5044a0d641288bc3178e2d2c5a88c4b198a34bc6048da31b0236ac6bb82a11ad201f420983950736227416d4dab88220e541cd85bb113a2bf416d8d7f00fa369e1518d689b4702dc28c84e706fe369c041807f1ae235a422082a3054235fc6bb8da31b0e36a46ba815d12ee16841f688ed06f6246c6c18afb143e27545658ad31606207c6c287ef10e536a62b083f70b61369e28c8d791b4b23ac4778d831ae201f46b482a3054235fc6bb840915f616ea6d1c56515d216d24cbc993132e0e6a6d0c8b509261d0c37e8c89191a2cdc59f8d2119ae27c44a3888c9b3f132c5d68bf11a6208345108a1f039a1d0c03086fd05ea321c1988b33058e0b2c68989c09b3b1e6c3cf8d791ad6020c1084d9b8e2227026ccc10906da0ec26cbc6670d293656396848113a1364e2fa86bd1b2319a40074d8f8be61a5a6c6c0d30ced0f661da83b707b20df26c5c6bd0d8a034c33a4d898daa35f40af86c48917288450b848b13e1) (q (ReplayFast.packedGroup 6 0xc240418d790c1625f4523831291b30b2c19488bf1119182e47288d911290c4e6c389911b090c266ba8ad502f235c41848427010e182c1cf839b05b60d4444b898307d20c4c44a8a4713232b3c5658a2310ee2a124c1c97d13062252305c931124a264444688bf0c0e182c6ebcd7d109e261c6e9c1610d8937360018017073e0e544928368956b00f46e489991b0a14945e18c0504b209443eb826b04da09bc10f8223000e1bf400b807900ee1fc43888d791ae223bc6c084110b620e7c1ca8c49189a24c4492836916b62d3c44686611486303c63e8d591a6225441e988bb117a2ad43558a1d1b0e35f46c18b051b7b213c3cd8884933314944cc8b4b178609643f987e30df9266662589991b0236f41f983f7081235d46b88dcd0b6a15c46c38b0f1b4137365778dcb91da360a6dec5bb15de36b66c18cef91d623b41c0499988222bcc2dd439d9b92018c15c8d6900fa01c403f8007043e0e7456a8b25164e2c7c6c18d811b0a104c49a85311332094263dc9ab14410e7615c8d69016e35e46b888ef1b021b941ce8d7a961b0e6c4cacbc7121b3434604439d9ad2104c6b8837f047e23a447888dd1b0622541ce86fd0f56368c5868d85101e243444286ff0be21a5c326868f024e1ab44ca4b0d926a14c457587e304b226665e18bc716962d446978c0914420e7c4d582da873b0dfc11f8707121a361449a85310fe62bac4d68a7914420e746a6490d9ad2203c4cc8885121a1c1442486d91af92436335890d1b6d266640786491b4619ac3474995801218ca486c68f005e049a1cecd4f1a5d030e01e845318422cfc59e8dc9173a09a40e6806303ea08fc43482bd057e030c135826d04de087c1118007003201e403b8d791ae2374c6b88d7908a626641ce45918b2235d21eacd4f18f50e766b8843d1af2308459f8b3d000e00446118b43191e1bf46d68c1f1676350c60e8b3718c62f944398cc3198a331c5ad8b4b169e303c63e8d59178631ec6498d3104b21c6428885311b0a0e745838d87132a290c445894712062434487830b0c361a141ea86ab1af635d46be81610336042c0078623062201821cecd791b0a26a46ac8c231686323c37e839d132a28b4543499d82c2066a4cacc21167e335c60e8b371a422ac4557894d128e27bc4d8888c873b36144d48d87181e35c460e8b371a4223c46c18a1f13e222ec45a839d0b2235d41fd83d2873b10f42ea84cd14962a1a061c45318462d0c6478dad007a308459f8b3d1b92335c60f8b3b18e6307459b8d2118c631145f28c1b16662d841bf806304a62f045e18bc716b62d2c5a88b6d179a303c6738cef198a30241ce8d81161a030c03c80771af235c44ce827b04f226646e58d7507f636f44ca499d90e6266657b899591e2360a2c0c6230d89030e0bc803d1b92018c0038dcd10e62b945788af7133a1b9c37086d5133226546c289ed1af2185c0438d7b1afa030c6ba835502860f3c19483988187361c05b85ad077210ac0b08591130e16041f683ef03360a0c1a882f5022e030c1cc839b117e003c16585110c46223436089110d1628b45454dcd816e0dfc01e881f105e20b413d82791b0e35f46e68af11b0a375c6ba842b02c216444c383ed159e292c523837a9baf0fec1aa83d10796252c4a88991111a0c2c16583989b9b2094416817906fe018c37386e1010e10346e58d7506aa0f44063894b0cb5372e4168d7d105e361c40f842b02c216444c38dcb07da142c5674dc9802603940034dbd905a35f44178d87103e2f045e18b5b1696303c6978a1f13aa27c445d88b507a635d42c88db3930e2b42586cdad007a2b54439882f04de20946c386fd160e2c346c28d83126a14c44d68dc914f225065e48ccd1aa90e76221839d15aa2c446eb439d934e0e746bc80831b6635c21cec8c111c223ac44a8d8312d2361c4178ae110e50e066b880831af109de108820d173a07d428c8381073a35c4041807d1af235a413b83f3081a0fd46c08d751b7a269c4b9896d06b3238444a427780fa35a428c8dcd1aee0ae46bf803d044237245e18b4b198a2f1c5a88c0917822d6c5b6807700c60d642bb84ef04ee15cc13d8d871aea10ac4a0887315aa373c6be898702c2066c06e839b1332379e4d38d809b9f1b546dccd811b4325dc4d34d9f91aa22524a0c2b91afe1fb43ee87ef1b5a321c6458c8d16662cec59f8cf718e62cf400380e5018e0e6c1ca8905113a196c36a894086b3020c6bc807d1ad214646e68d77057235fc01e82211b922f0c5a58cc517922d546aa8bc716a230246978bc116b630d46078bcd16da2f145a7807700c607d46e78d811b722b542e98359050621cc09786e10daa1f743f487ef033635ec6be8d850216045c58c800f1b06188c6cf435995aa146411084e706fe20bc4168279104a361c1ac8b07161a372c6c28d831aea24d453c8a1f06a60f444d689ab1b4136e628c8221007a07346f5881f105e20b413c8de71b0e35f46dc835106a635d421581610b220fb26dcc4f9145a2b3c2c88d7507960f4419489931b710d6628c87ed1b5a322c6468b3b167e31cc59e800701ca0d6406384f9121a196a6f5c5190442139c0318283025e37ac3eb87ed0fde36b46bd8d85191a2cfc59e8007016e0d640a1814509f235d46be8a2d08562a2c0cd8547022e116c0078623063201826f5c12f00c6) (ReplayFast.packedGroup 6 0x36ce1f987d70f561efc5398d4d1696312c2da855f0ae215b46c38d751c7a35ec40b870513ea36cc5848d81082e373e4788d709b67373c6be88591b653b3e103876f1d9e06d46a68b9116962ccc6258c1b0b6a13c42b484529dbb35fc1208d6d1ad20a9c6b582ad1aee0a546b787d71d96361440c881b100e35ec38286e10d921b6c6c08d7d1af2187c76a8ed90b7631445aa8ccb10e63b6e40f882f1b0e2c0c4ba86c50326269a76cc4c91daf23ac6c14ed59af61b846c08ed38ef607ec4368cef99de360a765c2410176006c76585bb18962d2c6a68ed30ec63b3c226844f08d629e4539868312061efc71f8101148a2ddc69dcd3d1a753b4e2dd8c5116aa332c12080bb003621cc41282751d9208cc7088bb50d063b465998b7702013b262288ec89d9f1dbc3bd81b517222e645998b43190e346c74f8ecd8f7e385a765c4af0976081c7618ec989ee13c42db8c4b18a22d2c5aa8d4d199629cc43988291d8138d623284eb1c693b1e7608a209bbb37746b84df79bee182a762cc1b08a53b0e2298e359836307c5998b3b17222ee471a40ff848202ec00d85230a4e145c07f8b7716f22ccc59d8bb5172a38d671a81b49d8311ac38b81b517222ccc60d8c8708a608b437e4ebf89ee29ca75ecb971d7737140034eb998a20a145eacb5517a93ade42c89750d793ad64708d9e9d672bd4387886d03622e445998b311836321c00386fd0f7e08b453989af08a63ac62b481db05093abe37e8b911a7a321a189c97312da0c4a740ce810b7616dc37c822d08c6121c0d88ead88a62e4469e8c1a9d571c3c0d88b93166e328c37487829d5325cc4b688949d0316ec2db846309e23a02753c0a91ae13a9620d84151b023a8e4768d709ce723ac6bc422f8b7616dc25784bb09e239cc1174ea195ea1dbc10385bb18962d2c6a68ea1089e11ac1178a7317721efc59d8c8b1d3d3a860da8b9117322ccc5a18bb51a3608bc27b8e169d3f1d8c3b786fc9d3b394c2db4e9b839a083a74cc6fd036a3a5e3df846b14e53a5647586e91af13a4e0da84f70e2e29ca748ccc91d1f34345c54e8d8dc635ea729ce5317153a2e5ab8c529d1313c42294e8780d60be41078e85866e2ebc741cd0d17e53a061198e0f035d39fe5998c870df9388e4b78e229cfb25a444a4e7b87a2330c73ccd5b181d39d673a85b49cef02640074e7598a6390c5394e7388a639c65dc8d25183d38462da8e6318962d2c6a68a751c2229e26e0cdc110e539be5bc8b3b172a2ddc5998bb5045e08c422786f9036938f66778e3c9cdb34346854cef99de23ac4768d791ae21de42628873041e39346634e6b905e20b46c38d7d12ea2b3a734cd7d12ea3602733c54f0a7a116a732c46b14f1398e231846b0b6a387453c4e619612360a708c7bf1c21397e13781f903f616d472ec87318a2396e6668cca9cb313dc3df82329caf16dc72acd0b1ca734346274e51841e393e6268e4d9a662eb2725c84b159a2b444898a589c931e4c4fd4e479a220cdc722cb5717ed390e5ab8d5693f727ec7164e419ab6356271fca330f7e08cc5dc8b3b183e322c22981a70df938f63708d809c7702946bc4e399a9e353271bcb7716f22ccc59d8bb5172a06bc0d8844f1c6b1be41194e33813635e2718cd0b1a1a3322717cacd1b0d37066e08d4c9c5b28ac39288a713a538ae3a387049c53025c0074e278d9235f2712ca211b05388e4b48e2191be225270fcaaf156222d44f74e1d9a9a353c6254e1b892e116a70cc0a31ae1385e5398a75113226fa70acb3f16f5384e2b88ab1155e25344f74e118e2e08cc0da8e0f976a34f45c84e0d94562304705c8a71129382657985290b6d126e24d84971599138622b845909c1381e3828e03101a36142948d6c9bd725144a98deb07d92b1e4e289c713861c1422d8983109627d42ce8ad08b2f165c5634e05909637ba6fdca491bf5380e40587ff0e09380642589f5159937f64e18dfd130627d45654dff909e261c5674dfd938a270c38289831bf7211456745418aa6150422d4df991ce37dc46d88949bef25f45238aca8f271e1c3c94df595922b445258ac78b3a116a561cac715860fba6f9c19f0346371e0038dc70df937c646286309bdf27d43ad4ded8dca1b2c6b48deb82c235f23c9c7930e09160636e86cb1af235f442789870b013736290851508a537260ac8153001d33a60978161050620f46be4b9d88a6307460f8b3716762f945fd8b9d079a0f44185827911762aca5cec3671116243c1858ab104f20f4a55ac35d02860f421cec07d00fe0e72511c8ef1af10e0647188e10701266603c8077073b35e4184c8ef1ae109de46086950d2e2454454889481870844106803d03ea08fc5ce826904ee114c60d8c1f1842308c5998b3b167e2d0c5ec8bfb18e6350c59e8cd7191e37240618d7f073a35dc15d85251332361455a8b4b18960c246c08b1b1446361c2b885b10b6a10245718c099b9635c2511c9911ae210244f6c5b10ada35d42178da09323110446b89a712d20c4e4718894861308441068b9d04ee114c60f8b3b17f631cc6a18c21167e2cf466b8c231686323c0618d7f007a306c5998bd9183a2cdc5f2839d1aee07d411f826905762ad45a58ce9189637244cc8d850a4a34845b084110b6216ec2af85710ada09b456a8af91b0e35d41288d8313da2f1c5a88c091b9a))) (q (ReplayFast.packedGroup 6 0x7d416182691cde35fc0d885ad01fe05e40d781f5058609a46bf82410176006c1178c4b189a31445a58b4f16aa35345d68ccb052621cc0c186d70f7208c45da8bb717722ccc59b8b3b172232ec59c8c8b000e36cc74c88410e2e29cc71f84af03aa083a6d9c6f70e7e06d46d0c463041d0a4e3bd8ea0835f03fc1498185035d347e5da8c1b04663a5c2294cef89ee3b045394cb592ee165c1f44b7b86de2b0e47188d711290a4e120801b017638dc07f8d7f0363149c3718104835f09046b68d6b052635bc00d80bb1c6e03fc6bf8e8118922d6c5e68ac30dc605fc08281b1105e06ba0d8ce8118a22d546658c4916b62f3456186e918962d2c6a6887303621ce47598eaa835f3a046258b4b1a9a209413a886d1d9208cc5da8bbd16662d0c5c88d47035e11ac7318a73125229120d8c873050a1c3c27881b117222e4c5998b37176a328c11986fb1d661e0a561c7e70f663b3c58481b10dfa001c5c88829026e07745998285176a13c411940ff9afe09046b680bb043a006c0ce80dd1ad20a9c15682951ad635dc6b780ff04ce2b0c56a8afd15f62ba46c08d831b0e389c4b78da102022ddc5998b31000e073c4f6c511132235c4262806b041e2eb45a78c4d13d92c263d98713166236cc59c4ac3848235b40ce80dd043a03fc1338d69052a35bc1568d77054e35ac6bf80bb00362c2456186810e261ecc08087fb16f6340465a4ac3848235b40ce80dd043a03fc1338d7f1ad20a9c6b582ad1aee0a546b78b091b0a15542888ac31d4636047638e271b0e20bc4398ccb16aa31446774ac3848235b40ce80dd043a03fc1338d7f1ad20a9c6b582ad1aee0a546b78b091b0a150424285530a2202ec00d8e5f1b021b8436a86e7020235f46bc8b7716f22ccc59d8b31176a306c6438d1f172a001c0e78ac31bee31246268c5116b62d3c5aa8c0f175a34c46658873103e20941398275105208cc76084f31baa373c1078a21007e360c1e589f7160235d44c38df49b9f13242628dcf1b05384e33286949bef16ec2db84bb1d112b0e0e786e71af21b546be8d6d0a8212142a985110ec61dbc3bd8207040a21b474f8ead036a360c3df8c49189a119c5ad8b4f179a35645f88ac31c26361a561c9f716022b0c142855f0ada37dc6ba4ac3825e051c0218d75065e165c4c38d71159637d4213830f1585397e1208d6d033a037410e80ff04ce35fc6b482a71ad60ab46bb82951ade14447688d87105e15c472f85b718a22d546658e7d10e53b461208d6d161236142a084850aaa35cc2a985111ad202ec00d8b03132235c426285bb1892312c6268c5116b62d2c5a78b55181e30145d68d311996389c439881f105a09bc412827304ea20a46be820f1d8225d4035800716622ce45998b3b16ee2ee408082330d0613cc1cb832914420f2c6c18d7513ee37d2756c5bb0b6e12ec2788ead03693b3e3d98713190e322c6d9cb3316762e445dc8db29d97165c4bb83ee99df35cc2088d811d8e361c41785711cbe16d42648cee9d8f2c0c4b74e278ef21dec6e9ced71af12c2600d82411ad214446e98ecb01ba3a8c6c08ed307e635b47678b091b06389c416826f04ea20a46be85b5189a2d3c5d68d31041e018c0cd81611aea0fdc6b98e67090a3b1a713cdd31d96006c1208d6901ba3a8c6c08ed31d9e2c246c183f31c4d3b3e7518ebf9b0213242628c089d47105c36a8d711d9e35f273ec77b19dd39d62b88e3f1ce9374e12080bb00361f9c3f587b302022ddc5bc8b3316762ed45ca8db38466113c0da40ff848235b46b482ad1aee35fc07f8afd15ea2bec6c08d851b06206c6bd8da18db639ca4b7c3f3132235c41fe8da11ae92066041820e900f131475145af92de39f207fc2411ada1f5c6b482951ade0ab46bb82a71ad635fc05d801b01ba16bc275846501fe38d46c284531032206c403856903a212bc6bd87050dc21b2436d8ed51b0235f46bc861f1db621cc6618cc719962d6c5a78b55179a2eb46288285041e16e4097806307e6066a2d7cd7f048235b46b482a71ad60ab46bb82951ade09943eb8edd0b5e361440c881b100e35ec38286e10d921b6c76a8d811afa35e476c861f1d7e21cc6658b5518a216d42b8856d1b0e35d442c89751ba516be1f987d7048202ec00d8db30b5e2c246c18ebf1c4f21cc6638e27169e11ac6988a209d7f0fcc6b480dd105a09bc13a8d7d0b6a31345a78bad041e018c0cd816102aa056c6ba800f07ee0ff471ecd731ae20b841db4e279ad202ec06e8cc719962d3c5aa8bad18a216d4278826d0ad215b4229820f1aea306c0318b3303362ddc0b08e2702012c261f98d690482006c06e8ebf10e638f46628ccb08d62d2c5aa8d4d18a229e42da899b0ae215b46c08d871aea2c246d04ebf87e620b413782751dce35f42da8d71189a0ff45a78d75175a05841078063033538f605d887319962d5462885b509e209b42b48453183638f476845af803602ec1208d691b660fcc3eb8d6d01ba132425784bb03f213142d78d831ae23b9c4398cc3198a2d6c5a58bcd1a9a0a14097819b014e35e436d8d7b0202205c4028b770e0a2ccc3988c1b1d823afc2294ee7905a35f47678ee591da3602767c3f3080a1b9c6ba8d7902c2029c0cd4db38fae35b43bc877b040e07ec4368d791b063b3c227846b1b663a7c771c2331dc3322c76fcd251771) (q (ReplayFast.packedGroup 6 0x1940fb8205000e0a145988b390f722ccc59d8b91177208cc22781b51db31c5c5104ed18b6e31345a78d31175a3b421cec0dd0036090407f8d771d023a3474a8d6f0a2235b413287f91b0a15042aa8d73081e03d46bd839d1b023b5637586d91b7b35e46de8d7c972b05ec752439d8b6e31345a78d31175a121434a8697172a360c1ce8ed09da717cc52489d115093b462648ea51d2f3a847608e6b14412e565ca880711092e5642588451d2d201e3c9879b0cca39bc6bc47f981fe21a412080bb100e1c4c3d98b9509e208cc5da8b3319621fe2659cd37176333345d84b959d2a35bc74080bb003609044038b09000e04dc74680650e261ecc76786fd0a2235dc07f88691d4212ec0da8b95167632cc3fcc6810ff13a860e985b5189231345ad8b4f179a2eb41428733041d201e52e8e8d1aee03fc75084ab099213146c18d71100e1bfc3c389f51456239c23d89d29d432a442888e951ade3a046bb82411ada02ec00d8ed109e215a42b68ec31aea11742358ead1a9a2d2c62585bb07e6106c20784151b0235cc6b88ea11ccd3b461208d6d04ca144474a8d6f1d1a3a046bb80ff0176006c2da8c4918962d6c5a58bcd1a9a0a4c2da8c4d169e2eb47648ea584d604fc752820e9d9316d46268b4f175a312c5a58d4d18922d6c5e682311cd71d747358eb9903e2212118c20f04de08c2149c2410176006c032817b03ee001c1428b3116721ee45998b3b17222ee414982329d4b35f43ae8dda900f2a442888e951ade3a046bb82410176006c40384f10ad23b0c231846b1d5a35345a58c4b1d4a16ea759c8ed08363602756ca7314f21efc4818a450466351c5deccc117793aae21189a6900f09046b682651d0203fc06e88071af61a5434b8e970f9619944428d7d0f363a8e3698d789d2f1c143c985f1110a35e44278e6f8da635f2731c4af09763b0c27b8cbb05261bdc5cd8e17168e3472403c5111d0235dc1208d6d0176006c07a8d731cce12144038d811266106c73185b71cde3b0a403c2411ada3a0407a8d731cce27dc2888e8d1aee201c2da8c4b1696353474b4ea1861e2dec65a4e9781fe1b346be8975109e2b24516868314e93a5607f8241053235b2749c39d1b013a3607f82411ada3a261558d6a9d0303fc1208e7d9ada0abc6b44e118b6a38446298e43197538b63c989f51c5a2b3470dc46f09f6386a73ac5b518962d2c6a68cbb0d063842566c84b159a14047254e6f989613dc5a58d4d14e938b6716847b1455121e2b88e6b189231345ad8b4f179a2eb4142848703f23b0473a4e6b840e07ec75c85b4845f31240d7cd5b179903fe1208d6d01ba35fc07f822f035d397e69089ee9c7f08cc77086fc9c6f35c41878d74835f03fc0d78d7f1b0a2bc46c08aed1d2a360a71ac2f90795389659c80069bef2c2400341af81fe35fc1208d6d01ba08bc0d74dd58b0e163422d4dcf9ae20b7c1db4db391d638926d0c979134d33be4818a44997711446774231890e08c45998b91052632ec231846b041e29cc0e787bf1a3f001c11985399dbe2ce20d7c2411ada06bc6bb82971ade0aa46b580ff02f235fc05d821d0036067406e8d1f0a72144427584651c6a099c22981d10dc61bb40c186e90dae35ec6c08d791afa205c40287050c3e23ac6c1877b096e083c5d68b4f198e21cc40f882f104a361c1198b1112ea3adc5dc89a70d8a19a459d842d02de367e59c8039000d25c64b589711129347e6b6821d033a1f5c13385c90b9a1bb437486d7190f36046bc8d7d0a8b269c4b5897106b114e612081af1aee03fc6bf80bb003603740c1817f1d1a1b5c6be86e91af21bb46c08d851ada0a5c6b782a91ad605e410e819d190e2ccc5c88d1f1b3e207c41788251052361c58889751b4208cc5dc8b3b1672322c00386fd00721c1c0d38cbb090a36cc29c854508b536866b682971ade20bc6c38975162220a440f821d1a3e36140ce844f08a2139c14981b51d8235343838b4b1a5e368413388050e0a187c75b8667134e29642e18e6a9b3f35b414b8d6f055235ac10e819d10e6330c6628cc716b62d2c5a78bcd1a9a2eb41498d9f04ce205c40287050e62121c65d8ec1034e29cc74c87bf1dc52efe5a38bbe890f074424382849b3f33145a58d4d0526331c5a78bad1ada0a5c6b782a91ad617242e685390a8a116c2428cbb08c611ac1078a7303a638fc6ef8d86990f1b5c6be86e91af21bb46c08d6d052e35bc0bc821d033a2cc45da8c87000e00e46cf881f105e2094414886d1b0e1bf41198b1112ea1c1c38b84f714e635345a58d2f1b4236ce13388050e0a187c75b86c50cd205bc21689a69b432c442de8ad111d6275450b8d829b3f35b414b8d6f055235ac5988007039e347c4398cc3198a331c5ad8b4b169e2f346a68bad050a08c4243c487041d347e6b682a91ad61dec76b4cbb88a606d460f86f916762ee41194293889e3a4a118cb311a3e001c27881cf026e0a120d7c0ff1afe09046b680dd035e3614117c6e30dda1ba436b8d7b1b0235e46be881b1b2e1a5c2f98d9e835f03fc0c281ae83af349464541b1899216d20d7c5ad01fe05e40d781f5058609a46bf82411ada02ec10e801b033a03740d887d70fce1ecc7678b0904ce1bf41188e9f000e14440eb8bb500ca08bc5998c4d17222d3c0da8bad1b4106c600d80bb048216b407f8179035e) (ReplayFast.packedGroup 6 0x3fc740839d1b061fe406e888104ce14445878d81083616ec6268b4f175a05ec6258b4b1a9a2a4414c8d6f1d1a02ec00d82931d421c4c65d8e111d5a24d47608d73090a399a0bdc2411ada03fc14c8d6f1d1a35dc740817d073a360c3fc8ad50176006c09b826b02f609c4003820f16121da440347f989923a22231ce671ae50e760be8ad51d0235dc07f8869048235b405d821d0036067406e8a0d162e2c845858d851b02361c20d82ab053222046b58d6f04ce15c428885b71892312c626829316b62d2c5a78bcd1ab235345d6839d1c863a843758713090e32ec11887b904661c3c3bf8bb51a7a32821cec17d15aa35dc1208d6d033a037410e80ff1102099c2888e811642360420d8b0b1b0e0a646b785710b6e0aac6b58b171b0a283405d801b08c62e520bece811aee03fc1208d6d043a067406e839d02fa099c40988111b0a2bbc5798d831b0235ec2a9c6df1ce505f63fc82411ada03fc06e8d77073a0a646b78e8d1d0202ec00d851104ca2ccc6c18aef15c62be46c28d871b0215542a0855302fa35cc242840f01ea35ec59d84f104da15b47618d7508ce25dc4d384291ae201f419c8bf316a22ebc6d74b3b8d2e35dc6b9840f1b0e360c2d88c49189a2d6c5a78bcd175a2cec1428daf103e01fc4428d790f223b4c6d14b3b83f6073c13781d3000e3b0459a8b371a4231345a78d3118922d6c63e86950c9e1a5c4548a1d13e222cc45a88b9112a1aac6de4b33848235b406e80ff1aee0e741328e81167636142aa8d7301ea35ec6fc8b331b01398e6cb8e2191a6388259dc0ff1aee3a041208d6d01ba0e741328add1b0e2bcc6c08b3b1bf235ea72cc50109f62b2a6fcc8eb11a6237c6bc88950da636f66cb8d7c96771b3436f8dbc82fb05ec138817d0b6231445d88ea48ff303740ce821d048235b407f8d77073a3a3426484c51b0635c459d826710261fe46c24b3b84823a346bb84c51ae213246c1839d01fe3a047728d6d04ca13246c18b3395ce3b546c347f995e63b921cece8d1d0235dc07f82411ada02ec10e801b033a037474a8d6f073a099c3eb8801102620346c287050e621fe46fb8b3309e215c42b48ec11d86148c2dd8e1d1d592cce6bb8e8101fe09046b6819d01ba08741ce82671bee006c05d8e8d1d2a35bc3eb88131b0a200440687050ff21cc44038b3b166616e26fbc3f30836100c20a83138626360259dce8d1d2a35bc1208d6d033a037410e839d04ce1f5c07f88131b0a200440687050e62006c05d8d771d021fe44088e751af50c4e4d38d75062635c2599c4eb08ca3b0c0e88c49189a2d6c5a78bcd175a0a143dc8233176a2ee45998b3b17222ce40da80070e1e3696032820e900f3a046bb82410176006c09b826b02f605f400385b916622cf46258c4d16662cfc5a58b4f172232346a68bad041e1c3c0da85231d311fe639884c9095e12ec2628d831d8635c428b84f1197635345a58c4b1bf10e7674a8d6f1d1a3a046bb80ff048235b400d80dd0a2209941ce8d870ae2201c6c184c90b6a31246258c4d16b62d2c5a78bcd1a9a2eb46d287f91b0a15542a08d73090a03d46bd8df700fe07dc6bc8285103e20f44428d7d1c26368a6fbc571099216d46268b4f1a623a5a3fcce811d1a3a546b782411ada09944038d831aee13241ce8d870ae214442da8c4b169635346268b4f175a1fe46d2c51101fe09046b680bb0036037409b826b027e05ec003820f1afa2cc459e8b090eba1da43ba877d16662cfc6bc8b91191a3a6437e88851b0a1eac42485550e0a35cc07a8da51af5201e6bb8e951ade0e746c38571048235b413285111d1a3a0407f80bb0036283440385b5189231345ad8b4f179a35645d68e431bee36142a084851cb201fc0fb8d79050a1e6c75c4e598ae216d46268b4f175a31245ad8d591d4239ac10781cf04de001c59a8b39166e2cec6908bb91cb2387a6fbce811d1a3a546b7839d1b0e35dc2b88a0d100e14442da8c4916b635646268b4f175a390c1208d6d04ca1fe607f80bb00361fe4149cc4b169635346248b5b179a090405d801b00ca37dc14947f99d423b24389c7130f661fe2721c2410176006c09b826b02f609cc003820f16622cd459c870f16662cdc59d8b911a422ee40da844d089e08cc37d87bf1c3d201e5068d771d2a35bc1ce8d870ae209046b682650a223a3474080ff0176006c06e84af097607e472185551ae6103c07a85b71af631245ad8bcd1ab2398c142881f110a201c34a4e639d8613dc09b8273000e2abc5588b31166a22d45998b37172234840da86f713dd390e6bb8e8d098a35c45068e951ade0e746c385710a223a0412080bb003636142318b951bf33acc2db4b95895e12ec761822d03f215c46248c4b16b62d2c5e68d4d050a398c41d87130ff33b3c37e44639d0235dc12080bb003604dc0be80070b6e2c246298e431cc50e761208d6d04ca144474a8d6f1d1a3a046bb80ff0176006c06e87f91b0a15542a08d73090a103c07a8d7b073a157c278826d0ada3b0c6ba846308d6119c2dd8c4d169e2eb45f88d31172a360c6d78205144136be107875d0efa22146bc884b108a36ba5cac9f71bf235c403e8338873b3a041208d6d0ff236142aa8d731aee103c2a0848504ca144474a8d6f1d1a03fc05d801b0b6e31246268b5b169e2f345d68d31073a360c2648b951da2)))) (q (q (ReplayFast.packedGroup 6 0x1c2638d75166a2cf419c8337166e2cfc17b8b9f18420784229876513b211a450d4f0f9ad2037475581869d0315c46fb870115162a3c39489c9138a25c46c189a70d82131c5718423123216e46ba8675189e04f434b8b5101ba2e2c0c34da58052008c787472d8a522b742db42af8016003405740ad855e35a405681251af61cb476d45959aea1654740472d815a1cb43808da304ba36925c7cb57171d3c761f586c106de19d278dc6cd1af53c6676d8d7a8b37166c6ba4e6f8aaa2a3a0dbc43511c6235c44a8917076102ce21a89a6815b02b40db80a1016635e2050c0a1012a003a059c2af1ad202cc7374f1787d635d278ac43506920ec2059c1b701661bfc77c843511c60d2446b88ef134222541d8891d0d82014c6f84ef9886a238c4b889a684bf2c9c5908d770992360a0e0c6bf0d8a245433a41bf8efa2b8c1088e4f0b7106de05982af1ad202b478a81b7037e070405a800f00a6238446a82f1112a3be44b886c1123a097c1da4ef98e561a5c77c8d7a9e2b0abc789872d0e5e192c78a43f187e235d278ac2af055602d2789c7011b461e5405a40b3853202ca788c2f513aa12a2787c6971e1b1b7c6bd40b38e5a02b4026800f0052009439787950e02368c157888302e202cc0b784351b4102b615782ab015914e629c80069d9f349459c4e8d83a2073c6e24beb935629e2056c00d00162fac0564da58c961cba5f5c8ef015517de2fb864112e21b02396c2ab0e5925ce59f8ece91db36942d9472d8e5a0abc47688eb01691cb64b9872d0e023a3421a843b1e1a02ac00688a71e062fac7874f0d92e61cb4380800b004e3c34787c267076a0a64284823c816b02d400480b29d1b25cc39687011d1a3c364538bea9e17078c784c6fd173e3c066a08c889cd7223473580069d1b099c7468f009e0f2b8c2da8da59b4a3bf2782c83d053235ba780c267053208f428483b292e7008c08681250232003c6bd8d6912e63b6c029804d114e235444a8917123a1b0477cc6cd1af925ce011810d001e013402889731df235d24b9c42307d625cc4b68e0a9df33be46b58023023235a406e80631e0235c405a83ff114e23ac46a8d83112a132c7818beb075e10e44d282991aee35bc09e856d030e2e2c5a88c4f0b722b8c5778d871b0a291c5454f0388fe0bc2780c349086a229c47683af17d711ec2aa89ce968f2d1c5f54eff983a35045cf4efd95622acc5178a311df727644eb8de09df3008c086800f023235a40928d7b01263b6a77bc56d05051f7e51887df0f813bd62298367183e3bce6928bfa9de3108c6c04eef861a114c5f28d4118393bb6011800e813b024404e800e8ca719443298de18dfa22346f08c8c9dd7214c5674ee9959e361a773cadd0a5216ea772c3b71ae53b8e6b9891b075d3b8649f852d073d3b7e17b857b07a53b761a9857507a114de29b854308b53b6e36f8d789da735bc1528d769da3380c52389fd11293b3e66b888c99ab33544464ec990a235f226bc4d708b5390e46b88e31c853b0e40a88030e093b06417857105053af6049809f001d2e665a18b989d7318740038c631a822cd2759c9c70aa22a3a755c13d027e35f46ba89791d55309661286fd168e3242757cc2108a53ab66be8d918d2e1a540148d9096672ccc6c34ea595a2361a6e2cdc508a53a866c08e111af12676213899c9d33057c0cd424182a2090274bc97f1ae93a565ab8bd6968b001c5a38b449d1b03541d949819302361a744cb3718c53a062cd845a9cef114c4468c211bc3340466b4c1b9bc2306a2aec55d181d33fe59f8cfe9ceb029c6bc4dc5800e37146104e7387da35d2565cacb1b0d39ae5a08cc119b1399e46383209b7b36f46bd4e599cb2361a6e5cdcb1ae936c62b8856d1b61390e6cb88949c53365c3054e239a6631b2708c8ef11d635c42638d82861f10741f783ed061e0dac22d4713800e1c4c62b4bb59ae213245da4db19b6235d24fac9f51b0d37e64158ab29bbf1ba45114dcb91ae238c44a843512da0dbc1f4833d076136be01382f09b4b39046244cbb9d7a06ca650c6670d2531f62298b4718492fce219823106920dd41d84bb59b9636025cacc5117aa0a025bbc7470ea6086a59dc70f0ec22c22599ce23134d2c2675781b29407356c63e48f18876377a403c1030ff3001c5bb87139a7a2cc22aecd5b1891156e2ae84570ab518be1b78d74890f06d44468b911a7a3342149c8f1052635e21cec6bf1af90a4e47686e71b0109b60458e288483055c0074231811a39da07fce411985006e1208d6d01fe0ac400d41ed92aa267a0bec79309a227ea0bdcdd514022b3200dc0ff048235b410e819d01ba3a040be888310fa2204133801b1b0a15542a08b1b1ae6360407a8d7b0d2e1a5436c86eb1afa365c33486651af217d42f985f1001e225438281ed0c5e280c3ad401b848235b40ce80dd043a05f407f888104ce144414c8d6f1d1a35dc740839d1b061fe456a80bb003609b46c385710b6a0a4c6248c4b189a2d6c5a58b4f179a35345d6817b1d421c4c2438cbb04621ee43ba8e3e84db09046b6819d01ba08740be80ff1102099c28882991ade3a346bb8e81073a360c3fc8ad50176006c5488b0f1b02106c2dd8c4b189a2d2c5a78d4d175a201c278826d0ad23b0c2358ead16121c4c00387691b49201e0be8ad51aee067410e82411ada) (q (ReplayFast.packedGroup 6 0x36142948b0f1b0e2b543838063015207046ba8979055e3644004803900a2014c1f583ef0d821b141b5836f0abe207c43c88510b4e35bc22a84850ab216d46248c4b189a313c5ad8b4b169e2d445e68d5917862fc45c583ad01ba04743448d69082a3cbc19c8337139e225c4538efd0e5e22dc51148ef966e23ba4e7c895139e22cc3978a23861a06745f28251166e0884477cb35183a001c1668452875b1a5c1db85fd05e10abe0e08d7512f202a405180af0e0235ec477800f00460eb46b482af1db523be02880531e390abe01383b111aa23841b788948383028c0578b271aee2c846c1809d1ae2131c0568d6d163636142948b0f1b0e2b5438083fd0ade16cc6278b5117160abc6bd83ad1ad203cc6bd8063030e1b7c09e8d791ade214432381c0875b1c0437f887d0382014c007809b1be10abe0578b271aee2c846c1809d1ae2131c56a83fd015a35b458d8d850a522c3c6c3856f0b6631345a78bf1077202a405180631b22014c15780dd023a2c9c6bb8b211b0635c42638ad507fa2c6c6c28529161e361c2b785b3189e2d445c580631ad2061c09e8e74855f365c19c82c507620edc27e837c8153269405740a3815e2c9c6bb8b211b0602746b884c7015a35b458d8d850a522c3c6c38ad50e02018c7408d7b014635d41fe856f0b66313c5a88b8b055e04bc0aa80a91ad10abe057809d001a002c1d68647055e0ad405843ad934221f436240a981e6061a051c00d0016108c4bc816506da0fb41f5849d0642223c44988d11b161b0442880cf0b4e115c27d82f1075902760568d6d015e1c1c4778d7d014635a45118d6b015202746bc8e811e19288e38380ad1ada02bc5938d7711de35f40518d69086a2c3c6c38b211b06018c5118d7b1d0202846bc877d1b2200e4028804d00a63c54796855f0ade35d44bc83ee9e5b097c58d8d85164e35dc2948ad50b6a31345a78bad0422083c0cf825f164e35dc58d8d850a522b542da8c4f16a22e2c6248b5b179a037479680071cea3cbe10f8131030e0a0c201881f1aea25e43624f2d81ba097c5938d77163636142948ad50b6a312c5a58bc30e0e2cf459f8c8d1cea074c37e8f2b8fc63ca611182569ceb35bc42889a10d8936467768d90944739d451145398a7208d273ac707015a35b405788ef1afa028c3efc6df1ad1028e5938d77163636142948b0f1b0e2c846c18ad500c6028c11880a71ad602dc7408d7904be35ec3be87f5054635bc2b885b51892312c6268b5b16962d3c6558bc31a9a2eb4108820f0342067c0e981d1039e001c59e8b3f1842323422986fd044228cc41a87df04ae19f453a48ef91de35ec36686c71cea35a25f9c23102122fcc5614f278b6a312c5a58d4d14ea29e44d58f07106e3c865178a311bc139c62298e71046923be4778d791e2a04747904f2586de0faa78acac30d2a247478a4ed395de3b4a791c56f15613bce37e8f0117c906de37e83671de6322a057c0af11de35e40598ef91afa0d240db81951e431b4c6b44a898dfa323468081cf167a001a53fc6c71af91aee08e869686b32a246c240af86b21aec7898d69015e35f46b8888514fe3a8a78fcaef098e16ea53fcd691afa1c0437f89a707e610e42118d771aea29fc0a08d8710ce15bc14f8d6b098a018c475864b1b062b8c2dc8c4f16a22e2c0c386cd01ba3c6e34b8d7a94ff269c21c8d691afa02b44298a7e86b31aec78980af0e021bfc1ac8d77056e0a9405a888510ce398e47085ae86b31aec6b480af1afa398c6b7829f016a0d642f88f1a86b335f44608359122a1a3c78d4e639ad216b46be80ad04d229fe15d89c98d9a1b4c6bd8d790be2024c04f86970d1e033c00746bb815e35c40568d6d05720a8c15a8199032a35dc6b584c50d76002c01480270d2e35ec4d389c91b0a14a453f49c98e020edc1d888c10a7e245c44a837d139225dc52d8a8494ff35bc6d889451afa1c1c53f8891112e0edc1d88e2109fa360c1be89771b0e20f47834da587de35d235dc2b5057235dc1518d6f032a066405786bb1af92cc6598800694ff35f438086ff0b5e219c4428da30d8e35e22aec55d07a11aee4d388c10d760ecc1db89171156225235dc6bb076211dc45582f08d7714444608db1128a35c46b584c50e0e1c0427e8917112a388444b88a711c2360c058800d06fa25dc6c38a5b107a2a147838d84815f02bc15a8199032a269c4b8896b12f2238445583b1076e13f410b837c8bef009423c81c2842f002c00680b0815f02b4789888510a2213c73182170bee013435d86b514fe35a46bc8da5015d29fe0268701013e238432588d5001e1cbc44a80c901a23c0c48f83b514fe140452b4e63816a0aec21c85448bef3c4c15b82171aee398c049809f001e17dc3398eb49e331cb4787ce53030d17de2fb872f1e1e191c3604f0f914e25c2740c1110cd21a52731cf13110a35a40fa8d71015a35b46bc82af1d02144478c8e630752269c4b886b311521a3a731cdf7109e361c0318d910072398c6c184c715c616ec6248c4d189e2d6c5a78b51179a2fc46988b8b1e3d3a064278d8710a235bc2b88d691bee02b46b680631b4a003c01c80531d02361456e872d189231346278b5b169e2d445e68bf11a622e2c7878f0d1e3f213c6c388511ade15c46fb881f0d2a3aac3598283050a061c73189a7017608840758d830846) (ReplayFast.packedGroup 6 0x214e6bf8d8710a635ba6d7cd7f1d9235ba426cd6f109a35fa423cd6f108e35fa442c8851afd36666ba8d691b3235ca594ca5d141a16b4548898f16512cae52e8a910b5a21a45068b2a885b35d46bb842d1b0110962128d76885735dc6b4842b1ae90a966bb8d6f054a35fa592cd771b062c946bf443f9aee360421f8d70888736046b484431aed0ae66b482b91afd25fe4bf89851129365e20a8409023335a408c8d729b2329e453a89af18db28cc2294acf943e331c564cd331a61128656784a11591309649a89371037361440d8d7a884b35c42128d748f2b1e543c487049833020403e8d790f3b1e746b54bcd948e25ec5674ad195a2215442c870495a31b143618ad10eaa19943824b8d88ce06ca5b6c1411db913663e68a5a89a31364268845a96af27644eb861b0dfa3c04631434587660d141da4b55935a26ac77d4b4b82622d5a59fc07d01e214c40c38b3f171a0cdc5aa8bf4968726b40d18775042232cc5104b3f80fa061c5c38b4b1786095c12c82230442068c0d086fd191a323c59f8b43167a308c00382fd08a52d6e28885311dc92d5e06f821f030e031c5c28d5b16d9172e1d885cb07692d4617d82f91cd51afe33486be969f2d5c60c4b378d1a045c085800f011e189c3264a7f8a4a16ec6258c4d189e2d2c5a78b51178634c46858a21143e267c4ec89d7124a223466b8b3f191a1bf43888a2383460962272c8e909c9282e2b889cf827e20f414249cb8cce1afa4e4c61f0d7d269e6668b8c92eb218c50c8a1709861dd42c2496d933e341c5a58d4d11d729d453c8865946628c4431c9ad135e1612428c0c91dd91f7e4048dd88e4b23044618ad28d3f224444988f48d2f095c129852f0346161661284528a8b0dac2c283e889cb237444a44e390c61c0c43244d787360e7c1a98357058e0b2c73b44cf8d1e190436043ed898e16e21dbc4cf09ad0ad637186db1c7635a2057c2df090502b66ba8ecb1b0d026e272845509c500961db80ad134e02bc04d8d79004a20241f68d7a85472d5c5d940af9b0e0edc05689a7015e35a40ca8545056a02b41518d831c42237c48b83b3076211bc6d742a38a8a02bc6b482a305730ae46bb4545869a0ad601282b5013635e44048d7b14fe220477c42b5815e35a415c82b48847088410f8dc487df074c54442b5876e02b404d8d79004a20246bd82b5134e0fb64ba8a7e856b35dc1db80ad004a1c6c40687250dfe380c6c382a31b0628ac71088df11a6282c22a8459134e156448b83b3075e008c17842a38dfe00947018d851ae20ad46b584c5101a35b429483b7015e35a4056809b1af220246bd87d70e0e018c3be83ed054635ba1f6cadd0ae216d46258c4d16962d3c6a68bad1a620abc1b78a1f13ae3c8453a8927134e22344a28cd71e0e2cfc41a83eb991a1bf21dbc88100490eb67908a74856b02bc12fc2b51ad1070623882f083132b5c77e40af804a20246bd809b1db502b604d8d79004a20246bd843b0fbd02a62b8872c813700944048d7b101a35b404d8d6901e61bfc7018d85015a35f40578b27161e21d40548d771b0e07044d081888383018c09781c11e1e3b9a0e0c415080635c46ba81650141062632386c4815f018c2a283f30872108c6bb8d750a52268c70888eb0c8e360c57785bb189e2d445c58187025e04f436288511add02b601288091af6026c3668d6881532c846c18b271aee097c263809d9d4e35aa04dc025014e02946b88d6b013a35f44758d830572132c04d8d76813b10ec4408544813720346b686ff1c063614294843b101235ec383809d1b0e026c76b409d961e398c4d3409b95de0a8c6b787d7013620f42b88f07110e24e4793409b8876251444089a6804b1c1c03180ad1ada02bc56a8b2716422c6c5878d771b0636146c38529013a35c426380251afa02a40c4843b11060a8c15a8d6f1ad620f42b885b518962d2c6a681c11af2023c04d800f075a0edc6bd87f5055d0ede2f886ba875b35c426385291e0e25144b28d7506da0fac1f6849d1ccd0dbe0e98769041d0abe49c8bea8383131c2da8c4d169e34c46368bad0e0e1df41088a21033a26a44d5872f1e0e175c34f863c831f25b47924189815200946be80af164e35dc5908d83013a35c426380ad1ada2c6c6c2852915aa1c040318d69082a1b342dd8d7b189e2d445c5818901ba008c0888187001e050436980511aea35e421185f10d1e268433b891d07d506266b48d7d0d2e17c475140a9804a35f40578b271aee2c846c1809d1ae2131c0568d6d163636142948ad500c604bc02680a9031235a420a85bb189e2d445c5818701ba272434b80290155062602681890d761a5401480d3001d02a60128d7d1af61b34051c18f1ad100960578b271aee2c846c1809d1ae2131c0568d6d163636142948b0f1b0e2b5403180a3015204bc026800f0052009c01180250d2e35ec15781c112e21a5c58d8b21164e1c0437f83b1076e13f42ac847b0e5e368c43c88f91be2224c6c541c180c602b46b680af15aa2c9c6bb8b0f1b0e2c6c6c285291642360c04e8d71098e02a409780a3009a003c01480230d2e35ec1578025004e22440e083b1076e13f422d837d13960584789872e855f0fcc21d84231ad235d407981870ade394c2da41c188aa11642ac83d88153028c0578b271aee2c846c1809d1ae2131c0568d6d1636))) (q (q (ReplayFast.packedGroup 6 0x361458f8d7e8ba317446bb45cd8b9a35da593cd771afe2c9c6c04b139aee35fc5898d86934b26946c045d38ba635da502ca0d1b2927365068a91140923ce52e8a0d13991e96506863503ea1e9233cca0d14ba263c2d68869165d0bce31a8a0d131e23ca0bcc37f05e504b61bf823f02f219e40964a079aea37246b4444b86fe0c940bc898f0b5a112a094c23f06fe19e40bc8128858308fc434826902f216b416042c383ea21a42d6817904d20b0a15ec23f10d207d41348179057923de6f68d748d3318d44c7832511ed18c631a86308c671a64319498b941a2a4450343b98772263c34c898a93130ee44c78a911311260e6c389831ae9274e52e89d293a328344e846c18d8235f26fdcd851b0e37ec6bf43e987d235d2305cd830c1635e26c5c6791b1635f252cca5d14b1363634c8d8c931b0ee434c8a911319296e5488a5a95a72b4c6c34e019b06361c7008d7e9bff361c6ba8d7d1bfe35fa11dc23f0475156652e823f0b5a156211cc23f04d208e211bc269047e08da0e1c23f03ea070a15fc869047e07d42d68269057d37d66c28d871bea35d2133c2671ad90dde1bb8d7486f70dfc1bd437386e635ca317c62f1ae50e861d08d7287af0f5c6ba437586ea35ca1b6cd7306da35d21bcc3791ae90dc61b88d7286fb0ee41be4a8d951a3612543ca871b092a165428d8487cb0f946ba4341868235c21efc3df1ae90d0e1a18d7086770cec6b843119aea0c446b84321864a0c8219fc33f1ae10c6e18d8d74862f0c5c6b8432387720c8a18ac3151ae10c6618c8d74863f0ee4192831e863b0c941dc831c9413283450441f384d207ca0f8c1f504d207c20f7c1f504d207ba0e3c1f5047e071a2cbcd870b2e35d22adca5d0b5a08fc1bf855a8a7f361429f8d7286d735d41b58d728a77361429d8d7694ab29546c3458d9aee16346c345a78b5a2a4413485a687c30f846ba45879aee161c6c343e387c635d21edc3db1ae916266bb85891ae916a61dc8269152216b42d44289851235ba146c28d1add2aee55d8d868b8b17146bb45c38b8635da2e0c5c11aed16f62de8d768b570ee41348a910b5a16aa2d2c3b90b5a2a442d245a3877216b413485a28b43361c6b785a11ae9166e2cd8d6e8b33361c2cc8d6e8b2735dc6b785931b0d16466bb85911b0d163e6bb8d6f0b1e35d22c5cd770b1635ba15dc23f0b5a07d40bc8269057538166c18d871c0a35fa35ec6bd1af91b163628d7c9baf35fc6c38d691bae35d26c4cd691b1235ba300c6011af517ce6bd85f31af1364e6bd8d7d1b2635e22fec5fd1af517c66bd85f11af117fe2ff8d7a8bf317e46bc45f59af617d46bc45fb8bf635e231fc63f1af12cb6506898f10d22a442d68b2c99d335a46748d749bd735a46f58d74945728ac6c1421b843635aa1ecc3d91ae50ebe1d78d72876b0ed46b94a8f951e3612545ca8b1b090ece1d98d728bab17546bb40b183ea18d419280b091f718d4506898f064a23ea47ec325141a18d44c788fc87630ec46b946418c8235e204acd79012a35c2053cd791ad2029c6b8409f9af2027c6b540a59af235a40528d6a9c0738cc6b440979ad2025c6b5409d813a35e204ccd71013235a2046cd69011a35c20ccc1991ad102ae19281f502f202aa05ac32503ea05e431a80b4888f0c942d683b906fe263c22342f1864a0bc2177c32506fe0bba47cca0d0c6a0c9447c409b864a16b450681f5013523d61928a0d131e23d26cecd7f1b3a360a343c6871af51a263448d7a8ce719cc6be466f8cde35ea33ac6790ce919de34c86768cdb19b46bd466b8cd635ea334cd7b0cd235f2095c37f047e19e40954127847e0dfc0bc812682e31a640bc826902e105be1dc826902f205ba0b9c3b904d205e434c817285230a446b746c38d8635f2302c6790c09072e11f81ca839307d40e441c5847e07d40e246038c6a180a3d4c869141a07d431a87a88f1735e43c58d828f0f35fc3c38d8283d707ac6b743a3874635ca1d4c3a91ae515266bb8d730a9235b22a7cd6d0a9e35ca2aacd6d1ae615546c2454b9b0a35dc2a58d72823f35cc08f8d6c823304646b6411d9af635a408e8d72874f0e9c6b944339ae635c42198d68883b35d46b9841d1ae110e66b98d770872360221bcd771ad210dc6b9441f9ae635dc20f8d74824735cc0918d7a822b35a408a8d72884335cc6b484211ae9219e34c8a9104d2219a0bbc3b90d3209a40bb4175877209a434c817902e911161dc85ad064a05e41bf844488930ee41928179131e16b4224419b833635a2090cd7b024235b2088cd7b022235ca085cd7b021635a208bcd7b022e35a23c9cd830f2635fa40dc81b1ad91a2e3458d7a8d1b1a346bd480b9afe202c6c248139ada36144098d7e9bb336147018d7e900735ec4018d848ffb35ec3fe8d7e902f35ec40b8d6c902b35ec40a8d84901335ec4048d7e90eb21d46bf426384c635b2407cd7b1afe203c6c2481d90d2297411f881c900b35ec4028d6c84cb09946b648119af635b44088d7e95072a0c6c24881910235fa42ccd8710b235f2424cd7d109235fa425cd87109635fa42ecd8710ba35ba422cd87108a35fa43bc8771afd21ee43d8d7e89c71a644348a9104d2138a430c869152209a443048579ade215c6be485b9ade216c6be485f9afa361c42f8d6e957b2af46c3428f851e35ba43ec87d1afd) (ReplayFast.packedGroup 6 0x35c26eacd771baa361a70ccd8314ba361c7168d7e9c23361c52e8e4b1afd2b3652e8d7f159a361a6dccd871b7235d24fdcd8314ba27ea706ce271b01118e2318d6c8aa7360c2a98d809bfb360c6c38ed51afd16b67068d828937126c6c344e1864a07d42d684e093db35a46c089ed1b0d32d66c08d75196a361a056c0ad1b0125be6c38d6912de36024c0c9811af926166be89851ae936fe74b8d7c92f735f44bd8d8692fb35d44be8d86958b36fc6c0496b9afa25ac6c049699b0e25a46c04a5394a6361a528ca511b0d29365268d84949f293c6c24ac1958a361a523cd85148e361a0dec1bd1ad927e64fc8d8293fb27f46c34abf957e361a53ecac11b0d27fe4ff8d8693e7361c4f98d829387360c4e18d8494af29f46c24213842635aa1f3c3e71ae928065008d8693ef360c4fb8d8683d307a46b749c79b06271c6c2426994ba2a4452b423d84d208f20ddc1bb1ad506e60dc8d6a842b08546b546b98d7235f2312c6251af118866bc86211af918a63148d7c93eb27d46c14def9b0e36146c18d7f1bfa35d2524cd87149236124c3cd7d1aea261c6c34ac79b06361c6ba8d7f158e3612525cd87149636122cfcd870b3e35ba2cecd870b3a35d226ecd6b1aee13746b844db9b06136c6b8427784ee35ea472cd8311ca35e21a6c34d1ae123766bc88dd1ae123a66bc88e91ae1236e6c188db1ae1237e6c088df1b0523866c088e11af10e061c08d80933326646c04dad9b5a3602469cd8111a6360a46acd8111aa35e22a8cd850aa235ca2a1cd730a8635da2a3cd850a8e35da2a0cd6d0a8236122a6cd851ada15346bb4a819502361229ecd6d0a7a35ca325c64b1af1191e3238d788f4335e46c187a11ad5374e6e98d8085db0bb46b942e39ae60b8c6b84347868e35c2173c2e71ae10d261a48d7085d70bac6b942e585ca35c219ec33d1ae10ba61748d728c9b19346bc48e79ae2239c6c14ddd9bba360a1a7c34f1ae10b7e6b882df1ae50b866b982e11ae113366b884cd1aed134e6c184d31ae130266b58e191ad1137e6c18d7109be35da471cd8111c635c24e2cc091b010c266bc83091b01235e6b888d71b0126466c08d871ad226446b846938d2635ea0f2c1e51ad5189e3138d7883cf079c6b5462d8c5a35f22c0cd7f1b0e16046ba408f9af2023c6b440939af2024c6b540919ad602446b8408b9ad6022c6b446b18d6235f20a9cd7502a635a20accd7502b235a20adcd7d02b635a20aacd7d02aa35a20b5cd7d02d635d20b2cd7502ca35f20a8cd6902a235ba0b3cd7502ce35ba0abcd6902ae35ba0b4cd7d02d235ba0b1cd6f02c635f2143c2871add05766b78d7502ba35a2145c28b1add20366bf880d1ad91e666c189c51b09155e6bc87991ad50dfe11f85ad06fe155a427cd7f1b0e213c6be461f9afa187c6bc46718ce235f2333cd7d0cce35ea357c6af1af91ab63568d7c8d671acc6be46b58d6a35f235bc6b71af9188e6bc86231af918ae3158d7c82c335f46ba81611ad137b67348d8692f335f46c089791ae905b66be8d7502da35ba0afcd7d1ad2057c6b749779b0e35d44bb8d8087bb0f746ba4193832635a20c8c1911ad10d2e1a58d70884f35d46b884271ad110ee6b98d6908763602218cd731aee10c46b84ddb9ae63bc46ba49a393463602214cd751b0210a46b844419b0235c42208d68885f35d46c0842f1ad110f66bb8d69087a35c221acd731b0210d46b845cf8b9e35da2e4c5c91aed20066bf88011ad936de6db8d7a8ccb35ec3328d7c90ab361c42a8d7c908735f44218d7e8d2b1a546bd468f8d1e35ea348c6911af5363e6bc8d8f1af537266bf8d871bb635f26d1cd831bde361a3cecd790f3a35fa10cc2191ad519263248d788f1b35ac3c68d788f1f35ac3c78d828f1335fc3c48d6a8f0b35fc3c28d7890d335e46d18d7e8c8b19146bc479f9b0635fc3cf8d6a8f2f360c3cb8d788c87190c6bc47919afe1e446bc479b9af235fc3cd8d828f4f21a431a8a0d03ea1e9a3d1c1f510d228343d141259ada35ec0928d72823735b46bd811b1ad10e961d28d7287570eac6b9410d9ae604346b641099ae604246b4425d84ba35b2089cd6d022635a20c6c18d1ad1065e0cb8d68820f35b40838d68821f35ec0878d6c8fff36143ff8d7e852f35dc6b782971ad90a866b78d69054235da14ecd771ade0a746b5429f9ade35ac14f8d7e853735bc6b4829b1ad50a666b78d6d053235fa14acd6d1ade0a546b4487f90fe35fa12dc25b1ad90ac66b68d77056235fa154cd6d1ad60aa46bb42ad9ada35a41568d76856735a46b582b31aed0ade6b58d77056e35fa6d3cd7f1b4e35ba0cac1951ad1062e0c58d6884c309846b642ab9ada35ac1558d7e854f35b46b582a71ad1097e6bf825f1ad5365673e8d7e956f2adc6c3487990f235fa512ca251b05289e5138d828b7f16fc6bb4a7b94f636122e3c5c71aed28a65148d8295732ae46c349a193423602597cd811cc2361a585cd831afe2c2c6c34b179b06361458b8d7e960b361c6bf8b051b092c8e6c18d81164635da590cd811b062c846bf4b159b02360c58a8d849603361c6c18b011b092c666c18d85163235da583cd771b0e2c1c6c24b039b02361c5818d84963b36046c28b1d1aed2c466c08d87162235da587cd811b0e2c3c6bf4b1b9b0235fc58d8d849107220c6bf4b1f9aee)) (q (ReplayFast.packedGroup 6 0x13241a782df0a4a0a9a75aceb30eee1b6c36786950d1e042c08d8117023a180c292800f0dfe16dc0ad8c4b189231343618d4f1ab634cc4308c051ab234c414d8aaf099227642a08a209d67207c415882f02be1b0a2a0c8730db61a5406e811b0a4a37446f14343950e244c6f3411388aa044c18488e311ae2b0c1a1833d1bce0c4c4b8891712260c8c004800d00ae066c75985510a8211ec0958ead15093ace1d78a8b04c604ac756c6cf101d3aae415882f02be3aaa089cb1b08aa044c4d0830911ae2b0c191805700be1b6c36786670d813aae40f882b0d893a9e3eb887282270c4458d83091586268474b4107820e044c0074e978d9e05846bc4e278cce1b0a6c3c9651e4535d623a847f069d35a62378477069d30662b685b6837b0fcc0de85511aea306420d8417080a0b7c7728d99022a08c40078311069d30660de855107e6306416f83af16f6115c0de8d8718320b7c1f985511dca0ebc6b484031d4d35a606683f316f60df448b8dcc983306f42a883f308ae0ff420a8c19163637347138e6f158a229c6b44c19882a0ff46c381bd07e630642a88e971dca3a9e36d811c9d2f0bac7534c19882a0ff46c381bd0aa20fcc22a845716063a5c60c8ee507660bac174836d0c5e39bc503800f112a0c6c6d285a705293a5e2a886db023a3b941d982eb05d20db43178e6f140e003c44a819b118e23140458da5057e0a3c36786c49b0f06f42a88eab1d2e0c247548d8716353aa64708ea89d2f3aac1f9830907fa105408e8e969d570fcc20b840505be0ebc317823e9d530fcc1fe8ea79cde379a6c3c3f306120ff46c38ea39bce3a664708e6e9b0f06f42a883f307fa361c74bc3b31d0318bc2fb4d87882a0ff458181bd07e6115422b81150212281c00786c912f2188c36285f70c5e361c7394d858c461b126bac1bd0aa20fcc23883af1aea105c1fe862f1b0a17da73ec7d70fda2c6c5474d85837a0fcc2a884711dca35d420a811d075e0ff4317841708ea115c6c28d691ceb1b6c58d4dcd9636379a6cbcae313ae2aca6c3c5a7051d36166ba8415082e389a6bac1bd07e6154423883af1dca35d420d8405023a18bc36e823e9b0707340304d819222341c6a78cf09aff287c5568d7d9a6234cc6af4d77984237326bac1bd07e6154423883af1dca033423a84571aea100c1be811d12362a1c58d86db061135d62a8847116f60eba0dec411081206f423a846f1aea2c0c5438a47158535d60de840908de11d4208840f07ee0fcc22a84570612238c56183411cde35ec48d891d150e2c6c6bb8d749af7115422b83e91e2e169c0ae4d69950e2a3c3e38a5a837b102420883f707e60c4c4d0841107e60fdc207840906262c6c0de847f06122b0c6bb8d7b069e35a41184d7b862235e636786db0cce35ca6bbc6cf02c130766a08c1d08a506f61f983f7081e10442048313163606f40b086cf061135c60f08d6d9dfe114a6b5c311001d06f61f983f7081e104420488fd037a35ac1898b1b08aa115c0cd8309158635c448e8d6d067a35d66d285a7051e1b3c3614d6d882210241f983f7081e066c1848d6d069d35ce36086c30e9e37c26b8cf171adb0c4400786db022d06f66b58313163606f40cd8ac3019e033448f8f1714f60cf424141bd837a35ae11881531ad32b0c1a18d68837b11f41a78309062206f40cd802b001e1b6c08541bd82ba281c0dc82bf037935a61bc8f16984b246c54248fd960626423cbc479150d1e2e3c587970e0923ee47e888f11f525fe6be897f1ae930666cb8d6c894312846c34bcd984a35b23cacd6b0f2a35fa59bcc191afd2b466be8d85179a361a548cd7b1b0e2b446be44d995221362268cd8309a235da1a2cd73068a35c22e5cd730b9635da35fcd7b0d7e35f22fbcd811d6a35e2272cd691af62cdc6bc423f9af213946b841f5847e07d42fb4325864a3c0a0e0c325038100966c08d73004a35fa737cd811d5235d2050cd79014235c2734cd6d1e0a35fa4e4cd7d139235e2267cd791af6133c6be49719afa25c46c04ac39b022b0c6b84d6f9da635fa2d7cd870b5e3602392c7251b0d16562ca8d6e815f35c40578d728a8b35d46bb85451ae514de6bb85371ae52fce6b48d711b022fcc6b94e679b0a35cc7378d6c9c9336046b98d711df235f235dcd7b1ad21aec6b94a0d9ade35fc7758d86816736046b980b31ae1063e6c08d73031e35d24e5cd791d7a35aa1dbcd6b076e35da15ac2b51ad5263e6bd89cb1af91f7e6bd87df1afd1a7e6c28d7f1da2361a31ac98f141a0c9434f4217864a18d40fa82169b9f373c6b94a5d9b0629747248d7e82fb360c6bf8d7714ba05f20bdcd8714ba35dc0bd8d7e861f35cc6ba830f1ae1398e6c18d851d6635ca730cd731d563602710cd811c42360a6e5cd811ae2372c6b94db19b623602725cead1af508c66b482311ae109b66b4826d1ad52dde5bb8d6a9c2735f47098d7a9c5335ec6bc8d831c5235f2721cd811ae235f47218d7a9be318d46f84ca19afa32846bd4e3b9afa35bc74c8d689b4336046ba8da11af90a4e6b882931b0526766be8d711ad226746ba4ddf9ae2377c6c04e339af63b0c6c242419ad209046b74b339b022ccc6c148f19b0e35f46c08d6911e235ca703ce071afd38b66c08d871d6e35f26d9cd791b663602713cd811b0e35a47638d8496f736046b98d7516f6) (ReplayFast.packedGroup 6 0x16d40ce83fd0abe25dc7398da5074e18bc18d8e0b09052cce43986db0d92207c597c6231e6104ae09580cf0d92217c6f686c28b4b14a43f78af5098a037408e810b0812156c00785bb189631346a78d33178634c412c819d0b4a1bbc04d877b090626a451046ef965e2cca2d2c7ef0a52131457a84090b76312c6a78bc304b206746288ccd199631346998d3117e2353401c855b08ba169478e87ef178609640d18d4d10e620ac41388231b3e1bf41658c89191e35046608c811846346c3778e17010628cc7908eb388a6293617f83368b4b2bd4262809b0ef6120c43989a91436044e54c8a7281870a8414d805b098a065c6d380dd08ba06f408985a501862c543bd8a4d023a042c292800f0b7600e46258c4d18a2353c6998ccd180a2eb45f88d31199635e44d08ef110e617dc6d987dd0fd2287c47f8dd11df535e63bd8083041e084419c8a1f1442124c3a181a30596378c7858bf7904621ca526cda70536030c58a877b00b60a8412081970362169426289a1022606f45268109001e15441d786db0d9217dc48e8bb58c461b02526c7ed0a4a04ac2dd80cf18a23acc6668ccb10e5030e1508da70536065c02d85a5022606f4262845d0186379c6d38ed70db6238251fc6db1ba5030e0cb829b1b4e0a8406e811d021614940078de70b7600e46258c4d18a2353c6998ccd178630145d68d311996030c6e988df0d9e25c2061c77b143e28844ec89db1ba2378c061825710e6068c3dc882b1e1625c41c0820e8b4b2c0c149cde70b5e37b436788e082272b545748afb1665016e0cb8da70542016c56a8ae915fa3b0a02dc1971b4e0a8402d8ccf18aa314c14985290a4a2fdc08944db9aea2a3202dcda705363c5402d8873103e090426d830911c62b0c5da86cf12e21b6c7898d7889b71b8436a86e7021608fc77e800e80b706546d3829b032e06c478a82a108ba1fbc3f681bd022604740858525001e0a4c01c8c4b189231346a78d5b1a662f0c6028c0f175a34c402d8311069e12ac26d8a1f147e288202dc24101ba115422b8f2705ea3c0452687ef04ae08744e2877b10e6207c797805f00b60a442af85a51e621a8436486a307a60fdc08e4f319bda1b12797c00f0646042c06786c911a20e72780c45d1e023cb63738ddc9e033cb4007877b0992287c7808a209e4f090406e845d069e12ac26d877b143e28847938f01001e3cb6370810a9e4f29345618bb50fde23fc12b88730f722d52780c039080a28fc43986e70dc21b5440f823f1dfb188c4c74a3f81ba1fbc3f687e9023a37444e08de31a2a1d0c6a0820d041e2d8c0cf8a3e9ad7095c43986d50f721cf44204bb591c63c9a149c19704820a6c6d382a10526271447184c90b6a157c5da856f1e4d2ed67378e731b4a03346b543a5946229d21a1c85f0d890b967198a8485271b9c3708f01023906c60cb829b1b4e0a8406e82c5068614a41d282df036224d4208839f180a353c6258dab09920a4a0d8cda70536065c1508343074a3bf417282df0a521fbc57a82c504822ed44398ccf18aa314c0d88f278b5e0c2456186db0d9e3c96333833d90be1b0a0d8c2e505be065c14d82a11e4639bc19e8d7b03622712791c3f70ade16da77ec77b13892ed6120881f176a1b240958971019e1b0a5dac24101ba042c0078bb507ee39bc1888f130b4236925dac0391b3e353c6258bb50b75367e5e18c0504b2095c1ca819f0f7213cc0628538874b14a43f78af5058a090406e84c51dfa38341d28c4b18a2353c6668bc3180a332c12c825710e6067c40f87b91e463c941ca839f09e6031449f823502162ee40078d251b3d3c9608482eb023a003c36d86c912e23612791c3fd08120424175811d001e39bc36d86c91b090e962dd85b507fa10242af82eb074a39bc7394f1d8ef2374a1a1cda706863bf41a182411b4e065437386e10daa042c0078623067a08fc030828b131d3c563bd87791bb93c4e4158eb31d563c363338f058c5a2252781cd4f18093c066d58eff8992377277ecbf711560bba77cc35516a12fde370811c86870a840de81970536369c5268343098a3bb43bd8eed15f60b1445582ef021204746f3800f0fda2c0c5fb8c55199e21cc36d8ef097ef2fdc62983310b720bd46bd4ef19056188c7554eed962a379a1a1c47f08ee065c46089a111560d0c44a4eeb8e56071276dc77d04bd3b5e36489709dab04840074ed38cce1af2526c113149a377c58d4ecb8aa2115c7654ed1969e3592765c2df1b9e0ebc066837c9d93157c2b6885f1d493b1e2af8ea49d87379c75ec96915853ade6f388e312e13ad64078ead84ee379a526c113061226464718de70da625c2089c1bd149a029c604811313223ad45da89c515c61df42dc8c4d1bce34cc4718ac312e234c4510891313522a143638eac9d6b26442b783128a8314942dd4113934229346048b15099206f456a8b1b02262c0c6bd85b918a233346658c4d1a6634c46258d4f180a018c05381bf033a1df4118845d15860d241a68bf31442287c4d489d909062a0c73a866f1d661502526c113138a35a46ba830911c62b0c1a18ad516362c0c4d08777149a1f5c6bd8eb518a23334665887310563acc36d86669d6b06f475b4d7b8abe15bc2b8815d1b4929366ba8d69037a2a34516891b123229346bd856f08ba3ad46678c5518a63ade2dc85b70956))))) (q (q (q (ReplayFast.packedGroup 6 0x3b2e1638ee09847308c2294ec58e061d1c761c4d51d4a141c52c4eb38342068c4df4e9f867230166028d4f17dd3a3625983369c7b34f47624b319a7a2cc20ebc6fd03ae31ca705cd3b172137ae1e983571df1377e42187049a630b2c19c4cd985ea0cba65cc82f0afe04f41414c1b86722fc662688cd9a662fc2458c89311f111d623a821a874f22c427e83a7119922c6454887102460334301858f0e522a32438c6951dca247406c80351586163c1928a8c90df13f41be472b9dca02bc01a837d0c0614243958266812322c4301402d805a32e404887d70dd21b8c36b887110de336460d8d0b9b7a17da66ccc87162a2c0c2b783090bee3a841f6891b1b7a31341d38d33151a34c44d48db2982b343460a402d805a342c66c87d70fd6306c36b8e4299b300b43eb8ddf0fd61fbc60d854f07622d0466c4ddf805a342e2aa87ed1a15367e16283b09ad7199c48f4d0b8dd21b5c47085f714f7321c4b8866714f6247a016ccb901221f5c1d783b3058a00b460d8ddf064a2a3c5468ad5162a2c0c36b84c70ade16e46268d3317e222ac4d0833905e20704031808100fa11f42fb89190dc60444347800f0c7e192436080550435339e09783c90d86207c5584cd991560bc265cc7d719722c742a58a8f19b20ebc1d9802d064a377a66cc7d71972152c58e8a8b151e377c2c7800b019a0c947724cb98fae1fac3f78c1b0a920ecc7728ddf1972233605788cd06f932e62a484570a12099c154803103920bc4646c5fd1e35306e3f587ef0249303e2a48125076502463718090975b1f2c3604b398d8a1b04428c7cb0ce91c8678b8da50a060dea2c7c91b0a160df208fc62f07650436086811f001d127e0868b388513047c71e409185121fbc3908091093e152c20d8dde8b1727642c244cd809a214224fc3f30826103c1fc8b1d06250af6562891b07d1024614487ef0e4202442098dde81231f5c14487ef0e420fcc4e68091001e04441d980af81b21a52048c7d705121fbc6078a8b151e02bc39083f30122100c203858f1586293c48d845b099a0ebc2ea8349138a127c2c582bd140a274438f821a8b1f3b2c16f8ee281230a243f787d7181e2a3c39083f306222eb423a81bd1aea175404882bd0b1d2eb600687d705121fbc6078a8b07e61c844e680af1836116c629841b1759314e26685890ba9306e18887ef06d6293c283889511820fa2607c3f30e4227343768b1d08062dec5d6c00f06222b0c0c786d702d52e2e317889496f7044459cc36d076527360918e3c815f1c841f98891111e0b8c77283af024604440078b3911c6106c2038b19160e0dac18884cd069e024402788a7151a296c3818701139a0714057845b0b1212a259cc8a7151d1c861f9841507fe106458e86d71b410c96457832485130fcc3eb82890e42105420583ff024a15241d9836d0c5e0dac7728549024a17dc4558b39168300d478d4b3985e211f41338297047a1c043e886030d212cce78481e094ff2dec1d948d98f9e2b4a466c91d0d291c866ef828987e6106420d8413080e152409283b31dca0dac1b6862f05c20b7c17184cd08b6003c44a85891c6e23041878055118612a20d8c187170e2e2c6a78d0d17862f4c12c8257050a06840cf821f1d19030e00a870f1975016e6d380c30dc2016a095c6fd05ba323c6608be080b711741508da70536016c26280c3082e04ac0cb8241032a037408e810b0a4a36ac0078c4b189231346278d4f1ab634cc6868c05181e2eb45f88d311a1606c43eb87dd0fd221bc36a86e70c46169453f807711b20cc414488cd038a1c84775864c94ff369c36a82a115fa0e6c4cf8351128a3624147885f149b25546f548cd85961b9c36a8afd082e131422a8993070a23345268d89130e25fc53f88e4949b217c42d885714fe1c144e3878b0be21cba466c6d5082e0c741e688cd0ade217c6c44289823a0b2c6d386e70daa188c08582a115fa105c14d84c5032e065422e845700c20a241458d89131e25141bd899f07ce0e141e6860b0ace15841c1899788a6306c4e048d985ea0ca4030839f072a0a24492893106a23be41f345a5841e0cdc0e6853985ea01820d8c525098a36ac6288ccd1996313c6868d0b189a34cc5f88c4b1a9e30145e1803915fa105c06e825904ae067c0d88925126214e411282270b4a081474f8c8f198233646118eb31119169629280dd098a36ac6258d4f1786095c20b8afd007230146278d0d1a1631446668ccb04b2067c0d88925126214e411381a3189a34cc69888730daa1b9c4c9881f0c46263c3058383143e29fc4e08d6b1a2634f465c45399896353c5e182590346067c12b8c51199a332c6268d33175a31246ad8ce7180a001c59c8b3d168234946808cc1177230846468cd9111a14e411a8e9f0dfa13cc439873d0e761cfc4cb839511b2083a29ccc51199a332c6268d3317e21ee4114887308a6081452641b1807203741cd84f3018a001c59c8d25177208d43dc88730eba1de436a86230c9a1a244cf89450d8104ae57e80dd0fde14a42dd8c4b1a9e2f0c6028d4d04b2095c0cf86e1023a042c49a800f073629d401c84f3018a1efc29c40c385420a6c02d81b1032e369c06185a5025628fc59586db0d92321a095c5a50dde14a43f78af5098a090406e809b0ef604ac084800f166633146678d4f18aa2f0c62982591e3e) (q (ReplayFast.packedGroup 6 0x33ce33286670d621ad4672881d0e0a3c6c3c685f31b26225402a8cf191861d6a676c667047d33ae3a5870499cb17c42ab864c99c71a4c34a86c30be233863e1881c99bf056c31186c119bb199c3054cdb8336380c047800f0cd21a4c32086c099ab05ac6d28cd380be1b122a1c5431b9d334634a86c30d821d3c7c442eb86d62dec317889505da0bac007845b02d60c646d249ed960627b2665c6b7199533063748e9694bb115452e417d88aa05f20bdcb1302f5314e4498f78988f2c2c70c4b6d87f22db24b7cb0312dd16063708580884b10946294b83988e2e0a5b5cc4716d52e6e6238b9a97c7311c5f14c01988e30025d3cc47174d323e6608c8e997f330465f4ca79982329a642ccc1190931de6608c7698d333046344c5f9982317a5c0ccc117012df66608b7c96d333045b44ba599822e9263acd0118e9319e6808c6697bf34045ef4b679a022d9a5fecd0117f92f9e6808be6999b349466a4c319a4a30c2229cd2508a532be6928e24995b34946914cab9a4a345a632cd2518c9316e6928c5a97bb34945ee4b659a4a2d92645cd41191530be6a08c2e800f35040034c9f9a8234fa644cd411a2931c66a08c7098b3350462c4bdb9a822f6a5dbcd41176d2e4e6a08b9298ab34f464444f998aa13e2236cc5508d92f2e62a8bca986b333461a40c7999a031a025cccd00952cd66668b34979333345e44c9b9a1a326a64acd0d19292d766868b5c969b34345a64c999a663262648cd33192130e66998c38986734cc6194b759a662dd25afcd3316bd05d66998174993b353c64e48a59a9e22923e0cd4f0f811c666a787189857353c6154b719a9e2dc25a9cd4f16a500866a78020987b356c61e4c379ab630da60fcd5b183d2dce6ad8b729693356c5a4491199e6244264eccf11221326e67a8910917f33b445f4c9999d622fa452ccdf1149325e66e88a4992b338c4524c9399ca2292648cce11149223666d888c9917334c4464c8999a222323e0ccad0f8130fe65787c0987b32ac3e04745993a1d1261dcc9f0e8930e664d8744986f32643a2471999261c6261acc970e3130ce64a87188dfb324437e4c3199161bf2617cc890df913e661f84f8985b30e427c4c2b986e13e2614cc3d09f1309e61d84f8983f30d427c4495986612525bacc3109292dce617849488db30b42364b71984e11b25b7cc2b08d92d7e614846c88a7307c22940c796ea031a5aecb73018d2d665b880c696a72dbc063404b96be012a5a6cb5d00952d265ac804a80432d240104b3596a600820bacb4d0041001e59a800682e705d40068172973b15fc5ce49ed839e27b2428cded10a123b656e88ec99cf0f1467341bf899206fa665c66719953d3649d8f4c94bb1c0c52e417d8e0605f226bc3f509ad05ee22a817a9ef31c0c7bc4ac796022b1a708c7031c212b363818acc9c331c0c70c4b6d92ca2db26f7cb011bdd27ee22a89fa99d333a40ae4d9d8eba367251fc6e1147d3b163a58ec49d9315bc764496f9bee25ba6fec6ed1bf9160647b85809def1ddc76d4c5388b2314a73ec7f51cf93bae09e8ef69cd320ac7344b3b8ef62cea55ac573156936263768d889d53131c1c140c3840a030a2a2c41f0a89381620b8ea88f0f1e1c7024dfb960a37ea6dbc8031b6d063e6ed818e862710a41894e01961638026ccc4211b312e3600f8b8c806700cc7754ed5821e3b527c4c817100a1c127c3c86314413e162fa800e9f07058c0074f81899a1b027bfc6690d813df61df83309ef70bdc19b4f79909627f47614f7785ee0f2a7bac5f10e092f5e7168bd69ee701340b74a8986de2a241074ed78a323b5a7b8c35318453dbe16383389edb074c41482849ed727645594f6993aa07343ad48518146085c36088511e613b3e0038ecf1a852fe66a08bf89ecf151c29d845a97af1af442a870497873bec50f4bb39ebe21cc110821f198a333c6a78c5517862f5c5d98f6584b20a140fb8f569ec721a43264f6180ee0b2474f4f5f84ae0a0c7aec1af178130862bf8ad710e6308466189d712c235666ad8d589eb7067c12c4f598e9218c27abc20f042207440e781a1033e37127aacad714ea29e45188a2f16aa287c69c8c5517660dbc10781d111d53d0e4bc8f429ea72b5c265877b105e3084567c87313ae2b3a475cad711d53d464ed8a1e9b2311e40e54d599ab22aca6a6c2c5006d335e0ce872e9997199435a8ec298432b5c3bd882f0fde21cc6628ccb1a9e33346a68d3714f229d44d589ad146228bc77d888d19ae34046108d91096e287a59fc4cb06de2cfa5d0cd25174131be69e8c6e9e9f05940074f4d93560b2c1cf88a5180e34cc6704f4b86ae28bc4ad8ab11da20f427a4c66913953a26446861b1d12334a7a3c2fb1ced3d1617d82f71ced3d0e3608f171ce6188c2c483209e8321a432188430d793cfe2c883e898bb340462e4f3d9dbe135a771c6650d79211e4238ee29e7728b453a4f39822a003a647cc8f0df93cde42786c49e6b07441074d919b22147429784529e6736bc0b486c49e5f04bc3604f2791460ce2636cb9103692cf60e881cf03a6001c59a8b3d1a8234046908c2118da387a78ecdb5170d3c56205807d030d3c2e2058186981b31546064f0990760a12780c2cb1d3d3bf600586029df30bec19b4e9f9d3e0e7a6f5cdeb07a13b8e42687049dc3146c76bc3530735) (ReplayFast.packedGroup 6 0x396c2fb88ff06120a6c3bd8db318f6287c43989ad0e7a2084351869b0dfa0fac4b989df1176218c19b806300d601dc0cd8b45052a05740728355044a031a819cded02be336c345833ca063026480cd0190d9e369a817c4c9053540ae2938525103540666f6815f10be379c19e8f31161e2c0c332868b118a38ec0298295205618c204cc0990612026480a8b0f2032336c41690071606149c56a87d70dde402c6288e5b10e61dec052819b054e04bc293900b18a2396c3eb882d10e61dec052876d0ec21d742fb88d511fe406c816ca0702b217d4349864d0f8a18cc815c6ff1039406e293900b189239e40d78c4b1c7210242b68283044608841f58c311a86291453a8a731276218c4b982f719fb258c1e94cdb9bda336c2fb8fbf102f17d46504099a0321f5c80386ef203637b46f38ad5161e2c0c3bb852720563e2440b873110b2409c56188e3054e23fc3338ca10132132466886bd0bae180c4ce812f0c0e00441fb8c19189631246268c511c7239e47118ac91cb618f450f8a2110e601b44d589ad104a1bf461783eb168a33f44b9835512ce22ec1e75027a00e149c37787771bda1024263900b189631246268c511c7239e472688cd1592396c63d8a1f144221cc4d68825185e33f46908967204e05840cd86c300c619a4333833705ea1c82815d007203637b46f38b0f0dde1ddc5818ad520321f5c814812f1f7e056c0b080110ada40346258c49189a314471c8e791592396c439881f104a20a467f8ac30cce328435e87231be21c0c40e4cff87ee149c2638c7b143e28846f589ad12ce33fc1f5502983360afc8115027881215b480f9023033604bc7df80111bd5259e45a8967125240964848a74a04709b40458155204319a46b9501f8106083c19b848f203b0bec4f8501ba01e406480386ef1bce16bc4b488e311521a4c3e290051b1a002c006819b01620a9c6d8c5251b6140663eb90070dde037408d81171fb21a2c01c9013202a2c3c80b881f105a37b47df86c2a02f40545818b0f15aa0c242928409098e402c6258c4d18a236d44668e5b04ae09644398223043e1d843bd876d0dfa2e6c5a28b8d002a0ce280acde712d217da809d0111bda3efc6f386c30d822b54587881f157a017c3bb88731b4a333c745900ca02314946d8900f8d9e2c3a806c52518330fdc60c500b88123c7a6d8cde7128a25dc6d885af12d22b0c0a683fd112e131c2d88c49189a39e44668deb00f640261648338a00f2c446f389691bda17dc36782b8a00b1f1433b5003910a400642588450e093ffe2a58a8e9ffb2d1463c86609ff705e41a74613999a184c6574ff98be221a4382884b11093fde03f807d047d3ec60268fb0899f133c7b14ff58f32270c3014ff3901e199433384d89fe3187c4e487470c993fbe0a18355043e031c60b83ce92233fb46948de913e224941ab8a1f159224427f6c951129637a27f5c7e90fba1bf27f4c9d91c4a35f45554fe7956235fc6b28d5f1ac627647228ac91cb63f961988a2110e60b1c6f1458b9442285c25b858a9fc717cc3474fe191560d3a7efc16b01263f763118d0c9fb7002400681269fb3045c085800e9faf05ac1888da49fab3a0c19c4fd389ae30346884fd1930225ec44a4fcf991e34a44f74fcd87320e5c07285191b893f2e4398ccf1d2a3f261418285043e08847e3c1d11b893f1678d82770bea3efc66d4fc387a60cdc7e0c8cd18253e7e49882cb1f3d3efe0ad8155001d28ee6d48b451bd228ec37e4fbd8d2a19946998869110913663c988851092213c3828799150a2a3c28084d88e2b1c542f74f938d2a19a413b8d3301423e4c69f4fbb99da1af27dccfb71c66384c3824fb7902a34927dac9f510b213522a4c5491dc93ece421866507393ec6014800e9f5f380c04780a3001e19a434987230c8220747d6c7c307393eae701800e813308c404c86690d261c8c3014c29844215dc28e8c2917920942065c6af0c3e1a3c01785f30be2032c3824fa98c9a230445488f49f4f088c41a8a3104a63e965e58c3e9f471e6c59288849eeb21243598f749f43218c4ba8c8f1a72308c261852f034211b27cfc99f19223422065c8cb0c462254007891301961f527cec915047d3e6e48a860a9e3b03ac0cf81871e3a09627ccc5110a620eca7cbc1a30eea26b461a8d37142d3e560d18775135a1c645d5820a9f2323243ad4f8b9f223e2c7c986bd0c3e1f7c34a868f019200bc0074f939f16199435888691b2619327c5c05900aa3e2a7c8c8490d6a3e3e42187df0e0a3e362f8868e9f171af4332866710d2193445485f119e3225467887049ef315dc6144f639ec6188c310861f0fbe3de406786650cce1a2400788690e0a225401588a70e5d3de63ef86c31eeb1a3c4218f749ec71b1436088430d123d8a614c2210a3a28cc6144e9791ce236c44a4e258ed238664ec8a1e85a3323c1f58de905a23aea6adc26b0411353e34a86c310921f7a6a0c7df0e0a17fc78d4c8d8cce1994315862d0fbe1c1464688949a7f34cc36286c30c46187c334800f0fbe34f62fa8f1a9a67212442187df0e0a34962f88f1a9a4717d43498f1b0cca1ac468bc81d1a2b1c6c3264d0d8d8219943448cf50c9934060888123001d024601a809099eb155c3c6870499e733cc34986950bea17cc2f8881d0f861f1c35e80590c42003c44a80d11ad5))) (q (q (ReplayFast.packedGroup 6 0x892144c3b31dca18bc01a8693200a1aea112c225025e02647df8161002215fc14482b3055a1de41d38b1d0a96379c77282ed12e10e9e04c904115c20acc4178cf110e6333c74a8283050a087c0e78fcb195e130c2978b7902062eca144c2251f7e058409783a7208e40fc3eb809915d200444178289189231440d78e791c82396c4398779054e4134395428995d215fc14482a7015241361fe89c485130afc132828920970ff4824c4c50b71411e6de8e20874f026457482251f7e05844178777208e0e9c3eb8873199e3a2c80e8e49150627321d3cf1b0bfe02441d383b0a08f0264574822502c220bc5958cdb1c92333c822ce8b2039410e4548602844b1b3c112446d8a4e02645748b2b19b6333c7458f2320160c4a112c22508da2c746f386b712e222a4349446d844a41041598fbf00220584097809919e211b2820cb23200f401c6f3446d8eee0ab42bf882f15b621cc6678e95050a07440e78f6d050614c4610822104463f2c43184c3034211b41c88bb299e31fbc1564225844a33c481fceed200f237c4b84cf182c20fdc04c8ae90afe3efc008812f105e1ddc67882a7201a31246268c51035e388c72d8ec1050a21cc10f87d71e361a546de85d70bfe180433288950e0a1cc446b8feb168a01bc023863c99e31ddc09784c90b72312462881af1cb60a1443981cd0fae3c6c34a8dbd0bfe180433286b50d621ea4678422582c20fdc04c8ae91f7e0044097882f0a4e30646258c4918a23c0c0d78e791c82396c7608cdb044a0a9c395c0990afe20bc1428ec115d21fbc111821f10e61d7c3b58c2f07d6348475d8eb1008a387c1e583d3145a0d444a28d6b1c4108962bf882f1e961de47b6872b10e608ac1aa82250fce0fac1e8893b12c225ca66dc09915d21ddc59588730fae3ab2395c2850ef23db40e788731d761f9c3ed83ea844b0d5405d839a8133401c395901515aa2c3c5818cdb0132046c08b811d1fb214943f78241044a405e6f6885f1b0902663959015161e336c04c8f1b0bea09048194cdb8e56401c3778cdb01ba046c08e8fd90072023c80a8b030fde062c15f903f105a405a81fcded1fb9336e395809919b61aec2f985f50d2a0c242fb891d207b0ecc1d8903788ee0bc266dc72b19b640ce81a819aa04f0b241cf4cdba00e1bbc57d872b013204bc66d882d202a3c6c34a8b030be217d450383090bee23fc33587050e6240643bd876d054e1fbc80d50198ada20b457d8527183231240d782850506314472d8c4d159239e475083f71b6631ec50f8873135a124c3f787db10c60a9c80984f312c60f42809c56d1eda0fac4b9835712ba0f4266dc72b19b540460e8900f836a08323d3d01f143d1cae04c87a7023a3ab4587872b0d9e4062395c0990f4e04747568b0f0d9e02643d3811d0d2a1aec6de86690e563efc0b08821806a21ba395cded01321e9c08e8dbd15861bbc35d88a911f2231446388c31d5a2c3c803819b20521b147259023009e2af404d84a91b4a118c39583b28f4f403c6d386cf1042045c80782411fb2046c04c86ef1bda217c6f3869b0d8a2c3c34486650cce23143158ac311f21c14453829b00b61e9c0e1872ea01f401c410811b0dde4044410811b200e3f6401c8525022e03743778ded1bce2b545878b030eee1fbc809866715861024263900b189631346288db5119a2b2472d8257143e28844398223043e08844d6882910c60fac2488ebb00f60cda410c099104240648078eaca03302646f6815f10be38ec3628db180a6392a410d0070dde20843678b0f1b623652410c0990d2a3c6c80386ef1bda36f43328de715862b545878b030812131c3bb85270b76313472688cd1c462b2450f8a21135a20847df81610d6a17fc3828731204e1fbc3ed82a7185e348480f48219e3622a447c88c711661a543348dbd0bae066c39080631c96408c1b7863d0072407c0abc61d02a331a46944099813204744109019202a40cc14a8da7160640dc0cd824102ae05443e2c5f50d261f14802881d11261bfc38d86330c9940de04c9019023a40d681b85f6a033208480c4cb585c20ec2410d007013240d480a8b0f16062b54410811d0dde0c242fb88d511fe40dc0cd902d203a0564503862f07660ec413282e90ab232d422c8320a05b04bc416811d0fae312462881af1cf2396c439875d0ec21dec3b682a7205a40ee2b683fd05060a14111821f04420fac5fe8367207338d41e582f7166540de0478e030c96003c3378692a06b208404c811d206a16bc4b488a911561a4c1d880d9200940d6410900f1bcd40c663e8d2b13e140762b683fd07d9208604c811d0fae401c37788f119b62b545878b030eee20840aa8fbf02b605840089031203a235c17089cd0762099427e855908aa0c8c6b4501d8ada131c1fe83ed189a31444668ac91cb631ec50f8a2110e61cf44d789ad104a1bf46178be31a420b7419882f7203940c67d88027194221be1d8886f1dc9208604c88f1161e37b408e8cdb200e066c814902317e63e24132821710b23b9436280270c56003a34dc15f06790266803809920561f5c818901515aa2c3c5819033044b401c377902f061217dc204900b11fe312c6268c511b6a23345648e5b0d36037408d8fd904ae096401c829b0ef6067c0d081a318f6287c439873d10421bf41f58b4512e608944ef8c7c8d37) (ReplayFast.packedGroup 6 0x1aaa048c09107613c1e02e825f0efa02642bf805d20b2415408e825f209a3ad4642c4c915c614a42da8c4d1592288450f89ad1356275c783895b1909415604c8ae300ba415406e811b201a313412f8ac909923894832905f95c640346258db50a4a3cac82f505580ba3ad404c8ae30afe0fdc02e825f099216e4626904d15924154494893b143e275c642cde90de33214378505595c615fc1fb84c90b7231342928ac9189638e48348e2520a941a63f183a4a0b3017404c904d20b2047412f84c91d6a2a6641a883b15c615fc29485b5189231345648a21143e276c54c8b5510c608841af8c1ea0cf19a44375059a09a026441a883b00ba416406e825f20be419658d880f1b9a25ac4b89063915241864538c20a0bf2b8c8068c4d1592312c6da85250992415482ec92912762f0c0d1905b8fe6096282cc05d20b23ad658d8eb4a0b3413404c8ae3201a313402e825f09922b2441a883b20aa24a482bca2116aa287a82ad00d189a39346258e391e060fdc292904f20a21bf4829c4c900f22d140368a8880f3067c03c8210a0a30d54072839aa09f26b43f98a78a09b01746ca4b2396461ea63d48de69ff717bc62f8d1a9ea71fbc298825704b2088c304c21f1be50e360e9860913b230e202ec6cf00b9025e5428ff50d1d017602e80971fb200e408d811d022e037404c882f1f7e41041598ae10eee0e044bc8da1163a1fbc29885c510e636947eb8ccf05ea132c0418f531c8a0cd41c68336870302648208ae1105e15fc1d38b1d1bce25144b589711586225c45488a707020fd42658c210fae38cc4398731199e330c7228b4f0546390419b833904222ac417d82c9034628ec0a18dea98432a143478a8f0f9e1d7e2808a5a874f15fc570882f0fde14c46108873125224ec6628cc31b6a390412c8257033e068c10f8b4503122584446405d8d9e025c7ec875f02b2017408d811d0a4a026457485710216045c06e882f207e1ddc1d38873199e3a2c2db85b5037a102425582310622238c7fd43a78eee25e42928ae90ae200e43eb83a7098e10242da8c4b189a3c0c4668ac91442287c6e889db13b2275c7f58de3168e11a418683308ebf01743af904b8d9e40fa3afc0970236047404c8ae9201a314472d8c491c82312c78183f70a4a15c406e882f0eee21cc3f487dd0d9e1d7c4a2897115662ac444b8efb06ae289e481839a8ebf025c08b811b023a0264574900d18a2396c41787770d9e3efc43987dd0fd21f5c6268ac9189239046258f0307ee14942b88fd901ba0e9c2638a21143e37444ed89d71df6135c4ad890315610e9e56188e30cce1b04361868f0c560e9a02ec0970236047404c8fd9007203743af86cf02361fbc08e85251fb2045c06e80991f7e25e46d08b2b138a38845148a270812199c05486c11896014c02e8db504b20afc3b5c19d04351d7e3f7852515d215c441783f7201a312c6248c511b6a3c0c71c8e411cb6096412b88730446088410f87770ef21d7c3b58e7f07d61bf45c88d131d762e340d4839f18fa385c49d8f2112c240a64f28ab29ed32ac46048a2f12e53bb62618cdb83420842604cab3156206244ed8a33034630247574cc19dda1ea65628e20877718bc71040978d9e025a112cead0fde2c5204bc2250336025c15983bb12f236842e285cd0d763694739821700a2231c1908cc101621164013837b1dc90eee04b90410eee026457082250566066c031882f0afe0eec58e8ead1bce1f5c40a8e33128a25ac4b88ac3115221cc3d484cb0d26333c66186af0d660a8c720820f0e573da455943bb813215fc04b90410eee2b8411282ad0566066c031882f0fde21cc6678cc3198e39141518e4115921cac1dd894512e22acc558889713b6275c5178a33031222340d18c7d1813130c10843bb855a0acc820819b00c602646f386bb0b9a132c63d8ee516860b140c4833507760ce2395c099105e025c8208ae1044a1ddc15687ef10e6330c7208ccf054615fc159819b00c614c4610892912761cac4a2818915662ac40d189db13ae28cc108888d098631f2395c0972082089415682b3013220bc3bb87ef0a62308449d8ae110e6330c7208ccf054639142bf819b00c61aec26583f5168608441078337031206840cf81cf07923f2a35dc231011a408204bc2250336026404b89791b4240a48268cd11656199440d8f1b1c9600a445480530c061b14236c6ff10c1025e04c8ae9044a066c04b903f0eee11b46678e8b203a302404682bf1036392a236c09701322ba4112819b105e21cc3eb872b1c960ff4046409788da08940cd8099105e336c6288e5b012e1aea66dc0990ae2066c66d904b18120a9c1fe872ca0970264574857103360afc8268971209602341718e4b04ca3b92826ccd119e3199c7104cdb95d22cac80e8e488d7702645748cdb0d7511b62368cf10eee40fa678c225013215c4574846d19e2314472d83f7033620bc395887299e30fdc80685b91d7e0a9a395c0990ae2018c3eb8f1b1d5a392c2eb8b150072022c04684c9037e40746268e4d119a388c564836f066e0ce431e8a2105f62284233861d1b363224631446d844a066c04c882f08da1cac04bc77904da022c04b82a70cd2392c3498723103a180c38187c3111e18c41ce472b81322ba42938f2318a2396c41786bb90e61f5c82343a78c061c0443042258d9e)) (q (ReplayFast.packedGroup 6 0x138c3ba8769051220f41418223185e320437a44e389920264571805d008e36542b885290b6a31345648c491c8206bc0cd812f051220f44b282831b0e2acc1118a2f16aa3daa144cc871f16220413b404780ba02644178ae1008e3a8c1448b1d09c6037408d8117023a3f643f78a070a6200e404782b30ef621cc6628cc71b6a096412b8f53033e0684110821f0e62074c4ec8da9184630e424284b70afa2dd430381f10a71138e144805d008e3a8c58e83a70f520ab481a84e28e5728cc55844e38336281c0ac81530f890a2602e80471d460264570882f0ae22cac14480dd0236045c08e8fd9140e149401c82bf09c61cac3b0876d061217dc75089a1081223fc2da8c4b189231346da8f03035e39044668a27028a3f1416482c7168a32ec7f582589f8b0e5419883511f5f0bd478b4a278ae22b844178ec1050a08841118b33191e276c6a38a43155d1cae292809915c20c242fb8ea1081223fc2da8c4b189a31447818ac91cb6287c6d988730e2237443ee8efa871b3bec4878a268513026402e80471d462cac2b88ae1105e0e341d387d710362a0c7198731057e02943c6819b025e281c0a980110bea0a24349864d061217dc75084090c9e181c47f85b91892313462881af1406233472d8ce9050a1aac4398223043e257c3b68c8f07d637a475d82cb008a00f419a43a79e3617d45039032808f1cac02382b287030fd46f540478e5601740238fd90072046c08e80dd013215fc570882f0ef60e041d3814d163a379c18485f711c2132c48989151a461f5c4398bb3198e14445648a8713523daa691ca8515161a3c394887188f62742395c05d008e046c08e809915c20afc27188711ec9138e7ec808f022e321c7df862313423432023c0470566348c04c805d008e1ea44b2814d09c615fc570882f0ef63ebc58e8de71d5a17dc3eb8e33122a21cc3498ccf198618fc3248e951c821cac1424faf8ef615fc570882f0fde21cc6678cc3198e3a547208ac905060a147b68ab104421efc0e888631ed70c242658db29a47011c15647a99f8a321c1568b1d1f5e066c6918fbe808f02642bf8ae1105e01741c6814d12ca1ea415f88711eca0c241fe901d1892011c0d78e791c821d843b683d11b0e243c81d404792ca15fc570882f1892011c7208f6a808f25940a6857f15c220bc6248c51035e280c7208e5b1d820a146c38ab310e61efc4ed87d70fd21a54599864f008e1aaa7b2c965029a15fc41783f7201a31240d78e791c823b0414283d107a63b746c38ab30f7e1d0c0228357091e290c0f08ba71a9121c64b2814d0afe2b8441787ef06120ff480e8c4918a206bc73c8e411cb63b0414283d31dbe361c55988730f7e1d0c022876d16651ea6153838d0f52206c34a864f00ba3c6c04c8f650aaa21c41d94f65899225940a6857f15c220bc1fb85b9189206bc73c8a031c823b041428f6d07a20f4c76e86ab1b0e365c3df804506aa3736119861b18ce2eea3d4c38d029a0264570805d16563ab418485f711aa40d47c4901d11fe066c39882a7205a1dec80c438d80ba02647e28c8716563ee440d861f057e02943c6819b0c9a02462fa8fbe80bb0174048838d0bbb2c843d4438d80ba0ae4048805d01320e3406e811b023a097c2ee8f651636203c6e68ac520c639ba7b2c52515c615c426485b5189a1df45648c4b1b6a3d94795905c8bbb0e3408d811d0a4a0264571857100ba024412f84c90b6a31345648c4b1b6a31243be80dd12f237347958a1f144238944ed886316aa0884519835b183d0e3604c8ae30ae201746ca85dd107a097c264877d209a3ad429485b5189631246268db5035e3934564838d00f2414c0978149028a066c75d8caf00c62de4108810303463cac1f5504d80ba097c3be84c90132177441e8d9515c615c429285b5189231340d78e411c9a2b241c680791d6a3d94494893b209a414e1418285044608840e88f86a09b20f45718571025e05240a2819b1d7636a40318c0912be37a27b2c83d15c615c4264877d0b6a312c6248c4d1c7206bc726838d209e41a437e90531b5b051431bc21f05051776048805d02c225e40cd8de71a9e220443e8e4b191a1b12048c05d01220ae204bc80f012d024602e85dd1642024406e811b023a097c29283f70132401c4b2814d0afe27146d684c50b623f0c6258c49189a0bec17b8f031cf2233426b83d1070a0ce2048c05d04be01742ee80910c6e0fdc7b280991642401c4b2814d107a15fc3b387731d6a27146d68add015213146248fc3035e390417d82f705062acc1118fce81232c846f38ead1c42202448b8915012118de02e863704bd3ff65d38d2a8c6f01742ee8f6501322c848038eb5138a2b7426286369ecb2c84783c8111d59177602e85dd05713b6e7af8221043e312c6248c4d1b6a06bc7268f648bbb017476d80991e0e25940a6883d15c615fc7fe80dd023604747ec8525201a0fdc01c8c4b1892313c78181af1cf23904141828507a23b741e98d871b2e2acc3df821f0e860d5c247904d166607845cf8c9f000e322c52185dd05aa374449d8c94a09b2b8c8068c4d1c9a132482f80791d9e290a7fecf0700ba02646ca8eb51ffa097a048c0910d253ff657184c90c6f25940a6883d0afe14a42da8c49189a06bc5018e411c9a0a0c1428d8700f208843df821f039e28bc7fe8f570c6e) (ReplayFast.packedGroup 6 0x14c416481ab06720e5464784b51ee142661fc8c13171237ac076818681ff2b8437c87db031203fc439509790b6272284ac335074e371a849cf9d1fc5424627d8dcaa11f15ac2dc508d876617541b584d0a1170ecc844c35107a1421e2db85bb0ad6159425c8c7ca10b19a43905083973e0782840cb33191e3dc471a47b38f662cca66dc4bf19b5075e0eb8660a0ff0d541ca507d876213f41ef8d690ab141ee2888ee4a0eb001c6d48b9f1846078451989d9155d2dee4e68b7b001d16662cc859f08b51fe60f084b520e904163fc8104a0f30ce44668b88a0ef28cc53950758926287a839c4b10ad216e2838c5bb0b6e12f425885631d5d41be4ea8a1ea0db1bf43838704a0d70b141a883948bdf17bc62f8be8a0cb08a47575059935e416282fcc7d1fd541766d485311bd22fdc81650598982288282ac35712e5414e3748046a09b2f6416e48b1912222c2825c601001d215e42b885b0e0940ce4d7902f946628bc73b502d9b5232ec6f489af08ce24ec64850199e060e7a789c891111e263272ec7e70fb61bf271dc9291939385e01c800e9af724a44b94c81923228145464c71800e2f925fbc93b209d2fce3e1886087772e8c50f8a2113b627644d78b551d5e0784116828084831f5c34740b18cd21b0a04cc90d189d011e0238da70162374c02380b105420a5404c815d1d46090408b8fd900b616544d083ba871b2ac41c68ab28777369473985f706320ddc22d4241808e02c4150809902ba40ca112ce5d0b75026604c8ae10162011c817856f0776047411285b50b7214441fe89cd014e09040cd43bb813215bc023902f05361dec57083f70b72312c6248c511b6a3c0c7208e5b044a037408d81171fb214941d28241066a0eec5f9882b12ca21cc6c38d9715661fbc4ed89d909ae323c4818d4714863bec1a982cb07292fce0588c870c4626840588b238d821de633385f6877702c4184422598a2396c0589035008e0a6c3bd809915c202c40cd8e3b048220ac2fa88730fae3c6a058c0470162369a10bc8c111f222444c641d590223c6a058c0b103aa2c8c0ea80b11982011c14d81d502ba085c08e829501622714262877901322ba41128bf3199e3a2c29485b50abe1b3c4bc83bb1ce5085e04c8ae9008e07540ae80b105361de45fb811b0a4a085c26284090b76314472d8bf30fde412a5fbc09915d2011c0ea815d01620a6c3bc82950a4a085c26284090b76314472d8bf3044b1f5c1124bf390e61b3c40f897909c733c436143a781ee3d6a0eac047054202c4023829b01322ba42b78295042e0ff426286cf0b7240fc6258c49189a31442948e391cf2393472d81d485d711542ac41d581061de4108820f0fde0e9403c81a1034621cc4138c8f07d6346c70b8a9d1466308c0ea8edf05ee3aec06083cc842f2714058c04705420264570804705361de481780b1042e046c08e8fd90a4a00e41d38409010616ec6268c511c9a23345648e5b05d50e9e023815d1fb2045c08d831100b616546d28ac51585085e04c80b1023604742928ae11e46314472d8c4d1592233472683f71fb200e4023902f0eee085c04182eb9dda35e210bc0b101ba046c08e852501322b847918c4b1b6a0cd43bb8047205e31346288e5b074a2b246248e791e060fdc367856f1fb200e410b894512e2225c50f8e2513b6275c17543a58fba2fda19ac1a30fd20962175cbc3191e0d5c5f4830b0799085e04c8ae111c62b0c50f8a211c4a3c4c47f89d71ba221cc6f487e90fba323a058c6cf074a011c10b815d052a066c14d902f0eee026457089791b422cac5f98335189a0bac0de85951b4a01440588e4b004e0e9a175c5bb0b7214442af8d7b07663b9446382ea866b36844bc8063119a138c0de85951b4a0bd402883351c960b141d343a58d9e011c10b815d052a14940cd8063053640bc3bb809915c225e435d84090b7631346288e4d119a2b2472d820f1dda0cdc0228d78842f011c14d83a50d9e38ec6388de71c9225c44b58217115621ba638c099008e0e943678777052a2b8459580990ade011c14d902f1c76018c5f983fd07da3134271c8cd1592138c19c88a11441138e72688cd15923bb403c8211034628844e08d1d06722f8c16e43a795063b921d2c04701321ddc81782950ade0a6c57083f70b721b3c6268c511c7639344668ac91cb6018c77683a712e20e9447143a78eee018c04c8ae10ade011c81783f70b7231347268eed18a2396c56488cd0d9e057c35d83a5866e0be46bc405d991e346c4e08a20808f01740238dd2828b1f6c1d24047808e051415c4289901e348a0a2c04700ba02642b88ae305123a8c58d83a701ba046c08b811d1fb2138c2948a07007220f412f84c90b6a312c6248c4d061217dc4d08f03035e3904466840911fe3f1416482c705963f240a287c59b521ea66f4853992be365a1d3c04700ba0a247518881074d0a2604c8ae30ae2011c02e8289023604747ec83f70a4a403401c8c49189a06bc73c8a031c82138c41e814d12ca0a141418ab31b2e0f4c1e88edd0e86088c10f83570a72186c5ab8e8918c631ac4d88007174e0b543d4848f03c11ea626481d103462d7c60e45398d561bd43308c711901138e7ec808f022e321c7df89a11ec50a26023825f00ba011c75a9035033604bc264805d008e365404c8ae30ae214a42da8c49035e)))) (q (q (ReplayFast.packedGroup 6 0x312c78188ff0ec21dec3b6852d103636f406e8ed5030e00e40b480731dd60a146a582cb06620efc17b839503c2147c2898d6c8a5b1db43bd876101e2061c031806719ca289c42b432d8c3e0cb228dc12f027a1b0484b832d8c7e38cc3474297a0a617dc33388e112e2321c6e98ae1008e2cac07f83c1104e1af440f832d0a5a146c14b857f03be1f5c5338dbd01ba28547208aaf13b6276463e8e5c942b0c245c2909e83bf0f042fb866711c225c441386bd052e15fc28d852d103e03fc6e988ff061228544b08aa101ba0e4c1c786930bae324485681de9b8315fc0d78e791c820a141e58e3505ee41d2648c0ed01c22b841fc876d135a21cc0c18cc5199e22947228b5106652a864b0857f1ba62b842fb88ff06120fe46e0806300e6019c03e87f903be1d743b0864d0bae3b444d5893b0596324c6488c0d1aa20e645508a6e9da325cc6f48bcb1d5e36a46b282f706aa2d3c1e541df95c221cc6628ccf1986331c71c8e951c822b2414281df135624ec50b8a9714dd077e4b98bcb03be3aba3fccdd315c20c2437b86f90eda21cc6678cc71d2a2b2414283c50ff212d46b64dc192c22b841fc8187170e2e145c48e8f1e0639044668cc910e61d843b68bcb12760b2c8168398979725cc7908eaf13b62aba50acae111fe0fe43f38dc117da330c06e80e101da0e1c1c9838f10e61a4c1e881830eda175c6088e71179628544524dc195c20fe43f38b851986061c439806300e61d743b6864d0bae2f2c4d5893b0596325a5e5cdeb1da206223f3ce7921350cb682985f70cce23844b880471ba6321c59583c1104e1af440f86c101fe2b8447f830907f22f2c4b0832d01ba038407686931b7a17c43eb8f8910ae1cc42bf87e71b8221cc856c77b055139c619c833705962d426e0ccc5199e38e45a790ab16a23c841e5838b14e91f9e570876d1b8242b2196c9610bee199c47089710782209c35e86c101fe374c57088ff06120fe419687d70fce1f6c6de868f1daa175c0b48f4d0afe25cc1f587310ec221843e68d6b06a239c484fcf15055139c61848b87170a2e247818e7915920e541e5832707890cb64b0881f15c239c48558973215a0cb42ba857b153e3abc4d78a72865b2b8473890ab1bd225cc40f83f9213e061c78a806300e6019c6728da910ae0d5419687611e420fac539822b141e32e455783bb97aa358a196cae110e633146678cc71e063a545648395065a0eea856cae10eda26b44398a73198e2a5c5648a16a13f2b845c28e8f1c82332443987610eda3c848578aae9ce3207c57083f91aae355474a8b8f1cb6061c78a887300c601cc033875d0ec21db43268ce50bae215c7a68cb91a9725cc6f483eb045636a25e5c81f0cce2b841fc8bcb01ba03b43498dbd0be21f5c42b857f1a9642ac7384bcb8cce0fe45e587d70fce36f43478ed50bae05a47a6857f031235945a78b8f1bd601cc0c34bcb8cce427c2bf8296904f17dc311863f1daa32821e0c0ff0bee199c47089711ba62b8447f83090fde14c41e090ad0aea15ec4138961153e2f2c53990ab135e39da413c57b0aea15fc29887ef01e242cc41350b79462089c53990b5935e030a0d9ce3d172206ca859cae1170e2e145c48e8f1c7239045648cc910e61d843b688eb21622a6c5188a5f0dfa28642608c7ca1632aac857ca0f14e542b629887ef01e22b8447f83f9213e25845e590ab12e637a45cb90ad00e6019c03e8da906aa42bc1ca8c0b1792396c12b8873044e1d843b683eaa15f0ca41e58c11182e36d472d825910e61db45c650ad81e20fe40c38b8717123a3c6da8f03119a332412c88730ef61db45c68395205b0efc1994bcb8a621fbc07883f91aae35546a88bcb181a2e3c72d825904ae061c78a887300e6019c3b690a9044e2d148168c610bd142a63b6876116761bf4163907f1689427e57083f91a9642ac84f818700e639c66f58c17182a396c6b08e70a13f2b845c2909f1c8228c45584d4b9aae352c5a7909b9c820f445588aa186a228b448f43c181e203fc2fb8dd311fe0c241fc882f0782209e78a829c878b17dc47f8dd3143e2d546d943c1904e208c41785310fde2b845c38b851b6a38e473c825904ae42ac5508961153a25cc53989ad07d503fe2fb866711c225c46e988ff06120fe4097813d027204cc36086c30c4618fc40f885719421a3c38380dd1daa1f5c29880ff0aea15ec1e083c51ee20e5460388cd03020cca7b8c2c9058e371207fc531026604e457083f9215242ac07f8c03180e3904466818912c20f240c08de91ee20cca07fcae10a6242ac0998139027a0fe484d81891aba36d40c080ff04b1426e4b083c31bd20e547b8c2c91b5103fe570853121563dc451880ff14e61dec4d7909aa15726ac49d8a789ee314c48558ae1071a35946b18e451cb621cc3b0877b1ee21bf40d48b44a1572b845f78cc51aba21cc559818914263c9c7a650a9827a2b846aa8e5b10e61dec14e50a7825e04f442b86c4a14b30c40d58caea1470f4c850cc1517a5427e5708b87170a3a3c7818e4119920e3484ec76d10e539c6439876d03112a8676f8edd0a621fbc5708823104e218c5398aa11bd6000c0d48e70a13714c43f78ae10df228c407f81891aba35946da8e391c8a09645398cbb142a40227b8c5311b6a3c0c71c825704b23dc475d8b09177626b483b82349ee3) (q (ReplayFast.packedGroup 6 0x379c489891505111e062fb88ff1e9e3a846e983091e5e00b402387c5202a1e0475147c59e9e0c246e98047081e149c78f8c491c82313c2fb88ff1e5e00b458787c501ba03c407080ed03aa204473485d70bea1a5414c866f0ae2003c01c8da90a7237a44d5893b059632523e2c02d1e9e3a846e98309008e103c2938f1f161e3cbc2fb88ff0f02268446a902d00fa019c039888120a60aac20785271e3e312472081af11fe345c2eb8f4d053e20f42b88283043e1f1268bcf1b0d1e37047ed891d053e05c468b505380fa04fc14f502d989e3a3c62688cd189239042078187066e0ce435286a3025e04ec09a82f505920b2c6d28b450abe3e2e6cb888c994b1d7443487ab07891e0620785271e3e313456488cd189239e46258e3915de15bc0a0896516da0f441e98edf06aa0be47b8833900fa01cc5a88ebb135642ac63d8ca514321c244ec878098e331c418541d581ba03c40ea4f2f9e9e00b46438b1b0a4e2c84023840f061217dc4d08f1f0cce313c7478f771ec6018c3238f2f030d3d8e7c58f631a7d3dde06e80f1102236f26efc8491bbd3d7633288689e9f00b40238b271bce40547518945190e3c4c1528dd3061217dc489891514f63d0c1448ad71ae13d0e03e82b69e0f17d43264d718afe20f40a083f91e162e145c481af1cf2390446689cf16da0f4c76f83d115661d0c02283551ee20ce426084cb1ae129ee016804701ba03c4783402d808e1b5c016434382da0d0a016c02d20a64054588804714f625dc2fb82bd1da3199c160816d067932f67858337067202fc02182c7197529ee023802d20a640545888b0315aa1bbc4d086d70bee199c65e8bd7144e17dc65080dd1d420c2420185272016312c6268c4f18a236d47818e3915923a3c72d8f1514f52f5e2fb86670be218fc5eb4a7b8bee199c1848ca10d1e03743eb818714f6018c03380730eba1db4326882704ae096485487bf044e29cc4d78cba997b04bc09e833c94f717dc3338db3143e21cc4d789ad0e7a207c35e86c3104e04bc12b8259030e1ee400a8b089083210414bcc31197900b68298047005a3a8c56a8297162a2c744d08ed10dae17dc3178ea3134223843338a7b065a0ecc360816b1a013b4636b82409b8300341bc80c91a2f3c5c7398c91893a0c8240bcf1700be1932296c7611b8d09062fb88ff0612105475082bd0cce149419681c10b761af43608c49189e3144097816b02ca06bc7208e8f1cb6003c29685f5048221ca14bd0531ba60a5c02386d7102d2a86005800d0155205e829802d1d462cac4bc83090bee23543178667144e3d0c3fcc5f50ba305ac7a74297a0a6374c02386d7052d0ede09f813b026a3aec5dd8eaf046a276c5188aaa852f00b482982bd0fde0a5a15ec5f70cce25e441386c102d6059476a8817001d0a5e829802d12f217dc33381c1008e0c242058ea315aa03c429882970ef601f42658873198a333c6638db51c8a0a8c5c78ac904ae0cdc19c820f1e160f1405f82290086123c7b84297a0a617dc333802d12f20a5c6508ce30c9633ca14bc531008e03c4829802d12f217dc33381c111fe3a8c1848b2b15aa3f6c14b812f02da0594266800f002200ac017868f0ba23c2c03383b70eba0af21dbc30910e633146638db51592095c7958221043e0f1475d84c1096a3aba15ed053005a25e42fb8667038223fc75188d506122cac3b0876d15420af46b5835106ee0edc10d81cd0ff23cac1118bc1035e09fa3fcc6fd07d62d1463a87f8857b09a422c850706420af2550c8ff0f561f1c37e83eb1ad62d1463a83510ff3087c32d825716ba2f1a2e8c531170e2e247478db51c722b2466482591e5642ac4398b3b0eda26bc260851b9df6286214bc6670d821b0c30f863f0d1e1f0c430829c8383207c417816d0d8500b602386d720a6374c57085f711fe011c18483ff11c2070414b802d190e25c43338b1d065a146c2b783ed0d821af46248c51103e06bc73c8e5b10e61d843bd876d0ba240ec092881b1b7917460b488571a023eda0e0c1c10dae011a2a4c575146630aa0e0d0530bee199c14b8c871342289c31f86bd103e192c2fa8dd31656011c18483ff11c22b6c01685d1024a15246de82c505e211f40e08f8916ee1dec03e84cb10e60ce43f3ce45199d174682982970bee321c4d08a270be2199c31f86bd10ae15fc40f86c10c9619242fa8dd3165623fc023830907fe1f9c56d802d154233846de80dd1a02061c01c805500e601f42e885cd043606740e5847d08ba0ebc1a88c290ff2324443987611a2e088c6b6ccb91eba094a68bcc8f18621bf46118c73168a0bdc32d821f0796031c60b4c91998a330c6da8dc1043e094a550c57f07fe2b6c5c28e8f035e39e46648cb9050a21cc110821f04461d843bd876d19e6323c6178d0117fe2e7c01c83671eee0782513c66719421a3c0928d010c461b0435e84cd0f86345a50ace8f030d1f9e8298297190e04bc2fb89a10cce1b04311863f1a02328214bc0470dae0a5a3d9c57f15650a5e8298dd315c217dc4708309008e0fe464389710cce0a5c58e856f1d420fb46248c4d189e31440d78ac91d1e396c28d832d0d821af440f87e7142a21cc6d98a1f0fae1c444ed89d91b7a1a3c06e85f1030e3c5442b80671dd61ecc1424a1592c2207c1fc8ae10ade0fb46278e8f189a23346248e41035e) (ReplayFast.packedGroup 6 0xdb41b5800f0ab2004422a845d037211bc2d38da5025e061c06f88810d2a392c33287950436073413e8249044219845ec82dd1356227453c46619c7a0bf459841e5804a025c01681e510223c6c34a8dbd0cd2208400741e5808e059c09e802d164e100c0b98025161e15c458d8b21012e1cb40f28661099f02042674661805a05cc0128167008e2b0c47186671b7a32846a788091dfa05ba267c047005a2c9c0b38403027a2c3c2b88b1b0e5a313c747818701d6037c04b8b21004a31344668c491cf2312c71c8529098e0cdc17b90bd06721f5c3ef82c50e620ec44758351113a0f444ad8b5083cb31344668c491cf2100c4a2897107a20d441d882c51eee0b8a0b9c02520c6342a012c04702e61b4c2678173005a2c9c58d8097024a14a468080dd008e059c587857116422b544bc816b0f0207943338ac30102105426380250b6e06fc5a1877d18963134627819f1b6a39347478f2b030e04c454441e582d625e404b86c10d1e18b402f88a9031e2252012c02d099e25e404b8d0102d619845938b1b024a14a406e804702ce2c3c2b88b2115aa199c3328ac3082a131c2db8c4b189231346278db51c82233474783370672061c17a81311e2e36941a8836b0b4e12140f2849710ea1b140308849004a1c1243ac0390c5a18ac02988950e0a086c44b8707033a30a41288273031222dc18688ef17c91e063ef88750c561b12330c8790f01133e0b9802d164e2c6c04b81250a52340406e804702ce2c3c2b88ad5080604f42db8c4f1d1e061c04086d313422b0c3338f4f00b221f435e4173812e340401c802d164e2c6c092852901ba011c0b38b0f0ae22b540b9883d027e3a8418485b5082a312c6248c4d189e36d40d78ac91d1e3cac5058283030e0f1410f80730e722d1437e870f20b505ce0b980971a0200b44bc906302d617dc33384ce82e700b45938b1b012e04942948d0101ba011c0b38b0f0ae22b54201813d0b6e312c6248c4f1b6a06bc73c8a031c823a3c795818700c640dc4b2883d02e6282c1e983d10506361c0e682f50442087c517806106ce181c5ff86ab18ee198281bc02d13423d8a0b3c02d1642025c023909b215e059c0929036a0a71b4c7a64167a15e426c0168b21008e059c81bcf1b1e9a1b4c0168f1b1e9a05b44bc8daf1b7a2b0c45486c5118a23e27a6c0970bea17cc2fb83090c5e40f266bd0370765059e0168b27163614a402390c11e9a1b4c023905300fe42bc04b8d0102ce426c0168b27161e2c844bc8daf19aa1b0c799855f0d12199c33288c50c562b0c44a8705082a229c66b81bea183414c02390a9215e025c6808167005a2c9c59090530992011c58d85f70612063c20a8f1f05ea31344668336a17f19ac2fb50af805a42bc14c50b3808e342c03f90bca15f00b4593804708062c8482984c915aa2c3c2b785b9189a233484d90af216601fc36990bd812e1a546de866910de0b1419c8e42a167025c84d802d215e3c6c593804708062c8482984c915aa2c3c2b785b9189239e42f985f51a1605044b283d106a20ec41d98477213142be0168b27008e100c590905309922b54587856f0b72313c74780dd215e00b406e80971a0200e4593804708062c8482984c915aa2c3c2b785b9189e3a3c6268ac91c9a42cc03f877d00f2061c10781331d762e8c7128a1f13b6078a85dc73f07d61f8c85cc7b904ad42ce31189a11e6542be0a090ad9d26061a854c07d0611427e003835d1839426e0168880a1330bc41845085945e41d64838a74a0c700b443a87df13423b4a829c02d053d40be821868e9eef131c04083389da7187c76985f69a2f340434581690c560e724c8c0cf0ced1e0636186650f29025e0168097161e011c3c08de70da637b204bcd17012e1e044c880469797287c5108aa3135a26ac5e54d17808e1e043698d169d3b394c0544d179a2e00b458d8527012e011c3c089a11586199c7bb8e9d00fe220434a868f005e0aac816cfdb024e03246b94e9d95aa103c7978f4f025e05b40c385711d393d3e43e86c29e5f103c7918c4f1d6b3a3c0c38a7b825e04f46d786c283ab0d5c4948a2f1939025e3c0802d03aa2c6c4078eb51bce2304797809683ab075453d8781008e1b4c8034a7b83aa29ea673c6910d7a17fc6ef4a7b8f02011c68b840f0102131c2938f1f189a233419c82c9066e313c7478c4b1e0629ec0c386d31b420bec17b813309ae24a473841d58f02011c3698781005a2c840238d17081e020426385271e3e3134466833705ea313c7478e4d1892390473c8c4b13423d3467388b11e9e4084097816b02ca061c00780dd01e2075434a88a90bfe199435a86b111f21c1446182ab0eb61df474d50218e4200348104f4f902221d40788e3b025e061a673c40f06720b2c163833705f60bdc8178ce69e9b00b44414e3ba10a1b0a673c40f06720b2c1648add0ade339c0c38deb01c2256c7384ce786720b2419b8133077a0f246738e710c9e38ea04bc80f1c42244c48a8097005e1a3a797c8f91162418a734c40b01021f5c408853104ae087c15b8b3f0efa132c03c4d178f02011c3698d169b8328bc53a4d17805a2c9c6f38971112e37b44a282b720823adc26580470816368453d87810efa01fc15282b1027a15fc0c39099170a393473c80791bd51f163eb88110a6223aa3c0c02d0bee374c47087811636))) (q (q (ReplayFast.packedGroup 6 0xac012843f0872323406e8f5f1fb6206c2a68a8f13523d3c09e8f1517122b246e984cb15c21dec5104f5f804a268c2fb8f4f0cce0cb42ab86c09e9f00944d185f70b26199c7564f138dae3c4a7a6c4b51ef53c96286823a9e2700ac374802508722cfc2c985f70cce0cb475686c1019205bc7ed82a89d5b216c42b8e331f192cfe4d180248b2717dc333832d0d7900ae374802a8ad735cc2abc0c902dd14b60b48592805700ac6e944878cca3f8a0d8cf5f044206c2015c6d7005507ce4d5893b10f100ae2b5813d15da009421f843901ba0fcc01581f30ef601f42658f15171239344668ac9042231ec2fb8f6b066e0ce447f89af135a0bec164848683e70aa4015c56b027a009421f8439191a03741f985311fb61fbc4d183c10bee2f5c333868f1dfa00ac0f9807d094f3c5478e8b87171236d47268257043e2cfa0f9c7ef07e6155c326861f0b86173c10d81cd03e612142538ea51596207c6708a2d0e0e14b40c38b871d1e36d471c8cc91e56095c1108eac8a5b1fbc576806700e63c4c5e78cc504fe21cc111821f0a593c4e6da8e3904ae29cc4d7842280571c9c0158ce1024e03243614efd8c8e3e02756caed0c9a187c2e185cf043607cc24284a71d4a2b2c40f8a2d10e629cc3b088628aaf190c2ab8e9b99c21af22b5c6d70ad63b5401281690c462c8e4d18b228b27009404989a31fb915ae36b802508722bb421f8c8d01ba0a743bd84cb13460f042b5859310be3c547528b8913aa39ae5648a1e980b3c0c0ea456b825e009421c80ff13463c942fb40ab8abe15ac2b283f11ee20d4419c8c050729008e01180aa9b97394c1f64dc78a4e3c3c8054d9f9e5604c46e347658eca386268bc9ad0ee22882685c45714b62a32646c9a5004932160a089650ade16dc6248c4f1cf2390474783d307a214e4559818706aa276c0388c70805b00b46114c298a4e15bc26485b7189231346278e7915923a3c1e983d1030e0d540388da91d762fa41f589ad1436275c4ed830a974315bc3be8c8494ff31ec5e1498d92c237a24b4cc8f11df351c52143bd872a0ef41984879859622923c0c3a510e61fa477d895b0719133e6b5889483cb09cc1e941d586ae24a41cd416792b6075205ac9ad0e31025e4b08e6a808f0b2c1cf402d86aa36a2012c0251bce00b44bc8ea30da6011a016c02d012e00946f388c1016a059c756880903ca26347898917122a0ec41d98693006a11dc301909883cb059c04b80251bce16bc4b488a911561a4c1d880d910dd059e05a804702e6011c05a83e1008e00940168167012e049405a8de71182133c3c081e490eb203c5474781931a3c4c5718913122a06e414444cf808e009405a81e502ce131c0238025005a37dc06e80b5028215bc57185b905d7313c74781871d260a7a0b3c0b5008e059c0b9c6d31ba5059e02380b507c2025c0238167016a00b40128de702e60796369901482e70ffc0928d01007203740a088c1128a2634789857f107a3d0c47f8913122a061c1448b8517122b5c0d78e791c82273c14183d11dbe2acc1108223043e0d9c4ec8b5517f62e846578453214a078429784bf059a2d7a0b3c02d054902d604b80251bce25ac4b888a91156059c05a812482cf419c34940b5805a025c0128de712e222a464380471c9202041ff8ded200e0374680816715c615bc26383ed189a313c72688cd1d1e061c0978e611b5e05cc3478885053e1abc3ae80b50b4905ce6d78d170fbd059e04b8d010072037401680251bce25c444b8c87008e392404083ff1bda401c15b877d09960a947308187170a2e240d78e4d119a0844776836f00f20ce40d182dd17c61bf42bf88351f9100960168047004a05cc0f288111e36414c04b8025005a07944088f1b008e059c0b98b0f164e15c45908ad512ca22a417583e18da60c22175c403027e0fb46248e7907a20d4436983b1076617d42a782f083cb011c04b8ad5005a2c9c5908b0f1636059c0b981b9004a15c41758415098e0fb462688cd03ca02047a688811e35079620a86d30bee0ce43178d9e837314a409f883d0ae2100c4b2872d189206bc73c8e4114160a0c1e883d31b0e2acc022848f0442088c10f8a2f13b20d9c5fd8ba1195e30c40f080710fe63c720b9c025005a133c408869502e632340dc897902d620820dcc02d099e20445938b2103721324012804702ce2c3c2b88ad5080642cc5f885b882e7025c012802d099e204434a86690cca36f478d8173164206e43be804700fe2c9c2648167161e15c456a81e5001e25e401a86011a822b0c1d88ee5112a212420a83ed0136118c46288c3118e1b1462683e11c9a3a6c25444cf8f02079400484ce8f0306e40b3802d164e2c84264804702e601fc3be8ad5161e15c458d85290b6a3134726820f03a2073c77680791592233401280971442287c4d589d710ea2b0c3c0862f194200d41d84875882a0cdc19c830d05ba2f6c5f241b9805a0aac0dc8009004a00b4267897902d6353c646882190fa1b12267c173004a011c2678781805a2b0c4718dbd1942202430141b9805a0aac0f28173008e0bac04081b885d700940b3802d16362c3c593809714fe372c84882eb0b4d06e60168b27163614a404b81e512f200940238167161e15c45908ad5082a131c1f68c4b189231346278e39035e2334747833706720bd416283b11dca) (ReplayFast.packedGroup 6 0x39c42118c7d06aa2ad42b98b4b0d4e0a0a017c025032e00bc0b9802f0da600ac0df880f005e00944d18c8d01ba0fcc2fb830911fe17bc5718ea11e1e11140558299055604fc2b88dcb1e2902ae57185250b76312c6248f03035e39040558067166e01f40398885053e207c09f8571050614e4110821f168a32bc4468bfb05960da41ca40ab95c616ec6278e8f189a23346248e4106720cdc0c386a305960b2417a8043025e04d435280ab168a3e2a2f7c309005e00ac06e802507e610e421682eb92ca273a0dfc02f20b60bac017802b01ba00942f781be85d700bc0128ddb1a02259417545ef8612268c1f988310a4e111478f8c4f1d1e17bc50ac299055604fc78a45ef8612149c78f8c4d1592312472081af189638e46da8ea10bee23fc56b85ef00ce01f4039829f027e282c2b88f2b050614e41e2821f0e722d144468bf70df917be2938f1f189a233419c82cb0a4e3c7c62688cd189239046258db51b8e0cdc097813b026a1a9417a80ab1da106fe0178025085a25946b8402f804a268c0158c8d20ce06fc40785ef1fe61a3c0178ff5151e098481683a88bdf32340158025037e203c83389a301ba0fcc2f78ae3142a10a46ed8081098e2db42b883ed189a313c4668ac91d1e0ce419b818705960b24163804302622d140038d1d17ca2e4450f8a190ee227025c8c9d713b60c325b6c2991b5e05b47ed88850d8a2cf64628f58942b17bc5718c8d005600940df880f20ce268c06e83f30ade2db450a84350752340404083ed151e313c4538e8f11f2061c4628e611e65285683380251346111456186670d1e00bc81645ef991a00ac01281bf101e419c06e83f3087210fc21682b1054a172415b856b0102132c09e8a8b0efa193c3338665030e296c5c484e71c9a3d5c1aa8b4a837f419c01289a30056323406e83f3037e271471088df0102199c2b58add0bde376c8318527142a1a3c442802f0c06207c6d7902d0e0e15c476a82ab1d7e16dc01c8c49189a313c7208e4d119a3a3c19c818705920b1c0988b3d166231b41044a1581ba2044857812f02da3a740c345ef81ba0fcc2b7844514f63c64092456b934610b41528f770ad506fe833802b191a037401283f315ae42442f784351bb6049404084c70ade14a47738c4b189231346278db51c8239344668ac91d1e0cdc0c382fb1cc20f2414f877d037e31ec7b445ef804a00ac833909115ae268c64680dd07e6149c50a84290102131c78f8dc7189631340978db51c9a23347118ac906720cdc68b876505960b2416380430bde42bc4428daf0262367c59882ab17221df40da8210a15f20443458fdb1ae517be3ae887b143e1b144eb89db0c0e0c342f7863c942b009401590672122149c56b89a301ba0fcc2228a151586199c797909b8ad6426603f829ea1232b5c4d180dd07e610e421f842d05620a9415b8f77010204f4298877d099615ac0c38b430c9e2e1c5c481671b6a2b247958a7ea0cf00944d1802b0bee3d8c3338efca0c71e7c43d86c302da05ac15d8ed4a0b700943698196a0a725cc693503781063d5a7eecaef0a4e30647c0c5bb09920a7a7bdcda91a8e37a452289ab14e13c3e57180dd07e610d46ed83a90ade050454583ed145a31246278e411d1e361c0c3881f166e22125b6c299055604f4264807f1e1e16e24e7c141056e0a947a184cb107a15fc0c38b85171206bc73c88cd139e0a0c1e88b6d1dbe073c0628c859ee20ce2418c5270d4220c2396c5270a520492175cad70056037401283f31eee32146ed8125028215bc0dc82eb0e5932167bb803915ae03741f98fdb0a4e0a641558831027e15c42db8c4f1d1e3c5464284289ae300ac56b80dd004a10e421f842d054a3d0c6b84a1581ba3f6c2938f2305320aac627813d00fe28527bbc4391fb60ac2614c2c709820ce2418cad707e620f44188837053e13242dd8c49189e39e47478c2908521a8c78a4c2995ae0fcc0a0856f088a0f441e9818706aa00fc0388c29168a1dd437e4ed195ae06245588ab31b2e1fcc51989db111a09640d68c7c997b14c456b8f23189e3a3c6268e4d189239e46258db50ade06fc14f813d030e3b741e883d300ea00fc31d835515323aec25e84b11d5d06fe2b7807f0efa06fc2648079041e061c0d190bb100704e40998eba80570094015819685831b3c52386671f6a38cc16042bd9006292454241c188aa0dfa015c02b03821b5c37482bc83831b5c0e0802b12f2009421686e91da217da0e0c02b038209065918025085a2ba44bc8ddb0dd209020e0c1c116471ba46e941c18fde0094015842d15d225e46ed8525085203741f984c720161ba46258c4d189e31446da8e39119a2b247478e5b04ae096485585f70cce070443987610ef61db44f989af164601cc8044b23997a2c2403390b693e729cc50c89d71e410b0654289c3138e2a2c1bf8e5909fa27cc48f889480571ba40158025058214b409242c18dae0b021d1ca4915150b0601583a315d215bc1608b2306113d7e14281cf1f912c8e06e802507e61114262807d1a0216e43118c4f1d1e061c0978a27964600921d1c02b004a0e8c296c44506110e8e6f68025074617dc5eb8d6b144e291a160c309005600942228d01058214b2015c6d700553c4e42e8ea48057009401584391e261ba46f68f5f0bee2f5c7ed866710361a3a789c6e91e26)) (q (ReplayFast.packedGroup 6 0x9066f6802b17ae32842fb4019804a006421786d70ef2009400c8241085d1e2601590468ef3009400c842f0dd2009400c842f0dae00644bc802b0ef21fe23afc6cf1ba5052e0a5872b85f20f4a048c1a11be63aec51e8eae8033024436780188aeb0b2c19840198032374a29ec14d0529006604886cf004a14f4220843b08860244646802b07e600647db856f15d220ac1f68c491c82361c51685751b1e164e5428871151515d6574882b0032131c40d82250ef63d9414d4019898e15bc57489651056149c2d98c4b1892313472088cd1592361c5598a31145e2d5455989d914421db41f5818918ba24ec16588a5067200642f4453d8dae0242134c513184503fe0a18ec0812302440158dbd1c42024401586950c9e323424080ff04d20094221843b0a4e15bc2208adb07e6131c3bb85b31896313462881671592396c82b88230fb621ca240c02b1e361a546de8665055222b439483c113a238821e0c2a908ae11ec52d8a8a85532a143af8a8e81ff02440158dbd0dd217da048c02b004a03fc04882a9078220544d18e2111be328433386030012064c6b943c1855203fc048802500562cfc71088df11a6328433387230c062fdc004881d0e062bfa154c0ff01220094221843b205615bc574844107e6131c2d98c4d18a239344668ac91cb61ddc154881b044a20bc3c48339066e0b1c17c8d7905350aa601284410886131c21d902b15d20fcc2d98c4d159202443bb8a1f13b61d946258e390fae345c475892914fe208c112409180562cfc13485931c6617dc3a78ca10122289a134c02b167e17dc65086670bea3efc50a41df811e3eaa07fcb2301fe38cc40d88150fae1ba45708731005600941f983090c3e2cfc2c985750bee3d3c40f88ff194215fc32585f503be3a8422285b9189231440d78e791cb621cc3bd876d2075077e40f8ae1191a009421c80f104d21dec0ef426981e215fc40f8ae10e620fcc2e485cf16ee06740e5848108ba2a1c516826910e61db41548f0b00ce01cc1e0821f1ad90f065a28c790dfa197c1118cb91d2a30fa154c57f170e2e146da81af1cf239041298285155e088c4ed908084d303c46628ccf198636d45c78e4104a63c2c557806700e6276c21141df90e63a4478a40ff96461ba456d87d7005600941f980ff0ade0c2422283ed189631246288e39035e39e47208e5b167e17dc4708ca10cce18fc39185f50aea1af440f8ce10f86215c4398eeb050a1d843bd876d03be0d441e58e3505ee2ccc0f08a31045a2e7c5578c1d141e148c53941df9ad609a422b853d05e20ed207fcadb0fae00941f98439087e2cfc07f83c103be17dc4138f890cce1af440f885b05521dec265807d10e633146678e391c8a2e3c7aa833907223c52154c02508720f0415445fd8e561c142ff85fd1e0a003a3fcc6930ff228525fbc19319a12db651882230f812bfe7c486311d3528760aa8669142b338c66844cf8cd21a4c2f987231f121c146708ce30f8e1af40688621099d08963eb902b0449238e0b28f7e91af215c0af86c48f13020c14d472b8c5218ac82588948aeb0504853456b970e2e240b38ac920ad0ea65198a310b0905ce2ba872a805f0ce419b82f91ee100ae0128173032e0ea44e28c8d0056268c017856b1c421b4c42786670d861af402c8df11a0227d4222872d87b63a921d4c025032e15ac0b9802f134600ac64683f3075210a421a8ac311ae238c3968e8f189e3f744078a4715162a14130847b13a20dfc37f845914123962396c6d301ba213c33386c314f61af40c3805921350ea60cb83f30e5a1b4c4078197109e22143c483a9024a34045458a8f148e292445388950f2a231415d8f328f13203c4278885032e11145b687891daa09840b58a8b151e3cdc52388a7118a22523c4cfdb05761e243ca8df11dc51cb604084c701ba2bbc39686d3189a313c4278ac91d1e061c09786c30d16199c33288851d86273e3ae906e8e5b1cb478f456b82e6009422186d30ad517be1108573050515ae01585ef1c42009422181730cce15aa418c7df10ee1a9e4fa8ea48bdf05cc012843f088602042168439005e00ac64680dd07e60ac415285c9056e04f43be84cb1e2a2e1c5c48db51e0639344668ac904220dbc19c833703460b2c17d81bf101e2a3c4d48a21143a2bfc80f8cad1acd06fe29881d51e5637820b9c02f004a268c0158c8d1ba617dc46a88e1061205cc0cb81bf101e291c5458a8504c20ea423d84450b2e27441bf8acb0dfe116450441bf82e63a840128c8d005600bc0cb85f711fe419c18488d51ba6268c06e83f315de06fc6ed81251a0205042948f1f1892313462781af1cf22b24747818700c63a4c59b829f0ada17bc442881f1096211414287050e0e40ec39c8743143d17be3ef868d0c4e19320dfc19701ba0fcc22285271e3e313c7478a1511fe03747ed81bf0bde04fc15d8dc70f3a018c442884b108a18cc7fc864c8bdf214c2d08885141a294443441bf9fb6149c78f8c4b1c7236d457780dd0fae1f7c12c82570e6206fc09f8f2b0442087c6e3806700e642945a28d430dfa29144d68a72837f21dc43f868d0fbe0a7c2d080231d4a1d543264173805617dc47f90670612374c06e802507e610e4221842d054a3d0c0a08187170a2e240d78e79119a0ac415b84cb06720cdc16582c9058e0be417b82fb111a) (ReplayFast.packedGroup 6 0xa7c7498f1d030e037c367c5f7066e23fc5a882eb17d51a6e0a085291e3e313c7478c4d119a312473c8c4b1c72131c577856f12ca1d3c1e983d111d64214175456b80660064408880f004a0fcc2b58429086a03c4184869b053e37b47ee807f1586313c3338eb48d3715ac18480191022009421a80f1085200cc4078aef0a521f5c1f98f23189638e4855869b128a2b0c33390991e5d1a6e29480f115de3c8c6258f0303aa31247208db50ade32f4768456b80321f7c42680331022203c29487d7004a0fcc78f8c4b1b6a15ac6ed897902da156c07886c50d86095c12c86290eae199c10e819d112a0a4445588a70b2a0a7c04d84828ad700cc01283f30032204440785291e3e313456488cd1c9a131c3ef884d0e622bbc21f8081066e3d3417c856b053e1df410787a71ffa078a2b5c02507e600cc00c8811101e14a478f8c4d119a1f7c4268445087e02042638339066e0be45778ac91a2e3d347268c4b1c721cc43eb88eb113a27cc4d7829f0efa083c03c8156894f05a47c1443f804a268c76941b995de11140dc42eb830e0ce406f80eb113a2d420abc2dd03c62e945f040338066055c17586d3003200ac5938f1b0d2a00947fc85f30b8621143e785af1dd10bae00c8b27005600946f6884f110a170c34a8f1b1d4a199438e8cea82af00641588019004a10b40ab843f08720fcc07882ea82af00cc012842d087e0064593843900560adc24081570efa0a9434a864f056204f456b84cb01e23c545c3856b077b1f8c120c83516d9055e00c8b2702a300ac7de4033804a10b421f801908720fcc3eb880f102200cc0a080f10a620a947a184a7056d00ce00c8033004a10e440880f1101e10b421f82b704820a9409e8f15170e2e246da8e4d1cd100ce00c880f0fbe1cc4012843910221f5c216843f07e60adc152807d15ae03c4298857f027a3c7478a8b87170a36d47818e391cf2096485581a31bd625840df40198066055c00c86cf0f11006601986cf02ae00640a88f8913ea206c012878f085e0ef471089a3134a199c7da88590d3638b45298ea50e92168c24b89fa8b271684789415780661b3c012802b02a2164c40d8f1b115200cc3c7844111f2230c1de842f134a268c76480191166131c2eb8afb0eee0fcc1f68c4d1c9a23347118ac9144226a45478295054e020c10789ed03a618f40ab87a6877b009401986e908850b062fe8f1a82a300944d189a5006600643c784430876054471082c100661b3c1de45ff866e0ce417d82cb1bd10ef60a888d311be388401289a3006600ac3c48ca10cce1c8c40e86030e06002457f4151804a1e3c221843b088210bc4d189a50066006401583f30b261b3c2638afb0eee14942dd8c4d159228844d482bd143e388c4668e4d0fb61a5478d8a85151e19a42eb88a9149623e41bf88b308aa11742378479077a020c1078f4d066e18f43a182f90c3a05444f843bd898e1ddc57d85250b7631345648a1f13aa3b245108c511cb6233462481af18963c0c811829b0b463a9440f885910e61c1438e85ff0436003c0e68039050a0a040a18221049237441de8de313c23dc23edc4c70eee2bec29285bb189a2b2450f89d51442233472687d71c66089439888591d4a135452587db01063bb410887a70672068c69082cb191227023edc4c70eee2bec29285bb189a2b2450f8a21119a312c6da829b104a168c24287db00f601bc40a825904aa03942118ebb136a0faa40ac71708d62c223edc33706720be417d82c9058e27c42118d2104aa1c5c61745938f1e00cc36785928f1f1ba4019478d833e3aea3bcc45d06fd1d3e2b382f707a51b5e1ed86c28b5b157c5694593804a110c22084c700661ddc21d852715ea10bc00c83f31e3e312c6268f031c9a23345648a211a2e31ec50f89af0b26020c108820f066e0ce4249874305f20bec16489f11a422e4c6458007036a03940ea4593804a110c57a80330882131c1f9843b0a4e3c7c6268ac91a2e1ddc217801905360a9c2638af50a4e3c7c6268ac9143e314472d87ef10e61cf463d8c491cf2312c71c8f031b6a15b44128c8f07d6340c4b3859319fe0f4c07b82fb037d164e0a1814704e63aec07b82568a7b1e3c4fa85ac891726b4245403380320094019842f0dae0902019c019005600941f988230ef2205421d844100662c0c7db89a3206a374c2fb88e11d42291c2c98a471f6e36dc38282ef0ff22bec40d902b0b763134564853d0ef6089450f881f1b8514f657d902b0b76312473c81af0abe1cc43c6829b029a20b41418285044a088c3b6864d0d0e247c1a8903885df1d3c3aa84d48067009440a844108761de4411801900560fcc57a8527134a268c6e985f711c23a8447f88270d2a3c6c32789190cd617c42fa870511e60bbc39887f90abe16cc6248c4d18a206bc73c8a031592396c01982a70ef614f46d98c7b143e26b44ea84d5103e217443987db2026258c45c86aa8067156c438829b0b32026c019848290e31fbc57a814d105a427480d482791fe2bd41f98827054e1dec112882d0529209e3eb852715ea16ec6258c49189a36d471c8e79159242ac413877b074e089450f86a10d46207c4ea8ec71bd5209e3eb8af5104e08943b0876d0536053480d485b8e4e2072413c82d05351f2e3e587cf09a9208e0128443102b1b5c3bc47f99dd21d4456547798032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x365401280330886006464681510876149422084c7085e00ac1f986951e36193c6d3856d0b62312473c8a031c8206e4646815102760094019842f029a110c2b6844100320fcc5718965107a052c55985390d56276437a861b18ca320a0a8c0250066110c22084c7085e10ec00c83f30fae203c40887df205608a457787311b4e15b4806814d189631246268db51e0638e473c88cd2156097c1d38deb12c62574446815100d62d141dbc0e5043e095a0a8cb431ce203940df40758c0e1aaa019c0750da600ca0a0c525201a3e02055cae31e4500ce019830880d30754770839b06aa3dea019c141004a0fcc0198075003232346ed806901560a6415583b702a23fe4422864911090ede03e813f098e2b8c2b8883d07da31246268c4f035e390472688cd1d1e282c141853906de3c540e781d101da038400d8b45000e08445f28775061a1bf4197822d1ee102ae6468069003200ac05583b71e363fe46db85f6876f323400c80ab028225dc0128ddb01e200cc29284c700d20fcc78f8c4d1c9a05447fc8845110a1d7459b879d041e371c15d81cd025e168477487d3052102ae01281411bb603c401984c7191a01d4034801900560fcc78d85f31cde17dc47f80aa82a301a40158f1a828300640198c8d00ea01a4015802507e6111478d86950be217cc32783b715c615bc0a883ed05320504624883d02ae39045168d86876f00ac00c8f1b0d2a06e685f8ff882a317cc2f8844515c605440ab89190f9e0aa41e089d082af2a14545855113a105061f981410ade259414c901d107a31240d78e7914063904775814b07a21aac5598d8702e614e40628741146237320a8c3f30a523c7c6278e8f189a2b247268c491c8239e426381410ade25940dc874f02960a7c03e818701be03ac75d81350eea1da41f587e30d3504d65d18c7b041e302439f81e280eb01a403a802b1c8501d60a8806900ea25e4646813b010200cc09a80251bb6006401583f30d2a3c6c6de86690cca175c45485fd055623e445988c302ae1df42638aef0a4e402c6268e4d119a388c564836f041e084419c863d1a2e073c00f8467036a18746338b9682a301a403a8979191a04ec09a80251bb600cc00c802b07e61a5478d8dbd0cd2199445485fd11f2230c0a881578902213c3968f3082a303c42928081098e2bbc8058dc71896313409781371b6a23345648f370672345c3b282c91b3d04ee00c8150826b01d44bc8069003200ac6d7816d0d8a02ee36186670cd2199416040758066131c034802b004a0fcc2228f1b0d2a19a403a856d026a323405d83ed0b622bbc2888e671516229c39489d108fe163c1da40bb805600647de8081027a1a543328f1b1b7a19a42fe802507e631246268c4f035e39e44668e8f066e0ce40c382f9003a041405e80bb07a20a0c4a2881f0d8a2214454816f0e3a0024301413580ea0064015806900661a543328c8d026a1204427888505761e5209ac069004a00cc0158019191a3ef40408075027a1a54332864f1b7a3c6c26383f30a522bbc2dd8c4b189a313c4668ac91d1e0cdc0c382f901be03ac75d81351bda213c76188a9118623e209acd170eca0ef41f5407580320a6400c80690056009401984450d2a0a7c03e8daf0cca3c6c6de86690bfa0fcc6468fbd110a1c743d287310e9601d42408ded1e620a3475240758efa131c2948aef1e3e313472688cd1592336c1078079066e3d3419c8c7b008a055a034c06907c204d4034813f00321f7c39880331022203c57785290fae00941f98f1f189631246278db51c72390474780751bb603c48558f151b8e3cac12b825900ce01cc10f8815076e36a453c8571107a24a43d4407580d21b4c00c87df004a00cc4078811026a01a40dc884b0ada0fcc2948f1f189a2b246248e79189638e4263813f191a1cc457787d7057604ec0338073076e037c6d480750bee23fc21f89ab14e628645168dc2887f2d4467e8de8876f38e46da8f2b04ae0964110821f102a36a453c8a731a8e33ba09dc025006604d400c880f102201a41f985291e3e313c7478c4d119a312c71c84c7027e2bbc3eb818701be03ac3674075928a16bc1e983d1112e2d44487907480d304d400c87df0e6200cc408880f15de14a43eb802507e608a409d8429086a04f460c80f1189631346278db51e0638e45648e8f1e56095c12c81d5030e088410f807f00ea01a431c863b102a41746d48a1714e6351c4eb8a44827708a409a80190fbe1cc40198811101e2bbc294802507e6131c78f8c4b189a36d44668ac90276376c07880810672345c6e382c9026e367a114c0190fbe212421f413b806600941f980191022203c2948f1f189e3a3c6268ac9119a393462481af098e1f7c42481350e622bbc09e856d087e020419b8f4d1a2e061c17c80df01d636a475d8d2917460fac111828304fa20d40f0877d0f4d04d601980191022203c5778529004a0fcc2b5829f099216ec6278e8f026a10a421a814101e2061c03f8308826b00941f980330032203c57788110a521f7c646829f099216ec6278e8f189239046258db50ad621343eb86e91bb603c412b821d04b21cc41d38f15034204bc09a813b0d4a1a8c6f98229076e25dc2d085930e931d6414846e98ad61b4c01280330ad605041f980191022203c2948f1f189e3a3c62688cd189638e42638aef0fae) (q (ReplayFast.packedGroup 6 0x396c74a8ac918f638e46da8657104628845c18019135e26b40c48a1f13b6194c63e82211ef2147412b828105060f0c0738041029d195e71c80190f4e22345178a6f135a195c413ce190df9195e32b8240904715f42bb8c7d0a5e26bc5398a9b1435194e4d589ad152e276472089590ca62f2c5aa822d18791f6e1578a75206629e2306cde70c1a25c436d88e08fa725146f3429388860a4a3e2c443105e1a6c5888de685272c44149454d8a9a0aca3d2c7ed10e518464b087b28c1b1b2400c454d8ebe110c00c877b0a9a2b5458e8b110fd620bc4398cc3198e2b243088e4113ae18344a287b312f1183672089d7142e287c4d789ad099612dc56183090c1a0ea45558aaf12c2157c0b08fd71ce624746b9460d83a6183461b454d8ebe153422187a505251ea621182548f4b2bb400c87eb0ef620bc4eb88731986331c5648611143e132c75b46119c82275c4178aed0ef6257c6fc8aab0afa15dc51889750c221e922a6c75f088600642a686c90ef63adc6f384cb128a37b44bc897115c215fc4eb88a71afe28b4543454d8ebe1dec22180190a9a1fb43648eb71bce132c6f6869b15c22b3a3afc75f0f111e9e49c892711191e960e98c368f1f146412b4789888641023acc57718451d5e7e886b70ea3180434947499c662a3a3a0c27d045e3822396ca2b114e274a37ac1091e711b6e36d86f18dce0062016c35300591ba627980c51b891b5e2b6814d05051b4e40f882d1e611b3e12a85b70d3b2f24628469b905e20b46f6463b972a16da31ccafb07d9186e57d901c8bbf04c475d45938b26006437586ed0f3916be37680188b271b8c36f879c8ad7281c2178da489c7275450c44818ea21d2221fc7030ce910d617a83368853270c54343e18c46003a19ec06500e236a2114c2a50dda0a82113c23b052105464c3884f0277389c71d40c795c615c41f640bb8eea06d2040c1d1039e3bba019cf4d005d00ae38d87a2804b12d417b89db16e9006601280810876110c00c803302a2365429283f3085e369c2b6844104be13142d88c4d119a314401586950276193c0a680bb0106388419c833711fe0b2416382f905ee39c4211835501ca031a0a8c01900662c840408da7004a10bc221880f0fbe05444fa884b1346388441884d514a6168c24b8a5c82a3006440880250102110c0198da70fbe1cc4407842f0ada110421d83f315ba02ec0a880a912ca053441e8c4b18923d2c0d78e791c820a0c0a58edf07a62acc111821f05f627bc7e78d211916001c49d85df136e21e20a8c03300321f7c04080251092064c2718025010210ec221902b003200cc3ef825f0fae204422084c5101e0fcc7738c4b1b6a0e9c62688cd1892390473c8e390176020c6d38add085e15bc398894512e2225c6f58147028605446d4888b0bfd07ce2628338826b0b141da4081826a020409dc0330f11020604081358da602ee0198dd2810300cc00c87df0ffa20244078b210452212404081351bda27d44188ec30176199c146833c8103020401980190fbe21244088025085a25e415d816d09c504d600c80330452020403f87df0e62204440787d7004a0fcc09a82a5027614a456e856f086a16dc0788c4b189e36d471c8e8f074e095c12c8187017e068c0d081391d7637cc68c8ecc826b006409a87de827700640198229010201fc408880f0fae00941f982a50a522b742b784c50b72312c6268c4f1b6a38e44668e8f037204ec0c38e2101be0cdc19c88ff16a20bac4508a78827700cc678813a837303ac7ad41519d762d14693888d145e421455683cd092227ba09dc019004a268c53d4081806600643ef8b21109208a43fe8809101e009414f80811bda27d44188ec30176199c36b4081803200cc3ef829f056e21241148811101e00941f980a9189e3a3c09d84291bb625e404080f11e1604bc271413b80321f7c14f8135909208a440480bb806600ac01289a31c42237c3338ca10c061b0c004800b02dd00ce00c802b004a0fcc0198443087610bc22084c7027604d477b80bb04be020c78d85d71b4e36542b6814d0a4a16c46248c4d035e39347118cdb00f2083c31e81cf0d3a3f2205dc13500660064015802502a237b4427819301763cda0a8c0330032365409a815109020064019825f02763bdc01284410886131c2178ba11532369a09ac0250066110409d8443098e10bc21d801907e61f5c40788110fbe40ac5778731026a06e478f825f1896312462680830efa36d472688cd15922d0c66d83371e9a1e9c1d382f91a4234ac5a28c1d185e427c11385611472307a0dccaef098e15bc4b285b31896313471c8ac92156345c1f0413580321ff43ef880f02a204ec01280330882212409a8ded18a6064c47c8f3711221d54761413580322044012803308861f7c12f813b0efa11040418731101e2bbc21d902b0fae131c21783f30ade16cc6258c49189a38e47208e4d119a2b248558ba1066e3d3450f8a9915460be417d87c51af604d20a8c0250066110409d8443098e10bc21d801900560fcc56a8b0f163615bc29385b3189631345648d1702a23c6c2eb81f3037225941f0c8ed078320f46d341b9804a00cc217801916362c3c221843b0a4e2b541f98441098e15bc2d98c4b0056054434a864f02ce3134466813b0372020c37885fe8373006412f41518032220209dc0330032) (ReplayFast.packedGroup 6 0x1064d280190d9200ec43c8041160615c431c8c511cb6312472081af18963c0c6da882f0a662b5400c8085020e03540978ec1050a0a9c3bd8f6d03a221cc33f86810fca1f643af8c8f073613ac28f8c22820f20bc01d857100321fb43d2852501fa15343bd876d0ec2096412b8223043e323c37e83eb17fe2e6c5c6839f072a24f4495838d12e625841b440d58a660a9c042803b10f2010458185710c72314472d8c4d159239346258f03105e131c2998ad500321dec43986db0cfe1a043eb87e50fb2041c70180d4820f1dec56a819b020e098431189a11b6617dc36089a912322a3206ac063011e0dbc3c78211001e323c05b8a89059206941cf839909d2308a042c533007621e40208b030ae218e46288e5b189a393441784c715aa021405f81190aaa066c77283b3054e018c013877b042221cc36d819d0fae023c13380d5001d02fe4178ad500321e943ae877b0eee0ad40cd8109022a003c311864d134217dc47086050d821b14338846c810b0104299803b10f22c0c2b8863918a2396c6248e79035e20bc56a8019025e05847df8ec1050a004410e80850f4a088c10f877b0eda1d8481d86fd12b62d1402283d2810b3efc08a85551dca00c415382670ef63a9a020c03b10f2131c2998ad50082148c2938085104a20a4411877b017e31344668ac918f61b6c46f8c8f135a3daa0dac56d04f605841078063033502fe2998085105a1a6c40f803b0082149c21d887916562b5400c901d07da05842af86d31b4a39cc3618cd511a20c8406c862f094a236433a40858a6600ec0208823010a1be4299803b0082149c21d85290232145c2918879165600643f584c715aa1dec4398ccf05463914745901d07da25dc2af856918462e6405f8211036a004400f8cd90ad502fe00c806303361b240b040858076010428b85230a5221e400c87eb098e2b54042877b10e6333c66382a31d162b241f6856918462e647c386f706de074c03b900e810b14cc01d8823008300643f5803b10f2131c2998ad50b76312c6268c511b6a38e44668e5b055e01045398a75135a249c04288730d061dec3b082a71e56095c12c8c8f044220546f48863003e005417f832e810b14cc00c8ad5007621e426385bb189638e43f5804114ea24fc4938a73135e26b41578c4d159236d44128829191e37a404282a710da00643f58a1f0d06277c12b822110c5021626385bb189a2b24466877b0db6234a020c0190fd600ec43c8ad5098e16ec6258e39055e313456488cd1c9a3c0c5958041104a20a404286db0f7629e44d689af191e02fc46989ad191e351c37e88ed1bd2291427a8a1f073622ec07d80e9066e01ac5a248ed935a1bf45cd89af121e28dc1cd886301fa03ec80848df95aa234e5f085f711fe37a450f88bb11730cdc198807705b902fe56a8533007621e426385bb189a2b2400c87eb0082021436d87bb1052209459580be8f77297c6d940bf8032131c2dd8c4b1c720abc6268ac9119a3c0c53c89ad135e323c6a38be10f76218c522890f143e124405f47bb97c2131c51b84f51bd2287c45d80bf866e0cc400b82dd10ba0e6a042c86d008300643f5803b10f22b5426385bb18a2396c6258e39055e31240d78db5165614cc43986db0d921dec3b68761056a22e453c8a0f008202143df84f70dfa218c5c1856916e60a1417e82f7017e053a042c27f050204bc2b6842f03360a9c06e8256808326bc62688cd189206bc62583d5098e010451c87bb0f7e02146118ba503c200f40228336810b15a424781db05060cdc1988017010a2d8c62c80070bda02e43424041989a233462481af098e1bf45b5804110c6123c0ed83370662005c042404188a2158c27b8b3300820a0a45cc0190d06249c15382571e5622b611088a5991e351c52248798db6374a438cecb1ba226fa42ec0fd054d21366118f711b5203ec1cf48238a520a9a3e9c52318451f160718da88f1f12cc79a475f818a13cc71f4759859624f41cc46578afa1d622efc1370bbd194e17a818e8bc307e42fb454d84421e3a01dc03b0a671b8c00c429384a609bc10541b180fa0ffc09e81b083f318bc73940cd875e3b9454380cd0b1d00ee36d80190f8a1d7c1498ae1055a0acc3bd87a5198e2b2401d854d163a1fb42218de71ed617dc470897113522b14489814d150e15fc288854b01fa2eca017c3f5005d00ee159875f0526153458e84cb007615fc189403b8ebe130c26584b700321f141498ae1055a195c3d28ccf1d2a153458e803b03f2067c14082850846051c189403b8ebe12dc26187c505262b8415680190fda208c2a686570f4a33146da8ccf1d2a194c2298c4318460a8c58e85330bc20a14105803b1332108a2f0c223098612dc57087a5198a36d43f681d3039e108c64785e101f21c6419a89a9142214445438a2d155d14ce12a825301fa14ca329cb1d088608842bb828103f2095427687d3156115363af87c505260ab441180190fda2b842a686530cae1e946628ccf198e36d474a8ac9056612dc261884d0f4e31f411085770a3a09540fc8280909b006471c84b70986132c3ed851d18fa0c244268a6f1356223447f8ac2909b14745188a2f14c222342ec858b034602d2411c0190fda2b846b18e5b0cae21ca329c75f0f8a153414982ad0ca6195e3bd82b28ca700643f68ae10f4a33146678cc3198e))) (q (q (ReplayFast.packedGroup 6 0x32bc0038b4518e6318c32f86170482267c4968b51111a0ccc72288be8483341c6888db504822d3c6f98edf0f511cd61ce8f9b0d891cb630f894511d919ae33586cd109119ae3ef860b1a661a5433588668bab16bc07880f301ba1754366884e8bab2c941b885d51f4617043ef883111b23802374cc5516a22f6447945d5964a1e6c44285d50fbe202422b89f50e5917562688b250f363e8c3ef817d188e27d422d8a2b1c2211fc2e18ee48b1333741ce43718dd60062193c5af01e6006407580f101be03742888247049a0dc409b82b700ca073c37484191332107c057852f0a3a0c9c2c88b130baa12ac1048baf17522ec40d78d370dd609fc366881f130e3a944ea8589106237f22c4ce831626006457589bf0672286433089ab20990c9e2888999015e147429780190832073c0328137064e2b6459284cb03b6082471e8eaf175e2ea45ec8e6d1d0606bc26e827d04fe2aa44cf43278a222664057841f039e019409b832704fa09fc2af85770afa20ec5538835152a17542558209176234dc846842590c62862057c425015d0c9e20f80190832073c03281370a222f4c5e881af17aa39b47418e4d1ac61bac104820b0d9a12ac25984cb08be17542af8589015e147456c895f1c7a31f47578c5f194e2f6439a8301064e13744cf8947111a25643bf85e910761cdc64b8a61155d2566386870b19291cd67418b4d0e6a27ea057c0af12b127ee28e895f1c7a31a45ec8615110e23ca4ccc0190832073c032813705f227ec4cc857f12aa29be851827c93330be400c8419039e019409b80390dd61b3442789bf175e082410584cb0eba3e8c40787df02fa187c4cc49bf839e00e47418b4d0c0e0cdc265879b1f46203c3ef817d133307bc6d146e986e2037407980f10b5e091c15b81cf00ca04dc01c824d0a2200644cc89bf0dd61b344fd86e9095608245d481af04fa09fc2bf881f14bb3e4c51bc7df0c3e284e7dd8a0b91d23f42374c431039e14442ea855f04fa2f4c60a86e90862144400c8955211527ee0e78ad5163e2c94589852f0afe255413e8bd317a22f5460a8e4d1ac60f4c104820b06061dd4509876913db0ea455649bf88622dea4ccc0f108620dc407980390a2200642038b7a89bb24b449088f3060225ca24ac9d7117d076e0ed82fd096a15f44ed849517aa09f21b8c5af056e037c0758da901ba03cc07885af0a220dc44ac895f0a3a32bc5fd82470032074426e8407027a15e413e8bd3182a242c17b84310765242e1e583d312160d9a26ec0dd01e214441b8841f07650dc606e80f301e216bc06f80eb1b52266412682470a2202bc1b8895e87432b544cf437180321bac1b88351003226fc22d836b0a06101c09e857907423b944f68430874315e41a88019058a0e844fd84ab1416137417b83cb1f820cc2505c5790032074413e8bd317a2305472683d1041225144ab80631ec527ee2bc85d516260adc4aa81d107a2428413e49bf803226fc20c89fb083e3b9416282e908fa11c40078a0b056e01f42598209144f3f545d74a0b83a21e740e681d10126086a4fdc01908320d4409e857913d90dc61a8801906da0dc4203813d0af2116c4df89ed85ee0f2c60b8bd504fa074415b49bf8862150a057c80f163e3ffc545850b08b611fc77280af083d2666288848512be203c58f842512cf2a2c4ac80af815e163a4accb1f101e3ffc1d983b512b210c24afc51d0a5e308a212c41f101e2c7c7728fff084a25665a08324927714542908c22927324846e04929883a0c4471b853716f51236141848d04fd2406111825491f3240481248f3866e0ccc23082dc91db337435e48df9b7e182a29fc53f08b52366489860a91a704fc09e89868b5f03cc2d748b1917a012475c46e99baa16f4374486d807218ac5a2906c90a31b14326816b1b25133e35e86230c3e1a4c7dc86950bea133c00746418d7a2144320869290a31b0c35e869519e6187c71946e98862373a0d6c3d307a20bdc17c86e9213e420c13e41ab84b2095c111821f04420fac0d681ab1d5e2d442bc83d28527068c3ba8292904725dc6ed8de68d9b1b643668018808f24c402341c188b207023e5c1171a791eee0cb8f1a8f4b1cf445a8de08eef20bc41689868ebf006437182a08ce71b0c362867307c11b4e42b86718d861b14338861f0e091a6e0068623167117ee1cd80990b7516760b490168ad7276439f8ab28a9f17ec17680368a0313142dd42698a3e09a2275c4c90b71012e0e7806b05f2051c0254235a0a23b5c11a449f950a14041bf446d910a0aec40644639c3a29d221fc7cf0f961284504439981ea371a197cbad0d890ad617c8330834b14942db41198876321a084c4b90a4216d206ac0671d7502fe0a18b44815b07440e98c1d1cbd010643c80190d920102042c559023d010601d84c7008210241fe83f30a662b540b0808501aa15c459580bf037a333c74585b50a2202b4083c8910c5e047c1d7811505e10356299803b00820ff40b0897908120fcc0568893116218bc0c78e730b3a2af45978320815b1b6c2fb408587fa058420483f30232066c0428b2b02c20464153819b12f2006406a84630a9e16740568e7300a20db431785f71ae6214421f8df081ab058408c82a703360064772849f023e009c45585f7001e22543168850810b10241f981bd0aaa3b94455802705e1) (ReplayFast.packedGroup 6 0x230434986671129035600c89550afe03544eb8611155a3e5c41a8a331f410356666888d1bd231cc5a2865f039e03547ca8bcf077a323a0edc18301ba03cc07885af015e006429b848503b62484496804901be03ac1b88b130afe3a5409e8955080e2d3c1e982f5056e0f4415185c70b7e2c9456a86cd1f261f5c3ef8731048209f400d822104120d9c2618bfd1d5d09060e681cf09522cc46578b4513aa315c5fd85eb06ce3e5c2f788350df9076e07985af162600644aa84070742044e07980190b5e2c4c4aa857f027a101c07880dd015e01242188d11169e0f441a883b30b8e037407980f10b5e02bc02480df01d60c9c089417f9a223a541518d071c72413c83483ef04fa05fc00d84b7041105fe6888e951a0e38e413e8285049220ec475411386e22c4c2bf8d111d2a04f400c8955080e2d3c1e982f5056e0f441a88d091592341c5928ad5086202bc11f83b30a6e16fc366848511fe38e46de86670fae1f7c34987310bae03540e681cf095223644ea8f9681ab09f41428223044225d44318112815f203c58f854b12ce02ba024c0f30032106419385af01d603c406f80dd04822bac0248b1301aa0adc03e84cb02fe076c09e86cd0dd60c044cf892d16a20cdc7e18bed17ea15cc2bc8e7917620f3c1b38bfb195e114c0e781a104110c064278aeb09962d0c4c9895106020ce419b8f4d0dd20b3c17c83bf078e26ac21180071b523aec6908c230a8a2eac5d48e39185606bc53c87b104fa074c1f5454589960dbc4cc89f1147228645648c2c8603132c5f78bf51d0638e45d88d3506de012c4d58c7b14f21d743eb8884809722346f48b4518d2185402541db8b22107c58986cd109e261c7528cd503b61294467832083b7213c20f8591130e33545898dff00323cfc2a2836d0c5e296400786eb03b50bae2fa869082ff132c03e8b131a2234241518e4515921b3419b884f05ea0bac20f8591130e37fc79f8ea50a8a18bc4ea8a5914321eac4d589af02fd0bae265807d1a220a8c1b78b8f0d9a391419b88b10672341c71c8d0f168604f402582fb16a20bac16889ab0fc629e206ac5af0482035426582b681ab03cc00c892111fe16bc0248b1304822bac20c80f101ba03546ab8d531c8a39b44cf86eb0d9a060c4a2894b0cd6213c19b841f0b2237fc17a8cd50a8a003c52c81db8bea1ff4332869081ab03cc00c892104822bac19380d50fc628d453a40d5864e0904079801915d62484827888b0092106406a844d135e29c4484899f1a122b2482c8a190e6e323c69489f081ab03cc00c8921111216bc024824115d6106407580f101aa076c4cf8d11054639140bf82b683b72c4c00c89451292252c42782b70b2201f43b48ea506de27545d88d37143d0356193824101e600645758921209e22242d7841901d603c406f8c8f07d62f8475d82dd00ce0ce45fa88cd176234244cf82b711f2073c433404981e600641208aeb08320c9c07580f101be0c046838d111a0a38e474a8e451c8201244448921145e251c827906914e226bc17e89d914220fac06a81da85fb2aac556883b117d076e19b833905ba2f643308b311cfe15dc09b80451e1105fe03e84cb13320ce45ef82dc80930c046888e450546341c079801904822bac20c83270b5e03ac07880df03061b34375817f056e132c5a1836f066e236402481cf05fa076c104892d049e25b246cccaf168a31cc46c86fc9333132c5a1899892b3187c3ef82771ec51ea600c8fa91ec50c06079801904822bac20c86d9060201f43d446d99242251c4cf430181e6006412086d915d6106419380eb01be0c046578b451b523aec639865f0f52132c5a18959111a25344eb899f137e389450c83eb14be26bc41a83bd0cae357455849bf9a5e34e41de82a313330dbc1f5495981e6006457584cb168603ac06f800717ca3aec20c892d1356267c0bf895511e62f446a8906914f229c41f58249153a074c13f48f3919a2b2419b8b91143123b64e58f628f5316bc15b430181e6037c07880eb0032090457583710b5e1b6420c8327026e01244cf892d03b60ada04fc5f5013e19320edc01915d6132c0e78b430f5234e46ab8d651c4a076c5d58baf1d060cdc1808de918ee323c46cc65f0779076e2658e251686073c1078209049e006c0d089f303b60ea450790b1155a20d445fcc8f0cad1ea61518e4504120cdc19c81a106021cb616e8be31119012601c801915d603744a289551326012444b89ab0cd6003c2fa872d0996073c3d48a191a5e34e471c82a314f2219e12782088f532a9454b8aa314e20a1474a8d568e5b1e744e5864d0c4223d2335c1651a7d012600c894d15d622346f48be318ee197c02486f70df2413c6ab8d511d2a391456488f305fa0114396828504fa2a8c110866a8e5b2bac2bb8aa50cd731f42608424809300644a68de915d601245e88d5120d2323c41d81dd050a09fc54f824914e9012600c894d111a2f8c46688f300920114335883504460ef45e7827e8cd700644a68de9191e3bec41d8c390ed20ada2eac36f191d09060798019064e16bc07580f101be03742ea86eb164a006420c879b1e860adc3358fa30fae1f7c398817d0a6e1b3430f872d0e6a04bc66e86bd0c16239447f8dbf122e1a4c2bf83b3076a17d42e782c5064a0bc4515845d13aa090417c83331f820f4a120c01915b2)) (q (ReplayFast.packedGroup 6 0x2e244d381af1cf2390472688cd1592343c2df83d107a60d7c161834511762ab427a89748c2b1bb415845af9cda267a133cd05133d08f637682b10d9a1bb437282b700e21bac0088955080e15fc09e80eb033e061c5c28b89134e06bc73c8e411c9a343c1e883d3068a16fc2d7826715b208f4496899e84cf1e6c4078fa3103e210c42482850bde1c1438387990be21cbc0e1845d03a6161211ec071033e04f420380eb030e2e2472689550afe2e1473c83d3068a0f444d38d0f1c8206bc5c38f031b6a1b9437586ed047a207c7d187d7101e377412982590db20bec279852f1ced08f609e857f0b7e255420383d307a2000c14282830bde2ac4559890f1176099c11e45af95922334726819f12aa15fc56f830106be16ba2dfc223106a0a0a2d7cadf033e0d144aa82c311762acc556881f145a13d44ba880f110a2a143ae89a9142d0d7e4cf889b113a05d2180c9d906010b0e0cf83450006000416184cb133e084419c89070eea0b421a2c489091e0822161c30b17ca322c617835f0eea3bb460e4267920e123c3a188bb13de34845fc8c8b12620d9a11ec4f3000600044aa840712e6322c6668bbb1d5e2f945fd823306160d9c075852b1e79076e248848f03b5084e5598e411a0907261da82f10689035e10482110eea0fba018c0490aaa037440d85af0dd6035c0188a8d03920ed428482671b1e28120e4c81b0aaa00c454688af1f6e172a018c45710361554525850b0a1a0ecc1da82670062072410982c3151d084e4578a0483930aac7db81c881af012440d80dd042616fc11e80d70d29172e23f89d08b7f012440d80dd0b95084e37585af0092206c2aa80dd04ce16fc2f885f304261a52161cb2d0ba5084e5028a8d151e18543e788950e0a296c4fe8625160e2adc58282c319ea084c3ad4615912232022e5c7d10d2916fe06e804910363c6a2d7c6eb0092206c06e86cd1c510dc64428f1b108a3fe2024c0f306e201222b4c3b11dca0dac2ac43cf9122224c34c4049812603cc02485af01e203746ee860b11ca1b3416fc0190cce1a4c2fa864b1ec625fc48b8449207906164078b171fe61a520b8cb3116c20222049c0dd01e6037c07880eb0b5e01242b48171189239e46258db506e21e7400c841b0b7e355c3668185079e36a416f84ab098e12c425e80931f2624ec21187d70fbe09540f3876a8b8f1ea411f43cf81e60064024841b01ba037c07880eb0b5e15a40b886cd06e216fc6ab8d391a22312473c8c4b0f3a2be40c28da905be024c31187a91ec608fc7c98945133e23fc4bd880f0fbe24b43988de911b2275c4d68a1885bf32bc5fd8d330f3a006457c82df0fae203c3ef85290e62187c04f800f0cd21afc34986bd025e05942f989450ada3f441e8893911b20d9c4d69076830b03cc00c80490836037406f80f101d616bc2b481710d9a0dc469985bf1aae312473c81af0f3a2be401c813705be1f5c40787df0a521cc430f809f001e19a435f86930d7a05942f989450ada0f4c1818fd1008a24e40c2827d04420eb216fc2771c963d8a0b8c37100322be420d83e91d7600e40b885bb0b7214442948571101e2c1478d8695079e2a2a0b8c0190836131c04e85c70b963824054855f0ada10742e58b7b047e25f43178e73076205c416f866f0ab2294c48f45cb901e3c6c34a85f5001e19bc11f45bf80322be420d8e8b0d9a16fc263809d0b8f3d8c11f897b1b7a02a440745bf8b7616e42948571101e2c147de45bd839e08222b4c2bb009115162b185691d5d150e7298f1e87d341cc6bb907087771f8c3f98c8e874312dc2618c2282ff01fc03287130bd503561058eed039e108a024c0f301ba03c42d780af00920354494843102fe18bc08f85bd07d21b346df43279d2a3d7a120c1cf050906164968aeb030a25b20bfc0f101e603742d780af00920dc411f417b82f61c120becb2502fa1f7a06ac0dd01e603c42d780af00920dc43668ddd01ba03c407985af015e012400c80df01d60c9c06a83a112aa15fc56c8371027a101c15b8f931a661f5c3ef87310c3e3eec474817f125a24840db89ad03461dd412085d70e3230d46088d5520ee0eb61e883d306ce2fec6668307195d06de00c8921125a25542bf8ad9075a2d3c0db83d3008a0fbc46c88351aba06221d6cd391aca062441a8c8f1df62f8455682d914be28cc7d084b7143106de2bf8e95169e0a1413e83d1106a08840db417f8b5e03cc06e80f1015e012406f80eb064e0dc47c987df0e621f5c06a82b700320e844aa857f15b204f4203899f1a0e05fc71c8065209e24e446c43a186e2377421885431baa10c42a183a1075a211443b83b99ff23c6a1d6c0af075a0ee44ff88c90a6e116c1dd8ee8877338bc1dc87df0d2a3c6c1e7c7cf1ff10ee67088acd07750eb600c83ad0772244c48b89151c5e0ecc34a853714021f7a1d6cea51dd20eb43ef8a010a6e116c1ddc50b07650eb644286951e363fe43c2843e87433e4c6998a36860320ec0e981db95660eec1424113a09e0eb206ac0f30b5e037407880af00920dc406a86cd1f2634cc3ef861f1f76245c11f40d5822603cc00c85af162625545928ad501ba037c07880eb064e02bc0248371027a101c21885cb07660b141718537090a076c69c8d571aca1b344cf86d903063e4c699892d0fae1f7c398861f056e3eec06a85d70483) (ReplayFast.packedGroup 6 0xb7e09e857f12aa015456f83010192101c0c38b85171206bc73c8e411c9a16fc1e98aad1be622ec24880d7099631c2144c80f05b22c7c2a5806300fa0a247b184310f22424c2e583ae81d71b9402a8adf01921bb44aa84070afe04f41aa8361018a02f407583d31826305c73c8ac9134e2f5462481870d9a09f414186eb00c620d40d382df09d607fc0fe8a2120ae26a430a40eb8dda1b941aa8407017a04f40758b850dd61b340c38063034e34b46248d0517820d74062836106a2015456f80c912aa15fc4cf8f6305be0c04275807d0862303c261880f0a962c7c1449093075e2a3c3c885ca8513018c7b1864d1fee17cc33389130511130e49683050776094c12b8203040a29ac5104305874237a418288bb184626bc50c42df817a061c03186cd0dd600142c987a90ab62da42f541a78c4634044ac40eb817a0d74062836106aa001405b83510dca015456f80c90dda2554203857f027a06bc720827d05061b342b5848f106a0b7c84f8c2f136a069c64584c303c22e8c5d28be70616130405e80c5056e03ac6258c4d1b6a2b24510870f0e12094c15544c388ba1c1c44b89d1136a130c3ba8a211a7234d47458e6d09d6267c4968615901e0b6658f8ffe834f0324002813d0afe03140d7827d091e1bb402a86e506a202dc1aa836106ba02f472086cd050620d416f909f12aa2b7c2b58c2f193e2f6c62c8407110e0bec45d82d9155a290c0d381e117462e945b3855b1d1e313c2f5c0eb056d156e0c386eb0111069e4da86eb09861dd40d389750bd634bc05a8a6716e10b7e247895515be15ac2038b9f17ca078437582df030e018c03e81ff03ee07f418588b311762ab450f8f63145a34bc69c8d35131236d47458e6d1122199c275899f0862303c1288a65163e0a2216fcadf12aa101c5c48e8f134e23345648c4f1a1e13ac16f830b00fa132c19c899f113a33346f4888d19f2323c63e89430eea416216fc2fb117602844ba8aad1ec6203c58f8a2d1f3a424c69140eb8b6e16e483984e908be308a02ac6e500aa156c0e78955027a101c2bf80eb1a222d3c1e88e8b171e03243768615009202f4082838705be2b642db82b08c2b061c37586148ab7255409e84070afe03ac6888b4f07a60f4474a82a3171e0154376827d050a13cc062881f106a1bac372855b030e185603e8ddc8ab701240c1801b046620441a2820917723e8c25d845285bf1bac36686e505bd03ae37280ea8a6b068c244c1a10b0903ae37586ed01d61b3416fc80f162e0b0e3cd88851bbe17c4305823d8cce1a3a075c0550dda2554203813d15b21bac36686e5133e1b64496893501d638a406e81251bba182c03e8667030e1a3c74785f1189e377c0548fa281d7015406486ed12aa101c2bf813d0fae20443ef80490e62377403e8187170e2e146da81af1cf216fc1e98edf16a2087c55a869680ab03ac02480c90dda2554203857f027a1bac37282b715ce01543eb87df101e1cc429480a9189631246278db51c7239e47478f2b04b2095c49c83d3030e205410f803f14f205c44968b5080ab1bb436680550f3e08f458b8885151e1e646ef423d81d61bac37686cd0dca0adc0768055080e02a46248c4f1cf239b466e8ddd080e15fc09e895507a20d441e98ae70192112476f82fb133e1b64496868f1fc60ebc4468b510bea0bc455a845d18f903b602480c912aa101c2bf813d15ce149460c8c4b1892313c7818e791d1e0f441e9818706ae0d5401f8171008e2d4202ac0eb00921bb406484070afe04f428882b715ce16dc62786eb0d9a1b94747818700c6337411e80ed0f3e377c4428b170ab60b0c3828e1319ba048c6808623073a28a402a8d9104350b0e3cf861f0c9a17cc5128ddd0c161d6c16f81e71a0108f62bf895515ce14442db8c491cf20f440d785bf189638e46da87d70fbe203c12c8257210a1cc42ad881509e6087c1d6892d14f103b62f888090d1d03ae37682aa81931bb406480eb00e20aaa075c0c9047a2b9c3728955080e15fc09e80eb0586061c5c28e8f189e16dc29380ec858715fc4aa86e5047a2b9c06480eb0dda204436686eb01ba3ef45948e2881db145c2918ae7000625542bf81af1cf239041e883d301da16e46278e6d05862eec757848f03b609f423ac83504650b0e0018bfd0db20d9a076c0030002122463e8eaf1a562f9c5fe83671116243c1858ab1155a131c41d89ee81d7101c09e80eb030e03b401840eb970a3a3c4d38e79189e343c1e883d30b7216dc244845f09d238f462085350712267a064c23d15ce000c4aa84070afe04f407580c9030e2e1474789a71cf2313c68783d107a616e42db900d133e122422f8515120e3bd2093cbfd06cd032637686e50586203c075823d15ce1b34375800300222554203813d00c601cc03880150b26377411f88e911fe199c6de8f630d1e0cb47ba89130be2263c0648127001e015430a8511151a281423a89d08c2b15fc2db8c4b189236d40d78e791c8209442df83d1043a13cc1b387d517fa1c146a2875b14862754556435f9eea032a161c0eb047a2b9c0018955080e15fc09e85290152312c6248c4f1b6a39e47208e8f1cda3cac1e88187002a094412c84f30fe6267c36c893514c60d9c5588bfb107630c211ec6ed056e185407586ed047a2c9458f8ad512aa101c2bf813d00e20c040cf8187170a)))) (q (q (ReplayFast.packedGroup 6 0x3ac6258c49189a313c71c81af119a2b24747803d00ae11b4442880104c60994382861f215200640c380f51c92321c4d185f70d7a0ce448e813480af132456e8ca4807b100c00280190afe04f440f8ddf05060a1438390ad03a607440e780ef01c61a0c34083ef1b5223ac11687d28063276441d8ab2800b1bac36684070afe04f44aa803d07a239e46248d05182e269c372805515be03243768093000a267c4968031030e018c0d38057101e018c7b182771a0200e40928f751f3a1a3c3248885163e13ac1f48b670111001637684070afe04f44aa803d07a239e46248c17134e015456f80ed01261b3437280550dda018c0d3800500af2cdc3d440058dca1bb43668063080e15fc09e8955007a0f4473c805515be3d8c60b81830126069c6248bd5182236d406482df0b7e00140938f9d1a0200e40b88b45060213ac0bf86fd1be610c438387751bbe0e7402b81b72126076c16c8d7513a1076e3f980b4836f1f5c05a880e824f0b7c0318f63034e09dc3eb87fd0fbe203c43487311c12171c21889171f32096415b80651be5001600284070afe04f44aa803d07a239e4682805515be267c3668c1717aa269c6098ac918221b9406485bf043e2d4c141827d120a20ec32d8c7316ca3334618855b13ae1dd40fe8a1e81271b34203895500aa2b7c2bf813d007a0f4473c8c49182e269c376809300c603b60c3804901d5024e203895500aa2b7c2bf813d007a0f4473c86ed1892024c075c2b109d60aaa06ac935133d024e203857f027a255401e83d118223c0c37280550dda024c06a880f126a14c41cd40d580aa101c2bf813d12aa00f41e8809301d61bb43728c17134e035478a8f631f263dd47ce8fdb0aae0e72075c40712aa015456f857f027a00f41e88e790dda1b946248c17134e187c3ef80eb09d60ac40498f151ec60d7c7c940eb8dda035415540d79262267a06ac6ed01da0ada01ec6eb01ae13a4279844f01aa03ac02a8adf01921bb44aa84070afe04f401e8127189206da093c57f035e39e4141883b035900f6203813d007a049c7478c4f036f16dc15b4127880e04f40ed403d82e200fc01e8a6e81af0354075805515be1bb44aa84070afe04f406b83d31cf23414624899f120e049a06bc0d500aa2b7c3768955080e15fc06b88ff120e267c6888e8b0dd608fc1f682b681af035407586e500aa2b7c06486ed12aa101c06b803f1b522ffc1b386eb007e2d146308da902e20bdc5a8832b184624c44d9899f1f3e34242f48ac90e16288206bc40701ae06da0edc18700920aaa0dbc407027a1b3437581b7030e3a3c627812785560adc806812707d106de06e804910223e4a06bc2f905ee2d446d48ebb1d5e2ffc26081db06cd0356075805515be03244aa840701ae0d5c0db80d500fa132c5a881db9ce224c44668d09133d03560db80d706ae0d4c075805515be2554203857f027a076c0328045060e0a245de80d51a222e3c74a818704fa0a14024847481ab06dc0ed8303008a101c02a8adf12aa1bac032803901ae0d4c09e857f060203ac37280c90dda1b344cf89350716203c0c38f93170a2e2476a81af1c9a16fc06a827c85130e846f48931133e34445c782a31d2a0d840c341db836e035c1ab8353027a15fc4aa805501d603242038da90742076c36686eb0511076e5a28da915be0c046388de913b6076c4988835133e1bf468487751cd50a266a381b701ae0d5c1a986e500aa2b7c3768955080e04f444388bb075a0a2403182931aca35845c78e6d030e12561c5899e852715fc14943ad926a0c141aec99f1cda34d2144c3a11a8e2b7c4aa857f05123904149c611155a20d45214289901e312469684eb143e2c7c3ae8f631eea22120dbc0d706ae0d4c075805515be03243768955080e15fc09e83d3182e39e460a89a717aa34146248d6109d6267c49a838b1262061c03282b11b5216fc6a38de91486275c55640d7827a15fc4aa805515be0c0407583510dca0324203828906ba035c03f806500fa36a45a28c6b036e304c73c8b4f15923414366861705262b7c4cf86d9125a12546f442939b52255456f8292836f03ac06480d700ca36a45ff835d00fa1b94144813d0afe255402a8adf080e0f4c36681b71a0a34247208ac9075a31c422889db06ce243c55643ad910e222c45d830509ea2ab20dbc9550afe0f4c1a88adf133e1b6449681b7075a37a469684f5117639045564293933e06de218857f12aa2b7c1808921125a303c0db8de90eea26b445d8a1681af0d743768955080e15fc09e8293182e035c1e94293934e0a4a06bc6ed06ba04f420380d7170a0a4e261818681af0d74144813d0afe255402a8adf060203ac06486ed080e06bc2618187170e2e246da8e4d052613cc158857f0b7e15ac18180d58a6a035c06a83a10b271dd4647456b9b5237cc1d080d685272b7c180827d0506073c41a8b450dfa0ac43f9829289870124158435d827a15fc4aa805515be03ac37280c90dda101c26484eb1892313462781af1cf2393474783d30d9a0d740c38049020a01141b0c27d003608221aec07d00fe0aec16fc811024a3e4a144c13d0afe015456f86e50dda101c40780310dd60a242758c4f1d1e061c366807d1f260aec092428980aa1b9401886eb0dda203c07583510a962c7c0578a8b1a020494516803905be018c36681a70511) (q (ReplayFast.packedGroup 6 0x1cdc140887314ce092c3fd44d189da222c17d8a4307a60f34293814306cd11f637d86f90f621e0c43943e18db61b543708d2b014a33743d08955105e0acc2b88afd133e0f84261809f0c1623947df898f0d82245c26888ff111a24c444e811d1f721cc426f89ef1566359474585b70b72144425581c9076a11f45bb44df895a0bdc2dc8bf10661134667d8d4912aa20bc2b88afd110e222c17d8943088e066c15380dd201a14946258c491b6a39e472083cd15662ac41a989e314863fac3df82568987188c30f8fd91f710f8636d86e10daa337436c8935125a04744468e290d2622cc39185f30bea22547df8a15054e245c40e8ce10f92263c06d83e0898312b463e44b388a2279c4b4442d926a24cc08e83b288530bdc17d9030871727046478d1a86eb36d4781907f21290d8645e8e8885cb2c041ba836113ea29f4172436187162924216837506c22c045158e1b0c161b6c43a438b86ea2c041c58a2b1c362a1a1c5c42906c30dd45808a4706c22a1c15e8e33101e27d470d838b14550dd62598b0100321b9c36a860b15a221641ba44b396020af400c880f06c2182c368846c88eb0db408883b088db203c26c442d8f260e2e36d878a86f72c041c5837b148e0d84543853b1ece13442c6842d145511862b98c26888b10341f482c901ee067c2228bc7175e0944105822103a6417a222c40d121a3a0c023839f072a0ccc49283531e8d0fa616383e8886328b4542442d9c662a043a38e2e86f70dec214cb01057a10a430543ad85ee12cc742878e86f70dec30543599496161c1ac83ad1c5d10a636d879288070d54072821f16ba2f1c12943e9897e289c66d43c985ee0be41e483bf078e3f347af8bd518150f3e1518c0d1c8a1e3c19982f9005a3f321d6c7471c650e66525858715950dee1c5801916020dec51584d1079e292c29d858708522b2c460889487172c044fb89f51ece1d221bdcb0109be28ac4fa8e9706eb38cc1b0ca4715090d7e23b837e8657231c1a7417188c205c20c1c6eb03050c1e01d81b085d71ebc3de825281a316440688aca856f059435882eb001d03462c88f3f1b4a034448d837a85130a2415b42df932a0e7a16cc88d13b631f2167c3690527300444642898dda00ea131c03b164d08b63f48efa83fb04bc09f839c83632c9c0d841db9002203438241b793921c120d8ce99036105d616485db02e906c62168de6835b114417b890a834b12fc167833883071b7c00c417f92b626320b8c2d308d2146a076c4bb0a3e16c204bcae309d500f600280190dbe00f2044c36700af36a45ff403d800a00f41ff8308807b001401e8057009200642bf813d0112374c04b8ad516362c9c3fa80a90a52312c6248c4f1b6a38e473c8e8f04b2095c1578187002a088410f83090bee019c47f80ab995e2d445fd890a812f001401e80570d9a02246e98049003215fc09e8e49190e17dc4708439134623fc5718ea1012e312c6248c4d189e36d471c81af1cf22b2474785bf030e018c7498067166e02ac38380ed110a207c142903b0e723862076c7070e021bfc7508ae30bee23fc00c87d71016381c1e282af04b2095c77d821f216a2862055cddf110a02ac004800b02de19c2055c6050ce6193435886230c3e05bc38283750f8e247a044c0051ba600f402b8049000a15fc09e8089182e39e44d38c49026a0c2478a82b6811300f402b8049000a15fc09e80ed07a20f4c76e835506123b7c17c8f7101122b8c15b8f1500fa132c83c40898d9a00142fb896b027a03b476e857f07a20d541848edf07a60be47b882fb06ae00f402b80490032022405581710a560adc0168c7d1e2a01f40cf888d170e178c010417187a60bec26b867f127a37ac15b80731e3902ae09e857f01da0014184803d00ae01246018c0b1e0606bc72089a7189600c40c38f1500e602ac0d640898a4a16dc04c8088824f37cc00a817081db001401e8057009215fc09e894512b6049c2df80ed10762a4c551817f0a4a16dc6258f0301120c22075c7f5127e29d2044c08901d505fe09e8309056e3c5403e84cb1712233456485ff0b26287a093c005007a012409e8bd31d1e061c184807d007a015c2bf81af189205fa076c03d00ae15fc0768c0b1e06269c625812702ff0adc09acae3034902ae29580ab056d049e002803d009204f478a830881db00f42bf8961000a012400c8127089a14ac076830909ae19fc0d840ed800a03b41844127800a0c2401e813d0afe0a0c10f85ef050a16fc4b0895b0092001400c80ed00fa3c540e981cf03a237cc7af8b891ee231f40ba85e3111903b609e857f000a015c4ad80ed0113006458d8089164d03b64a2800500ae0adc075c4451bcd0326295839e812f0c246e985f707da25ac59384391bcd024e7b8839480af0014299403d800a006437186cd000a00642bf813d0562100c01e8ad516422c6c02b83ed098e312c6248c4d189e3c0c71c8e79119a3a3c2fb89a511fe02240498187066e0ce47a680dd0d061a0417d82c520f61f6a049c07d0555022620180f5127e149c1cc839b073e019c03983550596025c6f54057800a0c2201ec03d055600141588403003215fc09e881300ae2b8c26480eb189a313c4668e8f061201f40c380dd01ea15542fb8a8b0672246c09a4057800a374a01ec0051ba600141588add0556100c2bf813d0992) (ReplayFast.packedGroup 6 0xcda102c57f07e62b943eb80b701b6087412d8239057e139c21b843d088a21cc10284c10502074410081ff005e081e5f788cd1b6a342410344c1979e2f4c6da84ad9cda081e1c4899e840b081c0fd8205033e0a047388e8317a511166628ccf1992330c6da8e951cda3904140899f156207440e783890123067c048438984aa0e4c12942678c8e188c31f86431fb212b207fc7ab0e02230444a89130cce23fc7e8897f128a029400c86950d1e03747ec811d0236175c325863f00720fec7d9839d15ca207c42b857f0432072c6ee877b01fe348c21e85cd151a26a44e88d7508ba0bd410d8ab3045a301c6848c13198e267c06b83cd07121e02116c77b15ca2b2411687e9034630ca116c3fb1df6162c06b89311a0e3c0c76b421b95ca357c6b08d63159239b472d8a1701ae08b443941cb8032251446088950cce1a5406e811d02363f6401c897f07f63f44572839d103e086434785d7122623fc47a82bf039508663f78935133e341c6878db51cb63d4c3b188728397006457283fb00722c645458a850a223d9c4d484851f3e072c3b78763191e0fac6f48c7505f6196c7f78df31d7601dc1648333166a2fd20e5c57f00322b941fd803904362f045e28bc71b6a39e472088cd1cda3314558899f10e6072c3f482f51b06086210dc57f00322b941fd8039066a111410c821b04cd111619a801907f600e40e681d300c20fac17a8c750cb63fbc1f7909507c301dc222421b866a15fc10c8ba9198621cc10d8d651d2a0a04122820b041a01dc25f8422843715fc10c8bed15622acc0f38d43148613dc1288281033e2f4c60a81cb156a2d4210cc1af1c820a045588ab30442290c6a181e79862278c66641cb879a0f4c1a980c1070a290c1998d43037701dc65740a5839606ec0528e1281ff00641fd8ae50a4a403459681e71896301469140a583760f843328fd90c460e7442a870110ae3ecc197811d0396029400c8219081a03fc7d486490d1d08660dd83e10cca3f64311839d10aa1f343808857103e0cbc4a28fb30236047406e81cb1bba23a411f897f11fe0acc0f3c57f00322b94292900d165a312c6248d231b6a38e472087ef21563b420ddc1cb07c2029400c8cf5043217cc2f887050c3e06ec06e8fd9023a046c3448d0d03ce425c4e48f7512fe3f44460806107f62b9407f88951f52244c1a082b3043614948068b2d033a312c6918db50fde09620ddccf5014a08642f887050c3e17cc2fa83e10032066c15981bb0982003c0f38061067e111c4bf824a8983072c33486948433072c052864d0c463f6478d41cb814a086467a81cb1fb21a34311864c8397086467a83e1014a072c26086930c9a199c33486230c3e18840078705112a1c9c4558036898317c434387050c3e1b020e5c3e1014a066c0dd83f3054e097c159829b043233d400c84ad0bea17cc2f881b712fe3f44382881d0ea6111c07f8b2d069608fc10d8913039628143cb44ad8d261abc32641b78be21a1c0db421987c219943fe88050f861f24361839d0c463f6434985f50be6003c4bf821901b50f867df81170bea12b404f83e119e912b67df85f5022e1ac4349448b902a1b3c1108a451a8630c44db8ccc88bf37a44b98c8f1a4e122a0ddc42108660fcc052811d04be0a9c0dd845f0c46130c0078669143a1a4c34a86b90be2207410c87c901b5117e052825f05360064125845119ea19347d485f301fe3f42228c6651f5a384a125cce50d8a1b041978cf50e0a1d4c00c8cdd0cd2003c31180610c9a231c2f988f484331a4c2f980190c820e747e88917119626220ddc5f5049608640dd809f0c3e1c141f0c6650d25092e2fa854f0d2619943338cf5112a231404f41a9903e20b47e884d481ff03fc36a81a902c21b6c370860b19ba36fc36086c30c3e2fcc6de41a98daa03fc36d86e10c163f646df8fde821310cc0cd40ff9e5a0a9c1f082b30ae22bf40848c49035e03fa084d0870b72042428a84c081ff0acc07f86db0c1623fc0d4824b07c22e9c0528955105e15c457e8e4115662ac4256845f08a213dc2f78281028e0782256c7bf0b7e0a040a3849303c1117e4aa882f0ae22bf47208ab1156639e46008a431a8632b4618847d079a0d9c806869d08bd11f617d82f713dd117e3f48955105e15c457e8447201a14946288e5b10e61c3c12c80dd01ee066c5a2812f0e5506a612583e112aa20bc159857115fa117c6258c49189e06bc73c8e411cda2acc5588173145e28c415380ff01aa06a207fc21f01fd06a62948c0106ce0f441e6814705f60bdc5a28fcf18fa06a416689bb09722dc2125c3e1177e255441782b30ae22bf437d824b08be312462881af1c82396c55981730e861cdc142828110e6050c3f7823288bf421c2dc85170a461302125c73107c21b8436a86db056615c457e824b1aca3a2c84385b9097212b463e8fb90a2a046a125c6fb12aa20bc159857115fa2acc558874313ce1cdc4f1824b09da13dc31d424b87c22efc36d8955105e0acc2b88afd18fa12e42dc8c4b1892313c62881af1cda396c142828110e6051c0a18b45046606a4166824b16e2117c5218d43199a22644cf445f91fe182a1f0c6e10db6255441782b30ae22bf46a48ca9196e34ac1f08d111a0a343c74a8b4f1d16390472d85b70b722acc558845f095a13b47578bfd08fa13444f786f70e86))) (q (q (ReplayFast.packedGroup 6 0x7a60cd8019052a0a8440e844703d22a0c55d83b5052214241be41e983d216645608551150d07a61488f251c5d072e1f98019130e2b7c21583dd08422cb4112882f05220a5411d84ff0a1a2074543405b814a3f64345808f1fe2193401587de8043029400188e911ca132c13388a71152224444b88c1128a00643e5868f04ee199406786b3023a046c0ef840d0c9a1d744348af70042016c4c382290a4a36ac5968c4f055239b406a405b8032046c08e840d1fb20374265894513120d740f4831d00c207340f587050e0e016c0e58af7189631346278db51c9a2b24736820d1442287c4cf81a10e7a24d443590b90715016e08e811b06ba006457b8fd901ba132c10c805b054236ac6268c511c9a396c106824510e5016e1ae8af701ba016c1138dab04f61fbc4398dbb04ad089e2068c4d189e23347368331070a267a0f4c45903d2167c113405b86ba2bdc20680dd06660e6c1ca8935058e09ec6d58c4b1892313402d8db51cf22b2422d8257079a288427385671b3631f468e421986ba2bdc206803909960bd417b82fb00c207340f581e90e0a1c1c10c81a1033e00b411b833e86bb14442928531160e2a3a19fcaf7081a132c199839b072a24d4492832912e6083c68c8bb1138234dc510433398163c0c5e48c4b04ae36ac3f7827b960e3d9c5474237848609144398cc5199e3c0c1518e45072a0ca42d2421995ee08345d78e4d176239b46268d37133e288449a892512e634644e0852b039736ac15040218032000c47288a90d1e19941338277019e077c326886915ee029408d875d11d204742068fd90072037432784cb114e224444b88c1128a072c15f8021057e006457b840d0d1e199432784cb128a1ddc4c38219184217142e68a8d145a296c7f484e70a160f9c17a81c91fce15f411b81a10346067c32b8c7d0846323c7f583a5187a330a11bc237043e0944129852b20bd08de7b8833117ea2ec472d8f57041a0e9443980770fd20fba0e5c01900062394454868f0cca099c13b80cf03be19344348af711d204742068fd90072046c06e864f114e224444b8945014a072c2238777130e08645968c20839700644348af70eba103401c84cb1182251421580219312072c382870704b608645838a85151e28b42888f6701fe121411b81d300420bec13d820d17562ebc6da8f031d06094426b821f04422494017807716a109ee0d0819f084600b413d8143064f09fc5ae8bd284f700b45a88da9124a308c64d8460804300642068fef004209ec0d0819f1d5e108c0168573184e30541e6427b841a2eac5d78db51d06094419882211ee1008600c840d18ba3aec2f38077033e008211bc019081a132c64783eb1222317417d85e7046d096e00c8af7081a132c4148825191e0fac6948c5d0bce08dc17b82fb1bd227c4492835d143d08de7f78df31d7601dc010c2c900422fbc19b41cb918226243ae840d0072132c4a287310e9a018417a831d1fde12140e588251be60814116886b04a508b65e08bc51cf2393446685a5041a01dc10dc27904f637aa102c27304ea09bc1e98203841a2ec460b41cb95ee10342658219160e2a145478a2d0a2203fc6f981c9066a094464783eb0442308c75d807707d107265e28db5119a2b246628fe481ff088c3ee8fa5040d000e102801912fe072408e83fb1fb2023c01c811b01ba230444a866704ce0e7440f8fd1128a029415c82a115ca0864001868d1fe238ca001cfd112fe0814150857f003202944a281c901ba04747ec803907f60ae4572811b118222543338267073a207c10c891311fe03fc430873103961444295851915162a3458c89a90ef6086c1d28203199e000c0a1832684372b9410d8ab11566290c4ed820198fa35220e5c2050542230444a866704ce0e747e882b901fe2184398897f0afe006405289450392037408e8fd900720fec572811b103e086447f81cb133e341c6828db51e06390419a8ed71562081c4b441cb9fa225fc10282a10afe006415c8ae50392046c08e80dd118222543338267073a207c4a280a5126208045e38d61066a2acc0e5820784461f7412b41cb840a0a8415c81c91fb2023c460889504ce23fc7e880a503963bec6ee42018392047400c89311fb2023c460889504ce199c1ce820505423f4415c80ff10c21d4c03082f50e62042c08d82370d1e175c4bf857f014a251406e803907f62b9440f8219122e244c47f890d1d0630541e983cd02860e141008ddd062a1dec6918f670b8a143c546845b13521174101821b15661e041168cc684072b9411187dd088a0e92100c01912fe0fec46088950cce0e7440f8fd1128a072c198833304461f741018200840b00644bf81c9023a0fec08d88c1112a199c133839d1fa225140528ae70a4a3c8c6278e6d133e24d475682bf101e3dd20e4c8c1112a199c133839d103e245c48988ff1fa225fc4a280a500321a5434984511a66175c2fa864b0be2066c38288570e621d4c102800f0072018417a833f063a11542428207055a099422381c8840f15fc382873107e62b943eb881d057e10dc2e485d3150e26a410381a1033e108c01683cd182e2f5472d828103f621ca103cae50402088c10f8221040e1dbc6198cc710e5081e7b88c8f07d6308c75d84bf0a562dbc03b80f7166908062bf8ae509820a041418143088a21cc10081ff040e) (ReplayFast.packedGroup 6 0x29400c8191025e057c7df815502c2004470185f50f963d8c34987d715ee1dec32786670d6a1ac411f88950396193426584011166230c3d1828b0e62064c1be83b320560ab4295851900b608b475581e8846f19e4762422d8a62096c7e541e9845a0e4c123824d01ca3f1c0f4420583a20bdc64781e91fda0812116c82508021dec265828b0a6214ac28c8b071d4a157c11b81a3045a100c1298da904de108c10682f7049d08de1f58c8f1d76308c1aa821f03a22d745e9827c8323000c1c2819b07ba199c11b8894831b000c0c6401b8006006c0c6ccdd19be3f6434985f50c7e3efc360401b8006006c0c88f6307e60994052801915ee1dec1ac823f087a199c26483751fb206345da43758cce36f434982250bea207c7df8672832306441c243598032000c00d88f5046f188446382368517073c743424f975e081474185751fd908b63bd8af709962f146da8e4d159233141068a21143e21cc0e8822d1362086a11bc193032e066419786c10d8a19a40e587050e8e1d4c32680611f09072e2f88d151e35006e1328003014a006400d80dd022e3f64085811b1f7e00e4047862319be3d8c19786c10d8a2bdc3bd864f0d12199c345881f0c9a08fc44a87470f461c7c20684cb1166231c383872100c2073414581f1057e218424280ff09ae3d846038c0b1e0639345e48e5b1a0e08341038873133e0684127835905963fb207fc935124a24c4583888d1bd22a1451680ff00560f841ac8b450342050c1aa821f041a39345ac402b90e633146678db50546095c1d381ca8037099400180a500320ed4097815f1f7e058405180110bea1f2c1fd8f630d261f5c32786650cce1ad43588cdd047e225432684cb15ee1dec45988c300561cc400d892512622f344b98de900b60fac0d18374803702942fa864d00561cc438d877b00322bdc11f84cb0fae0fec008800307920e3c1568237103a016c22e8547160e13547528a2d14ae157c2e0801b058a0b2c01b81c51fda06744a583758806012c6d48bf500d639c200dc77b15ee132c1fd801b133e341c6888d091e06391456483970662287c1a9842880371dec57b84cb07f611145d78bd31a6a288450f822d03a20bdc1d6820d04fa0cc4035801b06ea2fba222c90d1d063df41cb438987f6312c6268c4f1e0623347368388871f111400c42658006029400c811d071e0ed4097815f1f7e05540b080a30bea1f2c34987d70cca199c35a86b119ba08fc44a886f0c9a100446182e90e363d8c57b877b04ca0f2411b8445857e0f3e40d86791d8508de1568dd5103a08da1e4ceab12aa21cc718899e84cb10043eb8af70ef60994156881d0a960ecc1bec35106fa163c28187251d5615fc4aa8e7b10e5099657b84010ada0afc80e82651892264c1d98e7921110ed61c2819a871f047400180a500320fcc2198421086e13141da8afd071e16ec6268c511592396c1e483cf19ba0f76360863f0d250f3e1c28003014a006447a877b1442188446386c10d8a19a440f88730fae29a43e58fb9001e1d4c03043c9814a13141f9801915fa16ec6288e5b189a2b246248e79035e04bc0af8fbf0ada17d43e58f6d0d261f5c3338cdd112a1dec51089931166287c439889907a21d3c417890720a627c21dacf63032234fa1c7c11d07e6108421b80a5086613141c7800300322bf426785bb0cce31246268c4f18a2182c44a81af1c9a2b247368e5b0ef628844598621133e287c362894b1b1204bc7df856d1eda00443e587d710e6209411681d109be0eb4106827d114201ac38b8d4a871f000c05280191a662bf42dd8c4f1cda267c4aa885910aa3ee43828a1d0be2077c3498f1b19ba1ab4015864c86b3323c0e9835887130e5c7be899e849f0e1c127899f1a0e34447818e45079e0e5c198806b05ee00b21c3c0f71ec1093e1e4833117de2fd47818bb120a20e7c1f7824f04190b7e16480f705be0e9a1c2c00303be191c7bf4359805a108c6d4814301ca0c9a19fc2810667090c106431f844622b218ec61f0d79099e3ef8f410c3e193212dc55f0afe08de5838ea4845b25544a589f11a4230bc4d88c8a83d31004265820d175e2ea47268bb11cda06bc6268d37133e09f480e8a2112aa157c2b985791d4a218c583405b904a1f74111887300b6333c2bf8e950b7d072e10f842307de01760d0820c80b71f744398cc5199e1f0474a8a2d0b5a0a0a001c0031f7e1adc08b80218bea1a4a001c8c1128a029400c8003112e224445488ab11ca229c47482670996008402d869308a2193c33486b303be066c326887f0eba1c6c015874b0e9a072c4c481e900ba0ab4132881b088e0ed433c837d0b1e140c717405d803221fc57b802b0e9a1d2c398871b0eba0fcc3eb84cb103a0afc58384370b86173c2e48e2f06b228b40e2845b090a12a417a831f007208dc11681a10346096c4398cc5198e1f04564805c84b7068c412825b01ca37ca116caf709960c74116825504a614ac07b8226863b2bdc43981c9095a332211bc223043e08846f98f71040a0cc43f38872838b1174241819d038a00441138873198a333c6648db5054639b4106899f03a2073c2118388844f080c10d838904aa267c28c8d071a2239141298387071e32747a2833084372f045e28e791c9a086c106420384e609d413782031bd508666258c4d1b6a393412a826f0419)) (q (ReplayFast.packedGroup 6 0xce44cf826f04f224d449283911bd6061412b89870f5a2f0a095c895112e08144c38835107615c42dc8c4d1c9a23341088cdb00f20ce40d1812a840b21bc2b682c5183616e2101c33706720bec233801f0e5907a600c8945088e261c41a85710b7231346278e4d159239b4108899f126a24940c28ed91785078e06d82b88397006420b82b88393131415c4029852e20fa013c00300321b9c15c8fd91c9600a4334826d0462131400c8417001e009c0088667112a225c3278fd900c6251400187d70fbe203c408873115e614a42dd8c4b189231346278e41119a39b419c899f126a06646d3888110fe3b9443789870ad20ef42b8845d08f611bc16e88fb14562f644ea8e7f15661dcc0d18218838b267c72a80a88053000c00c86e7005106de00c8af715e22b9457e837b13863f42014c0031fb21a544048fd90052410c349402980521a4a0cec7571f7d063602680530739040600c8af315f203fe4e182e481cb16bc62740d181a2036c38080030cca045c38187df205d036e378800281a31994381800300321a5437387de814b06dc3e485f50be6003c44a891701b5023e26285011c9e084202ec4cb1c8e267a02dc90f148900ae06d82390a0a116419083f0803726ec1f740038006006c7b18e031f7e0e1200dc01b11d2239445588a91122000c052801915ee1dec015811d1b1e1a4c07f87d70cca19a400781df006e1c9c382861f0c9a235c3a386c502c221bc21b901d18a2396c439882f046e206c0e384570aa20f62015c01b115622a4001802b01ca1a4c332866903be03fc00780370e4e1c1430f88d7003622a4001802b01ca1a4c33288ab0cd2077c07f800f006e1c9c382861f0c9a1d1c3628161025e1d2c398819d00221f5c4748019081a0294472877b15ee132c44b805d051636a46578fed16f2016c40d8bcd0202267c6838d091a1e3c0c5648e5b1dc22884047887280b7006c4548003005603943498665115619a40ef80ff001e00dc39387050c3e19343a386c502c2225c00c805d00220294474840d11ca132c3bd828b1b523fb46a3812f0e96193c3eb8af7114e03440e3881d00b6117423c84731f9607142bf8573148103fe00d88a90d2619a40ef86650006056c31181cb0c9a38ac36240e5822e3f643458fbf1769034640f801b1152000c349866901a23efc6c2800e81a3006c45486930cca193c02e80a5104a20a44748019081a03446f9882f103e00ac3eb88e50ef62bdc26588ab112e000c00880371b521c9c6a38705103a071c30f845d0d8a05847f682270406086c520851904a90346052801b11ca1dec47484cb00720a2c7ec8161070a066c15f842a80bb00ac00d88ab1152000c05b81df00ba034440f80e50c46130c7ec800f0d2600dc332885a81cb1f5c35e86c50c9e1a2c0978fbf02c200dc0ce840281a30174072821f016e077c052802b0fae006c472877b00322bdc47484cb1152225c0018873198a333c6638db51d2a2b241db82530a9a2884298852b0e2e130c71989c10c9a344c3a38e3d0d8a04bc246405d8006006c44888e5014a23a4265877b00321034015805d0559024e4a589511ced023e4d6877b15ee132c412820510c501763eb801915ee40ac11285bb103e20bc6258c4d1b6a2b2450f89d5076e20141e7402b803623a400c840d014a23943bd8af70996229c454889700061f2c3478d8f1f7e193c33280dd1fb2046c1c280390c461b14326881f0e8e1c14383805d10be0d7401587ef011e074c0498a21143e27544f080ff043e063406885bb189631246da81af04a20a040d08563132d06360a18355064d03fe00d88e5003202940018897114e23a43e58fbf1b1e03747ec811b070a188c36288a90d1e199432687470e0a1c1c02e885f011e132c57b877b0072207c1ae802b03a6024c50f89dd13c227543f7864f01fe0634068cb0701a209ea0c6c01b014a000c3e58fbf1b1e3f6408d86230d8a017415f885e81ff0d740c682bf01fd06362068f6109ae36a47818fed1a0e267a049c7ef06ba207c01c840d1a5e34e478182a31d2a391474585a5041a36ac03b81a1048a2c1c13d828104fe2a142428abf01a2050c01685730125034622c80d0811f132c57b8039103e0d7401587dd0fde10343bd8feb191e346c694808f143e34bc69c8db505463a547228e8b0b4a36ac03b8b0704f62d145428459090a087c55f8251034207dc63e82810ae60342047cfeb0fde0d7401c840d0ef62bdc26589d5011e366c5108d39054639145a78e8b0b4a36ac03b8b0704f62d141cc848513e231f445a8ab501a310ac18c80d0811f1dec265844d03420fa44f8807711762d140e4821f04a100ae3bd8873198a331c6da8ac9040e096412b8a1f0056087c4f08df280bb006c454868f0cca1f2c7df80031b1e3f6431186c5070a19343a387050e0e207c052811b007223a400c840d11ca1dec57b84cb112e21840478873199e332466382a31d1639b45648a21143e38944ed89d700ba267c55285b90451017649a892512e62e8c68c81e300ba2702047c01b0f963efc0018d8f1fb2188c36288a90d1e19941c2864d0e8e218408d88e50032229c44887ef05522cb4150401b8006006400d818d022e3f6408e811b1f7e023c31185251ec61b0419786c50d121a2c32687470e0a1c7c1ae8861045106464ed8b72831b063400d85110006) (ReplayFast.packedGroup 6 0x213c3ae887f11061e4c57c84c9028231345648383143e26a44ea8ea509aa332c28381c10b4508b603c818b02b63efc00186b10ea22cf410c80790326062c0b08fbf01b6365442781e9036e14946d38027003208dc407822d1c3a022a11bc00300321a446e4803516160cac179421981b6369c03c81610ada062c0ad8fbf1b2a213c0f481b70a4a0064208825f004e000c25585b11896313471c8ac9040a08b40f784ab109e006434a8dbd0cca1ac444a8d4113fa1e1c3ad877d0706220c76289a9043107be24c81ee845b213c00c87d70fbe203c4408af3126a314c53a8895145a199c17786bc840b1804173803708e604060e388091e3501e606d884f1b2a07a40db85250032104412f8da7004e000c79b86c30cca199c10280dd1fb2065c34580390c5a017c0a88895020240346258c4d1b6a3c0c71c8e4d15923f8425588e7114e1df450f807913aa086449a8f2b00d241444ee886c84332c145478e1b1d4907060e08a8e840b036c42780b1004e1b0c3338f370cca17f40f480030336081446286310eaa1eec40788811d85081606d884f03d2066c05880270d86199c79b86650bfa18ac3ef87ba8163009c0aa80b083d3009c05180b1046106de219811d01b6213c12f8da7004e000c4ce81090ada3efc0aa815b05c206dc0f484d307620dcc43741e9895600642028af90efa13ac6268ac9143e275417083b1139a163c70d8ad283931e6417241b786560d3c19183b1094a12742c78ad2833b000c35d80279182009a084c11d0211059e49a852701ab395c4cf406d803215bc29285b7189e39b44cf8925126222345a38c5518ae31345648e231c9a312473c877d099201e450f8a2113b61c5431e808300da0c2c5a283550799034600c8531126a267c6838d051a123c0c7208ac920a203442988019126a38e4834857f0efa00c482783eb191e31d41d0865d02ce415a068c53104420d4c2a44027800600643738da7000600643738026809b0f4c1e882fb20a9009e15c80db009a009c001801901aa067440780d10d2a199c35b8669112a26240cd8897133a071412f87bb07e6061404181c90efa18040f48e17045906ae38b825881a3365406880d50032045c0ce880f000606ac4c48891122608f43018729150a0bcc58b41b584461ec412b41ab809a04742928571003210442db8c4f1cda31345648e4d189636d47ec803901ba2514001897f1b7e225c12f81ab0efa13244cf80791442287c49289d712e637a468c8da9043e0edc12881a11b3506ae58b846c833b365406a804d128a00640d5819d023906ae06a8571009a009c4a280190a5206d40db8417015231246268c4f1cf2388c736899f0db224b40e281ab189507160b08421033506ae6da8003003225144c488910cce36f434987d710121f7c2eb86031bbe1cc400881ab025e051c0a1839d11b2097c3038773010618f20d5c3d307a20bec5a88973017a06aa0dbc0270032267421989890336245c65a8fbe836b03540268945003206762088935038903560268027128a00647e88987112e101412f8d95036a14a40458c4b189a313c6da8e4d119a39b406a81b7033a066a0dbc0030032267c49a89210866020c0e48203066e084417d87730ece25cc6f483eb0776240206ac9450032035408e41b59b2a097c4c3856d00321014427897b1fa203440268027128a000c4078b05110a13643ae84eb099231246268c4f1cf239345648e6d00f2288450f899f13522a145478a4b036a06dc7ec810b023a065c01c892506be0dfc22e846f040a0e742fe868e840b037444b80190c9e23ec1a782f5079a3fbc0168da913be37a20dbc019080a225c4a286951e3619a4357871d0c021c14007874d0072018417a83cd07a6241c0608b311b5233dc6f4894313be1de401641b59f7e062c3ab412b81ca022e2b684051c11013600c81b705722b9c0808fd0804f0064013804d00a6036c0da808b0256213c57382b88257263c44a82b9020300645738100811704ac013808d009a036c0e5808b039200640298039001a018c4a282050432263c44a889703c608b42b685b9189231346278e791c9a2334736899f032a018c001801903960ce41628945046e066443742378ada365403c8deb124a050c738422d928a261c2b885b9189231346278e411c9a23347368ab315621e3c19b899f1176240c113c30d044b2d1c446421981b6086210dc3e9003215c429285b9011e312c6248c4d189e067c6da8f03035e390472688cd1cda3d7c0238ab31562083c19b899f04d622ec481893504ae31543d88cb10fed081606d820504331acc6ef8809032a1a52102c0270116000c3b387730efa1d74095808d009a036c0e581c900a6013c0318945131e086444a8897032a0ae42b885b91892313472088cd15662ac419b88bb1e420612095c027011a013406d81cb011607240018053009e018c40f898f036a04ac3ae877d0ee61d9c0cc82b91b2a08640ca82048433368c58587df1b91081644a8897128a006441a89890ae20fac2dc8c49189a313c72088cd1cda0cdc19c899f058a061436c893512e615a445d82ff08ba27b20dac0db1b4d04ae0138053009a207c4c78895112e023406d81cb011607240018019001a018c4a281e3033206546ca812b0a4a14040478c4b1892313462781a3033e36d473c8e4d119a2b2473681b5041e))))) (q (q (q (ReplayFast.packedGroup 6 0x59c17d82dd084211742b441cb80060ae401b84c5010600640ad8af30a5205e42808c4d1c9a07a446683370672313c7368c49035e312c6da81c11b4e07742b886d903963cac2df801d0172010c46c41cb82f2056c00c82b915e614a401b8501189e39b400181dd0db2369c2628083189a39340f48ac9119a31247208c4b1c720704013806101a2045c08081ca83d31dcc0d18210839700645798003006e1b642b88083098a0cdc0138c8f0396207c0f18ab3092222ec7e741e3898a0cdc17a833915e625544a68de9125a069416588a1084229c46d28f1707520dac24285a68397009c05886c303961b120eec02700c2034408b884f1e6e02c436181cb8cce0b020e0cda70572056c294801915e605e401b800304be06de26280830a021d9c0e98e5080c3056c15c852900322bcc08b8179000600dc097815f1f7e0584030808b0022312c6248c4f1b6a3c0c71c81af1cf239b40ce81b712aa25440e086fb00de036c110821f03962d146a4888d148a24b453a40db81b61d020e5c221043e09245a28da9111a24b402381ca80df01bc17c81dd0c1e2d320e5cd4717fe29140d68a711372308a0e0c01902c200dc0bc811702b60ae45798529025e057c7df80610116312c6da8c491cf2313c73681b712aa06bc00881c10fc61fcc01482850506087c1f7825e838300640b08037000605e408b815b05722bcc294812f02be3efc030808b189636d46248e79189e39b40db895112aa067462688cd1c9a38e400881c1043e072c49a892d1fda1ba40378da88397087c11182210a5229e453a831f09161dcc26290368383058400c803702f2045c0ad82b915e614a4097815f1f7e01840458c4b1b6a312473c8c4f1cda06dc4aa81af1c720a0c36781c114f229d438b87b70051070615c815f0032056c0b0808b189636d4294825715e605e403086cf189206bc0978283006e045c7df8e79189e39b40db8955033a38e40088935125a3fb45be8cbf020620fc05e87b70796307c539846b1e8906de00c819d0022267c1e883d3125a0bec5a881851a8237a410f80bd0e620eec12b419d929624844cf41858cca1ff434a4179839600da0adc0370032045c00188fb0309045e0018019006e009c06e81171fb204747df840d057214940ca825f032e1314041815502b62be43be850107d2023c6258c4d0346067c7818e4d119a388c56480470b4a3aa430389c11ff618f20adc019004e00dc00180dd023a045c7df82b90a4a097c0cb808302aa203c2628da701a210347ec803902161e4c58b8dc9110a2b9c2b8881f1bbe14043838799189631246268f03035e3904466804706720cdc16382c905ea3d7c0ad89550f660bec0a1821b15621cdc51d415b8e42309478b4155898a103457989350a02312c6268c4f1e062334736839b066e267c1a882f5077e3c5a06dc73f050500de01b81e280f326ac8558a710f622912036c1cf041d01860af856d02c100de01380030032036c6d3825f1b2a01e45738571006e12ac030812f1f7e05540b0815b0316028c0c9820512aa10140f785b9189631246268e39035e39e456485bf07a60f441a8806d0d62231444a8dbd00322b9c2b8840512aa203c3498019006a059c1d8406d80da22543338ce710ee1af2036c019080a255400884ab15ce22cc449817919ce3c6c332803510de35041aa873111b622c4036417980322b9c3eb87df101e21fc43b85290eb642144fc81018efa415a068c66510861b0a030c0370956036c6d380790ae200645738d9504be009c001834b069a0d040cd810901ba045c08584110b72312c6248c4f1b6a3c0c7208e6d00c2070440f8ddf108621dc43e870701a21a2439486c10bfa231417984d3020225540b38a4f150904061bb8f1681a300640688955047a1c82068c525003210442b88ae7133e2ac411e8931036a0e3474b406180322b9c2b884110b723134564889111ce22a445390210efa287c4aa80d113ae203c0368c210c0e208201bc01900f22b9c06d8d9504be369c0138003006e040408480610822224447388a9114e05e47ec81971fc2017c18886c10d8a0cbc4aa80d10d1606da0bcc0030032267478d895501a2203a080c03703390186013803700c21b0400c807915ce036c6d38571021210446ca85250b6e312c78180031ae605e402f8955084e267478b834f01ba41aa030c0db006e0404084807904be369c01380190cce19a444a800f00c2109c4aa81788383009c05886c30d8a3c3400741798202006403c8ae701b6369c2b88037021210446ca85250b6e3124720825f004e000c0b3880f03823f640cb8061112a199c11e86c30c06207c43e872908622ac2030c62d06560c5c362806102f2212422a81f08383203c6a78f1b1b7a199433486030bfa1ca436281b790fa0aa2080c0db006e009c0018009022e35cc33286671a82225442486290d8900de06d8da700f215c400c8ae71b2a097c001812f1f7e05840ad818b0146064c4aa8405006e0404170803502ce203c78d4101803210141a7832b05ea0bcc1e98e79189238240c24037911e18041738fe1006e0c8c22a810080f3036c6ca825f1b4e009c42781e9036e01e47df816102b6062c0c98219045a1af43328667038208dc4478fe106461294251875b1a8108de42781e9004e225419580351e361f7c407888118a5070633280190822) (q (ReplayFast.packedGroup 6 0x95412b8491034207dc0fd80031df20ce407e84630c3a0b745828f27114218f475483330732187c3c341a58ada2b24726840105f236a40d2828304fa207c0e981d107de37cc49d85b11896313c6da8e8f04aa12443eb87f30fd21fc4388870900063aa441e8b011b3a22120d2c56d08020be46d481ad0b6231246278e791cda06947f683d307a22d4447f8907133e009c57c860a834b10042b681ad0b62313c7478491189239e46258f0304420be46d48bff034a090c17b83290846068413a8b5f12620e7c1c489a9137226cc07e8ae705c9090e19882cb121506b62b68e4d08020be46d48bff17c2349c2928521048624ec7af82f703a206b445c820d16ea39e4443873318920fac2dc877515ce27aa17cc2f900d60cda248c07d0092061a0d2c337034a0bdc7574275898a15b420085b1189a088410f806b1b522d145ff81ad1216108c1948b5f137a1bf41f782750509122e141827d03a620fa206cb05148e0e6426a84a114121e6a1e3c1c105720f1c372895512ae213c4a28027063b3e8c3ef8cdd06390f1e206828912ae255411481c1057201f42008049027a061c5c48ac9119a39345c281af170e36d44a8894b15d6132c5a1836f066e0ce41e382f909161f8c1118f2b090609f4129852f1e8a07ec63d448b805218dc168440d928a255c4aa840d0382213c245880f110a009c7d188690f0a292433284d509421af43108a088917070437282b8881b255420644838a3a0f2e11082568733376444243338382009c3cd4275804e1ccc39f8275091a088410f8839105209cc41d873d0e620ccc1e58c4d1c9a0e6424184c51dfd120e107820d002a00fc211439985ee12bc181820f041a00541cc8086879738246ec8b051b921e6c57c84ea8667123400186f70e620ccc2458eaf18fa0f2c5fe8d1d1cf231247048482866712bc5b98c4917520ccc2d8448d8a42068425d820d1c9e16c2245c0030df61bdc3988eaf18fa2ff46a48d1d00b6118c241cdd909062c143cd8dc889072be426484eb189631246268f031cf22b244858a1b0a4a03f46e889c088c714a43fa8af31c1224cc231447b871e03f43fa8db51e0638e412c8257073e03ac53c87bf0e2e08d47078b8c88f325542138a4c81f7009c6ee407b81f601ea07bc0f7013111de55888b5155d11ce6f489e5127511be07787c488db255c1e8446b983a31142c1430f8b2e0c3a233c94f129225ca232ca43155911867e88b011f6911567398f170d8a23446484447882e10142234451895e423a223c0a71339111607d9026888707046e9443f95fa374a1d9c1c10031015600180191fa201544bf43af8c461622192c3b3064a0eba21bc1eb0eb510760e08e0c8567107419c82b3066d10ae21b8443085510c621e8430886f070415c443185420ae40e0842b84c6321a214c12d014d10962b98de4883b12fc7b742b385963d12144c28905650fee1fd8368881b070458941759486350c6578ccd186226c42f2817488170a04142821f029d100e1b383fb980235221f0c1c100750f76266864c87b30d5c4a583d0875b187c31183ac879f04dc0988da8853b3d2434a424b91c6272c007816b04950a26144829c879314742978a6b1d5e12d44ed8a18878326b453c426584ca0a921dac5f50d1d0eb66808fb887332cc45b04393847a08fa1c8cf45066d0e3e49f893500310c96091832480af015c1b443858a9a095c12c82230a690e0e4c0803d13090df61a9856107a10a2e4198c8e813314ac25c84090b760264064425b8516096a1bdcc7f0de50dde64186f2846f094c0d1825708ca1612096c027046d04a63768532801704a4005812c86eb16a422c85aa86e714a476841558a4e05521afcad713e5029605286c2805700340154001800213721aec0491b3d0d66575842482272b5c089414187ee05021a6c3f51ce10d2e2058dc686870ff426f404d87ea01320b3caf302cd0d061fa85fe865f2b5c82b42b78fc63e9a0bac40d1f3d016602c82b680f701ec0ba432b8e0610fa083c421020d0c9e088866a86472c2c41843199cea0062037c14700dd06a641781a881d714c4075431781ea2172023c40d008d0bce56c893885d72b6436c40258af60092173c3fd0e9d0b0641583c0857f10745bd414595b60512154c527201505f60be880e852f261c1a1428b8aa6006213fce7d003109ee5768d6e84db0704306426583821d7a013c183004d070637681c084b7081400c86c71ba5093e2918e64848f091c1d9424986da39ca123c4770761091617a81dd92aa077211cc2230501009e36d86dd0da2009a11bc6c7003108b64b98d4483df097c0e081ee84371bd40e241c18daa07020f7c25f03de0a6c020821988761832102c43b200d07c62b6814d050907be4e28f2d04bd078e503819a83bb25144a985d11e2d072e76b89950a990706370800282f301ac0a381cf05f22d220adc52b022f068412c40c9858e0322058cc7d1d5e1bf417586590f19000e00c80030dce009a030c9c705c900de42c86a6804f365412f81c1004e0184068815b057214a400c8af3022e05e40018037098a020c2808c4d1c9a07a40e588090fbe377c05886c30d8a193c333862b0eaa18a400788950022225c6d381dd1d8623ec58541dd898a2bcc2948501189a233419c82c5066e313c7368c4b1c721b642b883bd0dfa323c5f181e31bd2) (ReplayFast.packedGroup 6 0x5f450342e589f60dfa171c90f07f505f6170817c859b39741e086fc8487287c39e88408333252c4a8888c82a727c450c40ff8032105c12f90490ae2018607f82e500c2165c4c181528173030405c839a82f7009c00c41539bf637bc5258ac681bf037c12c408585ee3a3203fc00102a62044024800100fe1b34042407f85121ff43ef806300fe21a43668400810b20441628809101e377c042816b025e0594007818705c22e1c1c785312031054e4088289058a202403e84cb06722fd44d386cd0922377c097808583061f7c30f86c5115625fa01ac80f101200040bd87fd10221f5c00c81530006097c01a8571107a02a40fe8953189631246268c4f1c7239047368199110202120ccc02710d102165588a330a520bcc4ea82c5133e0e3c4968a5f0842021426481891b2e276c0d1897316be3aba042ca2b08e20d1c01384e1010a182a0bdc47f115e274a01ac811101e1f7c000815304be14a416287fd109622040cc803502f622ac43f88810fbe204440785290fae00644c1832318a6157c44a8e0918963c0c71c839714ea0d44516891f05de1a1c013864c82f72044407852902f60d220ccc38f006b108401a819b02f60b8c4c1824282f714045f8817a806b000c50382ed05d200d44c185970d263ba448c8d8c82f70b1403181f282a720443ef88090ffa0aec3ca8019004e1b34200861f1bbe272c0b286be80572bcc29484c91dce312c6278e391cda29e4834904f13560fac13a899e80370394280400d929a267a000c001001a1b340b687df0ffa2024423829f0306006c30f86bf10d20284200401b801a00040c1807d02da202442387df0e62203c40887d70032272430f8cdd0d8a0a5c4a2897f112e0ca2006cda70003000415c800102f6000c408880f059a1ff43ef87d700322bcc00d836307be0e3c006888104be14046258c4f1c7239b453a812d005628b443483e503320bbc326402b8006203c1c7812d110217cc4c186870fbe00644078af30fae097c62985010646225462583d71c723cec48f400d901e000400d87d70fbe20443fe817b06c60f7c1c7801915e6000c166825f0a02312c6278e391cda29d4516812d07c6054c440800d0d0e17cc4c18c5300560de444a400d801a212c00c869301b20f9478b8c5309420c821f2c945133d0f8e3fe886900061f7c0ef81e30c9a1a4c44082ef12fa40121efc0030ffa10846cc83b10c5e19dc349812d03c7077c2fa81e286c700645798003059a02a42b8883d12a607f46258c49189a313c71c8e41159239b41798ab114620d8c210825f076218bc1ef892d14be0f8c77d87751d510f8e096860a87bf0064579899e86c7254c1afc57102cd006e00080030852006a0fecaf3015215c441e89531ab2312200dc00110fe2204213825f0032203c579817b0006204416687df0fae066c0978a07002205f41c781fd07ca0f8c19180a90ae220f46258c491b6a38e40d783b714f241a4142801b1ebd0c8e4408019101e2bcc3ef87d70ff20c8c51684c914ea38742dd41fd884e00645798003069e12ac2dd8c4b189e38e47368a75133e28b4013894512a60bbc783417da0fa3b920bdc80f102200641f982b9082e10442b484751dca0ec41188d6907be066a000c811101e0b343ef873110121ff43eb801906be36d45e48c4b1aaa10fc00083f308260d8c772848502fa05ec4cd88ea8003204440782cd06be2f1c7478db5189610fc1448e6d178a233402487df0e6220243fe87d70032060c43486cd0c3e100403184991bbe061c56c812f03fa1b1435f87350c9e25144bf80a10996267c44b8001066d126614481830c3e1644589884b130e2a447dd812f092110fe4088049101e006420d80a9087d0d7e4088049101e0b343ef873110121ff43eb801906be106c01386cd087e21a430f84011bbe02a40318c4f1d1e061c09781370d7e0ccc4e5443f8fbe212c00c841b0ffa203c01386cd10d2187c200898700c63eec36286bd025e33742a181868803187c7b1864d0be625fa1c4c9871ec50d7e166804904ae087c795825909060a2419981a3034204dc03283eb191e2ff46a38d1b184612141b18413071e061c5c38f031c720e6c1af8369121e2bac4448eb314ed0d8e20f85371dc90d7e1c7839b14ea0da4842805a8667095c12c8f2b0c110b362988529083e2d6a021c049007a132c5a18d071a2234246da83bd171e0a8c564848307d612445f385df00862e440cf834512e90006024803d15b2132c5a1838f12420ccc19c8001170e2eac6258d2f1aba124477381310086107c5ad83b11dca0d4429b8485059a2f246aa8f7906be3d5c52f8863141e20d455542cd83720d72000c921071e012420c8db5077a120c1f58c8f17fa2f7c4b9836300020bfc5a58ebb059a308a199cbef1d0636d41de8d3509060fac77d835905fe25ca194c4cb08322b7c1c4899f05d60ccc19b88cd189a0ca2199c4cb071e0ccc6b28d571a722d0c1528ee70a52312c626835f1b6a233452f89af03720ce416e8bd918aa275c17f8aad0aca38f21c4cd1106673a2c194cee7054909d64a3894d12e5095666e80030dfe1af40948dde84871084118836d1b320cec78b41ad85122bec36d843e834b15b45648e2308020be45a28c6b1b522f840d286fb0b7e088c141827d103e209441987b70f5a07340e8893b0b62312c6278db51d1e))) (q (q (ReplayFast.packedGroup 6 0xbc40828aa1017a0f444a28db11ee61b1209dc17b076609da007c0210586131c00c800308320ecc408817b001e112c09d8987064221a444282ab160a01f41548c4d119a0cdc17a815102d601646c98f1a827700641618003001e112c1438021098e2be420c83b3102205ec2b8869507da199c3328c4d10d22334155807d05da0cdc4bf889505ea04ec310816b1c962142190c17b0766199406880590d790bc61d9802102f6069c3d4400f85860ecc408817b00421a543328669001e21a43d482ed1e3625fc7d886c4858705ec17882c302363b5404a86cd063b05ec1d988431bbe188c43485f10c990c6e1d98003007a213a178c28702f60b0c08d8ed50d9a188c1788fbb007a282a187c88505e70e8c43442f182f6188c0b5804507390bbe1d986cd1b290bb60bd8d8e85d3165c4c18ea51dd2294452a889513fe116a172c0a5061d0b0e1d98d9510221b3415fc3b302f63e4a143c3b3053105a63118169073909de709886884ab0ecc14f424b814a369478b87210b2e246c6b484da84773f8c7e8422982f6032e36180cb07390856381823b090107fe02a86c28393129c2fa839281971ae406541bb82f6424c4bf417d9b4a39cc18d8b8a814b23a44c1400f8cd21994333817b0c3e188431185fd0e0a22540078f1b0e4e191c2a7406182d600f40b4405582f6000c34a86930be217d42f9897f007a215c253839d0c42188c052404582f633b2010c04507660ae4366804507660a940bd8021109e0c744728054808b00840bd83b30f362c2c02281c902f9011602283b3037601846d3856d000600644ab840502cd06ee01083b3161605ec3cd8045023a06ec40783708377018402283b300422c2c6d3856d000605340bd825f1b2a1e6c00c8957080a2bcc04585291896312462680ff1b6a06bc73c8e4d119a0ba4262814b03c236b42f781bb1eae01dc75d81a483c314a400c8af30006207c4198839110a1f5c19980bd100e37cc00986cf04de08220ddc019004201141d98d951b4e01840458c49035e05ec12f80030dae07c411181d303fe06ec42588450e0a1c1c6178ca30efd06ee1d98045004205ec12f8b0b1b4e018400c8d95011631240d7800303e2074c2b68dad12ae39e420282e9029631344668c4b1b6a14a43cd88850fae0ccc403801d03e505f64079002808b1b3402240ff8aba16da022c019038201140bd80210f362c2c42788850fbe204466e861f1b460aec35e821512f614f2022c17b0042217c1d9879b05da1f7c4fa8cdd0c3e1d6c1439096804300841d98045057102b61148018808b05f4010c0ad0fae018400c8955080a15bc010800301fe053441e83b30fbe204440787310a5207f40548c4b189236d471c81af1cf20bcc0f88dad0bde11b41e98493008a22ec4f78d211a522fe40038ba506ce0e9c0f040ff804203de1d98da680431b34030803d0ade006420280ad12aa05ec1d987df101e36bc66e89c902d2129c0b38d01004102b607f83b3057203fc00181bb107a01840a6857f003225542028ae7049609541749049189206bc73c8e410dae07c4212814b08da0f4c1ec87b31b0e03143df81d305f611f40568d21193e2edc0038c8b148608cc49680f684ab06ec125801915ce018420280ff000620f40a6857f12aa0ba48248c49035e39e472086d703e211b41e987b31b0e13cc06281d308fa243c6908bf906cd092e1d980ff04bd06ee1d98da701ff03fc0bec061003200f411440ff8d9a05ec1d9879b00c215bc01e8019080e25546d78885162e059c6d7817b1c5234040b483ae80c303fc030811f87660ae207fc3b302f61b3407f87df0c3e237c12a40ff80c20ecc0bd8b25058501860bd83b30f3603fc030811f02fa06ec27287de837706ec07f80610766047c6ca8529071e05ec12f801908222bcc174850118963c0c0be80dd07360d440cb819503163f64585879b110a21143058ff912fa205a0bec0190376104407f806115e60ecc585817b0f3605f415f41bb81fe01841d9811f00322bcc0bd8b0b0f360afc08e82e9082e05f601a837080c30ecc030411f80322bcc20d824a81ff05ec1d982bf003215c457382ef000620f44a9811f04be203c58b8d9505e21044174817d01fe13146258c49189a313c6da81af1c8223347368dad15622acc516860b133e23fc49887cb150a2a2c50389c706fe0b94273827709fa03747ec8197036a00e41f38a4305ea350c0dd833684ef23fc34a82770cde247400783f100720bd419b833100ee3dc45a289e511190bc61d98b17101e05ec08e842105d2363c3e58f1b1cc6078c1788474823f0bbc08f80190822000c4a9835f057d047e177801915ce05ec1d982bf023a10841748417006a3654305862f023e1f2c13b82470ab213ec5038e7281b70e3c20d857115ce149c2db8c4b1e060e7c1648047189e39b47478c49035e36d40b382eb129a22346f483cf030e019c5a2821f076e036c1dd42ef8032106c573824b8d9a05ec1d982bf0c16199c6df8f631dfa00d46de409f82f6027c12542bf8766369c36682be85db214c585888485d305ec6ee42bf876636bc0b6817b057e337436142bf82f6237a118ca33044215dc7bc84f9179235947958251006237ca0bec5251b29028e0a48da8811b04746ca843302fa04746ca8433011a08c405182bf06da3664123833b0ab213ec1f3417d8212) (ReplayFast.packedGroup 6 0x846838d111a0a39b46da8e39171e39048278187012a067c06dc251019709c41398188812b000c09b800f00020a24010835d07de1da441d89d90e89023e001800107660a9444280cb1625015e110821f00ad01a6795894120d101661d9817b1fc625fc7b14053812a0afa000c003001e014c04780691fb6000401183b300b200040bd8ddf0be221243ef89cb0cd21a3a000c0190002003c001804907660164427802100a601a406d817b108621a43d486ad065901a6047800f0006000402c83b300a605ec4218869057601a204fc5150a423072047c17b076634cc02cc02100a6131c00080190006106c0078af9076605ec02c875d0f3a21a459b87ab0ffa04ec04e85250a02023c6268c4f0346067c7268e8f151204c4248409d8cca0ecc3fe800302f634043118fb30d7a018411d405980a6003c00180010092006420d802102f60ecc02c87df101e187c2948f1f05761ea4627806313963a3c0c3812f0d7d016604e80210032014c00080030836003c57c817b0766221415d8b050a523c7c6278e6d00b201a41c7899f128a038433488ec80d305ec178811113950166000800f000602741d98885160a14a40248019083600840298f1f189636d47958c4f1cda3a3c71c8f0305762be4082844b071e0e6c1cf899f06a20b244a28059027a2544785806700d101660bd809f0c46016422a410580a605ec14e82f0813b008400c8053001e000c000804908362be40bd83b3007a02743ef880f006a187c06d8d010d1606343d4409d8002000c01e8053001e05ec1d982bb013a041433486891396043c326410582f603847f1897e81c305ec1d986c301bf13347b1409d82f61a54176866712fe2254310809e809f155c02740538006003c0bd83b300a61e7415d800080a705ec1d9804500a621247c7405380a601140bd83b3013a1f7c346861f07ba272204ec0530006003c04a8fdb008a00040bd82bb013a037c070823f12f6155c36140e182f602741d9838881bf000400180cb876605ec01e81bb1ec50256022800302f60ecc68080950c463d8c18e839d047e01844bd405380a60ecc42487df057d014e00080190006106c0108af902f60ecc15f87df006a187c0028a12809f0ecc0bd88690ffa04ec33280ca80030064001841b00422be4007817b076600043ce84c91b5e21a43fe813b0cca038468085250b76313c74780dd045204bc25381870bea08f47fb400182f60ecc010800101be013c3ef868b0c3e425c26687a8809f008400c80df000203741d98daf0006106c0078af9053e221403e8105160a14a478f8c4f1d1e39b40c3812f009e112c1c783e502a9013e06f800307660a7c03e800101ba006420d800f1b5e22140828b05004214a478f8c4f1d1e061c0978e6d189a23346258db5098e2be41788d0100a6013c79982971fa22aec0ce88970522080c10e8250820b037c00183b3053e01f40bd8daf110a008426380190002037420d800f15f22ca408285251fb616ec0118c4f0f523a3c785812f0452043e3578f62820b0ecc14f8daf001e008400c82f11a02048c08884cd00a606340278f33131e3ecc34488c1112a262445381050e5e1c143ad898b08b2166c10a4105838607d468540df800205ec1d9804501be1f7c346861f07ba425a070c3b31b5e05ec0b440df82f60ecc6d78045000207241144001876636bc00c80030836003c010817b01c2131c08287df101e187c29487a91e3e018c6258c4d1e06233419c82c50002112477c8f4d01be0954550810f023603c41c784d682370ecc4378000821f199c4bd86bc81bf008400c80e1001e000c20d83b3020a203c2948f1f189e39b457c84c702f61f7c30f87a900c631344668339058a00040ce8f4d1df2312c71c8db50e621f5c475829f113a0e3c0dc820301be1ba2082c021003203841d98daf0006106c0078af9053e221403e8105160a14a42808c4f1d1e39b408780f108960e3c785899f025e25140aa410f8042006407080030836131c1d9829f00fa003c57c8daf110a041458285290a0231344668339058a0bc46d88aa1052e11246de886e820b038400183b3053e01f40bd8daf110a006420d800f00422be459482ed020a03c42928501189e3a3c785812f03fe199c44a86210f521b144648fb9086e392a082c2ed01c20ecc6d7817b05e236c47dc8dbd1c963ccc44a81eb1f2103861d98daf02f6297402283b31b5e05ec0ff805502c6129c05085f504ce1a42007c00f02361b341d982b102f6003c76a86230242049408d80dd05860ecc010801915f203843ce88691f6604bc253816b1e2a394c80e40e180320b0c00781250236112c010817b1daa188c08783b310221ea4266805101c236bc18d86351eea1c82070c3b302f6003c76a862300420b0c3d484cd1f66013c08d88110032263c3628885031a0a6412e82610d120e0c44a88a70e5e1c143ad8ab91652262c546845914b5003e1d98d950d9a003c1d9881102f634946ef400f85de003a05ec019082e008457c857112a603941f6400f87660ac416180030766204409d82ab00fa0a6444280190832008457c84c7001e001480e813d160a313462788cd1d1e39b419c8187033a007405e80e1069902f61d988110276000c0078299027a00641618419055601f40108af9203a313c7478187098e31344668339003a0be46248e790ada)) (q (ReplayFast.packedGroup 6 0x232003c3b3000a0ae400e800f00460124000883d0032254c0108adf0ae2132420881351892313462781af1c8223347368dad1b2e035c00380bd124a37a4028806b00a701dc6d440518042003c0008dad185240240518f5e800f008400c8adf0002254c0118571107a003c024801d082204d46248e411566276c5588c4f1cda035c0188c4d1592312c7818db50a4a1324002817b014e109c003819b01ba06d41c2838d0e221c245104007801e0004011883d009215c400e80210032104409a8c49035e36b46268e4d099200140bd812f140e33a42df8285002208841f781cf000e1dd45b180871ead007600283b3003a203c0bd811d08421f2c17686951e36281c0f1819b01b2366466b80a6803b0ecc00e800500460ae4027c0010032254c2b8841102cd012600280458766097a011c00501ed0076000801912a6008456f800f07660014210825f01ee20f408f85710a5213242da8c4b189231346da81af1c8239340188ab31562276c517801306e624b405e808c802700844328a311466003c00080f7107a36b40098f570eea0fac1d48e1503422dc400e81028027003c00080f71b5a047403180130336201c0978240800b1b34000400393ae0b62000c17b0766006400180010046011458f880f054a0c6c0028051110a3f442438868808b00640228001001e000c1448023078e01f401084cb08320ecc5758b43009e0a94024813d09222e1c5c489a71b6a39344668d0f06de0ce477c899f033a22746f48203191e0eec1118252809f00640108aeb008a000400780030512008c1e3807d083203c41c7853100ba267c17b82fb1fa5010e01e82a480470ecc0218023109e261c02840238766010c4078001163e05ec0118dbf12fe17cc8304023809e0ecc00080450512000c007817b0046010c1d9880f02f6000458f8fbc80a30ecc4078001163e05ec44288690276037c068404f8766010c4078001163e01140bd841f0c2a02bc2a583251a020eb4545862f06d605ac7d9886914b63722021c00105120114001800f02f60ecc021884f130e013c02980239fb6008c7b1404f8766000458982a5109e006400180450832008403f813b1109010e00082890006011403e80210996003c00c8aeb1686106402180f1071e14c47b08e9f0596013c05b806907d6177c13a80551e29010e1d9817b008621243ef8f75008a05ec1d98043108621a4178881f009e000420f801900422bac144800300fa10640078059012a023c04e8d01099a00e431180510d823c5c6d2864f06a2157c5a580ad014225344eb8213133d02b64a382eb145e3602050c00f00020a24010800300320114265807d15d602dc6f98b43191e2fa402484191bd20b444d5833911e62fd45e28b89176209446ad8490811f008400082890006003c00c8045099601f4575804f016e2d0c04a8c8f02f60ecc021884310d20bc420f84190a5e14744af865713b6074404e8d01099a00e431180510d823c5c3278351169637cc0478baf175239b47418b7305d60ce417f82d0813b05ec1d98d330085025602c804502f60ecc021884310d20bc440f800f0006013c0248001083e00640108aeb051201f4265841904461f8c51880690a3a025468084cd0c4601443608f171b4a193c1a8855f187a30fc15b8b4b17523a547ab81fb050102560bd83b31a650166022817b0766010c421886905e2377c2f888490fbe000400c804f083e24b43478f1b0c9e1ad4680803900a23c5c1a889930141010e01080010512000c0078019008a132c03e8aeb009e02dc024841f168610640bd83b300b225144bf88970be6025443482f1013a34042668039031a0144327868b110a17141f383511696028402e899f1a0e344468280431b6a0ef45c782a31c820eec6f9849101960d144af825081430064001804508320004144807d001e2d2c01084cb15d602dc0248b4302f624840508231015a3bec6478c2f07d637cc5f48de918c63aec30b80e1020a2f146af80da820b00041448021008a132c00c8ac919320bfc1ac40e18032008457580010512000c022807d0996106400784911e3a2e2453488f2816f0dbc6598e24815b088c41a8f2b0fc628c47d240a18032248400082890006011403e80210996003c5758b430a5e29ac53280a11df60bf46be8a1881432994536800f0006012400c802115d601140008289044620d461e82b71a5a067c75d83c8813b00640018045083200041d9802100fe3c6a04ac3b3013a061202cc05900a7014c0bd8d01099a361202cc05302f60ecc193804f0002107c00c8003008a1064010807f1f7a3c6c72585c50be63ec40be4053808a05ec1d981a705e23d7435e404f800202b2022c0530006003c02c83b302f6011443488430ffa04ec04e8fdb009d00b61c78f031c720e6c53889af0059016602283b302f621a43fe866500b201141d9817b10d2210c3fe813b0142191426686be80ab269c687899e80a705ec1d9804510d21ff4421813b0cca08a41da84a6808b05ec1d9804500a61f7c424861f13923eec04a8055142502560bd868d07b9014e022817b0766014c7c68dde811f082410583a10ed2323a029c00300a600642098045000205ec1d98885054a2b545898b1f007a0e3c34a808f00c6028426680b70d861afc4a2897f0c0e225c4cf800f0006000414480f1071e14c403480190826) (ReplayFast.packedGroup 6 0x201ac923000100be49b800080471a0c00040218cfe000200ec685000100663fa80008027362c000400f8c0a0002003c93300010016000867b0cfa23aa000c0010766001415c40018002006400389570766008457c8405000a00d42638da704be05342b6901d189231346278e79119a39b4173846d001e0df406b8355005e01dc1c0400f82f60ecc009800f160a0014407811d05da3edc78d801d14923fe2007c00f0042006401a8005000e101457c800112ae0e3c4cf80f7208a3442007c00f0a52008400c80350026001c2028af90002255c011814d0ada407407f8c49189a313c0d78e79159239b402f83d3133e067417d892d111a25cc6008049007e20e422f877507d500fe0008007029a003c2f78dad06cd00d60028007003210140108af90002255c007817b076600d46d3825f029a15b42758c4b189231346278db5035e39e47268e6d00be0f4c23680450a4a10941aa805d0eba3d5c01f804f1072049c106826f092a0942027c00700321014000817b000a0ecc02c880f0026369c0a689570ada097c0108af9001e13ac6248e7907a60114212846d06aa00d46268e4d00ba1d747ab803f10d2292443d8c4f1cda035c1ec8a03035e013c14181d3043a1f5432783610d5501760038019080a05ec00283b300b2203c0098b051b4e15b4000814d04be008457c84eb189239e4236804506aa0f640d7805f1406029c4ab8885103e212c422804f0e0a3fe40e987070c9a075c03a404580260ecc02c8b05101e05ec002811d05da3edc0228a49003901660038019080a00044ab80230ada059c1d9817b00ba1f7c3c28731004600640078007011631240d7805f080a00040a689570ada39e41e98c4d1c9a312c6da852900422be407f800504be2204264805903c2073c01f830304fa083c10482210eea122202ec0230032001c0008957080a15b40b3805c80bf003c0038001044620cc36b405d800e00642028001004605344ab856d001e022c6248e7907a6313c7368c4d1592312c294802115f203fc1a88005076610cc12f8059106620e4002811d000e0064202802115f200044ab800f133e0674496842d1e36091c2ac85d709ce0c1464783bb03461dd405a40598766001412f8007003210140008023029a255c2b6800f0116312473c83d3189e39b46268ac9035e14a40108af901fe0a0c2f782851b5a088c0e9848f000e0064202802115f200044ab899f033a25d4496836711760a4a028c0e50b75004e0038019080a008457c800112ae003c2b7801300a2008c41e814d203a31240d78e791c8216fc6d685ef029611b40188d871b2e243c0ba80558806290a028c019000e1014010801315f200044ab856f098e003c29485b3189e39b44cf892d033a31345648c491c8206bc00283b31b4e097c160814d0b7e06243ba832e8027001c2b78019080a008457c800112ae003c009803500a214942d98c49189e06bc73c8e411cda035c011883d029a16fc2128d871b2e0f641168a4280a30ecc009880f006a05ec00280a7000e15bc00c840500422be40008957001e047408480f70d2a04bc12f883d0c9e034c2dc830102ee312c6248039035e39e45018e4103e217bc6d685bf08da0f4c35587b31b0e365c0e88b9d1be6243c6388e8916ae14844da8050809f008400c8af9000e000400781f1045e4032009c007003210140108af90ade003c2948005006a16cc6268e4d1892390473c81af189636d400089570766369c12f82c1029a013c0fe81f10b7e00c40b98dad1b0e365c1e9843313b6073c4318df3145e31c40098b9d06e6014616b8b70806b00141d980210992097a00ec3b3101e055c01040078766001415c8005000e0004007817b0766008400c8af9003a203c582825f099200d420885250b763134564805500b201444be89830be61a3c4c88845057a22144d4875d1d510146010801900b205ec00383b3003a2c140028055032a062c0cb8fd90216203c12f84c915f2003c01a8525082216ec6268ac900a221a47fc864d0c6a017c390405982f6001c1d9801d000a01540ca818b032e3f640858035101e0c44125405580420ecc00e880f000a001c12f84c900322be400780350a4a10442dd8c4d15920bb44c1804500a30ecc582880f004221145248885139e1352022c3b3160a203c0bd83b8806b001c1d98b05101e00140bd811d08423c6c34a81e30cda3fe200ec02100322be40028001001e14a4011801d082e3c7c6258c49189e36d47818e39035e39b402a838f209e267c35286a1129200d406e8fd9008e0e7c1cd803908ce0b2402e8057172e2e3412840358032007420b802300422be4002817b076600d40288019003a105c00780230a52008478f8c4f1cda2be402a838f133e251400086a10d4a31344668c49035e312c78184c7000a001c022838700b201741cb833106a20bd41f8405d8002003c00c82c705963d7c233854480ab003c0118019003a105c29480211e3e313446684c715f20014003817b0766047401a87cb1b1e281c4c1805480b3157c2cb845d1ebd01560028421023a05ec0cd806303be0cdc1b68fae803b001c0bd80a5003a0e3c00c8411000a109c007852900422be41d9805501ba3f640ac831104be3c5c26483510bf5015600c801d08220014213817b014e008c0108af90766066c01a80518f96281a00ec0050766)))) (q (q (ReplayFast.packedGroup 6 0x31346278db51c7223345648e8f04b2095c06d8065007a3cac10f802d001217dc1e288ff0e1e3bec50c89af00e6061c19b812f0ca501ce03380c280cb36bc0328ddb12f205b436286231d021152032c0d90012006429484151e3e312c6da8259189a2334263806480c30c24366802d022200f46ed85710252131c20a83ed189a2334155807d0bee0cdc0f9862f05ea0b140c783b100c20432021c2090176083a016c009008600b4144812900e20a94184830700fa132c1c78531003203641fc813d09222e1c5c48db51e0638e4726825703aa03ac827836f063d01c65888439202900b602180d9001214a40948b0f1bee01c4039802d00b6312c154830880b70e3c00c8db51e0638e479583b709060e6c07582e300b500b61c785290032036460c81cb1896313c6da8f031c723a3c12c8f2b07360e7c075904f005a016c7058b8c80e70024038838f02522c3c6fb80430032036403989770b42046c5068c4b145a38e40754073825201c45878df7008600241848001871e14a400c80d90552312c6278db51e0638e40008e8f04ae03e40758f1510061efc5dd823480e304a45878df700860024294801901b20c2478f8c4b1892313c6da8e391cf23a3c03c825701b601c4110821f027a15b42fb818711fe019c03980aa80f32c3c41140719bee0024294801901b2131c78f8c4b189a36d471c88cd04b2036c032c29f00fa17dc47f82028087010c09482b0808700240948b0f053237dc15584c90086149c2dd8c4b189e3a3c01689770612035c15582991e2a1b34097810f1e6e187c0ed402d81ae0e3c781839f073638e409e81d51dc20d540c38f15067a01940388d4717c201e416d844d135e00b453c87b100b5010e5878823161e3a4c2648df7001204f42b686cd09d639246268c4f1c9a23345648e8f0bee0dbc77c82f9010a061c19b88ff0142023c07e8b511a5226ac0a940098012010c2aa8075023e2c0c2fb8a47151604a440940438d9a010c0768075023e2c0c2968c86823f03b4004803d022304a414c40f7873e0e5401f83531df61192076c0750086002408f8ad515f62b8c1848813098e10541558299104601f408780d71e162e145c48e8f035e39344668c4f06de03dc2d880ed0a220c3c289881f20020a141418707039e07440888c230456323a07bc043023e2bec00482990d9a03da091cddb12f205b42f0411f825201d402180090612204c58d84c7082a0aac14c807d0d9a048c06b80f709d631246268c4f035e390472688cd1d1e0dbc6988f0b021e047c0e8878f13b62dd43ae877505fe221440f8281155e2acc48487bf1bc1047e004881300ea2c6c14c86cd02460c24155807d01ae010c20a80f709d6313c7478f0b021e04dc2638c4d119a34c4726836f1592312472085f718520cdc47f822713ae22dc5568a19143e2acc3db870d071504462638513190903de2af857101ed043e097813f11a6213c79b86c3110a1884088404382520ac4004c1290086002403a86cd10a62c146f68103051a034e79885f711aa187c2064009823e043c02180750d9a2c146f6884f05761e741cc86ff0e06187c79b86bd0026034c44889cb02de1934004800e823f01d40218b05202a1b3408f412183461dd4108411f960a37b42e18102821f010c08780750d9a25dc582884f024e03dc15d879d0732187c79b83db2029043e03a81b081ef261c0874043825203dc01e811f07fe036402184c715c615bc36683ed1b5e31346278e4d15923a3c03a8b1b053e01f40c38133027204843eb80b5110a1d741088e251be5048608f80f7007a010c57183ff01b2131c366856f07da313c03a8e8f053e01f40c3812f024204e40998c4d159223346258db50372096412b8803034238947a690651be5048658d8daf0a22321c2fb89a30d861b4c37f81208087010c07bc12900ea03dc3668127963625e40b68daf0d8a187c321839881ef1b3403a81b115c6047c58d8e050ae20fb46278e8f189a2b244668c491c8206bc6258f031b6a131c06c81230a4a17dc47f82bb0f3a03dc0c0813702620ce461482c905960f3c5f48d471a3623cc6cd812681ef0364785807300ce03dc3eb8021110a0e6c40f8057050503de1db825904ae2d1402b80f7072a223416389d70186287a093cbff0a9a095c1b4822304e603dc521812588ee37a2091cddb190d04866ec839915161f3c434411f80ea0c2208ec0c304a5046e292811b0b6e16ec258846b09e213bc5868256823712f429085ba82230cac434410f960a040a085c5510a7d042630f8621065621a41cc4103909e2b446fd8102820b21dc6ec887f0c3e1d6a081c8690026187c1cc400188f6000207fc463000103f6237800080f701ec00040f9888a0002058c0b10001002e005800081ef1d6400040eb81d6000207ac69b000103ce438800081e3213400040ef862e0002074c7a70001039e51f800081c73b2c00040e18cea000206fc5810001036e157800081b303cc00040d781ea0002068c6810001032e3f88000817b1f9400040b78ca2000205ac7e1000102be3ec8000815b03a400040a581ce0002051c655000102860718000813b1764000409581f20002047c0ef0001023607e8000810f23dc000407f8d96000203ac6e50001017e364800080bb1fac00040598fda0002027c93d000101264978000808b249c000403f9256) (q (ReplayFast.packedGroup 6 0x15bc01583f702960e3c293800b01f236a40718dd101e20e046f486a320510176015803900ae0fdc2b785271d4216ca02bc001025a000402f8005011e054c00c802b011a00e4204852700020e3c03982df0132312c7458db51e0638e412b825900120e6c8348a7909e6031438b82cb210a0da45fd8cab0c26114c61881e701e620dc0ec87691875001600283088073000402f80aa801702b41aa839a800b01fc000c0390056000429380050812002c0e086db071e012c20e84c50a02312c6268e39159205141e240398056000429380050812002c0e0805d071e20bc2b885b7189631246288db51e0638e40d78e5b01f229d453c8873145e28cc20e870d01de0e6c0718dd1023e00361db825904ae06cc65d800d028e3ac2000c00b0db60004132400b827e030c04780ab0ae2002c013802b0a4e0014204838f011a02a46258c4f00d202646da8f031c720edc12c8257090603e41cd839f14f21c5c84282cb001a00e4584806f197500e620484c50106019a006c351022604044bc8057059e39cc78b803911663242005c13f018602ac006816318b60594637808f0056149c0028409071e02340548c4b1b6a3c0c1ea8e39076e096407c839f01d629e40058717059617b400e400d827e001401580ab081215c4006895502cd003600680c38032023a006c0ab000a023c2b8802b0a4e10241c7808d0152312c62780ff1b6a3c0c7368a2f14660edc023839b001a0b3a002c0050186023a002c0c3027e0014061c6db03820c22002c01900560234061838f000a15fc01e83f7201a01a46258c491b6a3c0c71c8e4104b207540048a79049e1c5c00f88a105b62f645f08bdf18aa39fc5cc8d1912c200c47598b8c807b05cc09c802702290016061803d02ee0c244e2800502a505de01e8571003200ac04680c3071e104407f80a9145e28cc6258db51e0638e40a98259076e0e9c004839b14f2093c450836905b62f745fd403d82e6009c01e40058ae213242da8c4b189a2b240024115964e3ada061c02b0a4e14c408a402b805605dc43c80c282ef0704061c0c300562c8412d40c3811e030c4aa80bb080a001c2b780e51c1105d60bc821f1b51030e015813b0bba030c09f4001800210aa0b9c001086105be000847882db0004205416b80021bd20b4c00104090596000837a82c700041bb416180020712083c001020d057e00081de8233000408c415d80021e220acc0011f7d055e0008ef082ab00040ac41538002097a0a8c0010315053e000815e827f00046d3413d800210ca09dc001084104e6000843c814f000405341378002375a09ac0011d5504ce0008192826300044ce41298002109a093c001088104960008a06823f0004153411b80020a5208ac0010559044e000842e82230004478410f800210ea086c00111f90406000816081fb00040ae40ed8002053a074c0011c050366000811481af00040cd40c3811e009c0008019017614a401581ef0ae2001c210807f010e01f422381c50152018c0538e0303be313462784c506da233473680b7086a077205bc007133d01f6000879b03de037437a81950c463774326860b098a175c6df85b50d82312c32783d50039012e000829a8057000405d802b165608640e0802b8002369c00080bb00562cac0e08218805700040158d94808b083c19b8a1f039a3c42015c00104be02ec2948571099216d46258c4d159200ac002c77d1c7236d400c8e2500fa288450f88eb135e275c02280e918fa04042418005077900ae05d8529003215c426485b5189638e406d8c4d159223346da8c51005602dc061830907fa17dc71282f911fe01c4052809500962d4459889d706622f6450c846905b902de29480190ae213242da8c4b1c72036c6268ac91892390441e85391c4a044c0228de9016e164c19740b7816e0ef2061c001023205844bc887d0d8a191c311821a805700ac047c0011b2900ae013800104be000400380bb0a5200642b884c90b6a312c6268ac91b6a389403f802b011e111a05dc00105420f84055c001057102860968da0811f000400c80dd0dea00e4199407d896e3d4203ac0a51b5100261c7800880e7149c56e850080e30064294833280cf0e3c2938e9f1e0216cc1638c4b189a3c0c46681d51dc20e42032cae308a2276c7358c4c80c3312c2dd4043816a323a01ec263062500060c1800080271e6c580884f110a0e643ff861f11ca3f442308a4700250026293839e8003000403a8dd2800300240008aef15da09ec56b8aeb05120c1c18484cb00fa0ffc09e807101ae3c545c38b891b6a3c0c72688cd1df234c4158836f024206fa016c1650491000603a8000801728bc5188662800300b4000800b007a0c1a005c1290549000618486cd001201841c78527081e035c09484c7000217dc47f800b0b76312c6da8f0301f20e6c021801904ae015c09b80670695010e03080d7081e0024293838f098e04a43668001001616ec6258f0307360e7c16580f901c6313c7478c4d1c9a3124720802d0ae2010c155400b8bee25e406b8daf02da1b0c36286730da6247431186470c7e190c14c84550016269414f888500fa1c9c6a68e9e8087035c03e8f150bbe0f3c5cb804304f207447578a3306b60492000c00900c2103c094802d007a000414c406186121b3400480610a52006406c8129005a131c20a8f1f1896) (ReplayFast.packedGroup 6 0xc58b8169027e00942b8808f000a38140a99049189636d46248e41189e39b40228091013225344a38c4d119a39340d784c5184630742298b811a42350c04f81d30102387c02a8336813f083c035816c813300045598ab1133e00d40118021036a095c12c8221034602b2048c0250002000c09f8b17000a38142b88153209231344668e4d189239040d78c4b1b6a131404785110a2a0cfc04f8453039a074c0e78b7f1a42350c70f8a2d00ba251c4a68a43010202d411185bf066e03b40fb80a504a501760128001000604fc58b80051c0a15c40a990491892390455989d5020a2a2a02aca43016a030a022c00100062c5c0b48025027e0014702857102a641246268e4d189239e40d784c5011e12140e8878f041a018c035803912aa0bdc1738b750286279c6f98835047100e6000810b000604fc0128005020204ec0b0816b0c1623946df810702fa115c2d34025800601740ae4003804a046c001805f004a012c012814f0176000c02c800500720ff42b7863918a2396c36d8c4d1592312c7818db5008a131c20e8873074a0154046852504ae0cd44138bbf046a00fc0278091143d01560878119134204d40ab804d8c8e05ac06b403980061b6c012804b0006009402281130236016405d800101fa0014263841d00be25e42fb86d30e0e00e4026808d0a4a14046258c4d18a236d478188cd1592396c0158fc51b6638941d282cb071501364bc811301fa048c317818f051e334c22a4039881206f42ca8122804b015408f80a1017615c4001882f009a001430d8c491c8202646288e5b189a2b246258f03004a107443980bd015e0344010803909ad02860028003008a026e020810f04d902664b08d968073001405d84c70a3e144c01c4055800600140228041105e02ec2b8800100b201341fe861b18963124628805f0db636d47818e411cb60464439808d0a4a10743b0876d0a9a081c12c8c8f0dfa351c5cd8b8d073e00fc0278a431df62aba026c003000a011402086db00c901160e08003811e04fc02680550006054c00280bb07fa023480e8c4b1e063a2c292809d098e31345648db501321d9400080830efa00941c283e9144202d41c540038176001402a901d189a2b244668e4d06ea0ff4026800100062c6c0878de7042e25c445588a7019a042c0a984c70136020c3be8044813b013c1658dd1013a324a04cc771019606ac51040558006044c026800116360282026c13f0176000c0008b1b000a38142b880c7189206bc73c8e4100aa14940468c4d159223346258f031b6a01942638153004a389417c8385016a032c37e8c8f07d60134443804f09ad01366a3817f017615c4002800101ee013416480be804b0744012406582263a8a02ac001021e04647518965107a05346d68ab107a216fc2f7890f00a9000e013800302a5015e046854d076e0b3a001c13f0176001420b84c70002031c6258c4d189e36d47818ac91cda389403f8057011a149401780c9008e267c13a89471a3201943ba89c107d6286405a854d0005019600280bb082e031c6278e6d005e267c0468c4b1e06149402382751a3203242638c4d159238946da800100ca3aa46cd838480af001405d8417018e313446684c701aa1dd402b894512aa04ec062806302be03a419b836d0489015e00280bb098e105c0638c4d159238946278e6d189239042b88001133e01bc02b80351566286455688350131035600280bb082e031c6268ac9119a393426380651d52287c4eb8057128a251c4aa8417098e031403181f3041e0cdc45081cf044d0316080816102d618d407a40c380c601ac0b0816d01ba07dc12c4057800a02ec20b80c7189e39b46258db5133e01bc01080350046015c794809080cf00ec132405d838202aa002c00500ba019a056ca4309660802054c64d11ba18ca002c005027d017600281c1027d001602e812d00ba0014093800106323ada04bc1271d6d01761848005800a0704047403d805e03948064005800a07040a94005800a03ea018c1430c6d001601e8005004e00c420289550afe025c6278e6d005e267a018c05d106a001401e840512aa15fc04b8c4f1cda01bc6248e41006231345648c4b1b6a1324000823f133e23fc010802301222ab450f8a190eea02661c58c8f089e23ba048c05714463bea039c0d700d3188c0b5405d827a001401e840512aa15fc04b8c4f1cda01bc6248e41006239e40d78c4b1b6a365c02e87b31562276c0348027025e050c05380d7012203744cf8021006a015c12c406f8092267a034c3d307a20c2c4878224807b000409c803d06122c740968eb6807b070401e405d828e090201ec07f00790016002805d00cf1b6c184405d8382001201ccc7d104d00ae046815a800b000400280271bba00e40558411011e0234292802f005616dc6258f0307360d441cf8c4d159236d46248129010e054c09f84c900ce25144a3816f1e2e389417a8e370b4e139c02e808d070a02d406581710b09019e0558039005e104404785250056035202ec1d1032100e60008005025201fc0438027014e00e40b040578a2a1484001403982d60c4411f862f1b7e3c5a015c0ab0ae204fa002cb1b06250006000805f01860004096802b00720004293838f00fe001402e8c4b18923c0c71c8e791c8229d453c8a2f1466015c046808e80af000402b89650072))) (q (q (ReplayFast.packedGroup 6 0x2ac007813d024e04a41f980568073003c09e81290156007c09f400f827e023c000800f161e2c1456a80ab008e00040078b0f004e00e2022c41100a500e600080ab001e2c142948b0f15aa011401c81530822014c2648060808b00040078b0f160a02ac20b805a801f003c09f4035898e1df440c400f808a02ac007803500a2054c0478001202a020c3be856d12de131c037807b811a149401885b1189631246268e8b1e0639e4726807b013a083c13c838080df000480a812d022101460008db9006b003c028808f004702ac2b6841715f2131c80e8c4b189231346278db51cf22334736815305f201bc4cf805d006a008c010809100aa3d141e983cd066e050c03b808880a3023c0a980ab001e2be402e802700a1017620b802f0a4a006a028c001001e011403f80df010e213c09b89870c42187c22a86c3081a0db419580e0801f0004022810d004e02ac57c8051080a003c017808f01ca0502007c00101560144202856d15f2054c2758c491cf2003c03f884e801f02ac20280a7008a003c06b812f07a20d4403f83b105c20562007c001014e05ac007810b07560c541a7823f148e126a007c0d902d6029c02e88851016376431388e9001e193202ec00110fe0bca028c0ab15f2011404781530992017401c802f0a4a014203cc32b019e038202ec00102a6029c0de8411004a01740a8812502aa01e4425900110f617e405440798002165c03c88851016071c2a789831bea1a7c774407980021e4443481c70a9e0ba202ec00105c9011609f80ab00f2017404583fd008a0e3c034808e808b011402e812d00020442045c0011b7101e6055807900ba022c00f808e812f29e453a89ad1149007e0008527071e0fdc5778019201a023462581cb1b6a3c0c71c82591e56075400480eb2156093c00f82db148a34ec5ec408b80023af4059407986260176013804480a700042938052808b000405580451c0a016c02e901480d3000429384c70ada2bbc2d98c4b1e06002c07c8c491cf238e46da8019011a03ac85581cb036a07541c08a45028e3b3a033c00120290176055856d1c0a2bbc05b8d111d16022c82482aa80b700040558aef011e14a478f8c4b189e39b405b807900a7023402d404580a6011202bc56d02cd014e0558aef0612023c023c405000e04aa022c00101562bbc04785290612054c2648039011a10442dd805b189500e603f80258002029c09b806902610006012800115d22b940334031898a0ff4292808d0b62312c6248c4d1e0606bc466807b007e00c2012c00101562b9c02b8dd3025a000401c804500ba014c5738add011e054c0238025027e149404684c507fa15bc2d88c4b1892313478181af1c9a233401f8dd3010607a403d8031107620d464783408063020c018834c80f7067c03d408181060ff4042405d8072015e0008ae301550116000804500a62b9c56e8127207d014e01c80aa808b000456a8adf012d00e60008ae900022b84572815c800b0d4c1ab83551e8a013c078400382263302000c001025a0004001807f1ba5000600086db0009009658a8168800b00040018442800300940018005000204fc2b88039008a10240a984c52092020c6258c4d1b6a3c0c72688cd004e023c02381e90a4a02340db803f010a0d040218384807f0d5c01f839a808f044c81f4045807200040018b17004e05a201cc0250002000c09f8571162e001470281532092313c7368039008a374c01781ec808b0004001808f007202340128525027e2c5c0028e050ae2054c8248c4f1cda31347268c491c8206bc6258f031b6a13143cd8dd3005e011c1cd899f128e253413a80571bd21f5c05a80cb170222141f5881f03a6011439b809e808b0234017839b000a032407c804715663d7c5578947017213d41674039804a0004001813f162e0014702857102a641246278e6d189a23346248e79189636d4262808f02d2011430588ff00720be44aa899f0092008c010809100aa3d1402983cd07a60cdc060827302390156290811680a725542b88005209231247208ab3035e00c46258db5098a313c736899f0042008c0488049189a233417c80991e8a11cc02983368073000c3058025000204fc58b80051c0a15c40a99049189a23342628101027636fc3178e731e2e0bd424e833700c600e2022c00100062c5c0b48025027e0014702857102a641246278e6d189239e46258db5011e1e6c022805512aa017440f883b106a22143eb860b133e23fc0248023012208dc040826f0919024628a83ca81033d140f2823680bb25540128001000604fc58b80051c0a15c40a99049189e39b46248e41189636d4047899f0046008402e8117013101760008003004a04fc58b80051c0a15c40a99049189239045588a2d189a39340d784c5011e144419f81cd00b90156001879b00022c5c0808055103e0e6430f88df0d8901560128001000604fc58b80051c0a15c40a99049189a39346258db5098a023c02a852119b61234031807701420584111821f04d603741f780cb1db50156022800100062c5c0b48025027e0014702857102a641246278e6d189a23347268c491c8206bc6258db5098a023c0488099128e253402a822105020a0c0e981cf010228f4050833704220c340d18ef28143018c0fb816101ba0942040ce410006307c70f80c106ca2fe469040558002) (ReplayFast.packedGroup 6 0x13c6f4800f003236a200dc14d011a0d5410f80a316b9006603b9008802f023c00080070156149c1c7801307ee15b4001808d0032005c0e582df003613142d88c4b189231346da8f03035e3cac0158259076e00fc1cd839f03460fbc1df83c305960a143d280290e762dd40118c22803700641c7853107ea0b7c046814d12c625742b684c50b62312c6248db51e0606bc795802b04b20edc1cd839f09ae3d7c0d183ef077e0b2c3d28b72802f00040028b0f000625140938de6802700040028b0f00062514008c1131bcd001e0008005161e000c4a2810f1bcd00160a9813f011e02ac00280070996000c57c841700fe004c4a88027203a312c6248c4d1b6a233456482f9004a005c008808d0059005e0008005000e132c57c800300fe213c0098027203a31345648025082e233417c8e4d18960f546da8c490ada25444a285150a4214a458281030036308c60e8c7d18d2005c69081990c32012401b86fb0df227c40588a19113e007201bc001197e06bc265802f00ee36a40ba8143091500be09085d4803700042b6848503a20bdc2d18b751496370a008c005000e132c57c800300fe004c013901d189a2b240128417119a0be46258db518922544008801b005b00b401740258002213c00189450fae00645828dc90eba0092017c56d0996015412c82570122308c111821f03a20bdc6f989e116e900b6000884f0996000c4a28c690c32008c3eb8019016a032c5828c8f1b921da4012c869143e29246e1402384b2095c0cf81748037000444b8007082e0014265801315f2407462688cd05f231240d78c4b1c72000c03f884f004e25140688095014a036c75d81a5025e3cdc30f8621081a2252008c001000e105c00284cb00262be480e8c4d119a0be47268c49035e312c6da800300fe009c2b6894b12a23fb46348cbf0022186400d80771b5205d40a18257016a122a00dc4cb05f20044101812106de010c12c40138002000c002800700fe213c20b8af90996251409b80130abe008c00d854080470404361813b005a33540118da502d6038446881610e0618c40af4013800a001c03f841715f2412462688cd0026006e0008c4b109e000c4a281010d8604dc57c8045004e2c140844013800625140808417099604ec009833705ea3c5c1b6802702be0312009c0630106004a00bc24d002201ac2de4011812a01d2007c4cb029201ac0e7812106de0a2c14240078156000403f800500062be4264800f080a15b42758c4b1892313478183d5035e2b24003802f011a14941cd839f078600446e888a305a60b545108f5f0ed21dd401487b5016a0072008c001000a003c003801f160a2be42b6840509d6312c781802f011a14941cf8ed7001631347268db5099201fc00181991fda2f8c00b875d0ed21dd46e48c8f0fae3ca2003c07f004e006c00385290021006e00080a7027a004c0ac82e102a2213c0018945160a08fc5238ee50942042a008c07f001e009c053813d00260564008812f000a2be42b6840509d631345648c49035e312c71c80031296132400c80db14f2413c07f8fed135e3d7c3db8c8f0f4a1da450f40138002000c4a280731e6d003e000800509922be403f884f0006251408081370d86003c2088541004e312c053861f0c420114098840d160a01e2007c02700490016002808e801300040558b0b000625146e48dd913ea00dc7da8a4b14ae168c24b8a2a800b0004002807f007100160008b0b00062514003801900fe213c0558af30a5203ec20b84c50a02312c6248c4d1c7206bc4668a7914ea23e45168ee90942157c00289510b46139c004800f1a86291411187b70d9e07dc140400f999a26e4450834308a5002619c8085114211a404940058002000c4a28b0b109e02ac2948019000e2bcc71c8a75145a3ba42af8027020204dc022807d0c4604ec0b0845506da057a001c13f02a6000405580050036000c028856d109e00f40478525011a003c2048b0b098a16c46258c4d1b6a393446680090026020c018808103d2014c44287d71bb21cc41c2405380021d743c9820f0f56074c01440098812149404684c50ada16c46258f03007e312473c8db5189a0e3c00c8f2b0012038c77080f920a209641658b5103460e041f7814700e236a40788de913d22dd2001c153000a006c01e80ab011e1494046800f081213140298dd30006020c2b6814d0b62312c6248c4d1e0639e4466803f084a0aca029c03d0a4e0e3c26284090032023416f80510ada05342d88c4b189236d473c802b04ae052c173842280a3000408986ee807b000408786ee8037054c047800100fe003c0558005003600e601380128037105c57980070a52006a011c00112fa07e2007c005138a03ec002c13f000a008c05584c7001e0fcc01c810f0226054c3be808f010615b403d4039804e0012011c00f000a009c0934005827e00040078039160a04cc04780ab02a613241f9803d00460194087856d0a4a16c46258c491b6a3c0c73c8047029a052c173842507a20f4c1aa80051ee211740d0802b16e21f5c4d4849f04fd011e000884f1bda034a011c03d0156054c0078af90046017409d403d8156003c1f98127025204f457c803c802f3d5c00b8da905b6073c2464039811e02ac01c8aef001e0fcc2948f1f189e39b405b810f02260e3c034813e8073011c01c8298808f)) (q (ReplayFast.packedGroup 5 0x4002810f061200e4033400180320014007800b001a0002005c00f011a008c012803518963c0c01f8db5007a09641db854d189a2b244668c49035e38e400c8005000e008401c800b11c217dc019802b002a004c00b8029005a00bc1f582c7056a3aea009c027007600dc271400b811a009401e854d00320e3c06d904f01c603e41cd8013004e002a006c01f0175002e00580bb00360032001c003001606b201ec207000500ee0d480028073010400140378016205201ad00d017500c680e80ba80030004086402f9676000a016c761000500ae0008a4680531db400140279052000a012c5250175008e1fb80ba8043131c05d401d80b2000a00bc8730005004e05d800300022bec04b40118016012a007c11f0017002c132800b0236000c00d800f0a5214940e0800116060442007c0010006006457d801b00b2003c262800b083a001436d8011011a10242dd8c4b189a31446da8ac91cb60cd412b88730f72090a008c001001616740a7885f1e62043c026400b800610740098005007600642648afb001e10240208011203a312c6268f031c7239345648017003a209441480070042149c001838f059a03e40058b4480430004001803b15f617dc4708a1f148e27540d4401d8006003c002803b0032132457d8011203a3134726801718a2396c62481af0ada004c20e8873017a0164057801d0a26008c1348c8f03a60dbc0108f6c8047000c002803b00260074289801915f6003c008901d18a2396c20e8873015e01642648c4d1c9a005c62481af0ada07443c7828500430a0403b81431a3d0076001800f000a00ec00c8afb002215b40098409203a314472d841d10e600840578059017a03442648c4d1c9a005c62481af18963c0c00e80f90736002c5dd83ef06a608cc140401180060004002801b1bda003c0208010803b0fdc2d88c4b1e06002c07c8eba8037017c001401981ce000a00bc003083a01ac03640138006003c002809a801f0014004c309000f1b6c00140058382000e09f8153011e00040028017021a004c00380ab161e000c004800f190e04cc023400f811a0fdc29284c50ada16c46258f03007e31344668e4d1b6a00d404181d103a60d0401780b50709002600080030026001c05583f7000a005c08684c50ada14942d88c4d1c9a374c0048031010607a402940038002001c046801301560fdc2928005002e0434262856d0b62312c781803f189206bc0018963029a003c07c80c9073e135c7af82cb03a21aa46f4817504f9003e0008007002602ac1fb8005002e0434262856d0a4a16c4627801b000604b46e98963011a312c781803f189a23347268c49035e) (ReplayFast.packedGroup 1 0x1e00740018011000a00040898007061200e47514001800a00640008ccf1d1600c40044001800e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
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
  intro h40 h80 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u52 := (R u116 Z2628 116)
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700175 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2359,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z575,Z3044,Z575,Z575⟩,⟨Z1208,Z3525,Z1208,Z1208⟩,Z1757⟩,⟨⟨Z160,(R u80 Z2477 80),Z160,Z160⟩,⟨(R Z747 u16 16),Z3194,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u89 Z1324 89),Z3690,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R u40 Z1939 40)⟩,⟨⟨Z269,(R u49 Z2682 49),Z269,Z269⟩,⟨Z946,Z3291,Z946,Z946⟩,⟨(R u89 Z1480 89),Z3823,(R u89 Z1480 89),(R u89 Z1480 89)⟩,(R u105 Z2102 105)⟩,⟨⟨(R u40 Z360 40),Z2830,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1098,Z3388,Z1098,Z1098⟩,⟨Z1575,Z3911,Z1575,Z1575⟩,Z2245⟩⟩,⟨⟨⟨Z61,Z2384,Z61,Z61⟩,⟨Z621,(R Z3078 u52 52),Z621,Z621⟩,⟨Z1230,Z3559,Z1230,Z1230⟩,Z1797⟩,⟨⟨Z183,(R u49 Z2531 49),Z183,Z183⟩,⟨(R u80 Z811 80),Z3227,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u89 Z1380 89),Z3725,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R u40 Z1985 40)⟩,⟨⟨Z291,Z2736,Z291,Z291⟩,⟨(R Z986 u81 81),Z3307,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1512,Z3852,Z1512,Z1512⟩,(R u105 Z2147 105)⟩,⟨⟨Z471,(R u116 Z2871 116),Z471,Z471⟩,⟨Z1122,Z3425,Z1122,Z1122⟩,Z1599,Z2269⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2408,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z676,(R Z3128 u57 57),Z676,Z676⟩,⟨Z1246,Z3598,Z1246,Z1246⟩,Z1848⟩,⟨⟨(R u1 Z206 1),(R u116 (R u113 Z2602 113) 116),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u80 Z827 80),Z3250,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1409,Z3756,Z1409,Z1409⟩,(R Z2026 u104 104)⟩,⟨⟨Z310,Z2755,Z310,Z310⟩,⟨(R u116 Z1024 116),Z3325,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1536,Z3868,Z1536,Z1536⟩,(R u41 Z2184 41)⟩,⟨⟨Z504,(R Z2971 u57 57),Z504,Z504⟩,⟨Z1162,Z3451,Z1162,Z1162⟩,(R u80 Z1638 80),Z2300⟩⟩,⟨⟨⟨Z139,Z2431,Z139,Z139⟩,⟨(R u80 Z711 80),Z3165,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u25 Z1290 25),Z3641,(R u25 Z1290 25),(R u25 Z1290 25)⟩,(R Z1896 u33 33)⟩,⟨⟨Z250,(R u116 Z2666 116),Z250,Z250⟩,⟨Z921,Z3270,Z921,Z921⟩,⟨Z1441,Z3778,Z1441,Z1441⟩,(R u40 Z2044 40)⟩,⟨⟨Z336,Z2805,Z336,Z336⟩,⟨Z1058,Z3351,Z1058,Z1058⟩,⟨Z1555,Z3884,Z1555,Z1555⟩,Z2229⟩,⟨⟨(R Z536 u9 9),Z3009,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1188,Z3495,Z1188,Z1188⟩,Z1730,Z2338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2366,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z586 u16 16),(R Z3049 u121 121),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1212,Z3531,Z1212,Z1212⟩,Z1770⟩,⟨⟨Z165,(R u49 Z2491 49),Z165,Z165⟩,⟨(R u80 Z756 80),Z3207,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u25 Z1343 25),Z3699,(R u25 Z1343 25),(R u25 Z1343 25)⟩,Z1957⟩,⟨⟨Z276,(R u49 Z2692 49),Z276,Z276⟩,⟨(R Z957 u17 17),Z3295,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u89 Z1490 89),Z3828,(R u89 Z1490 89),(R u89 Z1490 89)⟩,(R u41 Z2118 41)⟩,⟨⟨Z380,Z2835,Z380,Z380⟩,⟨Z1104,Z3394,Z1104,Z1104⟩,Z1584,Z2256⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2389,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z628,(R u116 Z3096 116),Z628,Z628⟩,⟨Z1234,Z3566,Z1234,Z1234⟩,Z1808⟩,⟨⟨Z187,(R u116 (R u113 Z2551 113) 116),Z187,Z187⟩,⟨(R u80 Z815 80),Z3231,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1392,Z3732,Z1392,Z1392⟩,Z1994⟩,⟨⟨Z297,Z2743,Z297,Z297⟩,⟨Z992,Z3312,Z992,Z992⟩,⟨Z1516,Z3856,Z1516,Z1516⟩,(R u105 Z2151 105)⟩,⟨⟨Z476,Z2946,Z476,Z476⟩,⟨Z1135,Z3432,Z1135,Z1135⟩,Z1603,Z2275⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2413,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z680,Z3134,Z680,Z680⟩,⟨Z1252,Z3614,Z1252,Z1252⟩,(R u116 Z1858 116)⟩,⟨⟨(R u65 Z221 65),(R u113 Z2612 113),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z895,Z3258,Z895,Z895⟩,⟨Z1413,Z3761,Z1413,Z1413⟩,(R u40 Z2032 40)⟩,⟨⟨Z318,Z2790,Z318,Z318⟩,⟨(R u116 Z1031 116),Z3330,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1540,Z3872,Z1540,Z1540⟩,(R u105 Z2198 105)⟩,⟨⟨(R Z509 u73 73),Z2989,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨Z1167,Z3456,Z1167,Z1167⟩,(R u80 Z1646 80),(R u105 Z2309 105)⟩⟩,⟨⟨⟨Z148,Z2435,Z148,Z148⟩,⟨Z724,Z3175,Z724,Z724⟩,⟨(R u25 Z1297 25),Z3649,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z1901⟩,⟨⟨Z257,(R u116 Z2670 116),Z257,Z257⟩,⟨Z926,Z3274,Z926,Z926⟩,⟨(R u25 Z1452 25),Z3786,(R u25 Z1452 25),(R u25 Z1452 25)⟩,(R u40 Z2048 40)⟩,⟨⟨Z344,Z2815,Z344,Z344⟩,⟨(R Z1068 u17 17),Z3357,(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨Z1559,Z3893,Z1559,Z1559⟩,Z2233⟩,⟨⟨Z555,Z3019,Z555,Z555⟩,⟨Z1196,Z3505,Z1196,Z1196⟩,(R Z1734 u33 33),Z2342⟩⟩⟩,⟨⟨⟨⟨Z35,Z2370,Z35,Z35⟩,⟨(R Z591 u16 16),Z3056,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1216,Z3538,Z1216,Z1216⟩,Z1782⟩,⟨⟨Z175,(R u113 Z2507 113),Z175,Z175⟩,⟨Z776,Z3211,Z776,Z776⟩,⟨(R u25 Z1356 25),Z3706,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R Z1972 u104 104)⟩,⟨⟨Z283,Z2705,Z283,Z283⟩,⟨Z968,Z3299,Z968,Z968⟩,⟨Z1500,Z3832,Z1500,Z1500⟩,(R u41 Z2123 41)⟩,⟨⟨Z385,Z2842,Z385,Z385⟩,⟨Z1114,Z3412,Z1114,Z1114⟩,Z1588,Z2260⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2396,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z640 u9 9),Z3108,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1238,Z3575,Z1238,Z1238⟩,(R Z1815 u97 97)⟩,⟨⟨Z191,(R u113 Z2558 113),Z191,Z191⟩,⟨(R u80 Z819 80),Z3235,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1401,Z3742,Z1401,Z1401⟩,Z2016⟩,⟨⟨Z302,Z2747,Z302,Z302⟩,⟨(R Z1011 u52 52),Z3317,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1520,Z3860,Z1520,Z1520⟩,Z2170⟩,⟨⟨(R Z481 u9 9),Z2960,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R Z1144 u118 118),Z3437,(R Z1144 u118 118),(R Z1144 u118 118)⟩,(R Z1627 u16 16),(R u41 Z2282 41)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2417,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z692 u16 16),Z3145,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u25 Z1261 25),Z3618,(R u25 Z1261 25),(R u25 Z1261 25)⟩,Z1873⟩,⟨⟨(R u65 Z232 65),(R u113 Z2617 113),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z899,Z3262,Z899,Z899⟩,⟨Z1427,Z3765,Z1427,Z1427⟩,(R u40 Z2036 40)⟩,⟨⟨Z328,Z2794,Z328,Z328⟩,⟨Z1042,Z3335,Z1042,Z1042⟩,⟨Z1544,Z3876,Z1544,Z1544⟩,(R u105 Z2208 105)⟩,⟨⟨Z518,(R Z2996 u121 121),Z518,Z518⟩,⟨Z1172,Z3463,Z1172,Z1172⟩,(R u80 Z1651 80),(R u105 Z2320 105)⟩⟩,⟨⟨⟨Z152,(R u40 Z2449 40),Z152,Z152⟩,⟨Z738,Z3180,Z738,Z738⟩,⟨(R u89 Z1316 89),Z3663,(R u89 Z1316 89),(R u89 Z1316 89)⟩,Z1911⟩,⟨⟨Z261,(R u116 Z2674 116),Z261,Z261⟩,⟨(R Z933 u81 81),Z3278,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u25 Z1459 25),Z3803,(R u25 Z1459 25),(R u25 Z1459 25)⟩,(R u40 Z2054 40)⟩,⟨⟨Z348,Z2819,Z348,Z348⟩,⟨Z1076,Z3365,Z1076,Z1076⟩,⟨Z1563,Z3901,Z1563,Z1563⟩,Z2237⟩,⟨⟨(R Z561 u73 73),(R Z3025 u57 57),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1200,Z3510,Z1200,Z1200⟩,Z1749,Z2347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2374,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u80 Z604 80),(R Z3074 u52 52),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1220,Z3543,Z1220,Z1220⟩,(R Z1788 u33 33)⟩,⟨⟨Z179,(R u49 Z2527 49),Z179,Z179⟩,⟨(R u80 Z807 80),Z3223,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u89 Z1370 89),Z3716,(R u89 Z1370 89),(R u89 Z1370 89)⟩,Z1977⟩,⟨⟨Z287,(R u113 Z2724 113),Z287,Z287⟩,⟨Z979,Z3303,Z979,Z979⟩,⟨Z1508,Z3847,Z1508,Z1508⟩,Z2143⟩,⟨⟨(R u80 Z396 80),(R u40 Z2854 40),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1118,Z3418,Z1118,Z1118⟩,Z1595,Z2264⟩⟩,⟨⟨⟨Z88,Z2400,Z88,Z88⟩,⟨(R Z667 u73 73),Z3115,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1242,Z3593,Z1242,Z1242⟩,(R u40 Z1831 40)⟩,⟨⟨(R u1 Z195 1),(R u49 Z2589 49),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u80 Z823 80),Z3242,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1405,Z3750,Z1405,Z1405⟩,Z2020⟩,⟨⟨Z306,Z2751,Z306,Z306⟩,⟨(R Z1015 u52 52),Z3321,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1529,Z3864,Z1529,Z1529⟩,(R u41 Z2174 41)⟩,⟨⟨Z499,Z2964,Z499,Z499⟩,⟨Z1148,Z3445,Z1148,Z1148⟩,(R Z1631 u16 16),(R u41 Z2289 41)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2425,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z697 u16 16),(R Z3156 u121 121),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u89 Z1277 89),Z3633,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z1880⟩,⟨⟨(R u65 Z239 65),(R u116 Z2662 116),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z906 u17 17),Z3266,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1433,Z3773,Z1433,Z1433⟩,(R u40 Z2040 40)⟩,⟨⟨Z332,Z2801,Z332,Z332⟩,⟨Z1050,Z3340,Z1050,Z1050⟩,⟨Z1549,Z3880,Z1549,Z1549⟩,(R u105 Z2212 105)⟩,⟨⟨Z522,Z3005,Z522,Z522⟩,⟨Z1177,Z3488,Z1177,Z1177⟩,Z1724,Z2331⟩⟩,⟨⟨⟨Z156,Z2467,Z156,Z156⟩,⟨Z742,Z3184,Z742,Z742⟩,⟨(R u89 Z1320 89),Z3670,(R u89 Z1320 89),(R u89 Z1320 89)⟩,Z1924⟩,⟨⟨Z265,(R u116 Z2678 116),Z265,Z265⟩,⟨Z942,Z3282,Z942,Z942⟩,⟨Z1471,Z3813,Z1471,Z1471⟩,(R u41 Z2086 41)⟩,⟨⟨Z353,Z2823,Z353,Z353⟩,⟨Z1084,Z3375,Z1084,Z1084⟩,⟨Z1570,Z3907,Z1570,Z1570⟩,Z2241⟩,⟨⟨Z568,Z3033,Z568,Z568⟩,⟨Z1204,Z3519,Z1204,Z1204⟩,Z1753,Z2351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2363,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z579,Z3045,Z579,Z579⟩,⟨Z1209,Z3527,Z1209,Z1209⟩,(R Z1762 u97 97)⟩,⟨⟨Z161,(R u80 Z2480 80),Z161,Z161⟩,⟨(R Z748 u16 16),Z3200,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1340,Z3691,Z1340,Z1340⟩,(R u40 Z1940 40)⟩,⟨⟨Z270,(R u49 Z2686 49),Z270,Z270⟩,⟨Z953,Z3292,Z953,Z953⟩,⟨(R u89 Z1484 89),Z3824,(R u89 Z1484 89),(R u89 Z1484 89)⟩,(R u105 Z2106 105)⟩,⟨⟨(R u40 Z366 40),Z2831,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1101,Z3390,Z1101,Z1101⟩,⟨Z1579,Z3914,Z1579,Z1579⟩,Z2247⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2385,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z622,(R u116 Z3080 116),Z622,Z622⟩,⟨Z1231,Z3560,Z1231,Z1231⟩,Z1798⟩,⟨⟨Z184,(R u49 Z2532 49),Z184,Z184⟩,⟨(R u80 Z812 80),Z3228,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u89 Z1381 89),Z3726,(R u89 Z1381 89),(R u89 Z1381 89)⟩,(R u40 Z1986 40)⟩,⟨⟨Z292,Z2737,Z292,Z292⟩,⟨(R Z988 u81 81),Z3308,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1513,Z3853,Z1513,Z1513⟩,(R u105 Z2148 105)⟩,⟨⟨Z472,(R u116 Z2873 116),Z472,Z472⟩,⟨Z1124,Z3427,Z1124,Z1124⟩,Z1600,Z2272⟩⟩,⟨⟨⟨(R u1 Z100 1),Z2410,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z677,(R Z3130 u57 57),Z677,Z677⟩,⟨Z1247,Z3601,Z1247,Z1247⟩,(R u116 Z1852 116)⟩,⟨⟨(R u1 Z207 1),(R u116 (R u113 Z2603 113) 116),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u80 Z828 80),Z3251,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1410,Z3758,Z1410,Z1410⟩,(R Z2027 u104 104)⟩,⟨⟨Z314,Z2759,Z314,Z314⟩,⟨(R u116 Z1025 116),Z3326,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1537,Z3869,Z1537,Z1537⟩,(R u41 Z2186 41)⟩,⟨⟨(R Z506 u73 73),Z2983,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1164,Z3452,Z1164,Z1164⟩,(R u80 Z1640 80),(R u105 Z2303 105)⟩⟩,⟨⟨⟨Z141,Z2432,Z141,Z141⟩,⟨(R u80 Z712 80),Z3166,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u25 Z1291 25),Z3644,(R u25 Z1291 25),(R u25 Z1291 25)⟩,(R Z1897 u33 33)⟩,⟨⟨Z251,(R u116 Z2667 116),Z251,Z251⟩,⟨Z922,Z3271,Z922,Z922⟩,⟨Z1445,Z3780,Z1445,Z1445⟩,(R u40 Z2045 40)⟩,⟨⟨Z341,Z2806,Z341,Z341⟩,⟨(R Z1064 u17 17),Z3352,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1556,Z3885,Z1556,Z1556⟩,Z2230⟩,⟨⟨(R Z538 u9 9),Z3016,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1191,Z3496,Z1191,Z1191⟩,Z1731,Z2339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2367,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z587 u16 16),(R Z3051 u121 121),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1213,Z3533,Z1213,Z1213⟩,Z1771⟩,⟨⟨Z172,(R u49 Z2495 49),Z172,Z172⟩,⟨(R u80 Z757 80),(R Z3208 u118 118),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u25 Z1345 25),Z3701,(R u25 Z1345 25),(R u25 Z1345 25)⟩,Z1959⟩,⟨⟨Z277,(R u49 Z2694 49),Z277,Z277⟩,⟨(R Z960 u17 17),Z3296,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u89 Z1491 89),Z3829,(R u89 Z1491 89),(R u89 Z1491 89)⟩,(R u41 Z2119 41)⟩,⟨⟨(R u80 Z381 80),Z2836,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1105,Z3395,Z1105,Z1105⟩,Z1585,Z2257⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2390,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z633,Z3101,Z633,Z633⟩,⟨Z1235,Z3569,Z1235,Z1235⟩,Z1809⟩,⟨⟨Z188,(R u116 (R u113 Z2552 113) 116),Z188,Z188⟩,⟨(R u80 Z816 80),Z3232,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1394,Z3733,Z1394,Z1394⟩,Z2003⟩,⟨⟨Z298,Z2744,Z298,Z298⟩,⟨Z997,Z3313,Z997,Z997⟩,⟨Z1517,Z3857,Z1517,Z1517⟩,(R u105 Z2152 105)⟩,⟨⟨Z477,Z2957,Z477,Z477⟩,⟨Z1138,Z3433,Z1138,Z1138⟩,Z1604,Z2276⟩⟩,⟨⟨⟨Z113,Z2414,Z113,Z113⟩,⟨Z681,Z3135,Z681,Z681⟩,⟨Z1253,Z3615,Z1253,Z1253⟩,(R u116 Z1860 116)⟩,⟨⟨(R u65 Z225 65),(R u113 Z2613 113),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z896,Z3259,Z896,Z896⟩,⟨Z1414,Z3762,Z1414,Z1414⟩,(R u40 Z2033 40)⟩,⟨⟨Z319,Z2791,Z319,Z319⟩,⟨(R u116 Z1033 116),Z3331,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1541,Z3873,Z1541,Z1541⟩,(R u105 Z2199 105)⟩,⟨⟨(R Z510 u73 73),Z2992,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1169,Z3458,Z1169,Z1169⟩,Z1647,(R u105 Z2313 105)⟩⟩,⟨⟨⟨Z149,(R u40 Z2437 40),Z149,Z149⟩,⟨Z735,Z3176,Z735,Z735⟩,⟨(R u25 Z1298 25),Z3651,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z1905⟩,⟨⟨Z258,(R u116 Z2671 116),Z258,Z258⟩,⟨Z927,Z3275,Z927,Z927⟩,⟨(R u25 Z1453 25),Z3787,(R u25 Z1453 25),(R u25 Z1453 25)⟩,(R u40 Z2049 40)⟩,⟨⟨Z345,Z2816,Z345,Z345⟩,⟨Z1070,Z3359,Z1070,Z1070⟩,⟨Z1560,Z3896,Z1560,Z1560⟩,Z2234⟩,⟨⟨Z556,(R Z3020 u57 57),Z556,Z556⟩,⟨Z1197,Z3506,Z1197,Z1197⟩,(R Z1735 u33 33),Z2343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2371,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z592 80),Z3062,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1217,Z3539,Z1217,Z1217⟩,Z1784⟩,⟨⟨Z176,(R u113 Z2511 113),Z176,Z176⟩,⟨(R u80 Z804 80),Z3219,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u25 Z1357 25),Z3708,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R (R Z1973 u104 104) u118 118)⟩,⟨⟨Z284,(R u113 Z2718 113),Z284,Z284⟩,⟨Z969,Z3300,Z969,Z969⟩,⟨Z1502,Z3842,Z1502,Z1502⟩,(R u41 Z2124 41)⟩,⟨⟨(R u80 Z387 80),(R u40 Z2843 40),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1115,Z3413,Z1115,Z1115⟩,Z1589,Z2261⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2397,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z643 u9 9),Z3109,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1239,Z3578,Z1239,Z1239⟩,(R Z1817 u97 97)⟩,⟨⟨Z192,Z2575,Z192,Z192⟩,⟨(R u80 Z820 80),Z3236,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1402,Z3745,Z1402,Z1402⟩,Z2017⟩,⟨⟨Z303,Z2748,Z303,Z303⟩,⟨(R Z1012 u52 52),Z3318,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨Z1522,Z3861,Z1522,Z1522⟩,(R u41 Z2171 41)⟩,⟨⟨(R Z483 u9 9),Z2961,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R Z1145 u118 118),Z3439,(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z1628,(R u41 Z2283 41)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2418,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z693 u16 16),Z3146,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3619,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z1874⟩,⟨⟨(R u65 Z233 65),(R u116 Z2659 116),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z901,Z3263,Z901,Z901⟩,⟨Z1429,Z3767,Z1429,Z1429⟩,(R u40 Z2037 40)⟩,⟨⟨Z329,Z2795,Z329,Z329⟩,⟨Z1044,Z3336,Z1044,Z1044⟩,⟨Z1545,Z3877,Z1545,Z1545⟩,(R u105 Z2209 105)⟩,⟨⟨Z519,(R Z2997 u121 121),Z519,Z519⟩,⟨Z1173,Z3464,Z1173,Z1173⟩,(R u80 Z1652 80),(R u105 Z2321 105)⟩⟩,⟨⟨⟨Z153,(R Z2458 u16 16),Z153,Z153⟩,⟨Z739,Z3181,Z739,Z739⟩,⟨(R u89 Z1317 89),Z3665,(R u89 Z1317 89),(R u89 Z1317 89)⟩,Z1913⟩,⟨⟨Z262,(R u116 Z2675 116),Z262,Z262⟩,⟨(R Z934 u81 81),Z3279,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u25 Z1464 25),Z3805,(R u25 Z1464 25),(R u25 Z1464 25)⟩,(R u40 Z2055 40)⟩,⟨⟨Z350,Z2820,Z350,Z350⟩,⟨Z1077,Z3366,Z1077,Z1077⟩,⟨Z1567,Z3902,Z1567,Z1567⟩,Z2238⟩,⟨⟨(R Z564 u73 73),Z3030,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1201,Z3512,Z1201,Z1201⟩,Z1750,Z2348⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2375,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z615,Z3075,Z615,Z615⟩,⟨Z1221,Z3553,Z1221,Z1221⟩,(R Z1789 u33 33)⟩,⟨⟨Z180,(R u49 Z2528 49),Z180,Z180⟩,⟨(R u80 Z808 80),Z3224,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u89 Z1371 89),Z3719,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R u40 Z1979 40)⟩,⟨⟨Z288,(R u113 Z2725 113),Z288,Z288⟩,⟨Z981,Z3304,Z981,Z981⟩,⟨Z1509,Z3848,Z1509,Z1509⟩,(R u105 Z2144 105)⟩,⟨⟨(R Z402 u104 104),(R u40 Z2856 40),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1119,Z3420,Z1119,Z1119⟩,Z1596,Z2266⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2401,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z669 u73 73),Z3119,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1243,Z3594,Z1243,Z1243⟩,(R u40 Z1836 40)⟩,⟨⟨(R u1 Z199 1),(R u49 Z2590 49),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u80 Z824 80),Z3246,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1406,Z3752,Z1406,Z1406⟩,Z2023⟩,⟨⟨Z307,Z2752,Z307,Z307⟩,⟨Z1018,Z3322,Z1018,Z1018⟩,⟨Z1530,Z3865,Z1530,Z1530⟩,(R u41 Z2181 41)⟩,⟨⟨Z500,Z2965,Z500,Z500⟩,⟨Z1155,Z3446,Z1155,Z1155⟩,(R Z1632 u16 16),(R u41 Z2293 41)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2426,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u80 Z701 80),(R Z3157 u121 121),(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3635,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,(R Z1892 u33 33)⟩,⟨⟨Z244,(R u116 Z2663 116),Z244,Z244⟩,⟨(R Z907 u17 17),Z3267,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1435,Z3774,Z1435,Z1435⟩,(R u40 Z2041 40)⟩,⟨⟨Z333,Z2802,Z333,Z333⟩,⟨Z1051,Z3341,Z1051,Z1051⟩,⟨Z1550,Z3881,Z1550,Z1550⟩,Z2221⟩,⟨⟨Z529,Z3006,Z529,Z529⟩,⟨Z1182,Z3489,Z1182,Z1182⟩,Z1725,Z2332⟩⟩,⟨⟨⟨Z157,(R u80 Z2468 80),Z157,Z157⟩,⟨Z743,Z3188,Z743,Z743⟩,⟨(R u89 Z1321 89),Z3672,(R u89 Z1321 89),(R u89 Z1321 89)⟩,Z1933⟩,⟨⟨Z266,(R u116 Z2679 116),Z266,Z266⟩,⟨Z943,Z3283,Z943,Z943⟩,⟨(R u89 Z1474 89),Z3817,(R u89 Z1474 89),(R u89 Z1474 89)⟩,(R u41 Z2090 41)⟩,⟨⟨Z354,Z2827,Z354,Z354⟩,⟨(R Z1093 u81 81),Z3376,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1571,Z3908,Z1571,Z1571⟩,Z2242⟩,⟨⟨Z569,Z3035,Z569,Z569⟩,⟨Z1205,Z3521,Z1205,Z1205⟩,Z1754,Z2354⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2364,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z580,(R Z3046 u121 121),Z580,Z580⟩,⟨Z1210,Z3528,Z1210,Z1210⟩,(R Z1763 u97 97)⟩,⟨⟨Z163,(R Z2482 u104 104),Z163,Z163⟩,⟨(R Z749 u16 16),(R Z3205 u118 118),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1341,Z3694,Z1341,Z1341⟩,Z1949⟩,⟨⟨Z272,(R u49 Z2687 49),Z272,Z272⟩,⟨Z954,Z3293,Z954,Z954⟩,⟨(R u89 Z1485 89),Z3826,(R u89 Z1485 89),(R u89 Z1485 89)⟩,(R (R u105 (R (R Z2116 u73 73) u97 97) 105) u121 121)⟩,⟨⟨(R u40 Z369 40),Z2832,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1102,Z3392,Z1102,Z1102⟩,⟨Z1581,Z3915,Z1581,Z1581⟩,Z2254⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2386,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z626,(R u116 Z3083 116),Z626,Z626⟩,⟨Z1232,Z3561,Z1232,Z1232⟩,Z1799⟩,⟨⟨Z185,(R Z2548 u52 52),Z185,Z185⟩,⟨(R u80 Z813 80),Z3229,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u89 Z1382 89),Z3729,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R u40 Z1987 40)⟩,⟨⟨Z293,Z2738,Z293,Z293⟩,⟨Z989,Z3309,Z989,Z989⟩,⟨Z1514,Z3854,Z1514,Z1514⟩,(R u105 Z2149 105)⟩,⟨⟨Z473,(R u116 Z2884 116),Z473,Z473⟩,⟨Z1127,Z3428,Z1127,Z1127⟩,Z1601,Z2273⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2411,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z678,(R Z3131 u57 57),Z678,Z678⟩,⟨Z1248,Z3608,Z1248,Z1248⟩,Z1853⟩,⟨⟨(R u1 Z211 1),(R u116 (R u113 Z2604 113) 116),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z883,Z3252,Z883,Z883⟩,⟨Z1411,Z3759,Z1411,Z1411⟩,(R Z2028 u104 104)⟩,⟨⟨Z315,Z2787,Z315,Z315⟩,⟨(R u116 Z1028 116),Z3327,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1538,Z3870,Z1538,Z1538⟩,Z2195⟩,⟨⟨(R Z507 u73 73),Z2984,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1165,Z3454,Z1165,Z1165⟩,(R u80 Z1642 80),(R u105 Z2307 105)⟩⟩,⟨⟨⟨Z146,Z2433,Z146,Z146⟩,⟨(R u80 Z713 80),Z3167,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u25 Z1294 25),Z3645,(R u25 Z1294 25),(R u25 Z1294 25)⟩,Z1899⟩,⟨⟨Z255,(R u116 Z2668 116),Z255,Z255⟩,⟨Z924,Z3272,Z924,Z924⟩,⟨Z1446,Z3783,Z1446,Z1446⟩,(R u40 Z2046 40)⟩,⟨⟨Z342,Z2807,Z342,Z342⟩,⟨(R Z1065 u17 17),Z3353,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1557,Z3886,Z1557,Z1557⟩,Z2231⟩,⟨⟨Z546,Z3017,Z546,Z546⟩,⟨Z1193,Z3500,Z1193,Z1193⟩,Z1732,Z2340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2368,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z588 u16 16),Z3052,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1214,Z3534,Z1214,Z1214⟩,Z1773⟩,⟨⟨Z173,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57),Z173,Z173⟩,⟨(R u80 Z758 80),(R Z3209 u118 118),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u25 Z1353 25),Z3703,(R u25 Z1353 25),(R u25 Z1353 25)⟩,Z1968⟩,⟨⟨Z281,(R u49 Z2698 49),Z281,Z281⟩,⟨(R Z962 u17 17),Z3297,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u89 Z1492 89),Z3830,(R u89 Z1492 89),(R u89 Z1492 89)⟩,(R u41 Z2120 41)⟩,⟨⟨Z382,Z2839,Z382,Z382⟩,⟨Z1108,Z3397,Z1108,Z1108⟩,Z1586,Z2258⟩⟩,⟨⟨⟨(R u65 Z67 65),Z2391,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z634,Z3105,Z634,Z634⟩,⟨Z1236,Z3570,Z1236,Z1236⟩,Z1810⟩,⟨⟨Z189,(R u113 Z2556 113),Z189,Z189⟩,⟨(R u80 Z817 80),Z3233,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1399,Z3735,Z1399,Z1399⟩,Z2014⟩,⟨⟨Z299,Z2745,Z299,Z299⟩,⟨Z1003,Z3315,Z1003,Z1003⟩,⟨Z1518,Z3858,Z1518,Z1518⟩,(R u105 Z2153 105)⟩,⟨⟨Z478,Z2958,Z478,Z478⟩,⟨Z1142,Z3434,Z1142,Z1142⟩,Z1606,(R u41 Z2277 41)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2415,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z688,Z3139,Z688,Z688⟩,⟨(R u25 Z1256 25),Z3616,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R Z1866 u104 104)⟩,⟨⟨(R u65 Z226 65),(R u113 Z2614 113),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z897,Z3260,Z897,Z897⟩,⟨Z1425,Z3763,Z1425,Z1425⟩,(R u40 Z2034 40)⟩,⟨⟨Z320,Z2792,Z320,Z320⟩,⟨(R u116 Z1035 116),Z3332,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1542,Z3874,Z1542,Z1542⟩,(R u105 Z2200 105)⟩,⟨⟨Z512,(R Z2993 u121 121),Z512,Z512⟩,⟨Z1170,Z3460,Z1170,Z1170⟩,(R u80 Z1648 80),(R u105 Z2314 105)⟩⟩,⟨⟨⟨Z150,(R u40 Z2440 40),Z150,Z150⟩,⟨Z736,Z3178,Z736,Z736⟩,⟨Z1314,Z3654,Z1314,Z1314⟩,Z1906⟩,⟨⟨Z259,(R u116 Z2672 116),Z259,Z259⟩,⟨Z928,Z3276,Z928,Z928⟩,⟨(R u25 Z1454 25),Z3792,(R u25 Z1454 25),(R u25 Z1454 25)⟩,(R u40 Z2050 40)⟩,⟨⟨Z346,Z2817,Z346,Z346⟩,⟨Z1071,Z3361,Z1071,Z1071⟩,⟨Z1561,Z3897,Z1561,Z1561⟩,Z2235⟩,⟨⟨Z558,(R Z3022 u57 57),Z558,Z558⟩,⟨Z1198,Z3508,Z1198,Z1198⟩,(R Z1736 u33 33),Z2344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2372,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 Z597 80),Z3068,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1218,Z3540,Z1218,Z1218⟩,(R Z1786 u33 33)⟩,⟨⟨Z177,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z177,Z177⟩,⟨(R u80 Z805 80),Z3221,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1366,Z3710,Z1366,Z1366⟩,(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z285,(R u113 Z2719 113),Z285,Z285⟩,⟨Z970,Z3301,Z970,Z970⟩,⟨Z1503,Z3843,Z1503,Z1503⟩,(R u41 Z2125 41)⟩,⟨⟨(R u80 Z390 80),(R u40 Z2848 40),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1116,Z3415,Z1116,Z1116⟩,Z1593,Z2262⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2398,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z644 u9 9),Z3113,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1240,Z3589,Z1240,Z1240⟩,Z1818⟩,⟨⟨Z193,(R u49 Z2586 49),Z193,Z193⟩,⟨(R u80 Z821 80),Z3237,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1403,Z3746,Z1403,Z1403⟩,Z2018⟩,⟨⟨Z304,Z2749,Z304,Z304⟩,⟨(R Z1013 u52 52),Z3319,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1525,Z3862,Z1525,Z1525⟩,(R u41 Z2172 41)⟩,⟨⟨(R Z484 u9 9),Z2962,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R Z1146 u118 118),Z3441,(R Z1146 u118 118),(R Z1146 u118 118)⟩,(R Z1629 u16 16),(R u41 Z2287 41)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2422,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z694 u16 16),Z3147,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u89 Z1272 89),Z3620,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z1875⟩,⟨⟨(R u65 Z237 65),(R u116 Z2660 116),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z902,Z3264,Z902,Z902⟩,⟨Z1431,Z3769,Z1431,Z1431⟩,(R u40 Z2038 40)⟩,⟨⟨Z330,Z2796,Z330,Z330⟩,⟨Z1045,Z3337,Z1045,Z1045⟩,⟨Z1546,Z3878,Z1546,Z1546⟩,(R u105 Z2210 105)⟩,⟨⟨Z520,Z2999,Z520,Z520⟩,⟨Z1174,Z3465,Z1174,Z1174⟩,Z1654,Z2326⟩⟩,⟨⟨⟨Z154,Z2464,Z154,Z154⟩,⟨Z740,Z3182,Z740,Z740⟩,⟨(R u89 Z1318 89),Z3666,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z1922 u97 97)⟩,⟨⟨Z263,(R u116 Z2676 116),Z263,Z263⟩,⟨Z936,Z3280,Z936,Z936⟩,⟨(R u25 Z1465 25),Z3806,(R u25 Z1465 25),(R u25 Z1465 25)⟩,(R u40 Z2056 40)⟩,⟨⟨Z351,Z2821,Z351,Z351⟩,⟨Z1078,Z3368,Z1078,Z1078⟩,⟨Z1568,Z3903,Z1568,Z1568⟩,Z2239⟩,⟨⟨Z565,Z3031,Z565,Z565⟩,⟨Z1202,Z3514,Z1202,Z1202⟩,Z1751,Z2349⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2378,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z618,(R Z3076 u52 52),Z618,Z618⟩,⟨Z1228,Z3555,Z1228,Z1228⟩,(R Z1791 u33 33)⟩,⟨⟨Z181,(R u49 Z2529 49),Z181,Z181⟩,⟨(R u80 Z809 80),Z3225,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u89 Z1378 89),Z3721,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u40 Z1982 40)⟩,⟨⟨Z289,(R u113 Z2726 113),Z289,Z289⟩,⟨(R Z984 u81 81),Z3305,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1510,Z3849,Z1510,Z1510⟩,(R u105 Z2145 105)⟩,⟨⟨Z459,(R u40 Z2860 40),Z459,Z459⟩,⟨Z1120,Z3422,Z1120,Z1120⟩,Z1597,Z2267⟩⟩,⟨⟨⟨(R u1 Z90 1),Z2402,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z670 u73 73),Z3121,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1244,Z3595,Z1244,Z1244⟩,(R Z1842 u52 52)⟩,⟨⟨(R u1 Z200 1),(R u49 Z2591 49),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u80 Z825 80),Z3247,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1407,Z3753,Z1407,Z1407⟩,(R Z2024 u104 104)⟩,⟨⟨Z308,Z2753,Z308,Z308⟩,⟨(R u116 Z1019 116),Z3323,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1534,Z3866,Z1534,Z1534⟩,(R u41 Z2182 41)⟩,⟨⟨Z502,Z2966,Z502,Z502⟩,⟨Z1160,Z3447,Z1160,Z1160⟩,(R u80 Z1635 80),(R u41 Z2294 41)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2427,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u80 Z708 80),Z3158,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1288,Z3637,Z1288,Z1288⟩,(R Z1893 u33 33)⟩,⟨⟨Z247,(R u116 Z2664 116),Z247,Z247⟩,⟨(R Z908 u17 17),Z3268,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1437,Z3775,Z1437,Z1437⟩,(R u40 Z2042 40)⟩,⟨⟨Z334,Z2803,Z334,Z334⟩,⟨Z1056,Z3345,Z1056,Z1056⟩,⟨Z1552,Z3882,Z1552,Z1552⟩,Z2223⟩,⟨⟨Z530,Z3007,Z530,Z530⟩,⟨Z1183,Z3491,Z1183,Z1183⟩,Z1727,Z2333⟩⟩,⟨⟨⟨Z158,(R u80 Z2471 80),Z158,Z158⟩,⟨(R Z745 u16 16),Z3190,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u89 Z1322 89),Z3680,(R u89 Z1322 89),(R u89 Z1322 89)⟩,Z1934⟩,⟨⟨Z267,(R u116 Z2680 116),Z267,Z267⟩,⟨Z944,Z3284,Z944,Z944⟩,⟨(R u89 Z1478 89),Z3820,(R u89 Z1478 89),(R u89 Z1478 89)⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z356,Z2828,Z356,Z356⟩,⟨(R Z1094 u81 81),Z3378,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1572,Z3909,Z1572,Z1572⟩,Z2243⟩,⟨⟨Z573,Z3042,Z573,Z573⟩,⟨Z1206,Z3522,Z1206,Z1206⟩,Z1755,Z2357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2365,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z581,(R Z3047 u121 121),Z581,Z581⟩,⟨Z1211,Z3530,Z1211,Z1211⟩,Z1765⟩,⟨⟨Z164,(R u49 Z2490 49),Z164,Z164⟩,⟨(R u80 Z755 80),(R Z3206 u118 118),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u25 Z1342 25),Z3697,(R u25 Z1342 25),(R u25 Z1342 25)⟩,Z1955⟩,⟨⟨Z275,(R u49 Z2688 49),Z275,Z275⟩,⟨Z955,Z3294,Z955,Z955⟩,⟨(R u89 Z1486 89),Z3827,(R u89 Z1486 89),(R u89 Z1486 89)⟩,Z2117⟩,⟨⟨(R Z374 u16 16),Z2833,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1103,Z3393,Z1103,Z1103⟩,⟨Z1583,Z3916,Z1583,Z1583⟩,Z2255⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2388,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z627,(R u116 Z3095 116),Z627,Z627⟩,⟨Z1233,Z3564,Z1233,Z1233⟩,Z1800⟩,⟨⟨Z186,(R u116 (R u113 Z2550 113) 116),Z186,Z186⟩,⟨(R u80 Z814 80),Z3230,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u89 Z1383 89),Z3730,(R u89 Z1383 89),(R u89 Z1383 89)⟩,Z1991⟩,⟨⟨Z294,Z2742,Z294,Z294⟩,⟨Z991,Z3310,Z991,Z991⟩,⟨Z1515,Z3855,Z1515,Z1515⟩,(R u105 Z2150 105)⟩,⟨⟨Z475,(R (R Z2890 u104 104) u118 118),Z475,Z475⟩,⟨Z1129,Z3430,Z1129,Z1129⟩,Z1602,Z2274⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2412,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z679,Z3133,Z679,Z679⟩,⟨Z1249,Z3613,Z1249,Z1249⟩,(R u116 Z1854 116)⟩,⟨⟨Z218,(R u116 (R u113 Z2605 113) 116),Z218,Z218⟩,⟨Z894,Z3253,Z894,Z894⟩,⟨Z1412,Z3760,Z1412,Z1412⟩,(R u40 Z2031 40)⟩,⟨⟨Z317,Z2789,Z317,Z317⟩,⟨(R u116 Z1030 116),Z3328,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1539,Z3871,Z1539,Z1539⟩,(R u105 Z2197 105)⟩,⟨⟨(R Z508 u73 73),Z2985,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1166,Z3455,Z1166,Z1166⟩,Z1645,(R u105 Z2308 105)⟩⟩,⟨⟨⟨Z147,Z2434,Z147,Z147⟩,⟨Z722,Z3168,Z722,Z722⟩,⟨(R u25 Z1296 25),Z3647,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z1900⟩,⟨⟨Z256,(R u116 Z2669 116),Z256,Z256⟩,⟨Z925,Z3273,Z925,Z925⟩,⟨Z1447,Z3784,Z1447,Z1447⟩,(R u40 Z2047 40)⟩,⟨⟨Z343,Z2808,Z343,Z343⟩,⟨(R Z1067 u17 17),Z3355,(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1558,Z3889,Z1558,Z1558⟩,Z2232⟩,⟨⟨Z547,Z3018,Z547,Z547⟩,⟨Z1195,Z3503,Z1195,Z1195⟩,(R Z1733 u33 33),Z2341⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2369,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z590 u16 16),Z3055,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1215,Z3536,Z1215,Z1215⟩,Z1774⟩,⟨⟨Z174,(R u113 Z2506 113),Z174,Z174⟩,⟨(R u80 Z760 80),(R Z3210 u118 118),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u25 Z1355 25),Z3704,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R (R Z1971 u104 104) u118 118)⟩,⟨⟨Z282,(R u49 Z2699 49),Z282,Z282⟩,⟨Z967,Z3298,Z967,Z967⟩,⟨Z1497,Z3831,Z1497,Z1497⟩,(R u41 Z2121 41)⟩,⟨⟨(R u80 Z384 80),Z2840,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1112,Z3399,Z1112,Z1112⟩,Z1587,Z2259⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2392,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z639 u9 9),Z3107,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1237,Z3572,Z1237,Z1237⟩,Z1811⟩,⟨⟨Z190,(R u113 Z2557 113),Z190,Z190⟩,⟨(R u80 Z818 80),Z3234,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1400,Z3741,Z1400,Z1400⟩,Z2015⟩,⟨⟨Z300,Z2746,Z300,Z300⟩,⟨Z1010,Z3316,Z1010,Z1010⟩,⟨Z1519,Z3859,Z1519,Z1519⟩,Z2169⟩,⟨⟨(R Z480 u9 9),Z2959,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R Z1143 u118 118),Z3436,(R Z1143 u118 118),(R Z1143 u118 118)⟩,Z1611,(R u41 Z2281 41)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2416,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z689,Z3140,Z689,Z689⟩,⟨(R u25 Z1257 25),Z3617,(R u25 Z1257 25),(R u25 Z1257 25)⟩,Z1871⟩,⟨⟨(R u65 Z227 65),(R u113 Z2616 113),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z898,Z3261,Z898,Z898⟩,⟨Z1426,Z3764,Z1426,Z1426⟩,(R u40 Z2035 40)⟩,⟨⟨Z323,Z2793,Z323,Z323⟩,⟨Z1036,Z3333,Z1036,Z1036⟩,⟨Z1543,Z3875,Z1543,Z1543⟩,(R u105 Z2207 105)⟩,⟨⟨Z517,(R Z2994 u121 121),Z517,Z517⟩,⟨Z1171,Z3462,Z1171,Z1171⟩,(R u80 Z1649 80),(R u105 Z2319 105)⟩⟩,⟨⟨⟨Z151,(R u40 Z2446 40),Z151,Z151⟩,⟨Z737,Z3179,Z737,Z737⟩,⟨(R u89 Z1315 89),Z3661,(R u89 Z1315 89),(R u89 Z1315 89)⟩,Z1907⟩,⟨⟨Z260,(R u116 Z2673 116),Z260,Z260⟩,⟨(R Z932 u81 81),Z3277,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u25 Z1458 25),Z3801,(R u25 Z1458 25),(R u25 Z1458 25)⟩,(R u40 Z2053 40)⟩,⟨⟨Z347,Z2818,Z347,Z347⟩,⟨Z1072,Z3363,Z1072,Z1072⟩,⟨Z1562,Z3898,Z1562,Z1562⟩,Z2236⟩,⟨⟨(R Z559 u73 73),(R Z3023 u57 57),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1199,Z3509,Z1199,Z1199⟩,(R Z1737 u33 33),Z2345⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2373,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u80 Z602 80),(R Z3073 u52 52),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1219,Z3542,Z1219,Z1219⟩,(R Z1787 u33 33)⟩,⟨⟨Z178,Z2522,Z178,Z178⟩,⟨(R u80 Z806 80),Z3222,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u89 Z1368 89),Z3713,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z286,(R u113 Z2720 113),Z286,Z286⟩,⟨Z972,Z3302,Z972,Z972⟩,⟨Z1504,Z3845,Z1504,Z1504⟩,(R u41 Z2127 41)⟩,⟨⟨(R u80 Z393 80),(R u40 Z2850 40),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1117,Z3417,Z1117,Z1117⟩,Z1594,Z2263⟩⟩,⟨⟨⟨Z87,Z2399,Z87,Z87⟩,⟨(R Z666 u73 73),Z3114,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1241,Z3591,Z1241,Z1241⟩,(R u40 Z1825 40)⟩,⟨⟨Z194,(R u49 Z2588 49),Z194,Z194⟩,⟨(R u80 Z822 80),Z3240,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1404,Z3749,Z1404,Z1404⟩,Z2019⟩,⟨⟨Z305,Z2750,Z305,Z305⟩,⟨(R Z1014 u52 52),Z3320,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1528,Z3863,Z1528,Z1528⟩,(R u41 Z2173 41)⟩,⟨⟨Z498,Z2963,Z498,Z498⟩,⟨(R Z1147 u118 118),Z3443,(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R Z1630 u16 16),(R u41 Z2288 41)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2423,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z695 u16 16),(R Z3154 u121 121),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u89 Z1273 89),Z3632,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z1879⟩,⟨⟨(R u65 Z238 65),(R u116 Z2661 116),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z903,Z3265,Z903,Z903⟩,⟨Z1432,Z3771,Z1432,Z1432⟩,(R u40 Z2039 40)⟩,⟨⟨Z331,Z2797,Z331,Z331⟩,⟨Z1046,Z3339,Z1046,Z1046⟩,⟨Z1547,Z3879,Z1547,Z1547⟩,(R u105 Z2211 105)⟩,⟨⟨Z521,Z3004,Z521,Z521⟩,⟨Z1176,Z3467,Z1176,Z1176⟩,Z1712,Z2329⟩⟩,⟨⟨⟨Z155,(R u80 Z2465 80),Z155,Z155⟩,⟨Z741,Z3183,Z741,Z741⟩,⟨(R u89 Z1319 89),Z3668,(R u89 Z1319 89),(R u89 Z1319 89)⟩,(R Z1923 u97 97)⟩,⟨⟨Z264,(R u116 Z2677 116),Z264,Z264⟩,⟨Z941,Z3281,Z941,Z941⟩,⟨(R u25 Z1466 25),Z3810,(R u25 Z1466 25),(R u25 Z1466 25)⟩,(R u41 Z2085 41)⟩,⟨⟨Z352,Z2822,Z352,Z352⟩,⟨Z1083,Z3372,Z1083,Z1083⟩,⟨Z1569,Z3904,Z1569,Z1569⟩,Z2240⟩,⟨⟨Z567,Z3032,Z567,Z567⟩,⟨Z1203,Z3515,Z1203,Z1203⟩,Z1752,Z2350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z2382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z620,(R Z3077 u52 52),Z620,Z620⟩,⟨Z1229,Z3557,Z1229,Z1229⟩,Z1796⟩,⟨⟨Z182,(R u49 Z2530 49),Z182,Z182⟩,⟨(R u80 Z810 80),Z3226,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u89 Z1379 89),Z3724,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u40 Z1983 40)⟩,⟨⟨Z290,(R Z2731 u118 118),Z290,Z290⟩,⟨(R Z985 u81 81),Z3306,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1511,Z3850,Z1511,Z1511⟩,(R u105 Z2146 105)⟩,⟨⟨Z470,(R Z2862 u52 52),Z470,Z470⟩,⟨Z1121,Z3424,Z1121,Z1121⟩,Z1598,Z2268⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2403,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z671,(R Z3126 u57 57),Z671,Z671⟩,⟨Z1245,Z3596,Z1245,Z1245⟩,(R u116 Z1847 116)⟩,⟨⟨(R u1 Z205 1),(R Z2600 u52 52),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u80 Z826 80),Z3249,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1408,Z3755,Z1408,Z1408⟩,(R Z2025 u104 104)⟩,⟨⟨Z309,Z2754,Z309,Z309⟩,⟨(R u116 Z1022 116),Z3324,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1535,Z3867,Z1535,Z1535⟩,(R u41 Z2183 41)⟩,⟨⟨Z503,(R Z2970 u57 57),Z503,Z503⟩,⟨Z1161,Z3449,Z1161,Z1161⟩,Z1636,(R u41 Z2295 41)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2428,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u80 Z709 80),Z3163,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u25 Z1289 25),Z3639,(R u25 Z1289 25),(R u25 Z1289 25)⟩,(R Z1894 u33 33)⟩,⟨⟨Z249,(R u116 Z2665 116),Z249,Z249⟩,⟨Z920,Z3269,Z920,Z920⟩,⟨Z1438,Z3776,Z1438,Z1438⟩,(R u40 Z2043 40)⟩,⟨⟨Z335,Z2804,Z335,Z335⟩,⟨Z1057,Z3347,Z1057,Z1057⟩,⟨Z1553,Z3883,Z1553,Z1553⟩,Z2228⟩,⟨⟨Z531,Z3008,Z531,Z531⟩,⟨Z1186,Z3493,Z1186,Z1186⟩,Z1728,Z2337⟩⟩,⟨⟨⟨Z159,(R u80 Z2474 80),Z159,Z159⟩,⟨(R Z746 u16 16),Z3191,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u89 Z1323 89),Z3689,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R u40 Z1938 40)⟩,⟨⟨Z268,Z2681,Z268,Z268⟩,⟨Z945,Z3288,Z945,Z945⟩,⟨(R u89 Z1479 89),Z3822,(R u89 Z1479 89),(R u89 Z1479 89)⟩,(R u105 Z2101 105)⟩,⟨⟨(R u40 Z357 40),Z2829,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1095,Z3384,Z1095,Z1095⟩,⟨Z1573,Z3910,Z1573,Z1573⟩,Z2244⟩,⟨⟨Z574,Z3043,Z574,Z574⟩,⟨Z1207,Z3524,Z1207,Z1207⟩,Z1756,Z2358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700175 ok700175)

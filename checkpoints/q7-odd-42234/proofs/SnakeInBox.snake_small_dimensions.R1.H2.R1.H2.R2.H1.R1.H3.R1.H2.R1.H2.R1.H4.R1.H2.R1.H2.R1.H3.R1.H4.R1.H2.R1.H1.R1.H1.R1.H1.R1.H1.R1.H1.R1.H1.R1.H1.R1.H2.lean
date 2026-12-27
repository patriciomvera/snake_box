import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175194321) (lf 286739) (lf 286739)) (node (lf 97318121824421) (lf 3424627) (lf 97318121824421) (lf 97318121824421)) (lf 11806208975238511067168) (lf 68725987057693)) (node (node (lf 117110136316053) (lf 140204310257855) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 1572928) (lf 7449468971) (lf 7449468971)) (lf 127008023109831) (lf 53332690051153)) (node (node (lf 2214830101) (lf 3326229) (lf 2214830101) (lf 2214830101)) (node (lf 103915996995749) (lf 136354743648356) (lf 103915996995749) (lf 103915996995749)) (lf 14027448519) (lf 13208337187768711561254)) (node (node (lf 6644080675) (lf 3162443) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 1761367) (lf 8389501029))) (node (node (node (lf 1417373) (lf 1859795) (lf 1417373) (lf 1417373)) (node (lf 8560118005452542083208) (lf 3408255) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644342851) (lf 139103322218701)) (node (node (lf 86871620378770) (lf 16980517057) (lf 86871620378770) (lf 86871620378770)) (node (lf 26941189365801) (lf 125356808634426) (lf 26941189365801) (lf 26941189365801)) (lf 127557309087880) (lf 15101304993)) (node (node (lf 14832607389) (lf 3227941) (lf 14832607389) (lf 14832607389)) (lf 31339638497305) (lf 132505178595533) (lf 1908841)) (node (node (lf 29139809902627) (lf 3539285) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 9076798001593970114710) (lf 139104396091565))) (node (node (node (lf 1812127763) (lf 66527433523256) (lf 1812127763) (lf 1812127763)) (node (lf 102266259734699) (lf 131951596797976) (lf 102266259734699) (lf 102266259734699)) (lf 46734412128323) (lf 69825498701911)) (node (node (lf 101715094446217) (lf 3227907) (lf 101715094446217) (lf 101715094446217)) (node (lf 132504104607917) (lf 117661971955796) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 15504007363)) (node (node (lf 14966595743) (lf 3309873) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 6107586627) (lf 136905372803303)) (node (node (lf 125905692598437) (lf 3375457) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 12765570287955625001034) (lf 69826572574799))) (node (node (node (lf 46731190509587) (lf 139104060407996) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 123710025162911)) (node (node (lf 102814874558611) (lf 3195149) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170899) (lf 139652339056726) (lf 12148170899) (lf 12148170899)) (lf 14832738501) (lf 130307497681061)) (node (node (lf 10625756950164884652056) (lf 3350935) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 105016045559963) (lf 46734814781461) (lf 9150666052579048063144)) (node (node (lf 127005338427555) (lf 3178857) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117023) (lf 999920078253801626) (lf 1144046262788341934)))) (node (node (node (node (lf 1597587) (lf 16175177905) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 3449251) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 123709890978005)) (node (node (lf 954862087250813074) (lf 17114833121) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11879702699) (lf 1835104) (lf 11879702699) (lf 11879702699)) (lf 13356277897) (lf 53332555800657)) (node (node (lf 6241361941) (lf 3408153) (lf 6241361941) (lf 6241361941)) (node (lf 103916265447573) (lf 136354877866086) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 131407277777095)) (node (node (lf 6644129827) (lf 3342667) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 103366625961301253300994070) (lf 8389500973))) (node (node (node (lf 647199) (lf 17114800375) (lf 647199) (lf 647199)) (node (lf 3154485291) (lf 3539327) (lf 3154485291) (lf 3154485291)) (lf 6644392003) (lf 9298167940976811344076)) (node (node (lf 1253401) (lf 16711950529) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 138550948364346) (lf 62125695672361) (lf 62125695672361)) (lf 6107537483) (lf 6913040483)) (node (node (lf 2214846487) (lf 3211559) (lf 2214846487) (lf 2214846487)) (lf 66524816023593) (lf 15101206733) (lf 66528037642343)) (node (node (lf 55528357437477) (lf 3473751) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021045) (lf 66526963769431) (lf 1135039063399366828))) (node (node (node (lf 10134659219) (lf 16712016057) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 98967321215016) (lf 3288703019) (lf 3288703019)) (lf 1459212463857246274) (lf 69825364451415)) (node (node (lf 828750302635278484) (lf 3350935) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564880044) (lf 126458065109076) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6241787981) (lf 57731139264581)) (node (node (lf 12819095703) (lf 3375413) (lf 12819095703) (lf 12819095703)) (lf 1116998273120665752) (lf 14295916739) (lf 136904835915945)) (node (node (lf 1026915284316102818) (lf 3514795) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244527) (lf 122610379350219) (lf 8523735119))) (node (node (node (lf 46732801155093) (lf 210015244632126) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 105565196386356) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 140202699612375)) (node (node (lf 120407194820755) (lf 3326221) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 131956025983066) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 128108474179749)) (node (node (lf 106113677893785) (lf 3473729) (lf 106113677893785) (lf 106113677893785)) (lf 105015911276699) (lf 12544182333624451366932) (lf 7449894955)) (node (node (lf 126455515504802) (lf 3457387) (lf 126455515504802) (lf 126455515504802)) (lf 1144019871287689390) (lf 53332555817045) (lf 62129856913489)))) (node (node (node (node (lf 17716936713) (lf 8892402629997261095088) (lf 17716936713) (lf 17716936713)) (node (lf 101716168319113) (lf 3391869) (lf 101716168319113) (lf 101716168319113)) (lf 12953575585) (lf 121510733455565)) (node (node (lf 47830433718291) (lf 17114800321) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 2031736) (lf 11745452199) (lf 11745452199)) (lf 15638077637) (lf 12986944728738600517664)) (node (node (lf 10537361557) (lf 3195163) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163571348) (lf 138554572243056) (lf 846777897163571348) (lf 846777897163571348)) (lf 16040845519) (lf 135805726941383)) (node (node (lf 15235063971) (lf 3211601) (lf 15235063971) (lf 15235063971)) (lf 68723839311925) (lf 135804653068487) (lf 68727060930637))) (node (node (node (lf 1695903) (lf 17114783959) (lf 1695903) (lf 1695903)) (node (lf 3959808043) (lf 102264782405656) (lf 3959808043) (lf 3959808043)) (lf 15235326147) (lf 9298154428528259072156)) (node (node (lf 48930482233365) (lf 1144052860462039232) (lf 48930482233365) (lf 48930482233365)) (node (lf 11216124826914795126824) (lf 119859653066816) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 120410416455883) (lf 843875)) (node (node (lf 4228112411) (lf 3162411) (lf 4228112411) (lf 4228112411)) (lf 106115288703129) (lf 1728595) (lf 62129454227497)) (node (node (lf 10773348923201055662114) (lf 3277145) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115557138589) (lf 53332287332377) (lf 9298240007367613317292))) (node (node (node (lf 10403111059) (lf 208915598770236) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 116559507521576) (lf 3288703013) (lf 3288703013)) (lf 14295802051) (lf 69825364418591)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 100344827939109294114947140) (lf 13134568226422340206660)) (node (node (lf 1318945) (lf 3506485) (lf 1318945) (lf 1318945)) (lf 33539064487979) (lf 14430134419) (lf 132506789388457)) (node (node (lf 1368103) (lf 3424613) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 121510733373595) (lf 140203907735783))) (node (node (node (lf 86321931657363) (lf 1720444884026638398) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 123157382692916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13893165251) (lf 140202699579599)) (node (node (lf 981871590655615122) (lf 3260687) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661834773) (lf 125359358771296) (lf 33538661834773) (lf 33538661834773)) (lf 5302214727) (lf 1044961022799544484)) (node (node (lf 864779649745649816) (lf 3195205) (lf 864779649745649816) (lf 864779649745649816)) (lf 855787295844221082) (lf 121510330785941) (lf 13355938164704931299370)) (node (node (lf 31339370061863) (lf 3408241) (lf 31339370061863) (lf 31339370061863)) (lf 1581121) (lf 68725718605909) (lf 13577312605488510992464)))) (node (node (node (node (lf 368669) (lf 203416228479026) (lf 368669) (lf 368669)) (node (lf 128105521160329) (lf 3506557) (lf 128105521160329) (lf 128105521160329)) (lf 12953460897) (lf 139103053766813)) (node (node (lf 87421443301523) (lf 16980582641) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 116560715481146) (lf 16040452263) (lf 16040452263)) (lf 127557309087940) (lf 15101321437)) (node (node (lf 12684894365) (lf 3178785) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 139654889193596) (lf 1515577) (lf 1515577)) (lf 62128917192781) (lf 8781695141208057757862)) (node (node (lf 12013887651) (lf 3391829) (lf 12013887651) (lf 12013887651)) (lf 68723570810909) (lf 999917328870719638) (lf 139104396091621))) (node (node (node (lf 1543675923) (lf 66527500640313) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 119856968712216) (lf 102816082665643) (lf 102816082665643)) (lf 14161633475) (lf 53332690034767)) (node (node (lf 84122774184073) (lf 3162371) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 131954281152576) (lf 106114751783081) (lf 106114751783081)) (lf 119860593524939) (lf 811043)) (node (node (lf 6375858207) (lf 3326251) (lf 6375858207) (lf 6375858207)) (lf 136901614280857) (lf 5704933395) (lf 132506789404901)) (node (node (lf 99517413499043) (lf 3277149) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 1794139) (lf 7584210991))) (node (node (node (lf 14161240211) (lf 1711436585126035516) (lf 14161240211) (lf 14161240211)) (node (lf 7315365933) (lf 125355600674856) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 140202833862875)) (node (node (lf 10404224882845128286226) (lf 3211529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 13134568226422339960868)) (node (node (lf 53328528777241) (lf 3522875) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455803985946) (lf 1744981) (lf 16712081641)) (node (node (lf 1324114368627269666) (lf 3408231) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691405487) (lf 120410684874907) (lf 140203907735727))) (node (node (node (lf 117108525670547) (lf 17114718431) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (lf 15503843527) (lf 9371954918370892693662)) (node (node (lf 2214830107) (lf 3178773) (lf 2214830107) (lf 2214830107)) (node (lf 11363446580124630417428) (lf 138553498501216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 61029942616163)) (node (node (lf 1008911880453062808) (lf 3162439) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 1548349) (lf 120960574963860) (lf 1941613)) (node (node (lf 89464347826477860678582308) (lf 3506545) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738222010401) (lf 53332555767885) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 548883) (lf 16175194289) (lf 548883) (lf 548883)) (node (lf 101716168335525) (lf 3473779) (lf 101716168335525) (lf 101716168335525)) (lf 11806208974138999439392) (lf 68725718556749)) (node (node (lf 117110136348821) (lf 1148553160883421374) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 1736788) (lf 4228243495) (lf 4228243495)) (lf 1035945575865442498) (lf 53332690018385)) (node (node (lf 4093911069) (lf 3227927) (lf 4093911069) (lf 4093911069)) (node (lf 103915996995733) (lf 138553766936676) (lf 103915996995733) (lf 103915996995733)) (lf 14966989007) (lf 13208364209366475784230)) (node (node (lf 2886000675) (lf 3195211) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 52232775721031) (lf 7315693645))) (node (node (node (lf 1679517) (lf 1859763) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123400) (lf 3441023) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033746499) (lf 139103322218653)) (node (node (lf 117657945956498) (lf 16980385985) (lf 117657945956498) (lf 117657945956498)) (node (lf 62125695688745) (lf 126456320278586) (lf 62125695688745) (lf 62125695688745)) (lf 127557309071496) (lf 15101206689)) (node (node (lf 8117414157133615939732) (lf 3309861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119913) (lf 15101206735) (lf 62129454243941)) (node (node (lf 55528088969251) (lf 3359063) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 53332287348821) (lf 139104127590605))) (node (node (node (lf 3422740499) (lf 16712130793) (lf 3422740499) (lf 3422740499)) (node (lf 102266125508770) (lf 136349643374616) (lf 102266125508770) (lf 102266125508770)) (lf 55530505150531) (lf 53332690001951)) (node (node (lf 101715631349897) (lf 3260675) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607913) (lf 119860995244116) (lf 132504104607913) (lf 132504104607913)) (lf 6241755211) (lf 15504007331)) (node (node (lf 10671579287) (lf 3326257) (lf 10671579287) (lf 10671579287)) (lf 864792845361676440) (lf 6107586579) (lf 16175145191)) (node (node (lf 125906229469349) (lf 3408225) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 12765570287955625000986) (lf 69826572574767))) (node (node (node (lf 46732801122323) (lf 2089087) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 1026937276964839618) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3244301) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550824099) (lf 123159932829786) (lf 12550824099) (lf 12550824099)) (lf 15906480325) (lf 125909316706469)) (node (node (lf 106113677910169) (lf 3375425) (lf 106113677910169) (lf 106113677910169)) (lf 103916399648923) (lf 51133264076869) (lf 7315677259)) (node (node (lf 95668787273890) (lf 3359083) (lf 95668787273890) (lf 95668787273890)) (lf 140200551866543) (lf 990912328639266970) (lf 1080995317645164718)))) (node (node (node (node (lf 1597603) (lf 16175145137) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 3187075) (lf 101716168335497) (lf 101716168335497)) (lf 12953575609) (lf 123709890977997)) (node (node (lf 954862087519248530) (lf 17114833089) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702695) (lf 1867876) (lf 11879702695) (lf 11879702695)) (lf 15638077639) (lf 53332555800609)) (node (node (lf 6241624093) (lf 3424537) (lf 6241624093) (lf 6241624093)) (node (lf 101716973625493) (lf 138553901154406) (lf 101716973625493) (lf 101716973625493)) (lf 16040714443) (lf 131407277777063)) (node (node (lf 11208532131) (lf 3457357) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 12617996333166656897046) (lf 68727060930661))) (node (node (node (lf 647215) (lf 16712130791) (lf 647215) (lf 647215)) (node (lf 32438613270563) (lf 92369177608216) (lf 32438613270563) (lf 32438613270563)) (lf 13356277955) (lf 8265136760400524181660)) (node (node (lf 18143619768341) (lf 16175079617) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 139650460008506) (lf 62126769446957) (lf 62126769446957)) (lf 6107553867) (lf 827491)) (node (node (lf 4228128799) (lf 3227943) (lf 4228128799) (lf 4228128799)) (lf 66524816023577) (lf 16174948557) (lf 62129454243881)) (node (node (lf 55528894308389) (lf 3490135) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021037) (lf 53332287348761) (lf 1080994217999302828))) (node (node (node (lf 10403094675) (lf 136905708339384) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 1376296) (lf 3020251173) (lf 3020251173)) (lf 1459221259950268482) (lf 69825364451407)) (node (node (lf 828746454143238280) (lf 3416479) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1080969475564880040) (lf 131955623329876) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 6241755205) (lf 59930162520101)) (node (node (lf 14966579351) (lf 3391797) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 14295916691) (lf 15638257833)) (node (node (lf 1026919682362613922) (lf 3539297) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244511) (lf 122610379350171) (lf 8523735087))) (node (node (node (lf 46732801187861) (lf 210015244501054) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 116560312827956) (lf 12684992677) (lf 12684992677)) (lf 1468220762757849154) (lf 122610245099679)) (node (node (lf 120409073901723) (lf 3162383) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638579237) (lf 136354072559706) (lf 31339638579237) (lf 31339638579237)) (lf 5436465223) (lf 130307497435301)) (node (node (lf 123705863938201) (lf 3522881) (lf 123705863938201) (lf 123705863938201)) (lf 105015911211163) (lf 12544200348022960848916) (lf 6644391979)) (node (node (lf 1384489) (lf 3539307) (lf 1384489) (lf 1384489)) (lf 1144019871287689374) (lf 68725987057755) (lf 62129856716849)))) (node (node (node (node (lf 17717067785) (lf 811091) (lf 17717067785) (lf 17717067785)) (node (lf 128105521160357) (lf 3416479) (lf 128105521160357) (lf 128105521160357)) (lf 12953559225) (lf 139103053766869)) (node (node (lf 47830836387863) (lf 17114734817) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 2064508) (lf 12819226795) (lf 12819226795)) (lf 14027366537) (lf 12986944728738600452128)) (node (node (lf 12684861595) (lf 3244315) (lf 12684861595) (lf 12684861595)) (node (lf 828761849185206420) (lf 139654083887216) (lf 828761849185206420) (lf 828761849185206420)) (lf 8781650092566125297862) (lf 131407143297191)) (node (node (lf 11476983971) (lf 3244369) (lf 11476983971) (lf 11476983971)) (lf 68723839311917) (lf 122609976533143) (lf 68727060930605))) (node (node (node (lf 1695919) (lf 16577781975) (lf 1695919) (lf 1695919)) (node (lf 3959775267) (lf 105563317338136) (lf 3959775267) (lf 3959775267)) (lf 13624729795) (lf 9298167940976408625308)) (node (node (lf 84628054252200188107210772) (lf 1144052859925168320) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 97318524526761) (lf 123158187999296) (lf 97318524526761) (lf 97318524526761)) (lf 120410282221763) (lf 6913024067)) (node (node (lf 6375596059) (lf 3195179) (lf 6375596059) (lf 6375596059)) (lf 136902151184565) (lf 5839167571) (lf 66527500738601)) (node (node (lf 95119098552483) (lf 3359067) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472885) (lf 66526426865689) (lf 1957999))) (node (node (node (lf 12013723795) (lf 208915598639164) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 117659019165736) (lf 7315267629) (lf 7315267629)) (lf 15369543875) (lf 105784551419033653416149022)) (node (node (lf 50031738724379) (lf 3547567) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 14027432139) (lf 13134568226422340206628)) (node (node (lf 35736342749209) (lf 3522869) (lf 35736342749209) (lf 35736342749209)) (lf 34638576115755) (lf 14698569923) (lf 16712016101)) (node (node (lf 56627600613411) (lf 3457381) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 122610245066955) (lf 132507192058063))) (node (node (node (lf 99516071190675) (lf 17114783983) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 125356405981236) (lf 1433647) (lf 1433647)) (lf 14430036163) (lf 140202699579551)) (node (node (lf 981886983952629915) (lf 3293455) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 29140480991253) (lf 126458870415456) (lf 29140480991253) (lf 29140480991253)) (lf 6375989323) (lf 1062975421309026468)) (node (node (lf 1008894837821505688) (lf 3227973) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 855787295844155546) (lf 117112149942421) (lf 1630363545496010794)) (node (node (lf 31339370061861) (lf 3441009) (lf 31339370061861) (lf 31339370061861)) (lf 35738356260921) (lf 51133398294557) (lf 13577312605488510992432)))) (node (node (node (node (lf 630813) (lf 2023651) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 3539325) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 123709890928845)) (node (node (lf 118207768879251) (lf 16980582625) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 117660227125306) (lf 16040583343) (lf 16040583343)) (lf 114362498449544) (lf 15101321425)) (node (node (lf 14832378013) (lf 3211553) (lf 14832378013) (lf 14832378013)) (lf 35737953542185) (lf 1513262256791076940) (lf 9076843046387410583718)) (node (node (lf 15235113123) (lf 3424597) (lf 15235113123) (lf 15235113123)) (lf 95507501207548606221221916) (lf 1108007568553951382) (lf 132507057823949))) (node (node (node (lf 1812111379) (lf 8121024600) (lf 1812111379) (lf 1812111379)) (node (lf 102815948431523) (lf 123155503644696) (lf 102815948431523) (lf 102815948431523)) (lf 15235375299) (lf 69825498701915)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 136352327729216) (lf 132503030849705) (lf 132503030849705)) (lf 119860593516738) (lf 15504023779)) (node (node (lf 10805829787) (lf 3522861) (lf 10805829787) (lf 10805829787)) (lf 106115288604825) (lf 6107619411) (lf 136904835916005)) (node (node (lf 125905692565667) (lf 3342685) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 52233044189259) (lf 69826572574823))) (node (node (node (lf 7748434236364146507923) (lf 16980484317) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238059478307651620) (lf 126455112319016) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14295867589) (lf 123710025195679)) (node (node (lf 10404368998033204142098) (lf 3227913) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11289668610479358230546) (lf 131955757547606) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 14027432133) (lf 130307766132963)) (node (node (lf 53330676293661) (lf 3277117) (lf 53330676293661) (lf 53330676293661)) (lf 11584825526706189451290) (lf 51133264076883) (lf 136905372803241)) (node (node (lf 96218610196643) (lf 3424615) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405471) (lf 999920078253867210) (lf 140203773452495))) (node (node (node (lf 117110136283283) (lf 17114718399) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 138550545711156) (lf 7449485359) (lf 7449485359)) (lf 15503909063) (lf 9371950412022486253726)) (node (node (lf 1946378261) (lf 3195157) (lf 1946378261) (lf 1946378261)) (node (lf 11363464594523139899412) (lf 139653010145376) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 61029942616135)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (lf 35738222026805) (lf 117112082825364) (lf 7584194661)) (node (node (lf 89464347790445215167578120) (lf 3539313) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238779568176) (lf 68725987057749) (lf 16175194349))))) (node (node (node (node (node (lf 141841429446674) (lf 16175177961) (lf 141841429446674) (lf 141841429446674)) (node (lf 92919941079177) (lf 3506547) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421881) (lf 68725718556701)) (node (node (lf 810733705035423890) (lf 17114833145) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468967) (lf 1753174) (lf 7449468967) (lf 7449468967)) (lf 14027382981) (lf 53332690018337)) (node (node (lf 6241394717) (lf 3277079) (lf 6241394717) (lf 6241394717)) (node (lf 99517816152213) (lf 139653278580836) (lf 99517816152213) (lf 99517816152213)) (lf 16040730831) (lf 128108608643239)) (node (node (lf 3422871587) (lf 3244363) (lf 3422871587) (lf 3422871587)) (lf 33539064504349) (lf 52232641470535) (lf 7315693613))) (node (node (node (lf 1679533) (lf 1728691) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034107016) (lf 3473791) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 139103053717709)) (node (node (lf 117658348617879) (lf 16712081633) (lf 117658348617879) (lf 117658348617879)) (node (lf 62126769446959) (lf 131953878499386) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 1013431976714698912)) (node (node (lf 1302559) (lf 3326245) (lf 1302559) (lf 1302559)) (lf 66524279119897) (lf 16174948559) (lf 66527500755045)) (node (node (lf 55528894275619) (lf 3408215) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 66526426882133) (lf 139104127590573))) (node (node (node (lf 3422773267) (lf 16712130745) (lf 3422773267) (lf 3422773267)) (node (lf 102266259726498) (lf 138548666662936) (lf 102266259726498) (lf 102266259726498)) (lf 55531042021443) (lf 69825498701903)) (node (node (lf 6789122479188201341064) (lf 3293443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 864788446912544936) (lf 123159530176596) (lf 864788446912544936) (lf 864788446912544936)) (lf 7315497035) (lf 1035953273856082082)) (node (node (lf 12819095707) (lf 3227955) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764072) (lf 14430150867) (lf 132506789404841)) (node (node (lf 125906229502117) (lf 3440993) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808193998979228) (lf 12765570287405265141786) (lf 8523735143))) (node (node (node (lf 29139004497941) (lf 69826438225983) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 1474612) (lf 11879686309) (lf 11879686309)) (lf 1630279) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3260685) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550824083) (lf 125358956118106) (lf 12550824083) (lf 12550824083)) (lf 15906611405) (lf 130307766132933)) (node (node (lf 123705863954585) (lf 3408193) (lf 123705863954585) (lf 123705863954585)) (lf 103916399583387) (lf 12544200349672429731908) (lf 7315677227)) (node (node (lf 126455112851618) (lf 3391851) (lf 126455112851618) (lf 126455112851618)) (lf 140200551866527) (lf 999919527894007962) (lf 1144046262788145326)))) (node (node (node (node (lf 13020446866) (lf 132506789224625) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160359) (lf 3219847) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 139103322218715)) (node (node (lf 954862087519273109) (lf 17114800369) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12819243183) (lf 1884262) (lf 12819243183) (lf 12819243183)) (lf 14027382921) (lf 53332555735073)) (node (node (lf 85837127663781805736280084) (lf 3490073) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103915996881045) (lf 139653412798566) (lf 103915996881045) (lf 103915996881045)) (lf 14966972615) (lf 135805324288167)) (node (node (lf 11476967587) (lf 3490127) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 12617969311018801217558) (lf 62129722662989))) (node (node (node (lf 148439304618014) (lf 16712130775) (lf 148439304618014) (lf 148439304618014)) (node (lf 3959791659) (lf 98966247473176) (lf 3959791659) (lf 3959791659)) (lf 13624713411) (lf 9298167940976811344028)) (node (node (lf 31338296188951) (lf 1144052860462170336) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 116561118134336) (lf 62126769446953) (lf 62126769446953)) (lf 6107521091) (lf 6778806339)) (node (node (lf 6375612447) (lf 3309863) (lf 6375612447) (lf 6375612447)) (lf 66524279021593) (lf 16175079633) (lf 66527500754985)) (node (node (lf 55528894341157) (lf 3178841) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021021) (lf 66526426882073) (lf 1135039063399170220))) (node (node (node (lf 12013707411) (lf 2072701) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 102265856147496) (lf 4094009387) (lf 4094009387)) (lf 1459221260487139394) (lf 69825364451359)) (node (node (lf 828750302635278472) (lf 3449251) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1080969475564863656) (lf 136353669906516) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 7315497029) (lf 59930430971973)) (node (node (lf 14966841503) (lf 3424565) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 14698602707) (lf 136905372803301)) (node (node (lf 1026919682631049378) (lf 3375461) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956091) (lf 121510733439179) (lf 69826438291535))) (node (node (node (lf 10182836931263069331474) (lf 1720444884026638398) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218149) (lf 117659824472116) (lf 15906218149) (lf 15906218149)) (lf 1468229558850871362) (lf 140202699612367)) (node (node (lf 120409073868947) (lf 3211535) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638579221) (lf 138553095848026) (lf 31339638579221) (lf 31339638579221)) (lf 6376005711) (lf 1062977070778040516)) (node (node (lf 123708011454621) (lf 3547567) (lf 123708011454621) (lf 123708011454621)) (lf 7010609527555859234970) (lf 12544200349672429617172) (lf 1630363545496207434)) (node (node (lf 26940786663461) (lf 3285391) (lf 26940786663461) (lf 26940786663461)) (lf 1144019871287591070) (lf 53332555816989) (lf 62129722499121)))) (node (node (node (node (lf 11342651529) (lf 811059) (lf 11342651529) (lf 11342651529)) (node (lf 128104447385737) (lf 3441021) (lf 128104447385737) (lf 128104447385737)) (lf 12953559217) (lf 121510733455517)) (node (node (lf 1252017190694215698) (lf 17114734785) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 16040452267) (lf 2080894) (lf 16040452267) (lf 16040452267)) (lf 15637979273) (lf 12986944728738332016672)) (node (node (lf 14832345243) (lf 3277083) (lf 14832345243) (lf 14832345243)) (node (lf 846776247694688404) (lf 138555109113976) (lf 846776247694688404) (lf 846776247694688404)) (lf 1712209) (lf 9076870068535266394310)) (node (node (lf 12013854883) (lf 3342673) (lf 12013854883) (lf 12013854883)) (lf 68723839311901) (lf 135804653068439) (lf 68726792429645))) (node (node (node (lf 13825851550) (lf 1144050661371723990) (lf 13825851550) (lf 13825851550)) (node (lf 10994520702001000833058) (lf 116558433779736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 1826911)) (node (node (lf 84628054252200188107194376) (lf 1144050660901912768) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783085) (lf 125357211287616) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 6913024035)) (node (node (lf 4228112407) (lf 3244331) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 6107603027) (lf 66528037642281)) (node (node (lf 99517145063587) (lf 3391835) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472877) (lf 66526963769369) (lf 7584211047))) (node (node (node (lf 14161207443) (lf 1711436585126035516) (lf 14161207443) (lf 14161207443)) (node (lf 4094009381) (lf 119858042454056) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 123710025195735)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 123159664394326) (lf 3557187603) (lf 3557187603)) (lf 13758980293) (lf 13134550210374361710628)) (node (node (lf 53330676293663) (lf 3359035) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455804051498) (lf 14698569875) (lf 136904835899561)) (node (node (lf 56628003282983) (lf 3506533) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705567) (lf 122610245066907) (lf 132507192058031))) (node (node (node (lf 117108257235091) (lf 17114783967) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 126455917625396) (lf 3288719403) (lf 3288719403)) (lf 15503777987) (lf 8265145767599913156766)) (node (node (lf 981886983818403986) (lf 3326223) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11363464596172608782372) (lf 131956428636256) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 1062977070777794724)) (node (node (lf 1008911880453079196) (lf 3293509) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 846779546229620890) (lf 121510330671253) (lf 1630362445313294378)) (node (node (lf 57727649128485) (lf 3457393) (lf 57727649128485) (lf 57727649128485)) (lf 35738356228129) (lf 68725718605901) (lf 13577312605488510795824)))) (node (node (node (node (lf 630829) (lf 2023635) (lf 630829) (lf 630829)) (node (lf 8560118009301034123428) (lf 3359103) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 139103322218709)) (node (node (lf 118208171548823) (lf 16980582593) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 119859250413626) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044949476048404616) (lf 15101321377)) (node (node (lf 12684861589) (lf 3277089) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 1513271052884099148) (lf 9076870068535266164902)) (node (node (lf 8338730055520019054755) (lf 3473749) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187765) (lf 1108003719927611542) (lf 132507057823917))) (node (node (node (lf 3422724115) (lf 8121024568) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 8338874188302428700867) (lf 53332690034719)) (node (node (lf 101715094462601) (lf 3195139) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751766697) (lf 138551351017536) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 15369789635)) (node (node (lf 10805829783) (lf 3178801) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 5839151171) (lf 15638257893)) (node (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (lf 7084401006900703232156) (lf 51133398278171) (lf 62129856897103))) (node (node (node (lf 1220629) (lf 16980484285) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 131952670539816) (lf 11879686315) (lf 11879686315)) (lf 15369609413) (lf 123710025162959)) (node (node (lf 102815008792731) (lf 3326217) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550840499) (lf 136353804124246) (lf 12550840499) (lf 12550840499)) (lf 14832771277) (lf 128108474425541)) (node (node (lf 53330676293657) (lf 3277119) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559987) (lf 48933972369429) (lf 16175145129)) (node (node (lf 127004935774371) (lf 3457383) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 8191345281055680184474) (lf 140203773452463))) (node (node (node (lf 99516339658901) (lf 17114587327) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 139650057355316) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 1843297)) (node (node (lf 4093878299) (lf 3227925) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608667668) (lf 126459138850916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100949364644900102929465414) (lf 13208364209916567371846)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 990909030104334484) (lf 8389533805)) (node (node (lf 89464347826477860678582280) (lf 3359091) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238779568160) (lf 53332555767837) (lf 132507192107217))))) (node (node (node (node (node (lf 1335443) (lf 16175177937) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 3252619) (lf 128104447402149) (lf 128104447402149)) (lf 12953575613) (lf 105180088500219139439820828)) (node (node (lf 954848893111279762) (lf 17114833137) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449600047) (lf 1785946) (lf 7449600047) (lf 7449600047)) (lf 15637995717) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3326231) (lf 4093878293) (lf 4093878293)) (node (lf 103916265447589) (lf 131956831289446) (lf 103916265447589) (lf 103916265447589)) (lf 13893198023) (lf 135805726957799)) (node (node (lf 3422904355) (lf 3293515) (lf 3422904355) (lf 3422904355)) (lf 68723570860085) (lf 12617996333166656897094) (lf 8389501005))) (node (node (node (lf 13691617436) (lf 135255098540210) (lf 13691617436) (lf 13691617436)) (node (lf 1400875) (lf 3506559) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 139103053717661)) (node (node (lf 117658348609682) (lf 16712081601) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737416605737) (lf 136351925076026) (lf 35737416605737) (lf 35737416605737)) (lf 5167996995) (lf 1859683)) (node (node (lf 2214846491) (lf 3162407) (lf 2214846491) (lf 2214846491)) (lf 35737953443865) (lf 132506252353743) (lf 57731273498665)) (node (node (lf 29140078370853) (lf 3424599) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 48934106603545) (lf 1135039063399366860))) (node (node (node (lf 82814444134824463330082835) (lf 136905775456441) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 69825498701855)) (node (node (lf 720660063086346376) (lf 3326211) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1080961229026328744) (lf 125358553464916) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5436448837) (lf 1876069)) (node (node (lf 14966579355) (lf 3309875) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764056) (lf 14698586323) (lf 16712016103)) (node (node (lf 810742502202319010) (lf 3490145) (lf 810742502202319010) (lf 810742502202319010)) (lf 1564735) (lf 122610379350227) (lf 7449927759))) (node (node (node (lf 46731190542357) (lf 210015244632158) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 102266661453876) (lf 12685025453) (lf 12685025453)) (lf 56630687883331) (lf 122610245099727)) (node (node (lf 102815008776339) (lf 3293453) (lf 102815008776339) (lf 102815008776339)) (node (lf 837768498751226002) (lf 126458467762266) (lf 837768498751226002) (lf 837768498751226002)) (lf 8707854109071898132676) (lf 130307766132901)) (node (node (lf 123708011454623) (lf 3440961) (lf 123708011454623) (lf 123708011454623)) (lf 105015911276715) (lf 12544200349672429731860) (lf 7449894987)) (node (node (lf 126455515512999) (lf 3441003) (lf 126455515512999) (lf 126455515512999)) (lf 864796144299262110) (lf 1810525) (lf 1974385)))) (node (node (node (node (lf 1122313) (lf 16174948529) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 3375485) (lf 128104984289445) (lf 128104984289445)) (lf 12953575601) (lf 123709890977949)) (node (node (lf 1237015) (lf 17114800353) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 1966192) (lf 16040468655) (lf 16040468655)) (lf 15637995657) (lf 12986944728738600517712)) (node (node (lf 10805813403) (lf 3162395) (lf 10805813403) (lf 10805813403)) (node (lf 846777897163571364) (lf 136355548954736) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714439) (lf 128108608413863)) (node (node (lf 12013838499) (lf 3178833) (lf 12013838499) (lf 12013838499)) (lf 35738221977629) (lf 12617996332616565440534) (lf 62129722662957))) (node (node (node (lf 1433759) (lf 17114783975) (lf 1433759) (lf 1433759)) (node (lf 32438747488291) (lf 1245208) (lf 32438747488291) (lf 32438747488291)) (lf 14161584323) (lf 9298167940976811278492)) (node (node (lf 31338296188949) (lf 1144052860462170304) (lf 31338296188949) (lf 31338296188949)) (node (lf 11215908654132681343016) (lf 117660629778496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 2080595991) (lf 3424553) (lf 2080595991) (lf 2080595991)) (lf 106115288703145) (lf 1080987069898670284) (lf 66528037642341)) (node (node (lf 10773132750418941878306) (lf 3227993) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138605) (lf 66526963769429) (lf 1135037413527748780))) (node (node (node (lf 14161191059) (lf 208915598770268) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 105564391079976) (lf 7315234859) (lf 7315234859)) (lf 13758931139) (lf 69825364418639)) (node (node (lf 828750302635262088) (lf 3482023) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (lf 7315628109) (lf 59930430971941)) (node (node (lf 8191210140627843104918) (lf 3473717) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 14430134467) (lf 16175145189)) (node (node (lf 1026919682631073957) (lf 3391845) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 69823350956079) (lf 121510733439131) (lf 69826438291503))) (node (node (node (lf 10182981046451145187346) (lf 1720444884026638398) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906349229) (lf 119858847760436) (lf 15906349229) (lf 15906349229)) (lf 1468229559387742274) (lf 140202699612319)) (node (node (lf 837756402579759250) (lf 3244303) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661834789) (lf 139652607492186) (lf 33538661834789) (lf 33538661834789)) (lf 7449747535) (lf 1062977070778040484)) (node (node (lf 123708011454617) (lf 3178821) (lf 123708011454617) (lf 123708011454617)) (lf 855787295844221098) (lf 121510330785989) (lf 1630363545496207402)) (node (node (lf 31338833174565) (lf 3375473) (lf 31338833174565) (lf 31338833174565)) (lf 1144019321196232862) (lf 51133398294605) (lf 62129454063665)))) (node (node (node (node (lf 11275534473) (lf 679987) (lf 11275534473) (lf 11275534473)) (node (lf 128105521225897) (lf 3473789) (lf 128105521225897) (lf 128105521225897)) (lf 12953559201) (lf 139103053766861)) (node (node (lf 10256777031044749778962) (lf 17114603713) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (lf 15638077577) (lf 12986944727638820388896)) (node (node (lf 10805813397) (lf 3490077) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163456660) (lf 139654620758136) (lf 846777897163456660) (lf 846777897163456660)) (lf 62128917192783) (lf 9076870068535266394278)) (node (node (lf 15235080355) (lf 3375445) (lf 15235080355) (lf 15235080355)) (lf 68723570810925) (lf 1108007568553951430) (lf 68726792429613))) (node (node (node (lf 1204243) (lf 2039929) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 117657945423896) (lf 96218878664867) (lf 96218878664867)) (lf 15235342531) (lf 53332690034775)) (node (node (lf 88520954929301) (lf 1135043461647171776) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 126456722931776) (lf 132503030849709) (lf 132503030849709)) (lf 113263389532354) (lf 811075)) (node (node (lf 6375596055) (lf 3309867) (lf 6375596055) (lf 6375596055)) (lf 136901614280873) (lf 5704933443) (lf 13282196226605860044840)) (node (node (lf 125905424130211) (lf 3490139) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472861) (lf 12691792317210438565912) (lf 8523751535))) (node (node (node (lf 12013756563) (lf 1711436585126035516) (lf 12013756563) (lf 12013756563)) (node (lf 7315234853) (lf 123156577386536) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 123710025195727)) (node (node (lf 50031738707987) (lf 3178761) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 13134568224772871192612)) (node (node (lf 35736342732825) (lf 3391803) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051482) (lf 8043744303020015894674) (lf 15638241449)) (node (node (lf 1324083581899038754) (lf 3359079) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11732417495893935505438) (lf 122610245001371) (lf 140203907735759))) (node (node (node (lf 99516339626131) (lf 17114783935) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (lf 14430101703) (lf 9371954918371161129118)) (node (node (lf 1286173) (lf 3490067) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782356) (lf 136354475212896) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 1892455)) (node (node (lf 1008911880453079192) (lf 3342661) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 855786745484361882) (lf 120960574963908) (lf 1630363544824922154)) (node (node (lf 57728185999397) (lf 3482023) (lf 57728185999397) (lf 57728185999397)) (lf 35738222010417) (lf 68725718605853) (lf 13577312605488242360368)))) (node (node (node (node (lf 147339658756124) (lf 2023603) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560081976655523119240) (lf 3383707) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 118208171532435) (lf 16980517089) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 123157785346106) (lf 1450033) (lf 1450033)) (lf 127556637982856) (lf 15101305041)) (node (node (lf 14832345237) (lf 3178789) (lf 14832345237) (lf 14832345237)) (lf 66524816023605) (lf 14027448525) (lf 9076870067985174806694)) (node (node (lf 1351717) (lf 3490133) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 1108007568553853078) (lf 139104396091597))) (node (node (node (lf 5570207763) (lf 8120893496) (lf 5570207763) (lf 5570207763)) (node (lf 95669055742114) (lf 126454038577176) (lf 95669055742114) (lf 95669055742114)) (lf 1613893) (lf 53332690001999)) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (node (lf 132503030833321) (lf 139650862661696) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 15369789603)) (node (node (lf 12819112095) (lf 3211569) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 5839151123) (lf 128108608659625)) (node (node (lf 99517413531813) (lf 3342687) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 52232909905995) (lf 62129856897071))) (node (node (node (lf 29138736029715) (lf 16980353213) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 15369674949) (lf 140202833862871)) (node (node (lf 120407194837147) (lf 3178765) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170915) (lf 138552827412566) (lf 12148170915) (lf 12148170915)) (lf 15906513101) (lf 128108474425509)) (node (node (lf 10625612834976808796184) (lf 3309887) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 105016045559979) (lf 51132995624981) (lf 16712016041)) (node (node (lf 127005338443943) (lf 3506535) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 999920078253867162) (lf 1144046262788341966))) (node (node (node (lf 117108525703317) (lf 140204310388927) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 1523770) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 53332690051161)) (node (node (lf 6241361947) (lf 3277077) (lf 6241361947) (lf 6241361947)) (node (lf 101716973740181) (lf 131956697071716) (lf 101716973740181) (lf 101716973740181)) (lf 14027448523) (lf 13208364209916567371814)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 120960574849172) (lf 7584194605)) (node (node (lf 89464347826477860678565896) (lf 3391859) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208975238779502624) (lf 68725987057741) (lf 16175194345))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16cc6794cf986f60d5a4fec8d513fa206267bc00700121b12641c9a5142627fa4cccc83133133d621f849a99e70cac41f4cf186f2214a5bccb7919c5268e4d188d513821a42677c15d0d2133b6232849a99d70ab43f94ce98a661592673c191104d33962aa80ee98a31aac3bd87b718a21b4a671c5330acd338625b85e499bf0f345f64bcd90622f3266ec6c5104d25ae51483fd11a7234c4b54cdb8f8a1bf266cc7b719af19044334cd58a6617ec2b38c3710ad334e4668cbe83db07b43f948cd919a2742668c7251075333e390883a999b1f1437f4ccb8e6620ea664c53d1171331e3c08856998b17ec4274cc38ef22182660c6ab0f06111c3684cbf8f02214265ec465093932ee355877b0e5e1b425bac005125222f650688bc96d7057420148bf917e11145ba493996d600b2464c939095e23244c44cb98eee1dbc26284ae996f019417b4c0380d2300a65ac1d10dfd32ce18f82d106f60bd246fc8df003d32c62998caf80d2159a5f1c325107d22ee5f186d0917322ec45c4cad8f02213a655c39110a532a603482f6994f08b411985c30b82034c06b84ad09522d82436c3cd10d926065058980878310b426a8462877f0f0401083be994b151c2ef4ca38c4e1e7a1dbc05301410ed61db83b49943137c26d86ec993f078438d4c9d8a9a15143184c9b8faa32660f0871698f7120463d4c979066002c23f8715192b1c6c3ea81e2992713842314c918d761bc25b8c61916e1323e19d816f0199323623c8714991720842bd4b9f8faa2e7a644c7430e2d321e18f883e990b09b40134c839196270c3484c81836a31fe0ed822098fb11e463dc7d30e2931e63bc86ec98ef00540664c75802a032a438c9cd0f76235450e887098e7213c638cbd1141d31be376885b0aed31b63bc87f498d71d4c4254c6987222f2a633cc2f18cb2f142c349a79412269a5bccb790b0d318e50f89a298c32ed44e6495d805a0f5c47889ed12b9317e0e187510ddd31763be885098b703b402d4c2389da308a62cc47b0b41315e16e839d061d315619782c3083526fe4df88f5805a232447a4c53870e0d5a628cc4110cd313e46a8a1d189b1edc4334c4b81da1792610c54d184131264cc8a131385311e0768376988b1e6c0134c438f9a219a497ca09125d31065e889cc987f1d7c4254c3d85fa30ee61c88528f43117c376479f8f3e1e8261cc8cd129930de466899a986b1eec35486fc8e031aa43804c338d621bfa618c6a90f761c8c37f4c2f8c8221aa616c47b0e2930ae5e889c0985318ec3484c27852e00d25b9cb73143930964a58964984713bc433494b9426252a610c6550b35273e50989ce8f431e84013490d9392243260fc82d175d1c0e3e28702983b186c60dc45b0aed306649e890f9416243a60bc14d07d9305623d859c98271f244344c11805a036c4768911941a2442607c78b0e462eca606c64118171f1443344f98b0e13e44334c0991aa28744354c0787520dc2602c461004d300e299856898030e044294bff88aa15da5fec7a5004d2fae4188bea97f711cc2ce4bf98a0e12da5fbca1314212fd62f588cb1422214a5f9c75f17b52fc61ee8b5897df1d7c5ec4bed8c7621aa5f5c5450cbe166a5f4c66b0b412f962a38be497cf0dec1aa4be58c12177a4a9c8d312a50ed61da802691a323444cf4be38ad2274e4e989f713392f864cf8bdf939225425eeca1313312f6e416884a97b30cdc4254bd78daa2f56467894e97a7235450e8bbe97a3287c50e4bcf90460c3a5e6c6690b412f2e2f588529257281c4954bc986aa255646a8954978f11ec5dd4bc5934e2f0e5048a22978311ec38d497d940e25f25dfc7c510d12ef623286fc977715142ce4bb9906611ec3a3871b104216725dbc2d1070e0bd25daca1f13ad2ece35486d297630ebc0134baf8a8a166a5d6c27504692eae20f84c1095e112c5d4c981141625ba5d3c6f10dde138c3ce8026972b143c5ca4ba58fba143c01a4ba38d561dec3b74ba183ba1d2438d4b9f8fa600d25cec82b104d2e6e35587810ed92e66355878116aa1db45cbca0f13c7287c4f14b95853600d25c9c6ab0eed2e4626c8263004d2e3e11e8376971b1ed45794b8b904a0d8c2ef4b8984720dca5c3c6bf104d2e1651d806914e127764fb89dc969b2d340024b8380ba159a5c0c83107ca19cc4414b7f82420dc25bec371029a177a5bdc0ed0bbd233e46789d296f32dcc4d14b7790e6209a5bac8bd00092dce46a899696bf00140d68b5e96e3185c0134b6f85c62db6172800c96d723b45b4c01f16cf22fc4704b658f6a1bfa5b1c8bb00c622e645c800496c300145afc01f1172282c46f4b5d8e5e1b4a5adc8eb1416263a5acc2dd073a0dc25abc78b16ab0e444284b5388f6165a5a8c471169f12d421e4b4d805a22f450688ec969723b40164b49909e23364668a14968f077438d4b458e5220f25a1c72f10792d0622f86f0967f06d41894b3d810215ea59dcb1b107d2ce65468b378e5220ea59ac1c30de12cce53a872914ed2cbe5978b2096630c7c5404b2f9646070c596ca8116570ca45254b2995921ca45654b2796362c9622f857696470c641878b2195020c7c5324b1f963e2c045848723161d2c7e58f8afd0e522bfa58fc7250e5e2c1a58ecad70b522bc258dcb1b163a2b042d48ac4963b16bc2d28ad496372b3456e85a315ed) (q (ReplayFast.packedGroup 6 0x282657b8add0b56290a503ca7114da16a453c4a05870e1e2c5008a03987221424dbc18d136d28060d58bb693ff1c8c52d49f780f627b6189831104d607224e4c2d1063606ac17a49bd82ba0c9c20149b784be071a4dac1a9176526ce3938d8c935f1b0464b498d8b4633524c5c7231869261e4158ba092c30a24710401f92c2007a002c9610009250e4b08942924b2584492490792c2241a46ec96111b924064b08900805b26f401648c5937a23124c1c9bd130d23964f688e4918f27b446348c393da230a16dca0705b5230650388c092db281c4d74921940e2482481ca07120523f650388fc91b7281c46d4959941a260a499ca0d126523ee50688fa9263282c49849279416249a479ca0911e5255e50989fe928f284c4da49459426255a49dca1f1365096e4b6825a922f25b44ac44fd939213f2086c9c90219011e4e4804691ef27244db44d193ee134240cca05103123ce500881891e3280c40c44fd931a13f2268c98b09a10b6e4a282da91d3251c16d425b9276096a086c9170219011e47b8046805b23cc01648e591e200b200fc8e9003d238e471801e918f239400f4005918e0012462c8c50009230e4618004918323040024e2d8e521c843968a5d0386117c37888210d7a1afc006807b0afa208c18a81210dea09bc27280269adf1c8c6b74d898d523622687c0571a1d359e2aa8d669a73155469c4b27906e2c9a381c6b10e0536ae39e8daa9c570d0463b4c0785ba301a686c7271a19326e3618c9a993f1b0c64f4e298b52321a5d0c6c31741389e3a98bda9bcf097c6f343eb905a0faa712c33318ad37361978dcc978f20cc5e34bad84922eb26c5c4d51b15388e3aa884a9c4309741644e1f82ba0c741fe4e1d824218cc70dc025078938665118d529c2f34b44344e15802a12824f4c9f713d1384e23d84989c23081424e4e03802a033a63dc83318f530b64198c2c929b28244a649e59066209a476ca1313c9238670287c9005a23b450688e11c061e243c3801e9c1f08e414e4e0d88ba1bd2705c14706e1382629d8ac091d723ac0164e0784c608fa702c6010732214a701c851109e0e641cb85ff003d3806323886a9bff01941cc82f69bfb042417b48e7803e26f44734dfb8c9214ec2c34df990261b426fbc82506e137d6073800c9be717ac5614df197ee26926dccdb90fe122f645e800492eb26f44ba4def8f8a2b425b3c2af003e2d9c49f4425884a11aa4b9ca0712e537b6017823e9bd726444b8ca0d12e137a602581110115379e0c681cc9bcb00540624de384be08fa68ac5151a2937860ca819306dd377e3d984650e2937762f5884e9bb71df46268dd998e221426ebc25f06dd37566268aca9ba714a43524b5b8a3a2d6c0164dd18ef61fca2ccc81d0b31373e22986ec9b9b070c62b4d6985ca35a26e5c4730b2d372633488829b8f0a7c0e8821a9b8b15344134dc188ca37026e1c13b021e05ca6e0c515093536fe3c588509a571e2c6dd49d79a56275a6dec53b158536ee3f98db990a236de5fb89f09b6b11743764c459446219a3d4c79d18891e9e3d380250f51343e02c8d0e92f3282c4bc4db38e6233aa6d8c8691b5f0f345404dad804600843d54dab8d762ebe23c871a87d705240a68bae87d30fac01783e8820728544e2860110a6040c3484da98ca221aa6d3c6270c4a009a310c6210c46009a6d2c2130422128a6d1c63f0d2a13ac2c34da1804600941de4d9f8b4633a26cec7251079366e189830f023a021a4ffc9ff103136660db86ee9b2f1d3437a4d9585a229fa6c9c5450af136360d58d8d1a1936460a485a09b1f00240058d648873177c2f08439096d23ae50588ea9b1b2f5417a4d8b885a12da6c4c6fd18c21b42641c8191906161a6c3c88307ba22da6c2c02d012a23c44f689049b070aac3fc4d8185a20bd24e9c56513a61b526bfc0ab19c52d2615687f893a31b445a489d09afb28544274d7b8e461b42185c30b0de135e64278c370ac9266e504899a9aef16ac6774d75941227424d5c9ab1392289c433490b9412242a6b9c1910d8935c64258759116535be3c58c351a5e213a6b6c07b062135ae02b80ee9ad301441b84d678012014467049a98b0e1bf44ee89a89acb0b9c413496993ea25a25e1c81910ce2f0c5004d638e4630d467f886a9ac318ec6264d5f99fe219a6aec7471095356e0ee87169ab315146abc83316a535565078a1d943e28746a9c7b710d127d64fb89f49aa31cf43764d4f9062165a6a6c5450b2d2f7e35d81c30e7e1bc24cfc99f17be0bda6a5c3cd10d135263bd8d449a8f001c00585569a8b1aac36948ef91de00b26a1c7390dd930ae615869094231a5c4e3c9c9138d232e4658a111a3d3506228857a9a7f2e5c3b74d3d847e0dca69dc475087934e600480ed19c134de418859a9a6b1df43f94d33870e214a698cc63138134be5da8a0e9a5b2874695ca1f13dd313e4278c4f141d34a616e83709a4f31c44294d25909e348e63888669a431cd441e48d5943a23545078d1f8efa213a68ec69110a6346e5fb89c29a331ed435886fc9a2301746884d1780f60c52679c5b519e5345623284a09a270d1404083489a2310fc2bd4d0f99ee209a686c1ab1765342e2d7883a9a131de43684d0788f61d1c2504d058b5e2cda681c5b119dd340603482f899ff288c4edca0913b533f62d9883e99f7) (ReplayFast.packedGroup 6 0xbdc02e8d81033e28047a38763107a1134396873501ee20f4390876a91c3117c37a476b95162a3c54686bb174d1d8e5668b010a8e134622f857a889b0e1c50a894d14020b4417b8ecf1432271c5078bd112aa285c1e983d5089a17fc33f8b691e22219a226c5b5079a0f4c1ea844d16d2246c5a5815f0c8a308c349444d8b6a0f4c1ea82d1070e113443387c911ca23fc037803f007623cc3b4835a889b16d41e983d505a20e1c322868311ca23d447f897700de1e1c001803f00761134479835b0ed61342237c3d307aa0b441c38d331c0a21442f385ff1eda253476782f716d2231c02e897b11fe3ddc33f86890ec616d40378003007e23cc2378b4a8ec72b3427ec5470af111be41e85a90e5a11bc470876310ce13f45134f7785a20e1c17b805d140220fc5668b010a8e3c9a7b6ca23070e214469985ff1c0a0f4c1ea8f6d07a60f543228b4b0f122da27bac1a116c13dce29f80410b153dc622c85769edf0b4476782f7118e00ec48a80da9edb23844334f6b85a2285450788f312aa1da41aa4bc99d9e093c5e489489ed31aec4198c1518f630b404e87d500693d9e03582fa9ecb39ec7834f6385a23cb417b806301b53d8629c80630acd11062fd8d33142a266c50c89c7141e2f444a682d1070e36047968ecf05ee068403184408c9f277447844f98c9e13e2632c64f18ca310a7a6cf4d1e9111062208f458c8a3d12220c8eb08822d2a7afc82b0e3d3d763a18c2c8883237c22088bc9eb725645a54f598d5e1ab445e4f578c823cca7aacf0d195e3d4e29b853911793d4621f86f09e6b0dec79a4f4f8a662b824cfc99f19c53d361918a909e971f1458442858f6e2c3a0fcc27b050a07e2220c537088215927a4cf470b5e2a427a3c83f15213d16611868e9e87007c4bb844a9e832f447254f3f8f762ada79ecc4d15713cee3db8afe9e731edc55c42a38fe61fc41518e669e6f244c46085370d6e23ca79ac0691c3e309417b4f338a66162a798c37b02aa0ff2797c53311e53cb616883851e5701ac17b4f2985ee03ec1ab44c58ede13143bb4f2788be15f2792c6bb0e721bba772c83d107e1c84399872d0b5216d45818b0b15be3b945224f238f1a14643f84f2182be1a4a78fc1ab0db13c765118f1b929a0bdc02e85789d7328a44698a21128a288c4a682d1079a0dec75c4f198502304278bc8fd11dd3ade01d8eb69e2b14246c54f138a8e184c2bc4f118f922d2a787c99b087e15a2786c5fd0bf22da2767c2d11d9d3c2e7838a829e130c8c783c5af107d3c1641e87210e661cb439a8ac715922b2c41986bb08f630b43cc87d50e361bbc0c581e29e0710842254f0188ca262a12dc0d701aa096a150c18d0de5096e2148a21128e28a465386b9095212ac3b188bd1172237c5a58383034e0a8412d4eff8a6e14e445c4efd867e28ba657c5b1195d3bee2a188c09df30ca441e4ef78e6620f277ac759162534464e7894b0daa344417c4ee98dde3ba45594ef38c762a1a778c6b70a82255a777c15f0d2d3bb60ea81d316993bae1bd82f69dd3067c6594ee78e5a20f2772c45f178e11ec2bd80b9093d3b8e5488ee18e423b7e73d883c9dbb32cc0fa83fa9db71aec76ccd59178e30b4288814b0ced3b5e35d8c2c9dab1bc4376826d038d3b4e52f8ebb161d3b4615683fa9d9f0e0c766c1a705e93b2e15689bc9d93219c6268ec78f8a2c1a752c5a30a66288c513899b134e3a944794ec5989a2bd2761c83b16113b0665383549d7f30bc70f8ebd91a628a275dc2ad06360fea75cc2f706ae387c1fe80f90076049c75bc0db00de23f44894bc38d621f145e14eb59442219a759c6bb0e7620ac38a4eb19cfa20fa757c53b150d3ab635d87a09d570f541e989389cd70c8c7354ea990562a32753c0d716c13a964e385871d321a3a751c6b115f90016225800512ed3a6621384eb0ace159403184c71d313a8616889569d3f288c35588f29d3b24ec4f18ca70edd3a6e46089129d33112c4b7897911721ad42364e97950a168c5444e9592ae2882746c6af0d5a1aa467180631d193a4e0af8e91918e2472747c4f11d1b11b4745c00512fd3a262fc8e87888e1592742c6b112ad261646089849d0729bc31b8a6c9d03342c5684e7f8a76162a73ece7d06520c7c5244e7d949e0c8c5344e7b94960c8c5324e799496299473bc323107d27261bd89c89ce739cc73a8ae30c922b5273ac63b0c822b4a739cafb15c218dc5774e718ce219cc01a4e6f8a0614342504e6d801a10dc2ce4e6b907e20f458e87331cd3295c2d48a529ccf146428b89389ccb020c1d883109cc7292c1968a2e9cc31e045454e5f828205ca72ec7a9004e396e23086f29cb30a5414c819c9caf078438f4e558e861c52729c50d0a1210f2728c14b0149393e0ae86929c9b14342414ccd8d623332725ca7f1b5e21aa720ce411c931e045824e47989a2a3a722c7b50ed9390e0a380ee9c8338f45824e3f8d561e043684e3d8d561b4271dc77d0f022bfa71cc02f0cf138de16f88269c6b114424d4a0994262822719c14b014d38c636087149c5f1cc439a8b009c430b7c4138191061d36365258327145d33562d58690992f2bc42da8a3c986b2a2c5008a649427284c56a85ad14752e862bd811f0aed287e170854b104d284e2d485b5146d283604080c893ef001c17089f6941734cc427878b14e5))) (q (q (ReplayFast.packedGroup 6 0x2b2c5748ab918de18ec29a85e9079a0dec5108945128e3b026aec5b91aba288c5108a29128a234c7748f0515013c865a588e51e1a24747904ee9929a0b445658ab9079a0dec18d8f3105ee36041ab803b03423cdc7b14d5d951e313431a86411aba0f346a94d5d955e20b46d887bb155e2adc2a68b52977b034c06b8d5c96832d045de8a929a230c8465b8ecf16d12ef62ac8429113a22645de8d1114462884514894d11a63ba47788f05879a3aee1bd8eba9de322745404ee9928a0b445748ab9079a0dec18d83fd05ee36041ab815b007606846aec06f11f23bc445c4d119a220f34779886a9a2310a444e889918de35845584c6f95d2337c55c4c51879a21aa5dec429113222740548d5d1452234c76e8ab9002e1edc51488d31dba288419082d1177a1c843a387531a222ada5deca2911a63b7455c8a2513ea288c4ed8d7514420c841688ee918de1de46288ab7177a344655a81ab0d52255c2988d10977b117c376849f0d4e2ef2637c7f10a2a128c21f845f18dd314651488d31dba2ac431d8ead18a22ad2774cab90e561cc455b8ab508be1aec25186ed093e137c75cc5010a5d35761908899113a3574168886b10d2304c31d864715622ba41bd8edd1f561f0c4b388e5129a245465b82f700be036a6aec899113a0f345588d6115712d065a08a92979320ac6ae4b4196822f22637cf1f15692f26214889d0b7215641a58bc917f33ae45404bc98a8e184c43586350bb632942bc85771f423eba3b5ce430bc50e0e16883830ed52d062148a93113a36ba2eec5471b2615dc7d78085085617740118bf88d9f3edc2ed442995222a2473d8428889b23ac48c898f02be006c28e442998de0e1c7838429144628844a68bf7176e20f4428819f0d9e1c843bc844d14a2238452c444d98de10a45108bf71a663c1c2268f451be51136637842914422fdc69985eb17923e0a214ca4b18de3c1c5a084290ece3d14561442988523d242264b4198de2d0431d8a87179315642268f290ab211345e44b418ab20e1c77b82d110d6113454385eb1a6628544a68bb705ee067c02e8b4098df3d34511894d18de2be452b8af7064620f439087330e5a1cd45788af315ea1aec3cc88a11dd1096e78d85c104b6170a637cc6f1e0a2a42784c53317853c167828a611e122b3a782cf051eca2942782c3231cee16bc7828b1a98df31bc5484f1b8bda3efa772c6ab160131460d58c509d231a44347812902be14647484edd879a3b6e1bd8e1e98df3b946378a61064639dc41e85a90e421ccc3968adf16063b6c5854c6f94963d345118a2911a625341918e77107a16a43968edd151a1514399872118dd3b7639a83231f5a3e6c1bd8edc98df2a2c35d845f18dd3b962a38f1b14c22c541918ee49d730c6c75c4f1b9e9a2a445258a231ede151c30985b90ab20b441918eb91e3620f41bc87330e6a15e42bb88611f2201fc22f879f15fd3d367a68a889f7f034c2e14f4d9e9a2a4a7ccc6bb1f313ef63e28b0a9f77051c02d4fb99f5e178a7dbc1470bc53c867338f209f6b057c7d9c8e512393ec66c585e29e9b3d346268f9b10d53ebe088804b01093eb655788a115b53eae168837b1c3e0d5c7d4c94512c93e9e54088a1151d3d367a68a930c7618d41a58a870a8e184c2bb8fa58af232942ed8fa38222012c0778f9f885a13547cf4fa1885a135403f807501de3e7e01884b69f3b1edc5474f9b951e22846d7438585a20e127a6cf4d15113e6639e8c2c9bfb399c34b4385870a37f27cbc4cf16d130564198c149e9b292c7a68a829f2b1edc5654cb785a20e1465b4f9385a23cd2777ce671ddd3e465228a3311422902127c38910a2093c1aa4f8f87aa0f4c5a54f8d8f2e26d27c5c3cd1f130e040ae83fc9f0f16a457044418a6a11026f9c5fb1be53e1622f8c909f073bdc41f883d15ca16a4390872d15a63b6c5734ed78bd62a1a735c11b019d2d0641e87211dae20842a28b411cd53b5e2688a8a8ecf17ac31d8d3318e221aa220c5c10ece23ca214c42915862b342f5863b1dee34cc5638a0f17a220fc41e886716361c8439687b31dae2b22214c3d307aa0b441c385fb088234cc2d78a15141e2bac4a6893b17a218ec29a8d8105ee219c2e088f30342018c27a842916993e06097804101b53dfe09c863f16953df635487270da93dee3b289569ef3181c46389b89eef238c4908cbf03613c7616883871a66179c7b48f1d10d53da67b48f2985a20e1c7944bc98b720b441c38bc9142a283c4a6895517a20bdc1ab886b0076191c06d891311fa3c640374f6f8b6a2f8a5e4c5b905a20e1c69988510bfe2f247b4886b14462884513894d128a271c17b835716d2238c01d8f6f132223f4014812700de1df454885b51edb147434a4f299c0a2854507894d12aa3ca26ffce05187237fa78cc6450c8e0b441c38f69142a283c4a6895517a20bdc1ab835510d2017c78c4f698c8a191c16883871a6621442ff8bc916d22d2c3e58869144628844a689451ede0d5a5e4c2d117913d1656683231dee2b1c41f883d0b6a2c6c390872d0e6a28d42a68ac91ed22b2a788ca19138e1a42749c0390a7e162a500cb6908de2d2a3b5c1a705f51ade3e488ea894f0f4c1ea864510ca23bc5a588c116d2129c3c386b70ed91d8e6c98a8488df19147a28c230bfe3a4c34a444d870e0b442378a15129a) (ReplayFast.packedGroup 6 0x2144265810b04aa3f8a7f4c7bb03da219c27b8869050604e439186a90f161fc447588f5131e25fc7f486d1119e285c42784c90d02146a7f4c4f7083a131c23586410a3507b63dd87230d521e2c5118a21144a35d44ed8bf713ea2ecc3688c3103da213c42887f304aa05f4265827702162da4473893f12460abc5aa81ae9fc72da47f142838f761c8c3c5828304f230c44ebc9d70fe53f9e1988c569fcb050c0504fe389ee04e45a5405f80be0b5417b4c058af215ec0908c049fc339945d84fdf8eae3f7600a849e96cb1ac45b24fdb8dce1ba42734fd988b61572621c64b18853f5e6d78fc7115611ba7eac61f0c36009a7e9c43f0aed350e2308d429fa3192c4334fcf86463bda7e6c5350b853f2e02480849f931c8441e4fc784b6292a75bc5b317c528762d28f3287071cbc52c4181830206c212dca1d08de3adc547838304b53f1607f8f7890cb1df46dd4383870621945478f37141e2f444548db09f871acc4794eb7951e3adc5484fc18f161fc21c1c383151d3efe507893b0b813b4e48b8a1a943b2874525481991a22062654c31d19512876769846f1152226c5888a1d15793ede2a386090af126fe3988d488ca726fc3294fb3915211ba769ced314953eb6330865d00693eae65d8fa1988231327cdc8cf11e13e4e1e98f918f8621a25fec7a317f93e3e30e8d92808f14d4168806301ae011a6a4c1ab1a913dae28d8f69803e26527b3c4470f1a3c7a7b2c6ab1ec71dec3684f318bde1592769c46f1e3a3b4c796c32306362aea769ca8f1b5e1edc4348a2911a634847694f29956e35645574f218a8a2c9278ec8a315253c0e03485689dfb1824777c54716493b4e55d837b1da53ade1918d209d5b20ac3a0884a9bff37546ed88df0bfe1e444274ddb8c020e2c4294dd587121e4c4284d7f934e266c6bf8f3283db30c43c581ed17653446193815d0801322e3c787f294031ad40e986fe85530aa43bfc77f0fe511be2378a6492e31f1453a491d8e7a3ab246dc75308be322c37847e991b6238a266c519099a1fc23e0c0d106b51d9e35e86bf001915762a28576812f00e404b44a78a8e184c592446f803a2a52220cfb302c110a64a682f6803b00745444383870e376a12dcd5304570e1c115401d803a292a115ca2103f72fdc62e401d84b60e1c21482d1140200743b38a830bf634cc507895517a20d5c4358c1310d204cc1688a0f12aa0d541408357142a25344728b4b122a3dac29c8f5301b606847b341f78ea61bba0afcc391a6500766d788a7003a057c78c8a830c762a3c16883871a6628544a68a0f12aa285c4f489f51336219432283d307aa3e3c477891103f607dc031806b01b60d6c1c18793055208ac3fa8f5311821a0c47984210ac90e0e1688d33141e25541c383d500d619147c789110c76018c06d835b07a6239448e8a151432271c50b89e9079a129c77781890aba23ca0fbc2fb03ee07cc0d08f530ace1a0c3fb8a8e83f70b441c38bb705ee3b3c79681a100c6129a0eccc3905ed057e16883211bfe0e1c7b182d1064237fc43286450bfe17ec3408d111595007675b8efd1e3a00742f58a0f17a2219c1688a15127611046ea401d9e3a28644e38a0f17a2219c4aa8a15129a24bc1e683d307aa0e1c168815f003200740d383831e322a0c031846f1f1e23d44778fb51222265446d892b0d26036c008851d06b61eec15487e9045607640fd446f8f822a3a0afcf1d1432271c5078bd110ce0b441c38a15129a3ca46ea815f003601ac17d81a1035611bc7988f8e88df266c4b88f5311e63c0c2b5415f90ce0b441c3894d079a0f4c1ea846f1e4206ac17d80630aba23cc7ac891b1f1e057c277869288df11bc7da86909e433cc47908a8e9e5318047944f318f821f3457f8ea918d53ca62ff85fb1d561f045654f1d9a663c662fd8a829d6f0e1c16883211aaa2854507894d17a20bdc0348dd49aab0e1c6998bf990a217ec3be8aca9403096c1c382d10ab228045fc863b0c8e36bc7748d551e323ca478e8a15141e25344aa82f71d6e0d5a78cc31b15013ba62a285471ce5355616883211bfe18ec78c4bf98ab236bc3b38bf910d514f629e8586940310a412d8ee90c762a1c45385471ed23cc454783f11dfa28046aa8d3294033d943228647070e0b442f385ff0c0219fc340857900ba28044348a23144a25344fa82f705f607cc3fb4a01870e1f0c5a58f9110a228545078a19129a2f444e3838314013e463c98b689e63151c77e8a8f1e6234cc50a8d750efa19045428bc91c4e2a346868a8a9f070aa43c987f29ecb1c843958ea910953cc634086010bfe21943228f8f1d563d947984f698c76229c1908a8f1f0635547b44f8386420b446ff83871f063d8e6998a15142e25344f482f7176e3b3c7b14f8390ca0b441908dff0c8a17fc3408d119f1e3aac6888f6585521e4c4a789f50fe93d8e02f81a1094d177660f8d93009217727a6cd331a361a3a7a4c5eb1a653ba621488a704b63ba45108f4597ee2a3c79bc38718b93cc62f385ff0af201741c18b689dd3229c7234ec1863a3e4a12dc25b14952d062f185df1e2a15da12dc4291682096c5494d6183a230c26aec5330b0d31be3a38c2c84b7227444c8d5d18de096c50ec3cd06f60c6c15683fb143a258a12dc2d1155a2ac431d85350bd235845118a2111e6251c12d4c6f85a2)) (q (ReplayFast.packedGroup 6 0x4d42c55125872a448e302885292730a9449c512180d20bf2049c0930ca2162a27ccc6317a213e25bdc55516f5447e0de8314a23b1eec46a8866a237288c510899b17ee159463cc84f087e31e288cc38110a1445e043831489db13b427d87f0a22b067c5d95113855a100a888c42f104d443e18980491b35443621b8482a21703b41ba51098f021b4a883c8fd00d944161c882f69ed33da428e51038f162742880c5fb1af31df46bc50ff8be2213a87ed06707f943ee33b859aa1f310c423150f781da178a465c8cb13e143d64e789a4a1e70fb41b750f18a763a5483950ef9bc2078a876c77910211c7640d871ca1d703340678049014d43a60408578a1cf077410f50e58bce32b2871c4a11fe2128a496c02d125a075a870c3a905ba0dba86fc77b0ed93ea67d48354a1af0c4c187811d21ad437616e830f21b70e941d38026a1b30b7c35f8313061e1bbc378811d09c6435e13780269f2309e47c850d5903e0dc41bb812104c2009a869c3370672005a868c0e50245433e16a8b60a19b005c24e48f791ee289a865c6bf0de543262aa90c78aa60032862c4e50242009a77dc5411df5430e16e8ffea18320cc23d8bc71eba38c485fc09b217b1b0c00650bb8a5a1d0c419847b1c2642f485f90bb2182118c1e084e32186431401a86610d4a04f42cf50c58fa6197428950c38faa1c741458810a1831d0c23d90bb217e20cc2a28bc71ab2052c32e8035193600340248578a17f42f43a1847b0a5a384c85d8c930d32356285ec74308f614b485d84a110661aec7cc8c7b0e361f5401a86610b3e027404f801703ba003285dc8330a9e38c42cb87d51f5942e64a385c11f9a21ac27a8131007603ec14388e511de2d2c48a88c11eb2036416b8956a16f15f43758314a16b35d44a68fe30da942ce3a281df0e2d27ae6ac8bc70296028248bc7290e6a2a345ef8a4a86b31aac3c2822d0eea0d6448b89ea8d0b1a14429867f107d1a1650d88d3107e1a141fe50b185be42be170800ca15b21a4609812b04f62d2a855c475001940362a3900d194931262d1806b214e312467150a98a3217e484550a782b617f43484ffb89463fec24f50a5823a0212851c313009e366a49cc2ab127114f620e853c9eab01a40ae908520fa02d47aa88d900254286090811506e5405e80b8ce2a13f1924433509d89b212da84dc2670591426608980eea12f1ac44795095823605ca849c11501e142461888315066e0722847c8330e3d423632883d110dd422e320868ea1130e4442c4283888e1114141508791460d224dac58d09ee162a0d1cbb3136a068a0fcc1d503f21bfa0d4c1a90347068c5b050298a6615a40d59085088a0be417e881505aa40a436988c104b2238a842c1a505a60be20afc15f176d420e3cb839310a142063248c4ca0ff1cc47b5507d871a06b417e49b386f60b444d9507b8836202c45650798a7619242c540b382ba02ca83bc5fb208a205c657507587a224e2839c64910d541c65fb8cbea0df14ec31b858a825b17ec674412b825604b4435506d8a1612da835c7ff110541a615683911b75419e5fb896482cf059c35250658f6a1fca831c7570de9418634b84ed0a391fb63f68402a0bf0ea418a505d8be2214a82dc5350be2159a766c38d1d9941661f1836ea0af0e3417a825107f541562fd8d32a0a717ec65550518e8a1c5a827c29b07d941361c883fa9eeb069c7ba4f2b871e3caa825c13d014d41263a4884aa08f21ac6098652a08b0e4403485fb05ee253450a8caaa087078c38f50418a8e15f281fc479093940f62d2883ea077180c4275039862610162028314a06f107c257503592fa11b24adc72f10750e6e463895b073540ce33785daa06317ec68f40418e62010280cc02f203140be1ee83a306dd40b62d28ce2a05740a41fe81050202338a814c10b020e338a813c81f104a166a812c7d11eb9408e46c8010a04305340a383728d5b1ab435788b89407280c17b501f83561cc41568fe912ce0fea80ec0cf019604f40ba4eb9893e3ae42514cb18b4605744cc8cb0a0371d1c38b501980621f8a80bcf61035a069480ac06b2027111c2228b60a02327f45074e8d89d63a32807c6b11351403628485e2a0170314804c14102e9401e3208e4aa00b0cb441f50038f2e0e4c42c4d45835a3512800c3391fff02041884ffd804600843d74ffb886a14042414b4d88ce11a45a64ff987720eec0134ff789c6009a781c5330b4e3c0a7faca1510a13fce29684a09fe310ac2414fef8b4e32c27f6c26306e93fae1b8826106ed09f613e818304693f4e69483750526381a7cdc1c30ddd3dae1c8831b03563fa26a4c6a710423f4c36840298e621e2c1568a21144a2fdc4fa80290ff1171639886ab0f6e1b442c7cdb309df273c4f840418d563e6c6a440298f1621441c983950702213c7b584c9005213a427584ef09da3de446f8db30a76243c4f989f1134e251c2e280d90082163a7b5c851109e0e541c984c91ed53fa66ba894d0da63f8e40a82f490db21b46968db29adf13042244c239f361b425afc6af05a623ca141c1a516bd09561cb879710a107b63c586a90e461eec0f6886705061bf46c48d6f13b2276c26589cf17ee27cc5d988510fe2042c12a801f18461a044ca851a85071eec0f688690506219c39186a90f163fa44f989f11aea2fdc5d986d1109e) (ReplayFast.packedGroup 6 0x1e9c1384bb190162014138425387622ec2082c39112ce2854511904d07fa2d546558253215a04147cb52878aaa0032612c3fb184a0bd2942c82d1a994a0e517832b15014a061308240a4ff06dc3784d5f8f8a357c666527d855a344293dc1b5061d49e60de86f286a3288c51088ed11e60d443b7527794a63b2c51b5275904a06e41dc83149cb749d41dc83bb1cb549d6412831524e215c45fe8860a4e70dd40a280f0a4e320940418314a4df220c936c73d0fc549ae010823b06de0dd41f280f0a4d30e841cf8026a4cf1cf4646526590c2498e1d692618756009a92fc3ad17f9396e410802717fa396a92ec30f1a260c5292dc6ab197e1e0469f525994a61ccc56b5257903a20843ed88830a1a1c7a92ac5451509494e0788027028a0eac928c23b06dd493e18c83131cf54936410881b16a5492e03a8578a493492452c872d15f94926392873314b5491e57b85e915d50e6e12c839aa1270dd41b78145212549163a187d3248711e438c52418d521c94368523f8c2a1844013523d8a8a15ea91dc8250a92152c91cc313036a003291bc1bf004d48d62d2883aa4670c7c5a2523181023f82884c6ab221148be13581cca45b0c7402f522b8d8648a6360800ca44f09b418a52258cda488e3378034a44322f45b482d31d99487e6d387aca43b070c7cd86f109c6435a90dc81b103a47ca90cc55101413f867ff83131fc2485e135812107854856137826d062d246e7c59067223123ee47d891aa42717ec656521182aa190c788520f8e8e1262906c553004e2dc425985daa417070c18952099b6e1fc2903c50b240b15342f28bcd0bb6480e08a91a6a4032a345448a911a0a2a3a8ffd1fd0b3615142a88086a3fb012405051fb87c60dbc14a88829c17053470551f9903e208c38d8e3123ef0a640f151f590de33fc89951398f7644e46184c8b8556322a8f9c45f164a1bb43788ba109ca3212824c82b20913eee411882102963eea8f8c6ed0dea128c35f8015038d47be005823ea3db20ac3a48716a3d71d2c5e051e985c600328f3c7dd1105469e0a191a6a3cb045c0b851e1829a47828f1c7390e2d47860a285dea3bf03941ba51dd8536053401a51db88ee165a8ecc75d22f9475e00a90ea98cf14cc63351d5870241728e9c7db0069474668f8a76a39f005424d518587c24612845c09f0019041e2fd86410b4614cc5118a21144e266c4d38bf7138e33a46718587109e214c8458447020e11a43cb8f68a39b02640064d7f9afe1a427a9cf1119590e2e6a58c712231092e0ee8220821b348c65640618bf632b450b89e917462e6c507893b13ea28546ba8a190f021aac8818cc10da61fc43f9844502fe092c28b82751cce2d2c49989591ea622f45d684af01ae018478d838b0d0e04328e5c5a31be1472653b87b714f9471e135836ea38b195c01a51c3a23247066388c50a37f1f7401a51bd8856324a8ddc5a30c6e1a3a8dccab715662ae455a8aad155e1aa42fd878b236f14cc8dad011109d46ce55081ab149930d661a8a4aa3630c6c52551af8bca176c08a80eea35b008431951ab954a1e2c55051a980d245828d3c05101dd468e8d18ac8a33f1aa48cf51a58d5235ea8d1ca7515e62adc83b8a3ea34329dc3da8a74a33f1bf4393872314b937ce6f98ac50be22b8a8cec489091a139a8cdc4d7096d466611e836ea32f464c2f285db022a465626e8632a32713fc269852ea3230f042f285db022a1384319518f813a166a327c64f1a3146362d8815d133232ba059c069063a02ca63ac17502ee045c63a518b823a0f128c4c483230f127c25084db08c546161ef8034a307067c6075181887e127a8bfc015044945f600a8222a2f70a6401a5007950241145174fd79be6213a74cc8131d313f1e1748fd684b707ac12d45c58ef61712736c3f1200d35164318fc6803b0ba400e47e18f0a35123efc81b1cd91c7608880268e331c7438c462d8fbe00cc3f046298c52008c3164fd783d63f5a80fc31b203d096e431825a9aff169c6bf4fc785d23f1a00ec8630039437e35590de93670c6c4d95045863a4112766c31b1d99350e3cd8d429ecf1cc47b350058b5a4012747c4231d1d336e3588cda9cdb20847364f8d8e4e3e32859c7d52165395e3618e569adf107c6b7517990522a527f2c0511fc945de21f8498a2eb127c28084a2a2e314348b85173863628128b8c7470e2932366468034a2df16bc420516d8bf6367a6cdc007037a366a8b5c2e3104d45a64188545104d459e25c843ca2cb001c04251639a8e209a8b0c3871405457e0408335062545762f3884ea2b70e1c42851599b26012460f5157905e209a8aac73d0e2d454e0ca81e2a2a31cec415884aa29f0d0461f514d919e285c656514b8b5241ba8a4c18d0391451e1d488609feb020418a4bcd8a9a2f327b5c3911ed63fd26fccbdd139e37e28a2c0070115450e19a80811c0545061fe840304f20ac26fccdf90ac905f6357817d0da5322641787d1191144fe3d58860a27b10fc368497592ea250289dc009010944e667f886e9be3190429985fb0b0e37c4427513784a6096420151358c6a3562899c6a90dfd44c60e7819ca0ef0c7483b512f8c76219a7abc5a31ead44b63c086ab197e1b4c1bc819f061d44ae0c581c8a2530ca477b4e178f6e385c6d95127844a088c0c581cc996b32d40ce413590d6)))) (q (q (ReplayFast.packedGroup 6 0x4d3e9a7819f26561b649a8c83b16014d3e138829f26563904435934d944a27d43db87f2a6631b0c0dc9330a6972c4c57f86ab10d64d0e62086d0a65727345e8883b1aa62c5a98fd1e5001610fc23183c1004a4cac298854d263e18d432b9343269321841d188b4a6874cb458d934326514d1e8228a3ca68b07b45795343878e1c849938565267317ec544531f887e47941e0800b08c60094995854d0a62208426d82e30e424c742f0930d06d60d843d9862d0e961c2c0ce819f039e4c7c3528411115d4c7e58d931f266f2c4458a895b16054c7e58d83c7263e4cd499c89cd266e2f445688cd715894ce671d93392683390436c933f8c822bc299bc9d511a24cda995c5db0bc6199c32b836b06c24cac31a920126514cf641a8826a67717ec5785333861e0c5419a8086a6572c6c31a82e3078e1c843a59333039e451c99a932b26732c6c99a9329264e4cdc299883b15b94cde2b4856500ba17ec188831926494cd641d8b0ea6671b0c1719331833a4cbe3868826a65b2c44995cb19162a3eac5815329958e2b445658fab15994c9e4cb899d17a2233c4358e40a64b2bc45a18af6a6472b7456b8cbb15b54796336931d23ca1d4c336931d23ca20a41ee82e3264640342a3836b06c203942ed8827096206443af8f96a647002c33683c110f64c32990d321264628d42d58ac4a647168c2d38a3aa6432b5456085b1146d4c7e56a8ac122022b6a98ed31b0962499298dc5e106c221828f2d1e50dd21afc33683dd05c600cc39088b709221cf43ab845d0d4a079c0ce835f0476009c08b831526332a4498bce7d10791c3e387819ca3cb19b48f283610bc240341e0531596364c4e41d8a90a6232d544278aad0bf62aca106c1b5041a403422d836b01ca4374013821704e108360da82e3078246442f0882106d60c3c106819ca3cb19b4005872110f64794986c5db0a8e118c26d84870a25479643b83dd116e19b41718031096213fc1e0900d0a8e3edc1b588270d4a479438e80810d860644138829f26162994986930f96222af4581831f16854c3671d930d119e3524545530d942e2d54540530b94f22c245808b0f162a2aec1c887b51a554c2625882e300164c1c2ef836b06c2039443088af10861d4c3af882703223e5a983c54708c61d4c93288aea60b20cc2ce51dfa1b6477a981c14902860dda980c14300a2029a97fc6ab18454bf658585f115cd4bee3a787a0a5f316bc2d28afb0caa2b82979c1c3065e0c5a327c6b10c9d4bc616187450445417e16e905e9deb2c1423184db09421dec77a52e98a8e40347d852e7a1620c52936cce90aca14d4569526b889e1274269843ca2cf009c129859e922f06d4125456f95022a3c2b7883f10760c64941831f06521c843978a6514962a2c48b8f9b0386005422e87ad04d208922b7c8830f6600c49748a891112224c44b8a93151e2a042b792e715064bc454285ad145e0594935926d001a11449798577151a182430d922b08ea459a936c0750132053c06380e7002a29fc52583810e6a0ab42bd8d2b08be2a2a935d2e715062a3c936926aa5e715ec040923314c94bc69738a83005e00c46ac87e2a5cf16942d992e6a4db001c017803124561f8a935c82705be299418f8b43151620f439091f28adf225c5408893151e00bc018882125e216b42d28a2f150605942a4854b001a49ac352856f1faa15c49798b43151606ec93686f0a5e70c641948e03149549ae2a4854b001a059444b8a8111262a3c34f852924d64bcc2bf845f09262a2c067872f25ef0c6441e52f3817202ec0408a65063e2a3c01780310fc620f469087210e5e292c54581b7049549ae2a4854b001a151c4128821151e053c979807f0e3a02042b980f524d609ac532826f0de60c7c97acb4315154bce2bf8493018d4bc60178031150a495454185b3145e02742cc847b0fc54ba697485a90b5e495454152ef89c2094a976ca2f0b5a2a12975c75124394ba62d485b525cf2a148c78a2ea5cb14ec31b85a90b0d4b8e16c89fca5c342c441352df90460c4a957c6bb03ba4aba96ec6bb0e2a1c7c39f81e2a5b7495487452d9a5a602042bc84e11b4e3fe496bc1bf062d4b5604e8034a5a7020491e4ea795161dec54740d381a63a9a968c3291da14a5e23d9296a59f0a5c0f152cd9ce23562860c74321814b2e04d805aa4cf1aec93352c98d761cf48f952c7937e1dec2c752c594ae1cd457a52c3870e456c7698356a5830e3c20152bf88a215da95ec57b1742021295dc6990aed4ae63a59242a56f1d2c10e52b58572086a921c7db248541463e89050a56711fc00652b187220ff2957c73f0e354ab62298ed4a3bb14448ee52aba4561c7a954c5510a9e0032490c92111c54a9e3d48810a54b0ab46dd52a3890200d2950c73514b54a7e47588d700254a7608f8086a537005c25052998446088413282c8858f099416352978e961c6294acfd50af14a4e0de8312a523159c61b8d1ea37f1f6c8df4fdb86260c444f68fdb04a54a3e23b8598a51b0aec408528b832a063c10f528985be0032856c5331905403e57f8ae5158e2bf456b8b050a6a1eec80746b78f961ada2cfc07d06210fe61d49147062201f43cf43f38b5217ec2cf8853207a19041f983f9185630ba2cfc5fb0c82283c50c8bd1138e40f461783f50d2116662cc859e9f2f00cc0138bb10596) (q (ReplayFast.packedGroup 6 0x2aac5508aa303da2a929cec11101dd3e5e2378aa88bbb1774942420d9f2e151c1068031000e40349cbc0ef022215e2629c2d118a53c7e71d915b149a3c7c5504fff905e1c7c0ca88269f2f08340198031087e1c847cb86bf0dd23ffc283850903ee1d3c1f79385272e4e6e44b83e6a7332c2452f8abb162a219615687b510c94e5e99a888b07cd4e5606580cd022e022a9c9caf315462adc53a8edb147d4e465528ab914ee2bd47608a40a66b2a4c99a938f95064e362998a84a7172b2c2998adaa7131ac45645387959629dc6018a40a70b15346a74fff841a00c40198fff07dd4e0e1da8860a6772a6c2998a98a61b121c2cb4fff9f2e1ba435f820d006600c4003866d0582176c077882500421cf43ab824126813e5e10680330062002c00384630782008c07782c107dd3106368884f06bf4cec56342c18cda1782106c03305c608341af900d06d60b0435f86e90ea21ce49a042c1841a1d64106875d06be40341b088611f2e1424390820d261a199c32b8f8701ca0dac17183c719ce102c160819f18824de47ff8ede8e1b2c0471f8b148583151c386845b0582009a386c6c30e194de6504937918814e061988ffe98832c0458a8add15ee44246208c2ea6f3398c4204f97841a0d7c806836110c24c34072836b0a8e0f1c21f87210bb612c428380270e861d749bc88ab1f2e06e477a931726f94de601382e3087e4de41604ce7806600c41f642c190c20b8c45882c1106a339c138537f977e2c2a9becb0116122c545df937b988238fa7c3cb171f0e20ea9bccea3006600c400383c723b616642bc881b0142079c040819d1dea067c76f8b0116121b546208bbea6eb4dc44344f4b9d464de441d8f4aa6e31f1457e530da01a03942a38031001619b49ba84b10a0e12543ae8d4f1126009c1ee817526194dae36a8a8aa61b15e468990eb1f5e06e486e435f841a1d64106874f06bd102673e884086bf0834171800b087e1c8423183c1004600943a1875d26e220842a69375261a195c2ea835f039e06348a38375073a22c21afc63505c600cc00383c706be2184204936a86bf0b8c1af9340a61b002c10683c10ffe4c329bcc869144635d49bbc6d526a14dd633687d726194dc62f185db06c218d433386570cda4dc29b9c83b162d4dc61718007078e21849b5883519ce10229b5cb1b15263bd44358a231aea20ec71f8b009deb2c5c5318b051f9e29f2204c03300620c540438fe707d908361718033041a3bd4806854706d64c9c20486bf0dd247963aa93408813083477a8547201a0d8443080e506d64794003843f0e424dac31a8667092a1d7c22d8579004e10240cf8a93151e38ec54a936118994dbe19b927aa6db0cdc187536b85c6083477a8547201a0d84072836b000e176c2588507004e4a1424a875f0af210240c893699086209a9b2c40d26ca4d9e58c8adf0c822be29b2ca9526c607b499fd33f15ad4d8e579864115b110365898adb0c822bd2204c033006209c41658409081a38948758084a64f1b0c5ce4ef5841a1d4c77a53099d7a49f289ccb131abe2c1a77ac20d23ca0b8c00583c7087e1c8423183c10046009426d8495090e1d1c3af931f0c6a199c32b930910423a8c9939359113a451c43081cf06f20d7c0ce81d11dea4d8c89c8d5f15f944e689c8ab70b8a296a9b1cb0715fe1f148fa4ef59626298c5828ef514fa407c55f535996222c6456f8b0315f21dec368935398823362993cea30c6a4d62751c6ab1d454c2632b86670c6a0f1c2f1836b06c24d4c0cf81cf228e2a4c71d9327261221ac9b0ca231aea1b6454553538c6a0b8c019800726a61a9c4309361010e4c8418a935914f62c4456f8b03159e29143bd853300d222ea9b0c03300620fb47198e25067e022c065535d95f62b442d18ae0a6b338ec1e39327261221ac51193579aea1b44545535385c64d060f3819ca63b3134984d35715c10836106845f041a1afc8f282e3087e1c8498486670cae4d2439e93590a624cf2985d353161d1c3617188270bc61c341b5819ca613083435f91e5087e1c8498e930b090e124439e931f268214c4984935996364cd441d8b14a66b2c6c99a883b26a54d5e57d916d15a14d4e566910115ed4d06171933ca63f18b4289530b8dd21afc17180330a9a209c2ef883306d6085e0ce875703cd08368f2931f201a085c2eb84ff041a4c263528411261108368f2931f0a8e40341b58361042e175c25880e5004e4d4c24a886105c60f1c21f872126821d8410681b304e20a7c15e930b26ae4c3c53d53579c764d649a5cb1315b62bd4320934aa6831d2c9989341162a4d3e5818a7b1f9e29829a0c3c70e4238ec9ad934114123e1c9a7819f26ae4d749afcadd0c822bda9aece7b16862c729a7c033006209c41658409081a43aa9a0ce3b26b60f1c390934f1c764d6c1e387212656299472093230c824d0452b81ab15e14d6e52e8aff161e3f3c53b5353806600c46ac876107da06cc15e8270842f4c7c806836110c203941b5854723ca00cc21f85db0c6a199c32b849508b6009c99683c70c6a1c8471d934b26a61d840d98271053e085c15e90dd26164d6641d883d140e3e1c58e831f03da2ada9a9ce3b0c6a0f1c390874b269e28249a9819f1f0e4d5e4358a231aea1b649aacb1d16013e1e57d8f87162d4d4e0038271059610242068e330199) (ReplayFast.packedGroup 6 0x4ec650b883b22322aea9d6cef50af14c6e71d8aa515fe2ae49f891089e3f2a845538b4315491dae19a831089fb0f0c97481451dea13f21e1c3c1274a0f0c3b58f1f263621f49d6889d07d94eb61e183c11e3e1dac9d693b1074621829d8d31b10fa4e948e288b4a75b0f0c1e08f1f263621f43b593a511420fb278fc76b078608341e393b9275a4f4c78f93b0a7f71d2441590429e3f18d421f87211e3d4f4e10683c30ed61d649d6d3b907824e941e38721275a46e401a53b187824eb65bd90c70bb51dae1e183c1041a0f1c14d829707b20f8c149828d2192178c2ed80ed06c2039400688610ed52cc65988a909ec720f4548476b890e10fc390844f004e09c40cf93ad0ed61d1c9eb476b8c6a4ca43b58f62a75b1d643a1875d27613d8e9948a951ec621ac5118d75264648d4772470da75a20f438643c3841a0f0c9e953b987824e949dc53d387824e941f783c1277300d49cec66d25f343242ed52ab96061aac9ac51b98c6a199c32b8f87163621ac5108bf710762b345808b1524262bda1e1c3c32372101c43051b98782083486493fb0bb53d8e7ed886b144635d4991923516023d8c5874fdb95c248d458b44058226469a1e1c3c1041a43242f185db0c6a0f1c21f8721078646e4a0084051e3f1d1c9e94405892a18d4864828d052e0a6c24383c7087e1c84994876b081610143b093b9033e086a202c02f0e9610fc9968e3b1dea0a5c14d8487078e1c84202871f103e27b454a886b144628846ba8bf71dbe3c7c53c4ef580964e72202c49107820f1c21f87210d4e208c36090f9001a009402581c91dea10147ed4ef59dea21ac5118d750da23b7c580476b8c6a4cb471d865525563a8c9be92f910d6288c6ba86d10ed54be65828b1325f2256a955d305106601449555401878243242f185db07d246e6864872107be1964334888128021d1c5498ea3087e38ec68791b9086200328dcc827059e46e45458c238da2308c467933b142e4462a00c43f27ff1c8499a53fd90764c2e58d8acd162a2b74299930aa7f31c8498a43c3805e12548648033090e0f1c21f872110fa1d0c3ae875926fa4fec455840b0822101c33c93f90b3a207c1e18ef508de3f3c53353f980a24fe47f253fb90fa0fa29fcd39d019d4fde5818f6316214fd671d8850a7e72c6455f8e4927c24fc64669118a7df07b458753ed959e342c57c53eb9c7e2a2a9f4cacf246a2b7a9f0ce4116314ede5548a7b157a2724530476b9a162bc21e1cea3078e10fc390840b061e067c9db4213804600941e1420d841a4f6c01a876b04261afc37491dc84271dac106821327b600d41f192e906c221842a38d8b0bb618d41e3843f0e424f829f3c77b26854f9655a839114e54f8e5828a7d16262afc72088cd16ad4f865498a9510d64dee9bd8a8aa7bf35d471f53dd9092210c710476b841a4f6c3b5803490cb2a0453f8a4b070221929edc14d028a4f229ecc2ad15694f46435936b944635d49b553cf9c764f3c58153979aea44223b5c02f0426151c003939725d1084e106876b04261afc37491dd006a03ac0a693c99b1617828eec2e3052e44c611e819c9e970f8c1f2803484271dac171820d00160f1c21f872108c60f040118025092a121c7a5814d23ba00d4613823d07b20f8c9e482130ebe1d649eb914727a244c29ebc63527a73a8c54a8a8b10d6288c6ba86d11c764f3e3bd8b108427053401a828d07c60f6411e8c2705c6001c39093cf228e022c9e8819d039e084c3ae93d3014e032c54893d5a50620f29e9c65511694f46410886106c2178a9e7cea30c6a0f1c390937d279e1d749948a9510d6288c6ba883d1a1648d418c9323043619540cf93b515e14f3e39083c726fa0b8c9d8819f033a20842f183611dbe4f3641e93cb86320c3a9d1d3a316094f2611e863505c61c843a187471cae1b0c3a59329106606740cf93c710d6288c6ba9323246a2c3c5808a5f0b8a2aea9e3cb05162e1aac9da4f4b85c60f1c390931b0bc2176c075836b104220742a68035184e0a6c1ec83e3033a395c0cf8f4b0ebe1d6454a8ea315161b544e68bd1177e296c9d7cb070b8a2ada7a5c7211e961d744574f4ba6fa3a8c9d786d5107627345e88bb5274621ac9d58f4b0b06336c56453ab94a644a455753a394c644a455f476b8016001c9d188210dba118c1e080230ed6176a9d1c20d0e424eac37487570ea61d3c6c593a2a78b39ec42053bb88de3b7c553536390d621a420687bb26c54e8e9d193bb029a00d46138293033a0b7c9df93c3952a3b7c52f8aa72783096c53c53bf8cb219a498a53bb8bc2037c01a8c270526067441285daa7570834243800b087e118c1e093a500464e8c003803501de0a6c2f093ab0bc620742a68e570cf24eec45483e8a77b298c58c8b05161a2aac55f8b13055a1ed41c08d2aa7774eec430889f11461d840da8da0a777067c1e3872127733a8c9be93b5275d4ede54593b58c6a1b5441d89cd17a221ac9d9d2f915a14df69be8b16a7633a8c31a8721116219549d786d5139a2f444358a63157e44a458b53af958e2b5c5828f4b9e9616949be53ad939a2f44435883d162d4eae00380ef10fa17829d4c8d324f94e9e525927d145d4e8e9d193a5829a05142f053a3800e00d461380ef0526178c412819ca74300c49cfc03307dd3f3e00e8a4d1f9e2a827cbcf9708de))) (q (q (ReplayFast.packedGroup 6 0xc3c18b82e1010d1c36243938483ef1c3422981f6a83311bc55553c38c1e009a9dfc14d1066199c613803505361c7a0fbc70d08be07da9cdd46f2832213a0fbd39b029a083438686e90dba138439081f70e7a1d5c3a793bf27862dc41f483ef076a103c1498270a7871c849e185c728ea42c499e5477959e14cc56f54758caa18cca39d0b128b151c632c9334a7371c34229939aa8cf519c568546f9a664742a36c7b3211d40e681c8253010e51ae198830ea8d32b345538add161229e42998ce90d620b4440c5467977e2b22a2cc11f02420c529cdc70d08be1c3437486dd041a1c8424387570e9e4e6ca2c5463963620ec9e0545989c20fa4a2c840b28c2094c187804d251151661f4945928c3502454a5459a0725144944545795322b446a28a6aa73707dc9c2939b0c1a4c529cdc1f7270a179c1e3843f28ae516402e939b0a62209444b94611526518c553946587022aeaa31d46106f22cbc41e539ba8763bd42f28d8b00664e6aa30d43910a6285450d899b11a615ac5658acd14a24b44556545989c24e14a2b860f004e5164412945f9522493c41e5459a87651649cd545d9dbe2a42a2dca850b5a169451a5459a87600cc149828d07be362c13885e5077e03bc02b8f6306320c4aa2bc43f26695156a0385e4a8a729941c38a98a8a30b8481c544d870e0e0453450438d52440a438caa118022ad2386c70d041a410c43886130aea182427085e7078e10fc39083e908a21d7c3a3944d21620ccc9bcc25306211c369bc86352086083443886130bce0f1c21f87210e1a513e9e7932d109e28545078d7517a221ac9f0470da6f2083443886090c26410c31a923f0aea13842f383c7087e1c8445887430e1a0c64228875d289a094c4fb944b062d51362378aa115521e049ba544b837200329bcc8712086151c9bc943b07dd505650393d188de4e7e41d8aa6a6f321c4228820d10e218240198d8b09c2121c2a3861520864e7c91f86130bce10fc24a93790eb21d7c3a383e9051a0a4c203840b04e23e5c0dc89f700194de614b829b005e151c1e387211f0e0fa4a258ea327a21d0c3a5881f2806179423780ef282a094c9c0819f26f14cae99593250c824c8aa25c721078e510c3a1840b26fa10448759449941220ea9cfd4470b32362c0a4939ea88f16648d385e4a08721f4821543fa79e213c9ab8a14a7a31a9c38f8ea2a08721c42a3943b041a184c304843f090e4f44a1f9043288b22441f35043a70a179c39083e7112a510c3538ea30fb61d2c8215443a79e4f1c41d8b1d0da2233c50b884f28832be42d48adea86b4f3ca1a5043905e3ffc821543f806a50ee01881451b1617929e8c20d10e2184c30a86090a8e00cc01783df1b16179407788771a1e1d1c3a188b6a78f2c0458a9103161d21c610684e1087e0f042438c9321f200242a9943310e2179443e93c7113a0fa29e3c87d029a0fbc3068b710e4218d414d8297029a00cc33c908f1d460a3414983c707d20ed4138819f27a24f1aa1bc9d511a220ec5668ce915b921c610684e1092a43e464984870782179c1e3843f0e4250dca1f814d10e200d48dc86570cce1d643a392ab279e4dd2438c6350bce0f1c39093b50eb21d1c54a8ea328762c449fb887116154ebe52d93af15f94ed631a83c70e4251045818b19162a4cb435587430eba2c2c5308d5f0e1a07bc9da544180660534a2086990cf1510614b829b0c6a179c1e387210caa423c319811f02364dd49be870d1c760c643ae80cf1cc550fe10683c119260024a1985530bc950f6549943ba79e0f1c9bacea326e950e65678adf246a2c529bac84f142a283c6ba8bd127c21b449ba5437801250cc2a9887d0bc950d64e78bf7109e4fdaa19c115028a03baa18d0db062950760a2800d0aaa177a9d6c547275a177a9f7cb01162e2c549f78b08a77321841d583ad1103117401343c399fe2efa106c20d07861ba4440941d277250c4a169416a8632dec863942f96f6501c2ed541d80660a4c14690c91b1643dc2f1800d06c2039422b941ca85b00d428490f78aaa43da440c3c308be2202a10cd93105a01242ce541584a6345e1708d1691030f0c3a9888097f32fe4429540994ca351453f52c385a24b0a440d42127720fbc0198d8b041a432444083c30dd21c84a04881f0bb6178c77a90390e9e4f0c39f88350caa50baa04d421078608341e38721281250b439e942f0caa1d5ca0a542f8e421d5c9dd5415952a3b7ca0a542d841a0f0c440942127720fbc0198d8b21921ba422e8253081650ae18b8ef50bc5502686486dd281150a68e28b1aa7832a9c58b93c114bd509e5548b1914c2096c53d542191020f0c10683df0dba432443b9420a84b2c6c41d542384a60c52a10d3b92812507e3368034910322041f4541d84e2009aa0dca9b1a8a29b2a0cc77d154950363be8b129103503444083c30dba19b46c5820d2192209c2f18057282d33e61688cf8a82f114c0065415959a2a9c56e8b0914f20b4429994138d623a545df5411977e2adaa07cad114fa291c75b8b16a81b083486485df0bb605146c5940b80660f9aa04c8270bbe176c02b940689fb199c01a43c3878613f410692e901da4f4aa03c42d001950168d98a66a8072a8454d8aa7153e2a943208faaa80315e477a92e8a7e3012400653db954a458453b53d388a200329dcc03127b5) (ReplayFast.packedGroup 6 0x43ac9bdc16f1c964dec549543d907a0c6418b8e7c9fc33f3c9958721092a1d74a08943d08b62a449dd883d21d2020418c8fe113ee4a22a1ed4111926118c1e080230bc62a4472191a7107a012c18c80caa83f2a2c669ccd31c7d50569bd8866a7d735d49f5541195224f86731883ca78f2bdc52185b11599412e5988a649f9f4cac9e3875d1156125421f872123223e942f38575229a2a449f08fcf26260cc406789f72096032a9f0c7210aea116c986881f107a0c647318fe11cf545365828b19229a4f827e7d41508de3f3c55353c7a78e4e1ca00c5db1f4a0f029ebcaa1079a2ad29e3d32b23221d0c549843f0e423e942f38ec7142a283c6ba8bd127c229fc71f93711b614efe55483cd15794df65538abb079a4df2995c1f7087e1c84995881d0a8e15348358659110e22548dcd1b915254ec60d58a7aa657221c995539f8c26324a995c893090e4e1444a932aa70f1824649532b8e424e1c3378a93087e4e7c9959400a73f2a4c21f91b8a70f2a4c21f872123223e94995c5e71d8e28546ba8e3f16022c7441d480b90160a728dccb1b23724c965808ac7246a2b5a8dcc7811c7e233c9d8939e9db739848ad4ec7995a21c21aecaa915f22af453d8edb148907de1ae845303ed0dae3db8ec6841b0ccc18841f783ee0d742a9943b086210b41b5820d09c210fc3ac875f0e8e1c842a991b92656179c1e3938726494ed632b8512a70f22741d583ed1eca13f49b4532b878e2dc401380e527ae17928dcc553265620a42f28369104d312e625800c86bb0dac3a9820d09c20dac3ac81f70bce10fc39084630a8e184c91f875f0e8e4f3ca1e835d1f0f2a4c252884f1ae73a8c50a8a171aea27a43688aff1c8a2bf21aec3e307ba20a4165835d09fa35cc41344fd85ba52621aec35d104e1b1411d8f4b04e219b41b085e486d713f4229836a9ecb0a4c14682709d034e1c56d46d98efa2ae21b5c4fd08a208342488e8109fa10c4215842d0aa607dc2f3843f0e4250ec1b5860d0db23d94316887f1f0e0f6401a86670a253e1e30688b49ecb4e1443fcb1b0e0f50dc7b28ac7159a32ec56546d98e421b6443f8b1b0e0e18d49948f65a86e4c8c9a892351eca2c3a383c6d90aa617941b48707116921fe2a993bf27451b661f180350cda1f6c289436b83ee13f42a9943b041a138424a84911d0210c4215842d0bce0f1c21f8721279e46e48c8860f004e21fc7c3872110fe154c2f2836906c20dac3a593a30db21c1e1ec80350a261c1c41346d9a6c20f1c54a83ed051a09c40cf86d8a6c32c0435593c68db34f3c9b08f3b0db2233ca1b8a172756213c2d28acea74720cc2cb5361a7464d84434487f8aa617941b483e3006a144c43f8826a6ff1b4446789cf142e27c43f98cad16214d2e9e794370da24d428dcd1b926570f8ca0f4e8189fa11449a581f7041a2dc4306875d0e86124427e842b085a154c21f943b11420eac995872107da0f1c149828d04e2067c5488ea31d022a2c41d86d5139a2f44a339411225216bc52b4e819d022bea9a5c20d09c21d0c0fb84fd085a10ac248932b0862154c2f3843f0e424d2c8c885e50c1e009c1b4836106d622ac41388351d46524c545828d04e2067c36a9375919e285c6568a92a69707dc27e842d08561244995820d09c21254218843f237305341e3872123724ed401a532b87c60f9401a866d0fae144a27ed47f08be0834a3f948109fa1d7421f87210e96184c2f3943ca64b4f3c7c3cea3152a50d49ba8a2126fd13f6a3f845f290207dc992820d28fe48fc1cf83db07b2527430985750c12179c1e3843f0e421d8427e93cf289e3e1ca21934b26563b7c772532b85ba0c449c0831914124caa27ec4fd1ab14c96a3f845f2649528e5b78826a64b083427081f728fe15d491f94810bce1824309949d293e0f1c21f87210ec2528c7c393cf14ca513ca21934b16624c9432086ab15ad528e1e38d590c6a513aa4fc2dd21b6528aa4ed47f08be0834a3f8613290248fc2ba81f709c20f1c21f87210e8652741cf949f05ba528ea18825f03720dd4a50c0ed0019527e76f937ca93b0834a40947f0c261824458549b87da50ee0a6943aa9330b8c0e5549387da05240a68598a90351fc22f820d28fe18240fb83dd0c2a0f940ba923f0c2615d42a384e10bce10fc3908487092a4e14a49826b04be5204a4d94970ec252640e582e322ad526e12f826b05ba06fca4d54818eba520416e949b86220dd41a49301018d524e9c283dd2862524ca4094998d4e1c84a21549387ba1c84a409493292f1d2ca4acea32885524e1ee83e30ec20b2c1ae9156a9031c843ae8345019e4c4e5049312a70b19a49c2543185ba50c2a3fc20d03ee13843908c930dd21d5c3a7947f2902517430690dd081622baa40d48128b952460a48034a91f2fdca46c84f29171df4547548189c2437420588b4a8ff0834649874f0eae1cf424884870dd21b740fb872128fa0f8c1f294810cb21834a3f85cd10f652262898034a8ff0f74a3f948795260d9e76f8366a90b347c55c436794be2c245878abb14f21df43da906886bb0d9c1ae8270a8ff0b74a3f548187c60f74165843f2902155499a8b71075609c4a41c23b001952061f183dd059610fc99a8b71075609c41b3947f90ee209aa3ec6690e19506e91a941b15c151ee66b8a9aa8f32a9c6998a78a8df)) (q (ReplayFast.packedGroup 6 0x502445794f30e0a50ac20294e2a8571534333883d1b160c64a158e7aa9e7153424884870caa1a942cc816d28d7469c2ef44058a9a121c374930d103e177c202932aa8131d5c54a8a9108ba1ba4457940904a653cc05380a500a651aaa79c45f0eae10fc39094f329ca2c9c41d54f3952a502424a94f302de4cf2a79c72129e3536441d5399a7322c3aa77caa51a8a29daa32c05100194e669cc8aa728ca2c520b3c2610e9e059a5f4c54d17d153b640e86cea9d72aa454f85fb153153a655183cd156d059e204826108be059aa73c14b29cd4d7e9af8b16a9cf050c2f04f4f9e9e2b420b3c0311b1610fc3908491115e059c36794e58a9a4cd2a3dccd715114f469e88d4b28f62a7aa71c46f14fd537e03f9294a4df0ad41384f3f9e7e2ae28b7c1131ad510162a685df080a1662382c72108be1d5c22e825328ae11bc9e08a4d153e299c191916e82cf196c0b3412d955a2af4559812d155d102613086dd03ee1c144458861110e2224204926f29c2044c6b58827106221d42ed84d51ff2125422f94dea9c3177c2f1866d1b15537e53281131dea4c040ba80c71506537c548440984c21c1444488611116151c2a687210eae11747fc8a9116361022a6fceb7145d537644194ab0bc1536e51a8a511d962ab2819cac515aa29c46018a3a8e0b09840fb8705206649baa6cd45b15ba2b342d38a42a2272adc8898a5aa9af2a6c4058d32a9ab29b4535812d14e149be337802f0062362c2ed881d24dd40ce337803103ee41ac40e8d8b20651c16130845f0e094ff61c88a968e0b098437486dd03ee1c1432c93fd103a155444194cb29aa17842858034a9ab03bc08784910d494ff6382865904c21ba4390873d0bbe3bd424a84910eae1d3c3528897021e05c48d38d6b01960c641a2831506f220f49fe54d38b4a2a129fed399161d1c1613087050a9a2c6c21f87210e9e4ff2a67cb6515e5532e4128e5921914ffe0b480c690172b542fd8ac08e0b202c21f870527fd202e3a782608e0b19a4418930c84c309849cf87050aaa151c24883c108c6008ca6794c30a9a202c21f94d10e422c6c54a94cb10764d7aa68c72111124c529ecd3d914b1533e13087050a8e0f049cf855508c6008c07785e10c6a1534405843f0e42533c32c94caa99f1c142a3854d27f1533658d8cce9caf00d472b800c8e0b09849cf87050062362c367470584c24e7c405843f0e42500431a87050cb21954a2794caa98b0d244f6470584c24e7ca00880b087e1c14a2784630782008c2f194c52991532e99494031fb5532631a94c7a8062a52a62c0ef10ea343a382c261273e3e94382540395162a447d58a8e8e0b1c14130939f280218d4405843f0e42118c1e084872652008c3a585e3234e4c1443088b51fb60ecca01470584c24e7ca00880b03ee19b46c585e326f63c4c243882f08c600d401180250e96222c3ee8d6b059a395c121829d0e0a209aa61c65b282953062fd8af2a97f0cbc18954bd864a28baa5dcadf159e29ec6018a44a9732a242d48a84a96f06cc0ce5471818e032c19d8174a8bf00d4074800ca70f0af40cc81b3032a09c4209821a84c3202c21f8721279e09842a3854d0aaa324c23184910782121c01193870e963a8c99a94150c6a1964a2f54158bc21a9409d80eea70f15542a68547103a1c843b093870c6a4cd432c865b0cae00d499490c91cae3f6c3d98867144635d4548923526454e1e2f080ef02761a9499a534586d65052998c8832956176a7c3c43f28e1098640593cf087e1c841309331268a179c6498615270e4534243874b1d460daca2194351442219c31a8f87288d4d167d29344a96b06fc18754b3907a4df2a58ca8d295f2a4ca56ca8b295307b4547549d83da2ae2a4bd15b14e14d16998843f0e42118c1e080230e96176c2f18e431a1e4d14a49c6551069517e9948fdb06d6219c5118d7526461b4491a8b00a68b18d4994932d294e2a446858af1268a2bd2998c43f0e424cc42f39387090e4e14a4b5331a932524a130c80b087e1c84a4e945f1f4a179c2ba923f270e0984237942715422a94355910284c31c843b0826126c252a4006426185be4cc40dc82609f4b3e949748fe10af152ae2858d8a84c3098418a54a9a5ee27daa2fc7211926118c1e08023004a176c2f1937b0d9e390c6b580070392517aa53cb1727664dcaa01c46f2805471632d91c4a94b21449f5d3eb142952764058487092a1d8421f8721270a20bca4994990bce18542ba938726c2510c3538827293a1f743ed92251b1617948d38d6b00ae003409d82df018e39ec504883ea93b20bc9b094430d4e209c7ff800d05c23b7aa4ccfa525d215e43378ef4a927121c9c2843f0e42324ca38c3c128e2176aa40c38706b551fe9f8859ca8cf0b7c0dc9340a7a32afc5578cd715654dee2ed8fe10bc54cae77a8314a6273654532480b887e1c84995880b0a8e15342aa8c9308c612441e084950eba4c4c44f9314a627008c98986351c662a4454a9315282220f418c937b01994c4e2f080ef234e04ec3528b1b11624f44989933d866203327e7c1ab1495202e7e7939f2802513c23180250782178c0118e43000e090c3a18cf700ae4cac3ae81f703ca4cf40a38667006a1ffc405544fa5d23c4c7f0c1471de93f3e995843f0e423f3c31a8fe10cb6195424a875d15222a5441e94110632) (ReplayFast.packedGroup 6 0x2c1c983c39118b92e3e41288212a2d05b62a3816708ba4994390874f02da10fca72416d8aaa00343a7845d0eae20946eb816703ee1c8498a816d0cae196c5c7416d892220940b381f70d4a4c1c20b816d2a194c562a688971d570d9c58a8acf16162c4456f85a5166d375e0b381f705ba3aac98a84e10aea48fc86d8dd72861543e2309430aa1b4944013531583ee059c98a8eaaa8eb0b7436181b503ba44c298ac5470af201ec04182dd08b6436c013948306dd3aae0b382dd03ee3aac2708c9321b61ba41b78d29062a03b4a864eab82ce07dc75590f7228e10fc390950f08c612442438023004a4c543ac875f0e8e51d4006951506f20e74a02cea3279e541436888cf139e285c4f88cbf14c22c2c58894051579545616e836f031a15baa82cea3279e2bf45818aff14b22ad41af87b5055a50d4a8254dd81d619bca6e5475a1ee451c16e888f2a320034751862d276a00d411e836f06f20e74a8a82cd06d64ebc14e81d10dfe2a4c4ec8bf727e94c560b39147262a1d0ca8e9475115953b63618031005e03aca7687e506ee064c38f551f8b5e256aa3ad3150e86059c8a3951d03ee10fc390947526694c56a878167228e07dc75590f705ba10fc390951d2a3e1d7400693150a9a176c3678667006a08f41b78379073a54946698b1514c23be455e55259602296477c8ab4aa471f140838cd6aa434d4458d86d5107650dc5668b150bf62bda9a8cb1b26a1547ea8e950f08c6008c0b3914703ee3aac87b8761001a06d487b9117116d54760b381f71d561c84a7a94f71521546e91a8a84aa3303ac32d85e0aa2f44c40ed8034a4470d9411e94dd0582488aa8acb19161a2c4c5318abf281a4a963da92a4a26344c401a5513903a395ca658034aa2303ac01a511785ba0e747f39116971f17545c78034aa1f059c0fb8eab21ee1ba416e845d21b650c41b78d292a1b520c38e4eab85ba13541e090db0dd20dbc694943101da1c7411d940682cf3aaca808167113a22645eb843f0ebe2a545458a4b150217145474eab82ce1d1c755550b88de53bc5508a4d14ce2a5c3db92c6a87f10343208ad714a617145574eab82ce1d647554e39806638e2755d501087e1c8475585e715263a8ca1f4eab9d5645ce2a38fa49d573aac0b3875f0eb22f5ca304eab82ce54043a3875908c62f5c3909173087e505425e93cf1d462a4c1b593eb27ea213ca75835f02160e2436889cd17a2391c4348a890c8a3aaaa0acb0516322c345898ad115f61aa42fd9102a2e7059ca8087470ebe1d642488bd703ee22a464983c108c600940118213059a45cc0e4818d0316001ca6194150c5a195ca84c29d0069541e5478a4b1d762a02697cd2f1a3d3e8e2a3937b1f464ba2a4cc0311de945ce130856f062a15549bd4bd782ce45cc3a38bd6a2e722140b34c359526282e53f8a0b15fe297453b81ab02bd282e5058a15129a30d25ebc16717ae54043ac9172a8fb23343685173952610fc39091730bce2a345479043151550163da8db2a2e7151ca4c4bd782ce10fc39095011926118c1e084870eb21d7c9c28891111e2f5ca3e91731542501454f8aa315322a6c3549502a2e745cc5638acf1592410c5655173a2e6541c5818b0b14c22b7c53d86a90356540e2999502aa0f4e6450a899b1b3e2b5c56c904315b545ce8b98af4a8fb2f5c109802304c20094a83888f1052209c298855528fa067c7518a89287e2c0c56f8acf2a07168c4e94bd7911e53aca818bd7158e2b3c5648acb14a22ab453589b38f1626ca5ebd4c129f645cc2fd8b0314c22af453d86a903562f5c4e4517395f22bc452b8a7122e62acaa81c2130046098401295032a0f20849bd831503224242a81c88f29d620a4413855528fa067c7519503158e2b3c5628aad0daa0e044668bf8aa073a8c9e794c129f6540c2fd8a61157a4fdc15687b5139e54164f887f2aa072be45788a5715662e341c082ad1a5554063a98166a9ff530456454fd90162b7aa7dcb110bf62bd2a60d4c1161551f6011856f1122084a2b7c315061e0ce40434261904a178c3678d6a82cf1c8413086e902ce15bc3ab947d15221834a718b71077242c49e6547d82ce15bc390947d1522184ca7bca8528f348d4541456f84c21cf42b75475905e4e143848dc88adf09843a7856ea3834704600456f8ade2a42a2dcc0118e2352a2b7c56f02ce098427086e90e42121c22f875728b615344578edf28ea094ca3c930d0b32047c40f8049061e02ec04354798a9a1384a3a9423103e4c32a2dc70d0812506c12994791076516c039833125120c3aa3cd0b1284551ce54c92351535102641e83290811506e5569235155d1c36a0d94568adf059c130856f08be1c329ccc853289a299c6558a96965f51349fe8a668e1b13842f386e9087e1c84319947d163620ec58a8acd15ee2b746cf899b142a51cca3c456f82ce098436e81f70e42196438684950eae1d3c2b78897273115bea7b86590d42225c9ea883d06322cbc875881f0add53e6427877d154a300455c54f78c121384a0482531dbd502641e840906522a02204ca53246a29420b3c40904c2059ca048860a9eb153432a85daa85736c453f4f3f98a23cfc43354098e421d5c22e874f1ff20ed498b93c082cf09843a78166880b21ac3e294e882cf059c204840504c11c1618c8316880b1ba439087571522))))) (q (q (q (ReplayFast.packedGroup 6 0x395c3a98ea327be0dac4338a23144235d45fb93f527ed395e3ac83a29c830e8c0b6816703ee2184720942f290e0b8c9284e419e2a43dc3678e410cda003417191990069390678a85e301ca1b3c31a843f0e421d6498f82e31bc20dbc11d823d0336009c01a850d0a22199c32b8f5f0ea64f3c751845b26b23904427835f24ae38fc4e689d517a2234498e43a3a9921d741d14c4583b60a721d1d32f02ce05b4a0f8f150bc6039472b902f269a375c39088610c6a10fc1bc83ab0746009c22d94a7262e29e452f8b01188a2c22997d4c90eba4cba9efcb0519a62c62997d34d1bae059c0b6941f1e2a178c07286cf1cae4cbc1718ea303ee10fc390949306de37844db823b033644c401386670cae116c9d8d52116364d449d893df1076285457b921315995376a92931719a62c52a49c43f2925507e0b3932f05c64d340b681f7087e1c84a43823b06de0de41d5941ea993395c9a6902f02ce4cbc0b68dd703ee1c84a648f150bc61b3c07294fb10c2059c0b681f71bae395c9a6932f205e532478a85e301ca1c8436794fb07461c84a6e54fb8c6a0b8c21f932d1c824fd41bc836f047608f4013803508b653b633386572669390650a8a0f1aea2f447648e40a9930b8c390948704760dbc1d5839f27de4d06825883ca05f40bc3ae902f02ce4cbc9a68e5703ee1c849a0888705c610fc912823d06de524e1bc941fa83e2a4a9a0c16705c605b40fb9331290e206c11d91c7268140be0b3816d29c203ac99782e3269a395c6eb81f70e421d8424a8487270a524c3368035047a532481794dda0963d8aa64c2e329c203aca49866d006a08f41b7837903b6039421f8f8708b6009c0d982b304360c6441e94a5962a334c580549385c610fc2ed9487094a08ec1b7837907560e7c9e78a6515224c3ca1fcd7327e94d363a7934ca683059c0b682e3104e21d417185db290e362c11d803326814d360b3816d0dba4cbc17188271cae375c0fb934d287e4d2443083ab2926521aa1fc757287d521e2ed85df09aa0394013543f8dba0b8c374872108ba50fc78a85e301ca009c11d836f073e521aa1fc2e30bb6177c6c580e50066009c0f39222a69b059c0b686dd265e0b8c4138e57269a21d42ed534da9c2039436e82e30dd213546c58027006608ec10b532f82ce05b4a17931f9e2a43dc00652ab81d60dda72bc74302da059c0fb8e5725d203b4955800ca6174d3462652ab8d860b8c97480e508b6009c11d836f04d64cbc9114e578e7a05b40b38dd7087e118c1e08487004a1d2c87b86cf0bb6073c72b94c8a50f0b8c36191311e5b078401a4e57905e19b472b88231e59395e00686c322621c2c72b522384760672796d1e922ad05b6911854708c600946eb816d0ebe073c3ac849500460f043a385550a9a2094410843f0e424c7c796889d1092226c943930b29ce4e54955530b811605d406792ab952a2a2c1b58a8d26423a8c95581d115120674a1f822710ce288c510899b11da4c2a9afca8f137e292a955d3211abe1bfca1f89d917ba40ca796c721087e15342a3816d24461d6498f935f255615543a3800d279e375c23180250ebe073c24383c1092220940b381f71e5a03ac1b885e106f218d454a88511a470dac6914f2d9e5a0de4a52535fa63e1554911854702da1d1c3ac800d08c600946eb875f039e008c24383c10922059c0fb95191e5a22a41e2531f82da151c911875f0eb21254231802500461d1c40e81671bae07dc21f94dd110a223c75185470aaa022c2a68825103a1c849e7884911220f14a82817506de0dc436880cf044e17544e689d52642220c4f188d10f664c2e5d18e80a4471d4c0b64f2d904a20841b88de10baa4c7c8984d3f8efa34fc62e470f9cb21f8a0b6c54d0a8e059c6eb843f0e4205b4387922310c20de41d1930b110e1d7444f8b1b10762c6c9b98a5f160229e4584935f188b06ac79687c5216a3112a6ac97119ad4c2e387816d0ec2059c9118547090e0f0424885551bae07dc006930b269218b4a8c93b5171e00d46f3820f29a3081c14e530b8a9a488c2a394d0a44707dc0b3816d0e1e488c2a38463004a375c3ae81cf0a9a008c24383c1092214c421f8721250e4c2c7518b1b26a254849d88e3f139a27544fe88d129aa0bbc66953b1a7622982985d50d11560f12911c70f0a8e05b424a8487078212442aa854d1bae059c0fb843f0e421d84911800d0c5a4cd4a8c93b5006a2e3c11e81db041e0a72911c81d0a8e118c0128023087e53749438ea30a9a151c9118b8f006653b458a8b01261629e444b8cd307222aeaa76d425112e0f141648de125ee086a911c54d0a8e20940cf8de72a420dbc44b83c48e1f151c0b68463004a121c1e0849102ce375c3a1874b039e53b44309223269254642aa8821001a544c32b870ea9db05b42a38463004a375c3a581cf0e86121c1e0849102ce07dc21f94fb0aaa2094410800d29da544c54887210a8e153499a854d0a8e1c8432b86a5115e05bca6c93c4a9f705b4911cdd70a8e118c012874b039e0f042aa816703ee488c006416d8e7a05b292bd4fb15951c3e92b88251042178428983650e1d495e41288210e1614440ce83650bc1488e412881d104253749118de124ae44c2911c825103a20849118377033a17543858882aa1b546441288211bc244c43ff93b4a9cb23b43b75315956e) (q (ReplayFast.packedGroup 6 0xdca468c5c711a222144ea4c2399d214cc40c49d591a2171c4478705025a179c21f8721184627543af8747112254149e78ea326ea1b42611c8d1025a48fc0fb85cb18462f5e2288bd698473fac2288b6e91a31c142e3812d0b9613842f381f7087e1c846118b710c1a184c4688e39001627543af87471df2091444e82cb1f433c247fc8271033e2a247518a8b1506540c5424f09aa16506277cc6351fd60b3c5468a9515063c245424c419092106a468c12d0b9607dc4684c2393aa1c142e3812d0c6a179c21f87210e8e45347518ec9286a2882468c1cb02cd1c163ac85c7984619a409687050b8e310430688d10c6a10fc390845326523be47d08b169df318d441d8d0b27662bc47d58af49d8b0a54148908e98831c143f387210eba2a447d38ef914952e261d58b88984704b4382860d11a24fe2382c8d10b8e04b431a85e7087e1c846118705266a19a42299329279e4d84996914d109e283c5e88d0b1d891c1609684e111a2308c31981210236047c01085c70016172c31a85e703ee10fc3908c410cd227548a687430eba0724817907b27761c14a59502f8bce34a45498edf16122c047c3c7c50219310609688d11846171c2f3843f0e422c6c229943926a250dc71f4c238d3204b24eac4530b8d234622885c7825a07dc0b384e10b9643542e388d108c62dbc81748d18b9648fc0e5c16d16da3faa0b6c2e304760dda096c16d0012154c216843103960d8c09685da86c721842f186cf26d20d8c84c412d9f0e05b421681cb0aa6002c00481f7087e1c846209065111e5384336866f0cd24dec7219099006a0084087824308a61254228875f0e8e072444882cd1d464f3ca8286d1139e27c44ea88d1260207940639321053a1ecc09691b9062a0b3c9378c231b6629828dcd3211d464f3ca8286d113aa2344532931325fe52ea832cf870c6a05b40e5843f0e42114483284530e8e50549a28a92a0cb10fc229875f0e8e22a48dc4fdb8a221f92620d26102da10b42a985e301ca1b3c7c381cb03ee31048048fdb0cda19a401a84510ebe41928d1c2dd104d419622993cf001210fc3908495089e1d1c0138ea32a0a501411c86d106f20dbc4ea89cf05ba13f446889f12602022c5498271018e468c14f9065151d4bfe9888a151aea266c71e812d20664d1c5634fdb988205b47c381cb08a61d7c21f8747237131060e5889124c205b421685530bc603943678f8703964bfc62080330cf21d7c4168fdb0862209c27e844f1c814c7678c8a88988318d401a8511086210ac00593fb152a10fc3908ec9144628846ba8bf71526114c9e78ea318814bfe228816ca4df4e2c97f8afea4c305b40e58f8711521d7c2a9888f086210fc39084530c6a46e4415882705ba498472393e3163149869e78a23144235d45fb8e3d16062bfc5399307156946e654a94af275d3f6e37484571c8349a472080269f0f1d640e5c16d085a154c0e585da9ec7094c7b18315061e037c19880869ec7426499541cb82da10b42a9800903963d8c2f186cf213221827b1c16d0aa61c847b186691fb6114c7c34fdb9ec619640b68669039610fc390889508a611448dc4f6382da10b42a985e303964dec36781f708a649bc45780091c86043c84c8635087e1c847b1849508a23f6ca7988ac9fb74ca47ed92611f413d8e39088ad0cae00d415c841b06323d8a937c1f702da072c21684530aa6178c0048e43021e0084367909926f6002c21f872120f61d0c3ae926f039250f49be526fa7e62aaa83dc721115641ec3ae93bb06625042930d30127fe4f82202c40510cd072e0b6844f03950e8e53581ab14a1072e0b6842d0aa6178c07283a303953e865808b0f0ef63e821d1d26110c1072e0b685530e42072c334845307463e1e2288f86874705b42a9842d0bc603940e586690cb21b3c33680350e860e8a8ccd19917610e8e2298431087e1c8475184512a42067c227802704720adc138887506c6209a0e5c16d085a154c2f180e50d9e072c1d18451089e1c8421f94ed006a07dc01382390e96517416e9251a1b60dba8f2c44f004d466627e836e9f432c045878fa11c793a061cf8e409caf2b2c91a8ada9c8308e493743a3839618d421f872107463a8c9e7935714463b2454a43a388a605b20e5c16d085a154c36785e30e8603940e584530746113c86d43a38e4210fc1bc83a3089e49a20e5c1f70e42072c16e836f1c822c5c41d883d27660c6422a830f04be009a720c2dd06de089c2298ea3087e1c847208b1516122c0471f87810f8a27344f1876e9c830b741b7844f0e42009c11c80350cce1144a14883a83971d740e54b8b8472534413841cb88a63a8c005843f0e42072c2278451004e2ec411c80350cce195c9d843a3a68252920b6c3a302da059c21f87211c820de472b85db0bbe50bca438b8b094a362c1b28747075609ac3ac80331d024f3ca1f8a929d031b748f24e579c820e8c0b681671bae07dc31a8f1521ee178c36780e506c60d9472b889d0756221442188491132226c9b4902f0d4e00343a381970c5a3a043338035053a1d7c1664e818756009c21f8721014e116c045849501964c8454a836b1516219c5118d7513361b443bd8e809caf059c720816d1e2a178c1b183a31cae20a4817888d06f210fc3908a9327d64fd2817c6dd104d395e1d18e4106f21d1c31a843f0e42) (ReplayFast.packedGroup 6 0x32817c4170d4907de4db81f7038d3e8619891669ec720941bb4ef9a14218ca755c60b2785383e8e381c69baf18242bb4c2385ba151c00380ed16f601ec43f8611038a50c25ebcfeb247d2ec625a800c971712d401a49d1804a46b243fc5e509ae436c386cd2906ea0a4c11f47098ece209c37985530b8f06f400645278ece209a1b3c26b078907de135837282cf336c584412d83961d1c0e585c7025a179c0fb843f0e420d9c417906b02ce18343098527273e154c986887e82cf07dc0e585c706ce20bc44194ab0fb61c2483591e7025a179c293870d02ce48142288721087e4d8499a874b0fff225ca04470d8dd2324c2a3842c8dd3154c216c03501d617921b3c1cb025a1c3430986e90e8618343ff8167085618642a985c7085a17948d3800901de0d9c58d85e7087e1c8438346e9825a1c34309860d03961ffc0b3842b0c32154c2e3842d0bca469c00480ef06ce00bc018800b09c21c8437487390e7e518c45a8f63103e1f9496e47ff825a1c34309860d16e2072c2e385e703ee10fc39086dd0a4e121c3a193a310fd1c360e585c7025a149c3ff8167090e154c21685e5022a469c00480ef06ce04ec2f38451087e1c8424a87430e964d8438388af0e1a4cf4a6c47ff8ffe072c09684e10a4e07dc91f85751f4e179c21f89d10e424d843a58ede93a31d0c0e547ff8a4e04b427084870396171c2f3843f0e42118c3a18553274650e49b093cf109e28546ba93231c7a48d456345278e7a072a1b3c83317d1072e29387ff110a149c3ff889d0b8e072c09684e106ce118c2a98bd70ebe1d641e085e50c1a18645b8800b0012179c21f872113a203bc01782cb048a3e824e8c5c7039604b4270836708c6154c3ff8bd70a4e183444e83c10bca186424a90f90bce10fc0758ea302ea4c044249369019a0b3c9908a8318462a123ffc1cb06ce04b4293860d090e179c21f87210ffe4e1458d88870e0d1ffe0e58367078204b427084630aa6171c293860d0c32121c2f3843f0e421ffca238b1b0e0e072c1b383c1025a138423185530b8e149c2f280090c321ffc077802f0c1a121ca238b710bce2c6c231800b087e1c847518245286e27447fc8bb1033e4dda4e8cb1b107651a23ffc1cb06ce0f0409684e108c6154c2e385270bca2dc4248848703ee0eac07587ff0ec218b4289803505662e2a3ffc1cb06ce0f0409684e108c6154c2e385270bca03ac5b883ab0922121c0fb875d0ffe3be48cc4527825a13840e5836708c6154c2e3852713a2223c8c849d193a2072c09684e106ce149c23185530b8e179c21f8721232222a454993eb1d8d2f5e416930c93a3072c09684e106ce149c3af875908c6154c24883c1090e171c2f381f7087e1c848c885e50c1e03ac013862d0a2600d411c88a90c5a4f3c751914d286a0dac9d789d913e21bfc0e8829d053e4dfc3f98afe8a4f04b427081cb06ce118c2a985c72322121c29393850bce10fc3908893279e3a8ca1c89d12649149e09684e103960d9c23185530b8e464430783c10bca125424385e7087e149c8d394470e423a8c5eb8761269622bc64794d897af1c848a6875d115650249be4b77995629ca293c12d09c2072c1b383c108c6154c2e391910c1e009c2f280eb0922121c0fb87210a4e4fbc3b0862d0a2600d441e82b317160e94934904a8a4f002c3ae81e50ffe149a1b3c36708a65402382cdaf15290d9e3a981f7025a2f5c5b886dd0b8e23442e883668dbb20942e78fea86cf0d9c2298bd70b8e179407691e90922121c0968b7107561b742e384e103ee2ddc1b7851304721c125ebc3670e9e072c21f8721090e114c3ab93851bae3aac44b933486cf1d4c1b3480da1b60b742b745cd905a165a1b3c74f0dd2171c09684e103ee0d9c5b886190c1a22d47208487092218b42e6870588a634e440643678b8e04b427081f706ce009c072812106e2209417182e528a90d9e3a785c7025a07dc24384910c5a0d9c2e6c5130b9a1744468436783ee04b43a784531bae1d5c01081cb0dd2171c27087211a721c14a1c83671c82203601a80eb02da0032382c75708a61c842a6930d001a207c11d836f24d24c6236cc853109e47441c886d88a4f154c2f280eb0e0a149c70780348a4f149c9da4705901a0adca4441cba05e2f5c38285c7025a419481781f7105241ac309923f0a8e179c21f872108a2072c07693cf23d24da4362823b06de0de454993eb10b141ee0df8312a05f1c142e3812d20ca121c9428609205e184c2f3843f0e423a8c8a6943514424d9476450658ea61c12817c7590e093e9ea1882dd04be4942382c12d0c12184c2f3843f0e421c1422f8487270a5254228870503ee171c835881f025a138422f8487270a184c304923f0aea185421f872102ce435424a80ed01d64c0444a8175018e2824006823b06de0de441d94a48e0b04b43048613247e151c2e385e703ee10fc390870508be121c3b0849108a2059c3168ea311a2510c07685d101d6165c00685131036207c01a823b03b652da77cc23929111c162288705025a184c22f923f0a8e171c0fb843f0e42059c6eb875d11a203b400682e304760dbc1bc94dc91a317940b68feb05ca501a382c451025a48fc27081f702ce49a45b7837106de03b4a4145c78b8e18d421f87210e0a234433487530e8e2a545478ea315164f9c72349d5a4d2))) (q (q (ReplayFast.packedGroup 6 0x1c8419a801526a23a8c7808ff925a23fe429480150c1a126c7fb885d09cd3fde25884b309053c0630688610ef24d5c0df8ff71e014d5e1b5830f151e0b74130942b094a288447690de9e03067c0df86d3004e27342948bb50936395c780931ea6a30cd403e816b1c054d2e99e81ef269622d29a6c52f09354d2e2a686550c1a177ca7a8a8f06d6129486f89e9144a21a4a1583c721c2451c0728b909a13151c07682e51a11485690a923ea67b4cf454a534995e616a456c52efa5a64bbc22890b0a68f07b457a52efa5a643a49779380a56b076c95a534583de2a3a99ec1ef02ce52c299acac92a3e2bca670d1a708e63382997c81f1b9642c2996d4f915254cae5188a3318022912994cacb03da2b3a971cadb03da2b7a965ceff25c622e2911c80510c107be0f78a94a3bf0b8c9115167930a0dc28a4c29306e133962ed8ce50bc144b611c836ea24b14cc5415123800e021a83ac32f037e086a0f7c75d03dd3e3667b8e3f85ca209a6ebc37b063e0fea466ca9f05a229c23f0ca6718a229a212ac7e1119a0952684c075259532b61d281bf05ba0c3a5c9c5310bbd26465518c01156d25f608f802692f70b748ef802692bf06fc138467f932219fa0f7c1ef152123c61729166898b0f3c26247778f9a11a437e467f969614740aa86928b0713ac37e45639ff221820eac1d50f9e44ca1ccc399224513de2a38dd683971c8421f8d09039513ce12f9148898b449483a4425888e1e5436841ef83de2a321ebc4f3206d07be0b38721265207bc52543538b0a20941a841ef907a0ca40f788a1150107be1a987c510ce357c51181ef1aea44b21a9c3290f8a3a8c2dc83d713b2288466d883b177e4cac4e688cf13c60d4a1ebc5b9139e2fdc41d8a931c7e3e346568cbf099619fc2b1810b1ef10d4e27b858306a609fc5c984c5084611ac257895912f50d4e27b8139005a23bc4af897d07ae109423588f108460d4c3bb532b999a07bc896d109152516164e78bf72259109627b858508494ca60b38a8aa5a3138c0e551ad80d60e3c17e4ee38276043c0b84773835644221a8c8ed17ee32b48d68b9a83f728841a881fa8db711cc006432b86520cac515455b80f641020b3ca9515221d5c98c874f02ce156c83287210db62ff437383bb107a1ace18c86b31cc51b6e1b586db10c20de41d98a7f285636bc51488d3151e292c9688a808db7185c5b88ff9038a1bcc41193cc82cf1d3c2ad81670ef21b6c5fe87a30dce039430c83ad1dc60b7486e8c071fa60dd420591dd044e22d46fb80350cae178425287729bef00c432d84388ee70dac6fb8a2111da1dca992c4a50ed937de9288df71d914c8e4f48a249bef18d41e38df70bbd156e54a855b15214c7e564923515b140e658d8b3d1411156e98c90390e9e419439087570ab51ace03e83168ca71acc37e455b8b720dac5498a7f107620f47318b3d0ca628845fb948b10a2213c5468a830d62156c1a846539d9249441e983d5151e2a34a458a8309da194a59ec5471679194e68585a50ca513b627684f713e6276c66d53198eae3b82937c547010649ba986c38705a20d5288bc5470c1243a2832c6e5039540e6771874f02ce1b9c37286db0eae22bc81c87ad0046136427290f725ba445a81cc39d05ba00940108263240a165481c83db07b2151c0f3922320c94bfe2a69424a5bb151c2bb525186d621a2902c39f2373098c1b7510ba47e3292835c4b721ed31ce07283c497632ec49ce41f786d212d42f2416795221d5c0fb86df0d7e1af4411874f02ce1c84639934916e222d476f800d18ae03b42058fea98e718348a38c7283ef2a443ab8167025a1bcc25f874f0e4207dc0dd8b71269231ce451931683ef1bcc25f89b70c5a071c13588610b2a183445a800d136e071c13585950aa62d440fb898587b60f6401a483585c60ddc14e95108b2b0b9488544bfa28e07145b841f7838e09944db81f701d641aa0b3ca950e9e1c842dc836b1dc6165435388350c6a3b245118a21144a276c47689f518e62c245878b150ece059c6af877d006e1db43b787f109d212fc21184af03062612639c6df05ba1c8441e831918ae0c4c9ea88c980e61d9a41ac82105ba0dac41a8b0f162a1d9c3be916716f60f1c2f3887f98e621a241ac6df0d7e1af44108fc9063243740128709a4c200322cacee30e9e0dac1a5812d0e4216e437981c30e1218d47648a23144228944ed8bf711da27d42ca8b0914be2c3c58a816714021df4358930b0eda1dbc3f88bad09d212fc21188c88b2b04b437981bd219204b437981bd038a0b74413872110fe46e4076870d061a016c2ca8834a3730b748dc870d0bc6494486d51b9825a03942eb802709ce122c21e800c90ff0b742f385cb247e3aac3868cf127d91c26771812d0de606f40e282dd0e9e1c849028b0f162a1df443f881d0aaa1c2243fcb1524c200348dc9261001a0b742f3887f0ba2213c21e8a1508ca276c0b35205837a071439090c924c2481441d526fa47e15f2930c2dd01da21fc5bd5205a4c20b7443f85d1247e3aac90252618bbe176c072802724a312cc006520596360034239843c9dc71d5c77151c78aa646e62ef85db01ca12cc01351ad8bce466625285daa2cf03b45bd8feb06e2179491f8eab0242135c319514d8d7a0032847c547247e15da835c1e52a11419601a8b5196a2) (ReplayFast.packedGroup 6 0x2c742cd932f0a4f25d42934d678a1e481a2c8c7210b2250948e793510582059c390854d1062166c4ba8767104e15349978ede92eb01446b385e509ae177a2c8c975100a473c3f1802f26a20b0483281670e424e742c8883127154d463ab82c0a63f535c5364975900a0b0483287210eae473c4ba8590a39f0b043ab816720ca1c842c8919988ee4e1272bce21104e0b845a84e4590461b7c187497582ce15344ba88b694271ac47224975906225d46e44591907640e476f42c19526059c8cc8a130582201439087a7279e04b441d8591106253da2c8c72102ce20143b08897107a0c647518a8d0b22220c3d987e3051e00bc14c8e57270a473ca6c849726371a8c8754e578e42119424786fd043627640cf89cf17ee4c6c60793f515420e0455a45918e4220f418c8167112e201498f8e5728e6506c2c894d90f6a446400a935127be285c99a86a113d24c94672531f8e4220f418c81670a9a34dc9c2859b283e309c247848b051a4c7c10d904b037e3aaaa0fc54d0b3600d404e93d4a7bf43ac99ac13f02920332438d1ab10e14c7e2ef86a5234e05ac7f251ab909e214c8d5878b07022ae28ccca130e4246649f6498393060aba8ccc8050f4e04b47518a1305821d840b38721283e4c7c8cc8b07266a2bf28ccc7b3233215349f45199a79e465c9ef89e7142a213c2f3925723320d7a9efc9db0dfa4f7c9ab541f90624fa29bcc32f26f14c7e98f8166942720143d3812d09ee284c549538b8c2218542a38ce0942720143d3812d0a8e0b043b08167283e1ecc3f18873005e4e2c3d3812d279e3a8c2a387210bce1854308884f0a5e28544ed883b19c24d2450993df0df933862cd8ce12709507e40288b702ce1c84a1483e1283d50a640288b70582059c3909428a63f4c7c4415429806a0f7ca0fd3cd27d352e441d537f857a106a98fd185116d25d61ef8d3700690b060b3880526fe2c74291889712ea1e9c09687610e424fa498f941f0a4600c41608ce5021e1a92a0fc5071076473e8e794d8a82b2fdc476876d0f6a2a9488c8ab8a63f179c7638a1513b620ec72b931f29b234649efc01519d94dfe4ba8721284a059c58ec54d280925d640287a7025a1d840b387210a8e50143d3803126fe22dc9ef8ea3273a25d45838afd2692256a4bac8b707e215649e787a703d6179c91f9443048e2c744f389f3142a213c5888b0315521ed43b787f321be08c415789751add2c7615e8547006235d441d883d163a284c18c857b176600548eb8075033e086c20b8b51032609c2a02c83123b5475e8eb8a12a7bf151c0198031103633dc9ef88830a16176c2f2861501dd4f7e67b8547081e101c9ef9433247e17945c586c503360644138537f8a8e18249bf8be4a7ff008c2728ce4a7f30f9400688f18aaa23c29f9c79d0f52039488553e7827600d29f1c4d70bc94f7e6529041028a3bd2402c80515214f364188dc8900b059c44a8804a7872b3c2d28ade97af172c5eb53bb96f627449304b7796ee2ad29dacb8b096d34de33481491a6d4ece5fb8a9327633b1ca75835f0f0244645569213156520160b3880511261c849d7ce91150520169d78805025a1c8441e8b3d25054ebe390875d262d4e7ea268850a73b151c9c5c5df26ff3bd42be4c1981b63064158537d976e2992937c02124dd4dd640f8310a2671a448995357a6ae20ea9b2c09b001944ce5598c01153d3a466858a889d1727744fa87bf226609dc3f949279d223cca0b3c167152907be493896e82cf059c0f78a8a977f3a2c2354983930625024b5c96b177d07be0f78a909bf316c418e89cf17ba252c6fc8bb3195e3d8414188171e554d863548bb305061b429acc53313994cf62bc937725b9237646e8976842b3ebc2bc41ef8e424cf410a81ef26b24d949b04927924e075a9b0d36126ea3edc27b93779f5e4ba29abd2d126ae28d29bacf0110754d96a5e883ca6c329ac51685b310754d66309860d14ca2a0c75b93579a1628ea9a2ceb714814b462da85b3158944562a685df0b36014484c4f0194e216d451641ef83de2a4275ac77b1d92357c9858a2303a20a7c6ba911504353586148819303d127367508eb483df2a340b381ef0ec24cf4780934526b2358435488a3067600549688cd11636273496e4d618d52228c19d80150e422a249ab8d0b150615744e6c45b03961eac4e682bd04da2ed46b0821aa6b34cf47809359025a228c39092d125ba5092968d33d1e02228c39092d0a6b304b4451872115124d5c2ae9340a6af1c8430993419a162a0a780cf01152148ce1e78e669e03085439093408b231644919941a8b2329ac91a8a6c842b2a4499e816703de1d843908f010766228c9b0935910c236b49ab832f042a315c187831705c2098416f8087280e157210ac2150b214d861d988a3065e00549b088611b5a4dd49bb8fe7061e0c5c170826105be02049b2800ca6ef06fc41d802709c640e29bacdad002a0cbc2c092db0b223f9c187826121624d968c983c10866126a2c8c54d037e06d401384df09c6136424d85e30bb611cc2c88d0f00194d8619783b316e206fc15e9075061e0b7c0f4829110b609c29acc32f0766184c5b88619037e51ba780c1ef1e0222d29abca1310754d2e81c883aa5a3184ca124f018e423c0488b93d49e034cf49a5816703de1d843908f0129e146668cc90de9e03)) (q (ReplayFast.packedGroup 6 0x50d62a38613286715e47d1857685832a6c5608ad5155e3b0451b41d383960b0444281d280832ad40208a4ea8532a845268a67258e2a5aa0fcad714da2abc9638a52a837343ca00540b94e629246d98a68a7234e4456554018012155483685e483a70b043a981d2a22b2ad45508a73160a2b1c5788a3d079a3b0283dc46f15453e5e40c856483a70b043af81d3151921b62998e9e83a70b040e58899151e227444d81d3105a15342cd8b270b2e10cc28384b70046185ca35458b95362aac5508a4d153e2a5c32082ad0ef64c2a0e9ca7f15122a045258a8b03a62a5454287bb0c8221b20e9ca8b150a1c843c7878d0d522a5454187bb1b5e352c32085330b4647d44d48a23144e074c23389a711e6271c7ab8043214e2d820e5ca8d05821d4c5498a8b222a162c160875f20f650047cb85470d522a3c3c5931314fe502c532939f289a28546ba81cb1a1a15ec527805d2362280aa05c8910581500627b87a7025941ee2c59115058241ec3af888f11222a4c9eeca8b14ca29fc9ee878b273e28546ba8d0d14954f765528a5d24ae29dc55c93bd83560c6c0af507b85821d7c2c5911528c138de23b8473096e2c9a620c29703d12ea658887bb1631275e57f87bb160921565548acf16322be45228abd14f64efc760458b85821d4c2c548438d7e38da2c5c2c10ebe162a2c8c55b05c201ec83d923e8b17162c2a385590582445439085b9108620a42c887a7025a49bc27b8b3d0aee15ec00b85e70c2201ec42a837913ae4f7400649d7896a14bc24d910d0866209c2f294331ad640644414855a79e3a8c5498855142a285c4ed89f513d22a245478a8b2206346450987b51e46107c2788d6f175212ba421c2c1222a1c8462083331086275a620d4af2779275e2c582c10a8e44543d3812d0af601ec2bb8611167a005c27b926f279e3a8c39088b304a6388400684b50a5e126c23284330bca370ca198c41053e2a3c3da89d70df9162e16087530b154f4608a8d6a9b370b7c6cd538b814a016a2c5ca930b1616449c58a8a8b230b043af854d058220b42cd8d4f265e2c9c23b8473112221249d6859127b94eb69f889eca71744548db537184ca099c18a458b9526162c9c5937115154e2e44782c0a6e30b043af91150b160b0439088a929524ef2904d209109d46dea548a948b172a4c88a8721279e46dc5528a9b15324cec5508a9f29d61ed403085a3109e190c50a8a19134e271c2c581290d2146de160875f1516445416091b7152a4f3c751872111224ec450a8a171432286c6ba89c711a62a045418a8f1d160e04927c4251efe2a12901cadb1596263457a4f7f8d5235d436884450a6623cc16c82d714962a240d188bd055a168c853815b1efe0ffa8dbd115295245be57f8af106be2b5c46ac8d519b144563ac82c0a0cb062c0064e57956a4cfc8e04e458f8a4f426e4c19f2211359e5678aad15322b1c5688def0f020e2a695c507164d33869b88b04964f176c90185e485830b0454849e393c627ba58ec5fb236d21ce7978adc8dcf0a943df8d2a8dbf1e940dd86f28d6706f486442c182ce1acc2a382c111121534a6646b38582059c4028889163a419439086df2032395c9d686e70bbe176c439850b164e338458d86b299c333842ed4b27900a1b7c80c81670dce0b044448b1d275a419472b888b164e176c2858ce1a22a177a373c805275a059c1608889163a419436f90191cae222c5b886170c321e946b38b27038a0ee437988230dcd2c9e73e91ce90ef40f454146e78d7a0c548368ef50bc91b7e1608167100a222458e888b20ca338472285df0bb64eb46e486df1036207c43b86e710ba044c1dc8ff90de60b3490684b1037a0794121829d28bd1b9e4308bfd0dce4e2a36fc5df11122c9c390888323c21ace77a86df22de35ac43086e70d66210236fc721104e1b7c92788409b9322245938dc8a75b059c16088890eae2c729c5c11106293916160816711122c74445906516e21e943ab938b0772071437988230d7a1afc722831506924bfe039800c9b931c849e24ce182ce222c4188dc919c2177c2ed93df222933860b388311b92222c30b861927be338272bc61327392c763908b1d0a8e4bfa58ec2c102ce222c4028b1d2032059c3908e570bbe176c2859115275a509288ac8312229395e4028b1d20321d8416081670e42179c3098b710c2e18646b38b1b0e0e10fca0583b9037e473c18c9283061e0054411881f1cae1f8c8bd828f0435359e6b38ce0a22b166c8d380230b2e11cc25b4b1d900a0b040b387212836222c58e9401222a4d2a69bcad90f6a2b6a58ed41b100a1d841608b71077206fc30981670e4250945b888311b9234dc42d8b1ca837201416081672716500444592dd222a502e82591cea22b177c418859b1a6e469c88a94099b5a21829efc03128154e2e160816711160b0430c86170c26059c9c580332096473c670c83119c14e2e1608167271600d48258d370c26473a69bc8311a6e37229c5c2c10c26059c018904b07ce4f348e744b58062002425a80ef0bc94d461358113004d481e5448a8314ca32bc51751cf950640f45424b1d9eca0f9a3ffcab906f629da2c8c213096d0b06160859126a23bf40b38721163a15343ff4b1d82ce164444b8167058216449a88efd0e422c744189408963b059c160859126a23bf477087212812) (ReplayFast.packedGroup 6 0x1eaa29fc1d31136227479a8dff0396179c5b8885f10b614fc9c8833917b6162c0e28bcf0ddd162e19c8a951d2e2a8c54f8a9b2676162c3208bc3037e0b3c1874e9795063a5c19c8a9506d636c45118a831336212c9ba805d19c62a129c8c53f03a6216c42f8b7111363cd40e59391038a1bbc37a882110464db418a8017287a17948c98d8b28f7141c25053918a7e074c44d889d1e6a37fc0e593910a9a29fc54a836b0e0a36c451488d3151e51ec4168af3156e28fc93e8bd914b551ee6d88a2313b65224a41947b1569520e6d88a2911a6288c4ed9483145d5226a3d8af0a90720b493e947b17b22962a3dc82d131611942cb53918bce226c44e8a9514fe0dac9908a85271b36c451389c7151219043488a2f02ba2a028d9cad11c6e2aaa7c5c3cd1a963cbe79782c09d6b2ae41e693909c6f2b845238a7d157e2bec1e58b128a7f074c5b8885b1136227479a8dff039638dc75a94e30682070429f86ee9d6b3c241a08bdb152a29fc1b58f0906823a8c9898db1144623cc00a8a8f271a2b245628ac1158e1c8c3208eb49c6f37fc0e9885b16e2179c44d889d1e6a072c71b8f8b236607049c4c3431c4d46ce2a6882d0dde1af42cd859708ee300a7c5ca7f08de070437786a71f1538de0e986170bce226c44e8dff1e6a3a8c7c5882d0a9a166c71b8596a1b33634540458b95422a94391858a9f174c4c9908a7f28d21c14160853312ae27f4510899726c6159c523806914f93cd644c81d285830b045364dff910a074a6edd31314fe2a04664ca8314ca2a2479a8a2e845730048338f8a83a708ac2a6882d03a6072c2cd859708ee11cc601cb2712ea362c25b87670465249e4938ad0929337540e1822504420ae40f44927957e29f458c8aab15f646cc523422b929222a4115423389b21bb2115ca93150a520c0e581d3129208ac60181fb066608cc54f8f510a7f206c6354233951a252460181fb29062a3c6bf80a907e21eeca3d8a231442289c4d38bf7138e249c54441fb91222b445648acb0f762b04562864110ce28844768bf7153237fc9c4877d0ede08cc0fd853f199137560de90d8924f37542fd85a30c82376c4934d7f951a4c8454787bb28f6288c51389c7145e2a2498e86411afd520e4a48891152945de2329176a8e7070c90e946f8de2114c858546b89c21bb2722d4ff147e34cc61b8fee845725244548a93180639141154f518b4614cc2fd911b1b470dac66b422ba62608ac6d18aa284572a145468f51158a2b445358acb1bde08ac66b4f518a663d441b5946b28f53d4657d940d0d622c72722c8911291368e54f8a9b26762aac631c6411785300e4538949952629fc5408949111e229454a836b29160e2a2d3c0690b4e266c4a68c031ea20bf24a8cb0d160e0dac3be838a9293391454943cb86f60b4429985a302ba01a418e8ec11952267c1e583c9129225444a58c63138e25946d1840316960aac7864e459c8a2a32a35ce851441517684b8caa9c8b29fca2e8a83151217ec7228c01150139165078bd11c8a2a527a0cf41141d50de2fd9436a8d32b145608aad15a229ac51a83cd1dba3af46175463867231aaa2ec88d1052074c0e58a8318d6518ca2e90d328d13d460cf8f50a8d34c4c5478a8515121ac43be8b1ca8c7465c4108ca10a5e14149ee545d8942128c7f8850f27bb4f7c441524f8d7a1bb284bd097142946de299909694170d0463541d395262a2c54681d31416223c8db51a987821264219850709053f163c58a8e9acf119428a8498941722940e94561849e3f141ab41d395261584a2e81d306320ccc19e931d141515865498a8d15162a24a2e856103a60cdc86981cb235215348c88d66a3532a0c2fd8a7f0d522a0c54091ab151e0e0450a8a171432286c3c587231aea271c4698e8b249d41166078a8e940b4e344794561a8ba074c54190450ac228f45508ab515e246cc5394561940a2a0c18c8561153e2bd44668a7114761e2c8d45045a8ba074c502834127b9158618c8a65262617ec2b08a97208a28c22b0d3130d5251346998a8f142a1e2c39188f3140615848814a0586322a8c5838afd14ea518c502834114b5518e5518ac915e62adc53a91b3147d074e0e581d31052212aa30ca8128bf3e24517545d911a074a663ca97156a5134663545597362b1a4c8c319067226445414f2f9e5e288a9a3caf915e22bcc9a38afa83a72a345498a9503a652b2994c1ed1515359e8cb84a288534ca456341d3951a2a245498429114e51546b385fb03a62992a2ac31906722a0c4c88a7ea87f3f942cd4991952a17ec5408c011436234c7c58a2e88532644544410588520412a1cc53318a2395e7508a209323229c72b8b0b161a53fca748991141e2f44617943915b1395e0e58bdb1cad4d46a1e83110626084c9a8543983962f6a72bca93114e395c2fd8d669caf229c3f39439152a395c53f543d809604440434b83859e205c5c18310a3670b4482241d38632074ca1e8aa9152e4e641c88a151336253483b8a3106824c4c8d982f4a87b074c2378341287e2a520e9ca9903a60d04a1e5439a8722a62a23cc3720ed510e19e94e2a87f36bca1f8a45157a3b0453d543f9b5e4e645e98a0ea87b2b3c5688a35155a29ac9cc90671db9395e72b8a851502041c7365439959e2b445608aad286f19048e041d388de2a620e5c1cb03a6)))) (q (q (q (ReplayFast.packedGroup 6 0x4e9c19c94631baa206c5c1807300fa28140064b83a6ea03241dd9008940b2ff46e749cd84b2062454188130ac21c145458a8f1502292c70b8a9484b306240e98a83102615843f08259066e074c71c8753038637540f4821d21360b24187826910463e6a12cc18903a62a0c4098561151e395c12c8a948fc314cc31a8a7d26263a543f046058ac218140e94561910a074c41488130c6a158247ccbdd17ee255c6788b828dcf168c2fd85331802285450c899b134e23cc4e3916d19c614f416c82d7214e1a4445c815d11f201b22b0ca930ac2299499c8a8515122a3c4e6833918d62a2c54087230f1646ac1c09103142a286450d86e7088e271c4698f7e939b168c4e68a808ac32a142998bef0ac127365178c01102b057478845618ac229c2409c1d3111a2264302c63515262a0454a931d238115862fd8b92884f437c66084ae83132a446018189084e15843588aa28ac322a444d86590c6a1ac45868ab7161653a48e1886b1442251429cc7652619109e60181890cb218d42138ac915b22a8c58685331d4228844548c51156d109e60181890cb218d42138aab0a724cec4538aa50f76219c5118d9511e514e6555889b0a7114fe3dd886707fe288a29cca971552229455287bb10ce28845fb9306884f062444d8c030312196431a88a905a219f42dc84270a7e2b845578adf23820f341bd86030c0a31445118a21129a23cc5fb89450a7214dc2af824f06aa0bec471817f118114fe29982d105d250e44fe8a0f273e229471b940c884f0b445568ad1159e0dec8e083cd238631442678a2117ee25142b04189980618d42dc853f102620543588af315922b6455185a3139a227455b837b110a2c34a748c511892288c51089a7128a3d5c2c3835706aa109c7b98f8103123a6a4e6c6b115b22b24551863505d22c2c4e6889120f6395c72249cd9616530457985a31546204c55b8cab142a3d344e6899b134e3a342c349cd90260ba42d185fb27323d3450a899b134e3a642c3453f951a300c31a82e90a7e281444889cd15c22b6c3dd886714422fdc98f889d15bd27364488c631aaa224450286350a662a3c3da89cd152935564488a050c6a2a645658ac515a21eec4338a2117ee22746aa8ace940b29fc4508a83150a2a2454985331f1514fe53f8c03140a2a0c174945d08de14fc72bc0150ebe39bc33c814b028238aa71bce571e7d14fe1748e371d6a1eec29f545da8ba52064428a92940b281453f4c6395560ba49898c62940b300c5418635111a2812a1ccabd15be50e458c4a0585a22a547258a0514455176426945d15062a142998f8b151151c626f852ea8bb4cec54b94eb1b2a5172a33c2bd03823cd2a27c26b0de946f625091bd094550fe03585fd0acd3c36744943316d23c340358566a8671e3c0d68bb2a17314d485c41a38e4e068aa16c5472865508600a94709c2f1dec70b40f5800e03d2a0ec3291a414e36309938ca72719f400e52d9866a4b627aac31d1ea935ce71d8d72a723206ca335253aa32530a819d321206503d692980f49f8f218c7e34c6588d231924cfc5a3133d1b9e39186e69d171c8c745470d85ba1c329c6d44f23653ffe3618ffe87f30b741fc4c498bfa3122854c5a321513f4e16e8fd284b70ba412d4b51a1922d420eac72703a93e9e0128fa69f4715d47d1536f829a5072898c2e322614b662a292d8816716c405951f9801647e28ddc5e92375458616891609cdb0d2c736532f904a4cba977c54525dd41d615e9074a6c7152ca10535985a2520296dd42d16f54a4e16f936ea0a320bc828524b8a96492a8aac6bb22a9487e2c092daa3d7139490f51e7905e479a8dbc83323d51b7e35f86dea367184c96e43d789820f5a8d4c821299545fe16f9292a06f130481b4d438d76350a862c26f21893e2e16885fb202234ca79ac33b22fd1336266844a933f01ac2fe899e9e5f190c6ffc1550d21300e0e98a90979f0f3c3e7886e97274e6450a83ffa62623ca12cd3210e0a2a0c54287bb1b6228a44698a27138e288c512938d15022a244d385330c823d5c85485fd0b0e119c517815d0126024454586a90e4623cc16b8b4d11820a9474588e304b20ffa29fc2d11f162acc557864126b1074e79a8dff03a6072c44e889b179e14fc416854d17b6166c2cb8341067211cc23b8c031e1114fe5468f350396074c6ff889d179e2e4c54a836b0a7e2a3c7978a7f1b622884476833918d6206c40e85db094a284c3bc8db50ac53cbe0e581d31e6a226c5e78b93067214fc74bc84b103a176c8c991a89727074c44d8dff26262a546318a8d1e6a37fc0e9889d152a0dac6d88a21128a1c14989853f1d2e2abc53686b119f2255c0688b929d2f074c44e8dff1e6a2a541b58db114464c4c8db8a82979f14fc7978bce99870de46614bcf94fe37fc79a81d3113622743828a9526c62a3c51488d31d2e14fc0e58bcf113622745408a89145e49f452581c3066e46cc42e8e0d1ff146ce1878317104a50f42ef4bcf8e0a2a549b18a2911a60dac9c986b1179d3a5e29f8e971e5f15342ef854d105a50fa74bca7f1e6a37fc0e9889d1d462a541b5889b264236c45118a25151e2a0c5428a8b151a276c4c58723134e14cc234846711e60b5c16c8a2f117a024c3bd8e8b1695318e5518a9f15364cec6314bcfa3664c4c53f94690e0a3cbc6d8458b89b2) (ReplayFast.packedGroup 6 0x2a4c4cd916d087e1a063aa8a0b002a206c45984a3100e1bb213eca830c8a2a3c44c8a8913362a4c2fd907704fa291a322ca8300562214322467f911a29da322c82914162a4c544899b0a66190e2fd920687470c740ae86950fde100c200838d071e0a961e8923283f30ab498541ef8fe625a420141598f2214642ff87f11b6e4222015ca6500562a2a09bc8df11720b545e1402b80562a02035c5fd02b21a42015c67f00d62b6c56c864315c21eec0f7802b283e07e451189f315b62b6457087bb0e462b5415281370d061dec3f8413795aa2b840fc8a23054a191431a81eb13e627144b38adb15b21eec1d1815b0bfa0e3c34b8515083a28dc18e87ed026d10763af8015068246f474b43a395aa2b84322864715b62b6439187bb1e4624e46e842a595b2302c57041f995b62b6457087bb0e4635d4497894d13b650cc0fc8a53063606ac1568f6714023df40ff8445235a2da446f88d91172004416a8d0083f32b645708adb13b630c40e881eb0ebe07e400a83411cae08841118e9704ca2dc20fccad5146e4c8431f406b83de190c0fc806b15e60a9452d8b0d0c8231242d1841d074511260aa8694883b1cc415681ab063614cc6ba899b125e25344d38f67205207fc2c3806300d2004446b88d90d5a488420e86d4854b2bcc58682a50747288c66c42a58ebe07ac32085a30a66269c31f8f570b0e28fc0478465002a0d048c38009272901ae54481f903de190c41b8189054a01ac32087bb1892322c525831b055a0e8a035c34b0b72298c18d82ad00d60e8e0d585330e46168c6ba899b125e25347b390291e1a07fc0349022854b07bc0fc8643106e06241a585b9074601aa09bc31d0e461fc43f98681054a04da035c72313e61ed479189e70d5214cc2d1877b00d50e8e4ed86a90e46168c3da86fd08ca0e8c32085a313b61aa439186fd08ce14cc4cd943f1b9d0e8e6ba875f03d61aa431f877b148e35ec00a918083f319fc54741ef8cfe190c5608ac9158a2ab45638ad115961c8c32087bb03de29441d1831b055a163c3c781f912ce27cc51187f7211a2f3c733815b258107e63dd858f0f1e1e34156831b0e461aa46ba892f13b61b540fc898b0eee280420e844912de25dc47588b9003e0f4416a838f1849163e2c78d0c83df2b2c55681eb0f76190439186a90ef633646af930b144628941528d7513b627d4368817d03dd190e442802a826f05740348df90d22242405980b5026e4a7a31fc99b121625347aa44af8f6a1fc21ebc2a50fe500ae33f802b14da29ac5388a6914e629ec53a8a770e4617ec2d191d123424844030402b8cfe00ac459427d995631c466b402b8cfe20dc0c4834b0b7200ac56f8af916162b3c55e8b03162214cc2d186a90e464f3c31f87b513ce27cc791806b8fe61fc415582a50a2e01ac3218c491352239c00f8467126e26242578771046a09f400086ff18c24d82035c5170f6a1c8c35485a30a662d2c733893312b201ac624943f11760f5c4cb8771176a09f45b2463f93b62534485899b1aea2c0c5858b110e461aa457c85a327ee26fc68c843f14c23d54232875f1fba2912015c67f0b722a0c6aa8ad7156a2bc41af8aff0a66168c1c88e3b211235e450a898d15fe4c1c50b8a1913d2271c79789a715fa3a8c5d588f3005618fc1698e449aab19fc5418a8d10522a3c3c58d55142a4c426aac78b0d5235d44cd8c0f1af635545578ab30b4617ec80b4d559afe355456a4d7f8f1635d4686899b20ee35fc529914f146d35fe2fd899b1aea14cc2d1943f1ec235fa0f7c7230d521bfc0f78e369c8b161c7498b4c9c6f1c8c35486fd1e46119c2244c8b8d52168c2998723135211a44e289f3144642a45e7908d11d6322c46f4dcf8e461aa44338a231aea266c5af88f328663a248674bab95fe38ec5d58a129aff1e2c39193609aab2a2435485330bf6168c6558a151aea266c4798ce305e6411233fc8990cfd22fe1728e0b1fd6462c02d467f911a1f9c33f8a7514da29ac5388a7314f629f408394d48cff2a4c5428d55111a2a54299867f156a2bc499f835f0b4632ac50a8a191336269c4e3916d0b0e1a3c21f87591acd19fe29987e7117e2bcc55b94ff0b4632ac50a8a0f13362d7c5e884f91ec230bc1e7867e917f1f9c5448641117d35564468a9515822b246aa8ac699e31d6442548bf917e0e446788c0a9aab2b145568def0722335c678cc71197d22fea918ab28cff19042d185fb0a6632ac50a8a191336271c744916d117e19fa63cc02f01d6177c2f284d71c3a27441ba91ef096d318e9718ad6885310a45684b9394fe226c45281d30c6a2e4c79f8c0394422fdc5408a93291644625c9c1d30cb22a525c1ca8f152a4ca45494a05944230324e6c5fb17ba2fdc63c916c9027114c85747e18386375412c4427a32651ea12cc22504420a2c0f441fb8ef61ed446789e91d163d6c213418995222a3412c81890d6207ea29fc30f038a3e820fdca8d0a7e2274549889103a6229c44e863503f62b8456d94fd223907ee44888a70fc207ec3a98a951afe518c40d8f5115111f86a568a948a7f074c31a8a6d14d614cc4538a77112214fc53e4259951a1ac4546825914fd18165fb94f88ac3288c4d38f5684b32a1454482590312074c54188130ac21f8430287050c6a27343a98a8f152a3b245118a29134e234c7ab808f1502)) (q (ReplayFast.packedGroup 6 0x1b1421b841d117603ac072856f09e60724870802504da0f1c8a385e7120a23a41f68a89006614bc49b89ed00ba338c4cb8bd1152a237632088dc926f434c484c849094124165568ac715962b4470b8a5091d3168c9ae8ab311b32bc457a8e1714ad107636a81590d8a20dc0c4801107520b7419b936d062206fc5b8870d238e395ca1e4159906e062400883a905ba05642aa80ed0b2a209c386825f108a0c3a0acc837031200441d486d505ba107454188bb01ca15bc0cf84f30392438413683c7228e00342f385d11512173c2d182dd104e21144f6805d02b2338c46c8997133a11945e888cf087a10fc46e8b0d160a3df453148dd86d621ba45dc2dd0e1a0dd4012802109e6203220ec83703120ea416e833726da0c440df8b710ee21c348a384e309b203aca1e84df083a176c45d800c883b175420e48d98a662de246bc4f3039209ac2ca442988522b2245dce530cf11b5636a888d1175231633793f891771b5445d88c50ea61afc35e8821106e062400884bf0ece235c46c8339118600944e890f716f6142425b48d98d7e1af4410883703120b7496f830f21ba01cc1d2926108ba393437a84df2199235e07682dd26da0cdc1d292610cda19bc43e803506ee0a24148821c918b22ec35f882100221b543b381c5105220dc0c482dd01da4984386866f061a016ca3180a4917720dc0c480110daa12fc41482dd104e155486481bd0ea61e32384c0230e111e3637786f109c62034384c0210f591b5641b8189002212fc16e86d50e9a1e3438488bb10421af435f876701da230c7f5879d038a27441d2936f1eca4b6a461c2dd24c203b4728870d0612016a45dc2dd0fda22ec00581bd174e008ca2c83a701ca25ec694823d07da00c425b93a491771fb43c787708fdb00840e28ba68ee3436c01380e50e191c263c680110daa1d3441b81891baa1fb4012878f10421af43b8845d0a56070c8668e4d0e111fb616e90db21ba1f3618881c5287a1c323c7c79b1b691e3636a883703120044329879b0e9a36d440d94628eef23e45104771a1ba1bfe3cd845d1b2d1b5641b8189002212fc459468da9163312329c3390ca51a063aa83372439194e16e90db21ba0c440e2807d004d12fe16e83a9110a194c42d86170c322dc425f856f21ba155407685951092301c11c867fa9361bd2329c3a9228e2ff43d187a501ca25ec6038fd3047a0fb40a680310871004654280111519169e7b08ea5099b14f436a402b8bce0fec20083790d1a31b44304011802200ac3e28afb171a223457a402b802200ac266888d0f6a2ae2266c7c5157d00ae008802b0f6a1a02015ca83002200ac54a87cd0f9e25c432085fb0b4632ac6588a151432266c4d389c71ec23d5c7978d84805700440158fbd163100ae44c88850f6a0dac58940119506004450a8a2300562acc2668abd0bf6335c55f888d290913365598899110a2ae466c8abe805700ac54441fd9fd608fa02fc3911d9500e68f886ed0dea09ac12f86df0d7a1654006402b80562a0c0088a150072221433f8a7b0fce17ec8e84039805600445118c0d14f900ae5418011142a00ac0088a23181a2a52015c88520a62a4a008ca8114ca2a2401c80110e56292c541803900221f9c02f802b03fa168c390899b0a66282c40d84cd087e367c2b485e70eed133600a8fdf09461404650852e83fb2a0c2d1803900221cac02f89a71216266c01586c7145e01a418e815d1fde3c0c05a85f9099a14f40acc641152900465448a83007200ac2d386c70dfe14cc2d1899b287e276c210892f1496056418d82ad140217e40fe801116c615a2210c4670ca5004646b88df0022069c0ff41fd93b62534363842108961dc44bb82d51d9a007a0acc9db14962804156831b0a66269c2d1899b125e1b1c2b28f610842056445c88c302aa235c4828011012a07f44da8eec8dff168c4cd89db121601a418e815d1fde02cc78180b50bf2024421086ff0999169e0158a8300721f9c02f85a706821d544ed89a7152a00547ab808f199a38ac63a81d1005e4a623bbc05d0682282c00a8e57103a177c98080ca8b4f07ac2d189db1216266c3638a2f00d20c740ae8fef1e0602d42fc8421099b004c46e844a80bf017c5324159917225bc00284cd0a3228444fc405f910a2a4c01c8837031200ac414899b15060e440ac877d16aa285c4f4805f0e421cac52b8a0b14760c747f785a70bce1a9c35e86bf001a4c9487b405f8efa017c8348a5680bf20a4505839113b625344cd86c7147640cc18e8fef1952017c21086030dab0b4c00241598bf6056439586d5149505662d1899b0bf63d848b689db0daa056421087718d8e00145008a4a8dff2804002442188ce108437e46d5905214cc505827d9336481a01cc9a713362a0c299802b106e062401c87210d021b545388a7714fa168c44c8f5714f6023c2fd8cd719c6446c02e882110461af435f8c5b001900e64ed89a713362a0c299883703120d2c13e86810daa29c453b8a7d1492168c44c86411eae280453d85870bf6119c6718039118a23a45e146d595122a0c34086d50dfe2a4a36ac5fb0722214c5078bd119ae2a52340c88d151d1916072837684fb266c541802b0c8a09f45388a7714fa168c44c864114f617ec8b68cd7087e289c34089c719de28b213ec64500562a0c13e8a890daa1bfe44c8a8e8dab) (ReplayFast.packedGroup 6 0x18d4416897b29c60ce44258a8f0e422a2c3bd81f892f700e40598011105a518ca71495986722f6a059c03903a618d4008882d0a9a2fbc9898363151e2a547258a23121625344ed898112b202cc88a4959807200444168bef06c62a54713831912f502ce5418959131611942ce808f0165260654f8ac5156628ec538837b195125ee540931314fe36bc664496986822f6a4acc959156d1fde5268a310e560ab4675927d02ba16c403587f7226e0f447334959a9d228fc53a8ec1154500e601c88b283f707ec54a48bb9fca20662f2919b0bbd12fe2d8863e80730044416854d00723e3401c8011105a153425f88190c6a19ac050859d08ca22ec545890d952a23561b58457144628944ed89f5233e1e5455b48bb9d4607ac45d8b0d15a22afc5828afb1626291c3da872317de1bf453e89d913be2f744a5890d11a922ee0f584571446289c514899b121625344ed89c711a61d7c5ec88bb15922b1c4c58aca91770dac75188bb12b2262c55c8af514ee2354520495995e62adc51f8a7511ab16c47aa48bb95fa2ad45788aff14e628f437e85b1074520662a6859b081a3f9405085e50bbe00c48cd4783893e10c48c343c38786336a25fc0390022153425f8a8b0f062a54416854d11aa256416e83a910320c3c45d81c90b9609b48a3495986d623e63bb8a8a91ab0dac54583390eed1e565838a5b0ef636ca3c1c82d0b2e11cc00687950f0620661d48e208f2b0ce43c1c78314fa2c3455f8b1314c61ed4963478386d61dde5328a81151e4b1c52544bf80220d8e1a08bf2807300e4541408983821bd201cc039097e0044416877706c620b435e854d0d7e003407680890cce19ac01a88230136016c713875301821e0c87b8d8b2326128a046c11d01191dde008882d00721af42a686bf001a03b404486670cd600d431a8823097e388c1a0878321ee42743bb478396e2217c11c85948eef03b443083ad011a016c0478a9508ae288c48580b394ca2a0454480b3145d115e6058a8c811315342cb859b12ea141c2f240398112004441684bf00720d8e1a18c6a8073004404484bf0a9a20b441382e305ca1ddc31a866706c618645fe86170a5e00343a9845300710d8e2a6882d104e0b94171800d097e0d8c3bc8bfd01ca178c6c58ed50e422a540fcca81151e07e4525436388ae0d8c43084b324c51dde416854d001a165c2158ed5109231aa044c011097e022222bc6ed10c2115c93146fb8c322dc45fe81c10ddd02263aa854d105a209c17282e31c4600341a08089081a19ac0bb80a10b3a10ac3768bfd10ba216c868440d8a9a165c2cd84331fca17921cdc26b039d0bce13783c483f7348c662401180222a120ecc1d910a5040e40c8cae80230044453801111220bcc0088333106e062416e839d062201740fd889d020610a49a385a315fa2c1c58594ff0f16338c61b8cc4820707ec00882f3113a10a49a385a3066620dc0c482dd073a0c4402e8e25033e0ba41f8834b0df617ec6718997133a266c5e888cf142a1ddc607884f0f2a103450a85fb10a6213c2d1810307351dde58289d719ad1bee00885ff913a2a4a179c011112207ec7518783279e17fc9a384290eee2c7437d85fb109e28545078d7517a2368c53e8b0516260bcc39186d28f072274008477783f62c2ca578b1883f70044453801111222a0c008889d106e06240fd833305ba0e741888a9300ba2a2437dc5a30bf6338c4cb899b17a228544278da328191b562fd864110d62dcc67141fb8022229c008889103f62a0a2ffcaf3160e2c3458594ff11a907ee008889d151207ec54a42db93363fba0fdc5a30d8e0dac3208867144628844cd8bf7152617ec5fc91d119c60bc475241a3867e31aa0c3c5db02b31794072863280cf070c9b64011950a004454140438b0a2882008c159111a061c36a801102b2226441b818905ba0d2c2dc8a8d152614cc7518a890b46010c19c8a8b0bf61e0458e884f142a283c6ba899b17a245b47448ce3088a00f46068a63148e019c0d141878daa00440ac88991d4620dc0c482dd111a061c5648ac5155a2b1c5688def159e190466b8781021a288c51085ff0c0235d45fb88ed10a2420ca2a837911c64db44b9819f1ade1b5a0c3ca8d0022056444c83370daa20dc0c482dd069616e454480438a663a8c2d181fb00862a4c2fd88f9109e288450a8d751336338c02e8313033e1b4c0c38a948087168c02141879be21bec66b404383f6010c3c08af8808707ec75182e90f0214cc55e8b1926ce3ef4632886717861e143c18a231442289c4d388ed138e3d5c2c390a70086119c47188df05b626040c38cb883f714cc7518af1160a2c0c67085fb0eee335a0acca830daa056444285b9151a2a245478a8b279e168c54985330e4610743da8d1f1af2482450b8a19088a145c0fd89c71e5e2a0249bcafd156a2964581872b254924169018b1091d32bc44c68b0282b31b540ac88e891bb36dc6d9415982b220dc0c4801105ba0ea448288dd15292416003861916e206e42b748dd8daa0564008883703120ea45448a8b0016001c75182dd228e1de46d6856f033e06e40c6897b0b16438427184df078e4e941f688dd0066288c2418d750da61c8424c41598daa0564474d3cf268e10a454985fb109e283c5e88da3152910762fd8a9282b31b5441b818900220b741d4815919ee))) (q (q (ReplayFast.packedGroup 6 0x2a4c54a8ce124a2179c5108a8f06a22fdc1f6803305261df442883790b2a1d9c636800b23ba120c66481bb01ca009c294845d09310236008889b0ea6079c1e388d115262a5467085e706a20fb40528293171e331417280ed0b2a023402d43518cb604fc1a84ce1a4a228845fb86d8999326d42ca91e8971f00bc01990c9036e2e3a468c01506824cd41f6803311a131d63da8c658e5641a22c7d3cf06d6163c4348a21144a2fdc4fa885127ca31941c8940b14ed3196a4e8ab68b1f2c2c5818b11157a29ec2c78a6083cf079c351c6a307b123463af801506824c6c87146a391360042322c89b07b1079e00887531136234463a801703ce00cc871869f0d362dec32241e798ea2344008889b0ea6079c3518c6498eb2344008889b0ea631d401780a5198a155417280ed00b602344da4cc58ece00bc0198cc5001a076c0db9130998b114c37683530ef23aac8e38635152a3b245498a2117ee2a0465ccb5514c9322e98a8a7498eb0044468889b0ea61a8c01a865711e21d9c6308c75036e1c2463186f11bc211748ef802698eb36646304c638e120bca630d41716a11a8e44d87530cb603ac47880a3029e1a843518df72a3211747fb849891a3004444d875318c62344019864500120b9407689b51fd60ddc1e280231d5612dc63046458ece31b4171823d06de0ddc32280e505e61bba623c2e5188d31b6a0b8ed491a31d4c44d88d103ce319601a865711e21d9c6368c7518b6114c22e86eb18ca003262dc6f11daa26dc62d4c758dda1bbc22989b716de0dba636cc6d0de21bb4384836698db114c22e8b6f001a19143778c65a3be1eb2322c9b70c8a0d9a468c65b01d6059447883510ece3aac36e88d106a5318e3a98011002a0d0444d8c63005e43ac34e88f1014e4e52631d29903d206dc6f0909b0449318611e83652192178a62dc2e306dd0d8686d8361218a13642f04c4985ba34a41b780e501da13cc2b74bfb9bb221aa5e7caaf14da2b5c5cc8ade976b2e047b185de9757207486a85de971b00bc019829522f60ddc1b7821f01ca0d9a5c1c26305e60dd25c0cb7b047a08e45bcd1c700192dde1a986ed09b2009a5b1cc6315b120360e2880c825704ac1fe43538de209b4376435181d6546435284d31bed0046008854d105a07ec33481d311224e142cd846508ee11cc442888d232e262401a83e3279a23c43d98295001a0b8c4ef91fb06ee46449e7837901ca05d4050836314021c842478849019e37a449b8353156e2c1c52d8b0b1b660d444f84353a33e27641a98a9291bb2a4c5408a8f14964c7446e8858926f4f3c49b8afe9403212c05e84a2931340645c043d997062a320fdc3d903a618d401c88a7140226240fd4a01807200441ec8e270666510a1ecc01107b219ac3338635131200e44538a0103f710a49a393cf03f62a4a508cd23109d2806416854d1c4e277c0d1898d05ca03b401a89d7882626d21ecc011007220b42a6840d0b2e166c453809d08ee11cc4ba80350c5a00341ec823d05c60dbc416854d104e10540cb8834932313943d64989913a00e21cbc1e90445061e018802f01d60034374823f09ae275201cc18703a618d401c8011072e22643ac882d12b2212c54a8a8313ae262454489910b6228c24ebcb1915f229142d889899c96289c4e38a2117ee2a045498a890bf64cac0ae9132872f00440c381d30c6a00e444c839729c61bfe3ad8968872f249c42a8a891c9628845fb8f192731061e01c875900220e5c416854d1132212c0c382dd21a60ce441386ff0f0611dc239840d1f1a2a4c36286350cd600d40c889d706f2436c29584a3087e26245868a63160a1c9c66949d785ba15bc07289b48dff0ce416e882d0a9a210c35e840d001a199c33580ed006a26d486d83070dfd061e01c8011105a1d644258899072e0d0c4eb8a9315122a540c3863508ae28845fb8a830f0f17ec3c34187905a1d6442588990a9a46442cd8597017a11dc23984a30a5612dc0c349d791321d64416854d1352199c33589d713be003435e92ac93bf1afc8b549d78a9a0b94076809b006a016c03887a9136a38741b390f71b16365a4dad14906e926a62cd8597013611cc3b3916b00190e5e1cb8a948fef18fc5114397872e004441680390eb62f644b48899081a2a2431a87f7150617ec29b8ab71f0e2ad23fbcb0b157a1fdc605498d801a02845fd45378bf6299429b8a2e93130d7c507897b97a2115a1afc85310a21e041af48bb8576088a3c3d21316ed14dea238caa872f2a5400880390eb625a444c882d17de103431a84570d8e2a241cb87f7155a16c45194397944e271c5108bf71446266c54487f7155a2af45198a690bf6213c429806b195e01a41cb87870a6e3d0c2b647f79446266c3fb440d8a9a165c2cd840d08ee22ea3fbca93150628bc83b8a648fdf1ea437640b3952632ac5324039952a02cc3f7897b002200e40e9866b0c6a20b42a68e4b1452234c547898914fe36bc5458d6308ca167405083b719ee37123f7ca95016625ec00b80110072074c33586670c6a392c5128a27145227d44e388d3151e2624713875306321fdc6d78a831502262c23283c30e5628ac54485b102ba1a543f784009317128424f84db0a5d1fde3dd8a99006a2a7c54b82730fed26265798ab729d2296c93e8a3e93030574515497b952a0044059803903a6) (ReplayFast.packedGroup 6 0x185c04685e1094a2a542e68a8a98933e743bb45cd951e1edc3bd86ab06d31db49918868839f20ac2c790c71056163c0e7882706d21794006843318920a6c14b8f5e8b1f155471f41cf905600342a9882706d217942198c72830f00440e78741113223c42c7854d245631ec0f381870b99163e0e7889911e200443a0882b245631f42c748f98fa63232474c8e915ad163e45388f8830f226447880110e8220ac00685530b1e27440c384750c8923e644c88f100221d0441585cd05c6326c01a80eb1fd60dc447c8023024210e247cc3c519e20ce40bcc0a302f2053a2e6c89911e200443a0882b001a154c2c785cd08661ba42f287d501ca1c5c319828b09ca1374408458f8bb6177c075858f0c89173644c89d100221d04415871b0e2a00343ea917b0aa608fc07583631c3a0dca0f3c2e3264d073e00881e7113a073c4788c6d0a9a17320e7c01103ce22744788c6d1056073c47c8cc5199234043a38bae9a03002c6498de124d21374670c479241d33266368011219200348c88b4f88fa2d3a662c03313a220ac39d8baf13221bbc376818b09c208fc77c4c6da456004247cc1cf002223e43a382e3002220ac5c987e5052a0ddc2e7932691f300440f3889d11e200343a3882b08ea31ca1b1c2dd1739073e0f3801110562dec44e86a3039e331400683630f4e23e42ed85310e8e11e45d78c6d130e41946f0843f1c4a0de46648ad115f64d746704cc9a79e2a4c8b7835f142a35d49af8e3d14ee1cc45244c6d975e378493484e70a0a140438a48f9806620ac28585270962141c3a4926921de3d7a1b1ccc516f60044415873b175e41946f086f108ba49a20e7c1e7113a2dec008882b06c620942a9800d11f21e9c3a38c7317261c4c3f2828f23520a545da836f0bb20e74934839f233a073c19e822291f300441b1855310562dec00681e7113a2094298873b0b8e2e4c0d187e5052a0dbc1bc8a8f1526317450a899b0f1b4c74903436383ce2dec00885db0bbe03ac01a836316de19fe993800c89fb4fd454943639702227441591c708660e7c6398c6d06de1cec27e87a71d01079e00883630a9a1e34478922b03ce464433f88f905c62e7247cc9d1001a4acc21e84d70c664284762823e8f1b00441b1867f0a9a1e3424093a28f1b185c3c68d3924551e3630b854d1a72173233fc54d16f648ac2e6c82b104e0b8c95985cc86c700441b188230d821b0c00680ed11e22dec7f58b7086c719fc019803103ce0044415874708f2323428288f906c623c43c6800b1926483a3c6d0c923222d421b1c8f9002219fc415803300621d1c5d7852703ce18645b8836302ea1b740f588270bca4c0416e8e2b0f1923e633f8011105600cc0188747191a14143d98baf08f2079c5bd8cc5001a37844c38379241e118c27188f9228e332267bcad115f633865899101163133269e788dd1515331601980310aa62e2c2ed41f9950a2a2432081f88cff19fc4594c738e361c5414c87e498db20ac3a481df0e3519fe008867f17131b043618b890d47004436186c1101919fe3518011105619fc5b886dd104e2dbc3a38c5b88ea47e2624c7e527f519fe35181e7002220ac5bd87470cfe20942a9800d17261f945c091a906de0eac87081ce97271c5c0f08193255600d2351c0110d461b04361880d1713185c69c800c901b2dec00647f7a3261272351c0110e9220ac3fb8b710dba209c5b784750d461c6c0ef86e88fef00443a481eb03ce20ac5bd867f0aa600340ee87170fca00bc147947503a61e369908a8f15022a0c5448a8b150a2a545328a2f0fee336233fc8270bb6177c33f8b6e8d472dc421985d10e2a2e243f2467f886603ac322c71b22f61c520f3c1e71165171e39d86bb0b8e1e322c7c4330019079e008873b0d7620ac0f3803100662ebc293847924ce14142c78363241e2dec22e8c6124c637822c7c6bb0df6077497c45278a16141c38a43638c2e498c877423398b6497c37641e780221cec35d882b03ca2dc41a986dd08a6528a0f2c08d01ca2ff49dc86ec811b178421c84d504650046046888f0021074e3af834122f9065e2838498811b00444548011011a19540e9882d0a9a166c2e6889b114a065c16e84770a4e0f620cbc011011a19540e9889b105a15342cd85cd03ca11dc239862d1f1a003417188270336065c9818293078e02841b181e685270b8c41a836f06ee099c63941e58a9a195441689a908190236008808d11522e4a046c0111152004445280110c8a02340f28011113619fc384829321b61eb4406835184c61652149c011011a0a4c0f2867f0ef22a543a9860b09b243dc1a8881d0bb618d42c7467f8ea60b74636881b10421afc3b3946318d603b446183a5038a26d433f458f8d462a3a0f2c293011a079462483a907b10796149808d00221d4c44d862d0b1e206c6368cc50a521174251801703ca2a52662c2dd21b646e43d64c6d8dde1bb40de81c508ba1dc20f2c36b0b1e207440d87530022194c19c8023004a182c22e8dd5059a2ddc37681e50bb61de431a91c510ce0a74510822711da1a8c5838b8f8d621dba468c72b19d51a8e5468a4b0e5607e22c7c75305ba518c6358351000e15540768feb11850d46008889b05ba1d9c41390c9037a1e32149c08d05ba00445f7881b0d0219120f3c58f1529023635181e7078e00443a9889b011a)) (q (ReplayFast.packedGroup 6 0x23a69e780ed05ca155499080a500b6017448288e9152632fc50a8a171436266c4f488d315021dd425290f70bce338c93b8ad497271b0c17180351e961f745c94c7d818611f43368011105600d463cc7dd001a11d4718447d830e030c0088be918f21d1c23e4c798022030c5f480070aaa03b45bd80350bca12c44428cc897d30f8c8f3447d802211f436180c3105600d43ed8c8c979f4f641fd48f9958a536c565447d818600444159229001a0d845c491e700690d863ed847d0e29061e44780c38022030c1b086c10d86061c075814d0b9d061e0c388a711f2061c44c80110e820d8436186c110462084061882b245603b463680330faa38e44da8b8d179e1c646138be8979f164c02d830910952e364368e1d20d5275e35d8821105611ec3c1859d109602f400b48f9914a061e008874711f200441b086c30d82208c061882b030e199c5e7800d254603b44eb884a830f2e3447c801106c21b0c3608823018638e400680ed25b607f444e840713a2061a5c6c8a911f300443a3801101862e3463c850d11f131e600883610d861b0441180c3179e00cc00680ed18db0fb40fe4bcf979e309c2e68718979f2f3c01a8719001a2fa61488c46979f3f6c14a8c4700192e36008882b01860d8434d86990cae1b0c36088231096226c006803501da43dc4da8f15096e128c869886c86c302cc45383608b9f00bc2e74933993600d247cc47b0cf122fe69388668baf175c25989d48167030c31a801110560d843a088990b8e02cc1718c9b006a196c075814d1c160ddc5c98379031a1ecc54a886714422fdc549835f10a21de479245d5950a4e3c2c340b380220d8486483631132030c2ea802f0cb603ac45f800d016610cc36789d11c3a08fc81040b38022030c1b085d5113220ac3a090c906c6196c31a87150f662a5405988668bab20ac3a085c71712175400680350736311a2eac82b0e82171c00488a511f1171e28685110e290d86061801110560d842e382e3264e1754499802f029a1f943a38b92926720ac01a823d06ee1d1c5c445c780221d1c2e348f98cf24acc32248bf8296053445f45c78b8e0d840618011105631cc47c802f1c720e6c5c48c47256523e60088361018600d4075814d08ea173e5b781fd83fa0dda2e3c01110560d84061865b1712191401a839b188e42aa2c7c28f05161c5a1cdc291052a1c5a1b0c0111056030c2889170830f08fc2ca40c3830e004406186bb0d861b044108361002200345bd8c9307350d860fb800c8187061c45281871152030a08cc6dd1d55030e00887470b1e0d84171800b000e00440c38119006600c444d882b175e07740c5819307da0ddc6f085cf0186171c63186ee818720ac23c85231096461c35280c3002d163e00881e706c10e6e2918ce086c30d841b3c74700210d860088119219200cc4158baf0a4e1794076800d08fa1c5428281e310561284105884a839f08d44998b4a8233061c4528187115200443a3858f05c600444158119039e4a1c01780eb0fca0dd40c98716839f0b8c0c5818d0e2e17341b74119802220ac0c3858f18e6212c003889b0232073c86d83a7060e434c3058529250e494c6c584a2839f4f3c1bc831910560b8c1b3839b250e00bc3f28b93078e2a4c0e7885106c2286c4698c4918f22c4a1b3c2e303ba47b43f2828f1cb217341088b8c8233061c0058007113600442e38c630dde1bb40dd8367090a3aac08c86a48b1f00443a380111056432463981f721550d8679d8b04839f073c53e836114e5073e545836116262afc0e78a6286c321a45108a8f17ee36fa0e7c78b203d061e00881cf1132061c41086c3245603b45bd81f70bca274401984b10b1d07de0768c7d16f5061e00881cf0e8220ac0fb8c9b030e00c447c4187802220ac0e7874103ee326c44c8187078e2e241ed80eb179e31b467b8d0d1a46436c1d283610a560b145f48d398e2620425f4c37910561c5c3d98be89a470b8c0038375031a15bc0119459087134363c7808d037a18cc08f943099ef0cdc6784c6d85c61d0441587150e361ecc0c5819306ea0de41d38ba717d32a544348a2117ee0d7c5494bcf83ee061c0e7889905c60044415874117120f6c07583c7172a0dd40c987170f662a5443480b394422fdc0594b959c3a10e4436c0231c3507de00881cf0e8220ac86481f70fa6149c38a85e508fa52820fbc1cf1132061c008882b0e822e241ed814901d60f1c1b18b952876179416782e5094a0034219871517d21ecc54181f7152a21a45e7886d151507de3a087fb0dd9073e00881cf006607dc41086c10d8600340768b7b0bca135c6368cc993a2163e319823f024216520fbc1cf030e0f1c00881f718da163c6648747002215342988033006220ac5d7818b1c4a11e464687b30a0a483c21f8cf71a030cfc5e44cf7a64233dc99088691446266c3c694ba999307dc17193270021331635587b706d131b644e858e8d4708ec1ba41f7830e073c008882b03ed163e0c38ce7039d07de864858f104e07dc00641cf839e208463686a301da31f69f18d38839f00443a38187039e00444158b8907b622ca63ccabf1da2298a059ca8115264c740594b9580220d8c63c4b898c8a309c5ca8716839f00445c480110e8e061c00885cd10561c5c61380eb039d173614d87e4839f00440c381cf05c60f1c0c9837524c6) (ReplayFast.packedGroup 6 0xf8445b4de186f236da6ecc2bf037e08926e8cd170019373e07681f72802179427f881104ba099c2ca4dbf8d7e06ec3774b9197fa009c430826b0ddd0d961b28b9110c136e615f822504da20426dbc2e3006a08f47a5836e9b5f0cd490e4da38cd236664178c7c9aff03a440c4d7b8d76149c6c586ed0e122dda6b1d283107d352641780311a11080e15e841b040609c2691cb0114be2aec9638a788dcb1b940964c358a8e176c019802f1b164e725ead1e707be22da5c6c94b17ee3b1c9db8b0296db525c54f4b4f80f634324e4c6c1169e00d2432c3e31a460032406d23f0c22184c2e5823913aa22da1a8c00d01da179427f85070e32078c15f881104de0d421b0c82f0d820d820ccc82f03310efe2a386bb13be1bb41a9882723d6471c5b641998a4e1b0c5d840a596021e0458a406580ca02943348d58814b029403288911052272463e89c900ca151c96488290e8e221444693cf014a223c5e483191122203421f84511f46206469e85790bce48fc0cc80e900ae00d408b88270fba479c35383c7184e1c6424480c7151e0efc5f78a931d8e2a2450d88d328c22a844328a4c877f1e9c9e783bf15263d949cd8b93033e25345c6937d152d06662a3874717924b249e7880d1f4615e491f85e708a2206469e8d8b0f4e0c646b191af0d864c9c0cc818f032a04ec16f871b077e122413880c7053e2a045448a932736286c4698a650722100c5cec15d145d27260328547259220a43a38885111a4f3c052888f17922244336866f10f2203422889c9001a1b0c99381950e2d27262a3874717924b249e7880d1f4615e42e58117173926fe4e48bd5137d2e762bc85e725921d1c5e48319173a208c02d8e51120a453c61a4b9d806a209c3228717143e014c24481df018e0d0a406c3190a8e15dc2bd85e70c22017429784a321a62e7454940a5905201943a3888f111a2f242a381e71a922fa46bd80310fb611e49218c8d1c62078c411880d001a453c10580ed014a127c2ba805a9af7151c0fb8d63a7a6151c2bb8611001a14bc6aac475093135262a3806503ce20a43a3866d0cde21f401a8c7905ca03b45eb8b409a7b2c9c25b88190046469a693c1df0e31348e1728bd69a1b0b74a1883a504be0dd2684c883028a20642f28cd3886638c2645c02f1052220c0a288190bca002c360843327f531f63ed93dc984b1b0441349b381d605e24d4c11721d5262655e8a6116062aa453d82ad03560dec1688c248f2b3fc44c54777863628aa032c885152601944468885112220a42a387770b0219a4942898908ca1034a0289a908e633248a78d09006a4f3c0068cd307c608f417193cd06de1ecc1bc886d096e176c2f38859142a285c4ed89f5233e1e54794477780ca223444785470eee1d4c22f91f318fa19b43b380ed0bca464c0cb477791222a04032888d110a224441493cf136633248a78cd30eee2c1c53a8c8b14b641fc50a4cd3a7ca24da3bbca8f15161ed43bb49b38a8e3e344d98a8d257a10fc5478a6515160e443918cd293674f3c2a382dd17de209c54789b3151932fe6ba8c0e93672a2c52587230f6a26cc4f888d09367273c5fb90e51a91045e0ba8117023615e210ac7b51b710196414854700ca072c10a884b1366307c94280bb164e10cca02923d09aa12da4d9c21500ca072c414884b068222444468885199229945498d0d13662a0210ac0651052103410a48658e62440a10ac885152601940e5888d112220a42a3884b063234344328215156a2fbc55b8ab9152e1aa43c5872314d24e7c65f9160842b343444782151511343603281cb111a223c44888290a8e2c9422f8c7d23e618442bd803127be1d9c77a9401110508564468065039620a442583191c7621945f78d0d078e220c10a80250a8e4064a0d91af29564af2686ca7f2232286c469945e842b151c885923f04292196446888511222192032c88d110a223c44888290cd219b40328a931a1a2a02663c547198d3436664914f14ca26cc3a98c7c93672a3c53f8a8d151626cc5254ce180ea15ea664c54721d2020419c921506722cf4096884a998f4dec2bc4cbf942a01746ba913d0af501963368669111a223c0328cc70eaa31f62a38b2508be47cc308910d16cf14bc24c4065905222444478885111a19a43368cbf262619bc2a393cf10ca07ac3af884b063231f455b8ab9152e28cc5598abd156a29a401a944d0f6a1c8c50182731b7236ec12a80650a322d9a63ed3cf15263a8c5478a8d14fe446450a8c7d1aea01742bd843f1af62a2a65fccbf17de331e00b85470ea62c9487186110a5d32fe5f7886595262a3c5468a8b0e4621925c6d313142a25345c68a64973b2e7454b916114d12e765ce8c7da62628544a6910514c92e769cf908914cd2e5619b8cac972728545329089198d2e361c882f489df13bc3f84b5385c22e7247cc82b16a523a629384330c8911f63bc86ed279d061e00880c3030e00c433783e501d62244447888511e211f4171932706e215345ca83a7120a05e223ec0eb07ca19bc0178031118a07f42a982dd0bbe2e544e88d3c830f030c44681871122030a0c3c0110e8e030c23e866d0cd2061c008882b172631f4004855505ca03b401a89b507c60de46238feb110a089c1cd8b8d0d4e1aec5ec8905118623a45658a51159e2b1c47c87310b0a2592482c3391791)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141c45b8e45081e101c95c874b1c2209c242cc00b096e41b42838ffe8baf151c4178217001a1b046b2418f8a8e063c173c04b0af5063e96e82b51ab220bc10b8613247e01942a3922b104e0b9c45b818f1c8a1d2c15e8f3525790efe80c814511050e7e19d8c76842f0ad41cf85d718460efc42c82dd247e0e9421388c5042e00d242cc2b50bae0e7c22f83bf18460b742a385db0bbe41040758859004a0e9446282172769216638e84d916f206f486545d79c9a0e7c15a85d708a2116c42c87a716a248fc2ba949e96a3116c86d845105ba01942a385db285e521c4ea84b70a1608ec0dc8d8706de09c486e881b07ba2d441654859873e175c22d90db08a20b7415a80650a8e184c44591470bb643a4a17948704da12dc2858507164650147ff8a09163e21022ebc39f05ba216491f83a5118a109c03282b50bae2c7c2a38035280a4d2a462c3e32259216642c87a700ca0ad41cf85d7167a0b742a385db0bbe156c8c980eb118a00941d289d51716003483684b7047606e46c3850721ba09c440d8e1b16a30824a5b49d597024162462c5470bbe03ac2ed90410ab6019438e84b116f236dc1ce88b690b3019415a839f0bae2c7c59e86131116157494190391081175e16e80650a8e20bc5f491570d861b042eb8d87118a474a2ebc6130ab600321cfc06515220ad41cf83bf08be4b7491f85470af6175c10b80ed00ea17948c985070932126c3ab80168baf0e7c2eb93192435175e2a382b503ee0e7c22f92dd247e277c00686bd26320d4a10bc03308be1d9c5a88353037608ec1718216877f117c417873d077d0e7e1cf8e4c884f0f940758fea873f175c30993cf0f4e184430a85e7056a01942a3839f08a227547518b1f1526109c42c8ccf280a5122667c5472a222062213c065056a175c309839f0f4e04b44ea8b1f1d4615d422893cf0c2218542f385471526216470a8031280a3b7c00a94212602109c2f24859806600bc66781f7142a00346f0885893ab01942a3882f17d2361ca5587db08590e7e032839f13aa2c7c2eb8613056a151c95e88f107ba4f524eac2b500ca356471d439f8bae0ad42a3857b00ea27546be8065056a175c3098b1f247e385471f8d8710362d4411d839f07ba37da1cfcd87103e0dbc1cf88b69c7f143c2828e3e9c2b01942eb86130c220ad42a387e31b0e54442f28bab10320f945c54d7d856a175c4ea85d70bce1854308861300ca2c7c75193cf0f4e2a4c6be8ccf9aea20f45458b210da6067c72049d58c26184491f80650a8e20bc6c387db0a5e333c1f280eb0bca206445b84331c6a275493481630182097420d4b978eda2e5c9fa4ccf97d200d22ebc547056a176c8c9806525ba50bc6c594ab280a141c7ff8b1f0bae1e9c0968edf1076385450445d780ca151c2ed92dd295650bc6c585071ffe2c7c4458df6856b39342eb845f0cd20194762923f056a40e40e28e690ece345c8628ccf0de939a66678352856b3b1491f85d708be19bc336866900ca3bb47348a09212a00d41ef82b5107620fc390831908364314a274e6980ca175c22f86690a8e15ec03a876723e61c843ab883b107a281c1918e689ddb01943348eed1412358a776c5d708be151c2bd80750ece47cc3908757262d3b4635d91569d8b3bbc2eb4ec196722a3a75ac82f0e7a35ea74dc7b515193a4e2b18dad0f5635ac7294e5191da2e3a2ebc5d71c9b019454845d790f2175a64cd0db1b6d203616e8bd682db172c91f816d10c9175e337866d006a393403285d70c26172c30886690a8e203464c82e100f6016c728923106320cc419a883f107a4d5496285a9275532662eb8613101a393403287a7247e3a4c2288fa3025a003416f81b919320c4c58f92f69d27175c72680650b9219a42a390391bf220bc746d22b1d2a39e694488269c9b175c30987a70cda1844297923f0bce19bc33480651c9a001c004803510ca3a3421f812d1d3639e45049355140e3a4c15981df002a088c10f83190676067c78f815f261d39e673c82b303be1c642448223063220fa746ceb51d1a282275ac83b1c4a20fc74694bc9c9b19bc33680350bae184c3d3866d0c2214bc2f3866900ca393421f8451025a003464c8e9b9d462c7c6fc90e314124d5400a935b22064d3a64cc82f2456326274bc5a914ad39367468a091bf239e44178e4c9d2b48ac69d4e8da9723a32749ce7b16864d6a746ce79002a333c251480d80ca0f8c4064e819cc620fa72bc6d71515394e2b18ff9244d132e0cd8826898f132c263868e9c9b1d2c0ef8c790d861c5a722d35b1cf620fc5a193549c7f126424d80150ec138f69258e3b941238de41d8e25297a20fa712ca770e5e29ca70ecda110c1175e2eb942c9c371d8486645d78cde19b401a866f0cda0f8c2eb82dd1c36436c6db836f04721dc270dc0650cd2151c87482dd08b6156c70d8a091bf1386e91591568baf21d470d85d70a8e38747c6866d0cde49a46db800d08a24b7227ecbf709f9387622d8025211d105e209841721d5386e03285d7163e37de590883c8baf37dc1f1866f0cda019441788b70bae387425b92691c3538762a38c1a8baf151c22884750d821c7c21e82910bad37de6fb886124c60eac22d908e9bef37dc3d34df9963e20ea6fbc66f0cda37dc6fc84b724c6386e87b8db7001937e622d91b29bef11448d94defa79a) (q (ReplayFast.packedGroup 6 0x5423c8b3110eb2a44432d2491079123607583e521aa220a21dc16d1521065e2a385db0bbe03ac01a812d8a4a065a077c065031e02942a38033005e225496e8615025a03bc004897510323bd41b9c23d068b0a4c418840c847b05d41b940ef825a4b743088615005e00cc0528065031e172c2a391af096e10ec5bb8065031e172c3ec803325ba184401780a50a8e04b48d784b70c2a03bc2eb823d112a08e47ee80a1179a0a4a11ec82f1c6104b60c792dd247e029444a87d900ca172c5f483e311064f3440d835315222c844af8a8a814b063c44a80650cd20a4c052812d00f60b84032818f110e08f422f845b0cda19bc01a87d90cd218d42e5854721d2045c2f3923f068a450c15b84072462204418c8515091a4d545b68a90825b063c44a80650cd20a4c09686152012063c44380a5000e19b433780350012219491f823d0aea179c22f87d90cd201942e5854717161b141b9805310ea209a5c5cb8b17ca297c53c8aa716022c549de8aba97cb39f441f8b6d26a92e2e15b81df13921c64136848510212db677b8e97275527260ef8859802a087a096c23d1e2a19b433780a5006a04b466345cb8e86201211ec18f112a029433480650a8e3384149412d8012063c44380ed21ee0b941f18371096e225443640a5a44a08f422d8451014a19bc3368669031e01943ec800d05be32647d185cb0c2a48fc15b81b9080e508c0968811201238cc24980c70525172e336866f08b611440068c991e2a331a2e4c7a925f5123641f8af7162a1a3c68d8ec6868b0f8c406423d831e22540528b3d0cd2019481c8590821f1c9454640a5a44a0294032818f0cd2043c30a8575112a402411e8292821f063c44a80650cd2043c149ca090b2108e64e48a90821f02949748451001a019433482391f46390c087823d9c6603240638015068908e60c787d90cde19b4334888700ca0f8c6db80e5047a0bcc1e29009052604b415b81db10220d1424990ea814b48940c78547014a1d3c3b391f282db2c8441f40a5831e22542a3818f25ba172403286690c2a221c80480a5152205b42f3823886e750841a280c884732c84989857b00ba257c58193e516d905b69158858814b063c96e923f056e17242e585e70fb219a444380650a8e0f8c11c8bd702da38cc1b98823059e3a5421e8379218a2014408848d257a15ec066805d06322db44af8a79162a02945014b6d94e60764581495f9b3a257a5b5c21d1bce0a724e4d249262d257e9a4883e90b334ec64481e1001917463928a8a8b23358c54844118e662972205ca9f14622dac54b4407a18a489a15ac75724fd085ea5e8a64831f151c0c786090cb22f9477e88890bb61e9c10b8d8b025a00c429185070d4a128444b810f02e202fc7db421789ee063e0328a91031e085c15a8411080e0194208845f056a085c0c785d1163e116c2c8881f1062102c41d883d14120c64918440b963e151c8749448880f174422f845b0b22151c2058615080e52ac80c941b235d102e22f85470bb6177c61a9331077e343c1f394072132102c71045d180ca117c22d859117aa20bc3d3812d1f4611442a3895f0c2a27248c985d12956362c42c85d7110631f492194070942514410281e2939320bc2a385e5139203a49158e789393151c2f2882f235e00d46b5800718fa490c9bc81e292bf20bc2ed93311b1650ec1f3819904a6102c17083108b233e8c2a386130bbe176c7cf8e928823063c10b82b516da104493785470b22072c4af881b16ee0d4c91f85da92bf072c2a3884312be48fc0e283530dea1af48628dd092bf151c2ef83bf273916464178eb50d76210c69d8a1f001910460c7806508222c7c2c888312695164620885910c22019458f8b6d042e063c93782b50a8e101c80c941b235e03bc2eb85972695101e0328547110622dc205840707be0f847108035096a00343628a1e8b23019458f818f0aba4d2a208c06516da1e9c10b818f167a0ad42a3882f17aa356481c92dd247e18442c887db006a10441d783e11392174442c9401048a028c41f814f1cc610644af49c98bca03a4746441180ca0ad40c78d59207210422c8c06517aa20bc2a38883116e0f84205840713923884006859113ed2db60c7861300ca157481c888b08232cf46b1418f80ca2a440c7845f087e085c0328b8b16da179c2088ea3163e4f3c5498a8b28fa4e6a208c2b51ab201945c58bd5105e063c5b6923f08be1e9c09684510a8e391420887db006a2064074922b001a22dc41381dd270e122438d441180ca063c22f8b8b042e0ad46ac8e4517aa20bc3d3812d1f46151c6a4888307ce102c20891d71c0638da5b6c2171716063c22f93cf087e0ad403285470bb612946c594051526308c58f8d7310764fd45b68a070b520e1c54d4c238a8e0ad42ed818f1b1650140328b8b08be1e9c0968e3d03312e2e0c7845f00ca222c8258b7995160b9e5a18a8e831f0ad40c792dd247e085c20781cb06a61afc2a386bd001a0b9c2f285d716a3464c24c440f8e7a1aec1a9418f80ca2a4496e8217056a151c0c781cb081e464c2e884990baf141c2198818881f0ad42a385e505ce151c10b82b5164e1794032818f25ba184c8d790191bde04ec72288b7073e4af20c7c2b50a8e063c2f291931ab2019496e861317aa20bc10b87a70c2248fc42c82450bae0024a0084b71106) (ReplayFast.packedGroup 6 0x2b60778891152203bc44a80650cd202b45608ad502aa2b646828ada815b03bc44a866902aa019458d80ef07e209cc31a8289056e0d1457a925716222c1c91a8b1f0e5a297417889a5138628746ae86910d1e40f42348129015a1132178c53317ba2fdc7428ce310a601741bc82f125e62cca1a2d2350e521cd45798b0b2982296c8188a151432266c4d389c719c6287481e869100ba02ac047831902a2379451f42b7911603ba144c06515962cdc564415580ca19a458d80ef105e22543ee815515ba2b6c4ad883b15ae1cd48aa81df14a505560aa8a90847b111439881a9221105560cc806501de1f7444a882f0cd22c6c1ef903d246a0c641a2815522aa077c73d41558e42389473b815507064d6a0aac2b903be2daa077c0ef111a19a454282b70cd201940aa818901de201458d8635051208f41748a83207a48d418c8a8d19a21cb423386b10875119e55a8a4f0576070c11280151ac510ee5448a930dce29fa11ec065056e19a40aa823d03110dce2fd93988513221c07741558cd20adc077880500ca2c6c3f382730c6a221c1448af715ba2aec5848acd162a1ac42fd853302aa29e421d8b012426285450c899b134e271c7448d5d0d1e3cbc2348b5a82ab17ec5848add1956285450c89a710e6271c0aa8d5c8513019407782b7100a19a458d828915b22abc6438a6d0876334456b428980ca03bc1f18669056e201458d866f06e60b74144843b08ce40f491a831924920aec6b180a7002a47646ec82250522076c3b8836f00460c34805446795923344563443b851219bc33687670f1e1fb464c877086e7019411ec23d164240f20aac46708d20b541698b4d11723cbc0aa898f0bf23db211ec23d15890ade0328669163603bc3ec866f0cda20bc1b986bb21660adc21d4373905e019433480ef0c6a0dcc44385cb193631e41448a8b16362a0c174849315ee2b7455d8b15154e1aac373449385d220bc3ec86330926119472a86a7152620ec3998a57149e4eac3738a4c8c6702942328493950a35749d989a485131f641f180ed188e34a414490db0a56204486284d921ed0dce077866900ca172c1b98b1b08773ac454843738576077c1b989c9068e4ada1b9c7d91bce21f414e418f94961cc454540ef81de063c1b98a8e831f019400887dd10521cec35d8eb3031e1c5c0ef81e1110a3b548648489104e31e422e915100a6015c026834329c2031c08d863286e7066403280ef030e0044334843b06e603bc03280110cd2061c0cc843b0c6a24145408a89145e05744428a93276217ec788443b94fe10ec24947d78a661622249c48d155e14cc020448d951629944df8a4a88774c4c414914f15122994803948080834c4c0208a6886e72414990418f80ca00443ee8829031d03be5488669150a03bc1b9842d84722a3a1b9d2350331063e337866d056d03be548818f01de0d1654787dd105e19bc336872f15160ade35d91550e7a078432290c908ea4b820c7ca91031e2a3a11ecaad1c5229aa0c7c18f01de08e63948a8c833301945414197963637e20c7ca910fba20bc03286691636063c8aa81df1d61063ea128e25032e1cbc0c78af0832f2bd456d8e291571063e56b8e29156903be0328669284902963a58d2680cb063c449818f112a02940328345014a03bc0cc923f0c22065c2288575293e01940c7845f0a8e08e43e894ab0fb21f5c2f28b2727ce28348a1831910e908e605280ef033248fc308819708a215d4a4f8065031e172c11c852527be220c40f840726e2204211cc0a501de066491f8611032e11442ba949f00ca063c2e58547103208e4017943b1a9203a409d800d1106450c16f81b927224a0418a42398a8e114469e88190aea48fc30a81751ad600d40638407056e124c408419781de2cf40cb41998a8e4b747d280650a8e03bc87480a50bb64b746c594051412116c16e942f290e436c0dc830f06323d1a077c18f112a03bc22f80a5031e01942a381991f4608f43e894ab0fb21f5c2f28b2727ce08e40cb8293802a031a11ec19701de0a4c30a81991f46114405280650a8e0dcc441943b0a8e4f7c69e823c86e703bc30a81991f46114422f80a500ca063c2e58547105e08e400a83730062149411e8d2b09410dce2a388191a7a08f409d80c6852703bc8b9819981de02940c78547033252ac3ec87d708590666077845b00ca063c05285cb0332185491f8575091a0dcc0c788870a8e0a4c1f18035280a4c0405382e51706373a149c8f1279a029a0ccc0a501de117c032818f0b96151c2ed8b7b1b16141c0cc8525280a0a4c2508015047103be0c7889501de065e03280a5068903be96e923f0c2a01940c785cb0a8e03bc3d48dbf06a604b6670914c81df01940c785cb01de1f4411c80151002128a077c19701de0294032818f0b96151c09680311a9208e47ee8015087605142eb85e48877063c96e923f00ca221c2f3819704720afc98980ef0b96151c9e68483001615ec0f4805d0446087c5488319033e2a4c7638a15129a0be4503883e825b063c2a38035025a33848d74197814a063c21d8895032d10ee032818f0b96151c9f992dd0dea1e8491f861103761af46e7800c832f0194052834501de0294032818f0b96151c0cb8611087603ac24685e50bae200424c443b814a063c03285cb01de151c21d80350a4a50142518499140e))) (q (q (ReplayFast.packedGroup 6 0x4e3c3c642138f66223423a86c1087a12949968a1713d21132020c19900ca00443a3888d0c66224401885d7030e20a405688830cd208cc1e38145104214c441285530aaa1c5c8328a8f0cde179ca7584390046084c2b7848d008119be54187470cde24149908017152653e450a899b0aca159c21f805d09460c54109852e8cdf2e344b28a7f2a0e2992336d4590add19a6414803100ca00446458d088c6718cc0cc8065030e0564a224633833220a4032801102b202b48e988828baf22140cc458d8f3a20421f1c6bb0e721c520ccc3e3033220c42a680ad23b5124e9688a350b5e28ea1f3c1dd20a10f8e0cc80ad07ce0f8a226ca8b0877437c54743e7815a05640cc8831006a03ac2a683c98bca175c2cb43518dda35ec6488353132206f497c419983322a42176cf3503a7062c0f4419986a2066444a8a8e833301940cc8a830fce48020ccc351112a2a3c54280651636074c0568351112a06641f382ed07922a2415b8b3b06321aec29985fb206235e450a843f133640b441d805d0e423ad4207917f0dda1eb44c890c90d9e4ffa1e4c89526262a242fd939b142a266c4d3883f10761c84542853322da23cc35386c9151639ec0ac80ad0876474c1e4443b9cf60c642fd80650a6645b4816843f00ba481c44a882f00ca058c00a8de5011e163423292af093a43248cb43c9905e08cc64642ed87ce06640568351112a20bc03281d3163605646c387db05da0e7416e83c900690bb654280ad07ba22540ac82ed151217ec299883f1cf61cfc54786bb1af210fca8882a10dda0d4c4c8441197ee1a32176d3cf151217ec4278a15133640b441f883b1516389435582ed16390f9e0e98a928543177c04685e10872209437284d903fa0a841bb435186a22a421b0c6c313d90d4603281d308220d44547880506c22a1458d8a8308d22a345498a810d6214cc98e8a7f1802321c50a8a65133623cc41f8d63205a0b3c18c8b2b1b5e01740e192de879303ac1f2837086c30d440328b1b03a610445478805015a11a45408c8714ca0b741b0883f1ac636bc595436180ca20843b386bf27750d46208806516360564056882f06a231f454787d111060f9c417883f10761c84684882121921c5c0ee8b2c86a320bc05683c90fa2220c1f28065163605642269267150205643e8882f015a220c1f28721006a0d845458c870e66299452581e5219200341a89260884f2ec40ee92b88823074c3f388b6879322dc0e9ca9103a6221c54742ab85561dfa0e9c1d3047211320e9c88b03a50eae1bd82d1079208c47d48eba85931dec3dc823119d6278c5d141d3952202b40ac81d3105e31f41d5803505922c8459686bb0e7e1bec7cd808d01be2ff21d5c887151e2a440328b1b056d0b260328b3a846720bc3a58d491042356c86441d3905e05640e983e5046621ec933423383a60f940ac91d3110e074c1f2823305922c3c55c8aff22522972164c2c9152108d611a87748593221c0e983e50466019458d828d10750a265a48a4a846720bc0ac80ad00ca1d2c01a8c8d06c211e40f288210926312a0f2c6c303ba2eba0e9c82f015a220c3ed82331042074c39e81e50dba2dc20e9c2330aaa154c412882f015a220c3d9888700ca2c6c0ac91d301d6173c2138c0706ee0dc4164818d03260eb44d9828910b2074c1c1c28d161e104457f428d9c5e0e0c52f41d383a62a3a119c82f015a220c3ed81f7051a277c39e86bb234610ec006845304650a3641780ad11061ecc443806502b2474c07585e5180e175c2498289951e2c6c390874b03a720ec6914159815a01940ac801123ce0a5c0e9806500221f7441488212035074e019806502b200443ee80ad23ce0a5c414802f030e0a248aa8885111a4f3c14683df078e20640688ef50e8e2e2441186c314fe2a045478a890e8e074c54993b12586286c5178a6511a63e245ec831913d9074e0e98bc9120a0c644c492c314c9056654883ab02b218cc542412997ee29fc5498129150118ce056803307c5174635d91e289270f045a843e3906215349c2859b08e634f21d5c15907c60eac3ec93cd15090eae5478a8907560194233cd0515050eae056819797d22a320acca910b02065c0328b1b015a05640e583ab0926225454686c7107620fc6b1872d06322c842338b2b0b9700543f04467907e0c64233449380ca065c9008a828757065c2c08065163611a20c4ccd1151505662c0819700ca062458d8033015a0f8c1d587d9100a220c40d881d08d2124c2e586ed1b1613840ac45cb8f521e6c0728baa892700cc5da85db01ca362c5bb4469907610b62e88a8c8757065c2168468868b2bcc3948af4832f01940c48581163602b48f38bd507be0a5c1468a91107e358c18c91d916590626443818911162a020c4ca8f00ca160458d8345032e2ce40c4419795220f8c1f88345006602b40cb83ab052a311c3b3846909261ca4396843b14b9124e58387350876296a234c581089b0194a1243ab87c600cc441881b103a207c0fb844d10be0eb442e83ab1702521c90686f3001a062c41a81b70599065e2c0834500ca065a226c9d5118a2dc221dc7570df60792144c0090d820a2438f4345815a479c14b88870fba20bc03291551522160458d82f1951e0ade4ad8a8a8513154c21991ae82ab1cec35d8644815b02b49124129a63a3002077d1191531) (ReplayFast.packedGroup 6 0x2c0456e8af7181e43d4837498196162c0c6688b1492eb37cc429495f900a10a491a93ee924b37cc2f48aec91e30b849bc48c5872e21de019802f0572088c613841a90eb0cec00a8e030942127c0b484db10e7094c96b8026906b320401a47f783d200cc01787f69033256c547480596c62b823fbc4830fc7002405347d99be62a4a3c6c09902c637923bfc6bb1aa11dc6041845f11b62e843b3c1bd0dcb15242a5800c8dbb1d4c90d46c988f6191234ec54d002219546ab466f85ba0c4486e8083190919a63fd88608cb320ac8aa46339c9631c49cc45d794fe456c5324409954e458453c43c990f221ec0a743658c26187454e863b153d038e35d89e480cb2a4c5478065056e151c30985db194a038c45184a5008246cc78984d508a23e8ca43804b270647a43bc9205078e2a543db8cc506d24d546ac8ea281c7010445a8613008213dc7898d8b09aa11447d18111009600c4019926323d20d94879406595222a3c0328f1d152610241e480650c6a01049d787210e521cd454a8a8915062a345258c4d0b5e1aec2eb86fb144638e454289a71fb6357441f846506321c5438c8633103a077453294bd002a196436785e30cf2140c630849d01c611745c846599e2a1fda319c6bb07662f7c6e692f30df6487478a882526f5175e35d873d094f010432c44099526129c1e4ca91151e019431a842715160fc42dc872f0f6e31341d586ab0ef620f45118a21144a4c2c6ba88ed13ea1b4c86f8ba30fe207cc12884e9206e09d44c1406595222a3c1e4823900ca196c32a93d5107a2c8488b869d0811110621f94c687932a3c54983c91522175c35d84410e6a019432a86570cb618d42138e471446269c5418a85149640f42d28b212506175423286328cb3199c419847b18e5175e2eb8a908c671aec39f8335243a207c32245d78d76110402088b50d3a195432d8409907a4f5441d831921d6123400a8408891b2abc2d28aac888301042a38613116a4aec9c6846125d21b940728b9087932a3c54583c900ca2a2c33e8a910c6a1aac3bd84271c8e1edc1d5930b14462884512883d1aea23b44fa8b310da61db43b787f103e60944260843982fe13a428d81af124a2652213c04115290f263978a90877f2c845a143ab8d561dec9a18c4c80cb22d4020c041111e0192196c1c50ddd084e39f8f9a82b3089c5c7411b824e03e422040659522019408d832d02b220c402088930cb20eac1df8212875705644188041112e368c01a814318410cb60328159023603ac109d199006904663948d1880cb2a1403281188333293c1968a328233010444b8a8080cb01940208893151d019608c80411126019408d81990426010444b86591b31084e02080650756084c5418897246a1c843978319006a2c849418b2b1516059400a8bdf1baa0334067845327e10eae032887682ab1e4481d411982aa01044498a8f167204640aaca8500ca1694541411982320104018889702aa1a8441f8319250643ac5408015165505560208119112e20fc596811b00624b6c21341198082224c08d865902321f8c01a83e501d60eac4414119950a055408d803500ca010444983e501d62a0c426865911e248ac54792350e421cbc08c8a8a87572eac40e860b0bbd0a860de86ee8233010432c882f1112224c1508d7b023217921a8c51b04670abc4a1899482b320c42a680410cb20f2208dca91023601044448897112605645498233151e1df454686b10e520d444ec8d1908ca4e121a8c04117ee5054a7c84a50bce53d2119c54d008219646ab41978d764b820acc04111262a3c02088971112046c9c284651526065c3948d1913b22fdc0ac8b4505ba2c820cbc0410cb2065a08dca91023601940208213912606665428a830b4a3b020acc0410cb2347c62e85e706f227520aac04111122a4a08dc0650082224c32c882f0fba479c14b915501462a42056d4d31505028e5418a85151e2a2c3979234808302b40cc8065002222342eb8829030e010439d86bb1af6028c2a688270bb6179408d93d0814701942eb844d0332175c44680a329162a4a051c19911222a0403281990022175c056888d00821cec0ac80a302aa046c41286bb1052432411982130f6614c4092818715062a4c4278a15142e25344fa8a7f0756518c1a89321151e10fc6bc43aba6262a3c1c08a851512292c532831b055a3b3c1d5899f1cce1fd2119c6bb03ba06dc15a86ef033a138c13187ac842702b40cc8065002222340ac804102aa046c2aa85531052175c39d8d7b0d76220c8aa93a520ca27444c886ee82ab1aec39d8829191a2e940aa411b80ca066400888290bae010439d8d7b0d7602b42ed85e513a2264406f946b004d028e4148065030e00444488c7c808301940cc8011015a01042a688f88083175c032844d00ca06640c385d70c66224444693cf1502084c2aa88250a62010443d87b300221d1c0568a83023624149908a8f1512028c9a890d3066e2a4ca7c8a15142e28644cd89f5138e159421f84a30a2a1fd434b82ad1301046e0328199030e175c4468891150208cc02040a38062028c0bc814f0046046c21c42138bae0194109844d9512107620e8a828427066444680ad00ca175c8c880410c66224401881870022084c40c80e9001a4c9c54082df04671ecc9e788290466453c547848d285108ce5498b931336)) (q (ReplayFast.packedGroup 6 0x62c238800c840f2c6c4f68b1f040d090e58d87210eae1d744f6820790762c6c5668aeb15ba491c49286371331059e0e58099002a0cec0658081191e059c737850d0a061c843ab875d0e961d7c107849b087e081c3388b1b10763b0c5878acd162a2c049239042840f4fbc478842882cf02641cf8163002a0cec0658073191e090410a86db002a0cec04c839f02c6085464780cb00e6134c0b38206842b06d495a8034840f005419d809925fe032a0b3c2410016153c3ef93050b3a20c4416867702ce09649359236839702641cf8163002a0cec06580730102134c64783b310ea00340e58243040e009c0df82bd1e6a1d2c3af8215041e222c33b424388e611c4120c675008219e20e5c0150676026406580730102134c43a800d191e072c23a824311420902121c04103f648340b381bf04b1090604c80150676032c039808109a621d4006847308ea1194647888b113a39cc58d824103862c7c80788191521090600a833b0132032c039808109a621d40068473191e0e7c0b18471006a0ae41d9889d1636222c739847508ca3cd4999821b0e421d5c16781d12272403c5418a0712b6193c58441cb802a0cec04c80cb00e602042698875001a0ecc6478599040e009c0df90751fce0af479a874b03d20a440e5875d04e200540f4803328e233d479a87210eae1d7c58d8a830e0e20ec9234207889e127c24d875d0a3e51c426e886081330cec00a89d50fee1d7c107809925de026c2698207076621d400684730a9e09049978597061e206c0df8027089e090c24d424193aa1fdc3af820f01324bbc2698207013621d400684731116027400a8215114619da10ac0330a0607a424d907523c9081e10384d30fee1d7c4ea80990eae4bbc04e809b041e1d74390833b002a3a8c3d382152162003446281b5087e124424383c108c64ad401280350c5a0f7433884ff0482225c28993330f660de44af89d9151a208465a462d88524fbc31685130cba23c227fc6711a9d0856269809913aa1fdc3af820f002a002c239854f042a090c24d844f04a6009c0df90751eca07a2269c33b00fa0f7e0b48e028487124421e84d309fe12e210ac0990a9e11cc04e89d50fee1d7c10780151036208c2188dcb0936140c01a8c2707be41d433b85291f41081e3fb875f13aa02643ab92ef013a026c107875d0e420cec00a86e9118a002c239854f093614544398023004a14a428f84d301e200d421e82b91036372c5ac93cf048618d41038e0308360de4186821b03a226244ba8a1513b608544d18d0b299e2bd24d1cb0f16ca2c2210acac9042a2b2a4c4d3ed1629081e41186a70e42054405b92df0622067c1038379053a1ecc4c489cf17ee1b4c4ba8b029313270c4f887f124ae1a4c57a495f939e2fdc4ba93f690e70cec4af8e0302d221ca4afc33b00fa02dc4e848c5a16200340da92b5006a11dc24d851f04a60c3a374c099013a026c4ea833b002a1ba405b8169118a00d4439844f001a06d495a48c580662314005844f03d241d401348c5a16248e2374c09925de1fdc3ab8487087e1d7c4ea809d041e1d74390833b002a380c03e89d1089e42c49f881b5256a00d4374842927de2314478cd0b268d231632e88c48dd34bbc44b830f06f252949f693eb12e9026619d80992286020491d81630af643a405384e111e102664ea87f70ebe083c3ae87570e42023c19d8015013243ac0a8816f16361ba441d8acc8dd32c6c4f6883b15d62b749238637134641ba107c04102cd02663fb875f0eae4c043ae872113aa0cec00a8031005e02640a481630296380c02e807d13a200944c48465090e122c2418433041e1ba4310889712bd1ba65418a1d0dd2301c3144a1d9636179c39081cb0c52281c2b3899711162f447398e4726e5083e0a489d102961a94a7384e70f4e1de458d87210766222c20d8e731d460a7c1079333059e2a0c5038957190627c456d8d370fe526260a489d10ebe1d743ab8721011e26249f8844f0936145429484dd09a6539c58d8a1c931305244e8814b0ebe1d5c3ae8721011e002c4628b1b1312126c28a919309ba539c50ec9ed10762872492ca07124a159a50ecacd15d62b748378d312375262643a8b1b0016023c1e08c9329ce28741bc8988943b06d416f9332940f14d42998ad293db2bdc57a895b15e12316294849b19261a9243ac1b505be0ecc99947f793aa0cec00a87f7006202740b18949228621d4005918890eb0cec3fb81631c0601f48a1809d13aa00544a4803121c6052404793f1118a096424f819f037e0c34219802718aa14a426e84df29ce218443a898191220f6243acb1b13011fde4ea833b002a27b470188750fee00d423b80a7000e07a420c82228fef21d44ea833b002a0ae479a8223036a1fdc04d86da93db275419d8015010201cc03e80b713ca4fc4462849f08e6029a4f2c00b036a375463f8035014e11dc8c348c5a7e2113c1298027057a23124eac33b002a1d2c48b89bf13aa00d423c88750942127c040807327e214142298783185a029a4eac74b0676005448b80990292058c0068e0308ea01f4250849f09b62746129937f004d26fe0ef82b9044526ce23c899f8a3e12724c4d33712ea28544d38989133e256c5758add20de2bda4cfcae915ea41bc56d498995ca2bc48378ad69307266c9364981930237e45878aeb1612) (ReplayFast.packedGroup 6 0x18ec57647df878e34a234bcad515be17ac56944c5898a19fe4158bee898b226454986a30bd62a1c2f384c51d5a151c2bc857700f60bfc228867e898b2234094c89901671d040948959002e229402788a70d4613143ec8a930fee2afc5688a470b62057434b80b3109d1a5e50c89c70fbe1a5a3fbc8a715021d044ac8a2f114a1f64027815d1506134c2d8869113862fdc06e884e8fbf145468344c58e82229c452812912b2061c20e8a811b1a1c1a20ec41d0d4504a60948905145d04a60948187009e226445287d9114e0db473986a315022a140ae80a926421a444e08bd113862fdc4e2899b15162a0c54a8a9309f23a2480184c5185d04a644c81288f1b2a0c0ae8a95150e39b42f48c2a8253229c452890515061a8c0948a47146228cc51b9437148904a6183878d152a30bc0948a208f1b2b7c4058ae1155e2a6c6c6822a8ee3190463347058c923572374cf4f00820db236dc37506de051482745d5878e0dbc18343e383c61c621b6c6db140e2b02183c70514fd03767308a928167392458c404f9056013c0de8f2501661fec1f140b388ca229402781bd1e4a1e643bc87411baa0ce418c86bb174e0b7c4158c9b114e22343fd85d103263e643b886bb1056499c54a8a8926420c1c05980dd1ce60db41e3886b1446269c2ea4307a6421ba45408a93123628ba027c04f10561d0418346db940e36f2183c45308ea2f7c18346c9946e2b546778aae8c532af42f88aac860f1aec183404f8d761d043f6804f0db50c1e64a83e282ef2ab40ae8a34809f229444c87410d7620ac0068a1f05c2209c2aa86290d92223402c804f0a62229c183890502ee048c1d387d91ce61aec9908a83152a2a4c88d8e4a860f1aec415800d143e0b8441385550d9201640278681005e078c18346e995362a646f88aa8860f22944159463264222643ec8629111a39cc35d87410e2e1fec79286ed087e1a8c75683070246054454186911306271236dc7a91b6a009a364c7410d7620ac0068c7b0db61ba4364470795122a0454a8a93145e08ac53f436d874e0db2374c6bb05c21a0401781e28db71d0435d882b178115b64348a23144e266c4e3856d155a2b0c51a815d18511a8e4528a888ceb2c645d488668c9f45849fe8a028bbb3fac8c58370813f027c31a835d2732179c2ee84d39de62a221aec64f1435027e2a2809f00ba15e42f38632813f4c4c04f8967129a29945408eeb14fd027e7258a23129a027c9df835c813f4c4c53282f707220e1c54b4053905a221444d875f109625a404f8052810b19d4723405380a6117c0424089936a31b2042c75f0aba369c42d808880a720b43af8bd912d21514029857b257a001c004804d19b9014e3af8969105a2f64442889b113a2264228845b00a62eec60f8477010a19dc1f581470db6498c5b78370810b151478a84d280a720b43af8bd912d2014c78986130bba052c8fe40538ebe25a44168bd911321a8c02986271b26456485280848db72a541b2c36b0cea50aa042c6272811014e22d86a3250a1194228802700a63f94442889d0a8a0034042857910be144c7518a9506d60d92029c82d0a8a001c0298cdc86cb2a3c5468a8b15021c8c1b246a3910a226c44e85450c6a052c8fe80a10cee15e4019885f07da35a454a8e4b0ceb28a4327c8d30c5b2a245328a2f15023b7453f451f8bce1572289c2e30d450d961b28a2313b61bf4546436590ce352c1b244ff886e4da226dd4b5004d134e78986131f71027e4f58bc71ab2012404f8f130cee39bc288820b252d124622f8b250afe208402e86f1033e0bf2243c1ab0e621e2c7f444339aea490441d843f0b5249542bb44198cba4a3a082c3910209105e800808110be3fe41e0c45b0afd0e5e29384b6800723d44bf85331e66161c6c2800308d90bb6a338880852321bc54a424388ea114c24e4215804e2ff46da4203802a0cec4df82c325e23cd401a8163042a09b412f826b266a080a10ac01501320b0c19d92f11e6a077410a8027039a090c832847508a61274403877e84870cec038878c842b008c012852b039a11743d48d390939081e29589b30fa6138c40841fb9046209421e41cb889e00d4238899e82cf0cec00a82ed0445026604c833b002a032c64784d3073e0174040807302a2058c0e58167052208541cb8243082e081c02081fb041e0f0220bc29101320e7c0b1801506761d2c4df8034840f081c1e0d0e3093e262c26d8dd9004d081e3ab875d0ebe081a121c099002a0cec065807302ce0e7c0b18291042a0e5c0e58151010201742698c8f001a11d421a84330782105c3af8242882f02641cf80150676032c0398c8f09a602040e581670522058c10a8397001a11d421a84330782054402e90e304b225240df80270a56260410343c1808207ec10785db232a438a1cbc6db0b310a460b38099251e0f040e580150676026406580730102134c6478397008207ec1078b1b0522105c15e80270a3e128c22e8df927dd105e1e08099002a323c19d80cb010201040fd820f00e6134c1118f35031600340e181bf219211c43c1926b004d0f0626980150e9611e4250851f004e06fc15e8f34872f00cc04c839f02c60cec00a83c10ebe105c20c9293072d0f060e58099073e054400a833b019601cc040805d191e090c1488949040d0a4619d8015058614941118f350942)))) (q (q (q (ReplayFast.packedGroup 6 0xb1c138884509950b1e37b877915162a5446a8dc1058d10d637b8861201a21243bc8e7315162a5446a8d15058f1bdc725836b144a27d454787230fe1065e6d3802710c2039e271857680e700dc9d080332002114423885771b4e019c18794b5058e005c20d849f1c6a1c8428a8a8f15161ed454a942b144a27d43bd84ae80cf11448698849093d0166800803706220c5478985790af6434c6d3862708a206e4424800d0f2a00c4079938a806f0ea416e889b113a221444c8435000e00dc37b80670ade01cc2a5807b00b20c4484890d3109200942bd8b4f01ce1e5401983ec80e7019c2ad8435000e226c03984df287a19ba033c55b086a001c44d81970cde156c0cb889b00e60ea416e8067002e10d4070804b17fa0c448a388490c56137427084a28cdf0b741d483750e1a008433740378ab610d444c8885113a226c03982dd075200dc4168551104e1b840cb86bb156e28fc5868ac915e62b9c1b5815d0b6217a431d8691138627044a38bd11f9a21bc06887de8dc300dc16e84350ab6001c44d80730752016426f943d00ee0dd4386866f804a098c315914689bf156c21a800711360b741d49091004a00843158e5280b315bc21a8551105a156c442889d11360b741d48d1700a60fac27983ed06ea00cc02890fa806f156c21a8899110a227444d807305ba0ea401b8adb155e2b8456c80590ade2b5c1e384df00f60c4419b85579c2e294a26fcae115a62b547399321158217a43648c09138101660398a37113a2abc2ad8ad311322b6c44d8ad5110a39cc21a82dd0752019c0cb86bb14a64c845608b530bd201643648d2913960f1c9d44037913a155c0cb80371501065e21a83a90a9601ec68b81c51b4e15e201bc3a905ba01cc21a8557000e00dc3e6830e806f01cc44d8885086a156c7398557152a00dc004834b108a2a3426f83c7032e01646034557913622142ad8435113201cc1d48ef10ade0f1c2ab8a948ab710d444280c316422dec87b8f150ab515be21a800705ba0ea4603804b1f4e42422abce73006e0d2c2ab84dfa6422a241b684df150d155e00382dd0a9601ec1889091066e0094686857901a2179c46c8a8f19b22884514894711a6155c52a853b0b85155e70b927d1479137e8398a231442289c4d38947138e161c54190a70bd246ec79785c30b8213ac06c8423206a244a21ac89900e60b741d48a9d228e137c21a8557062236b40434557886a137c0c38a9d228e226416e83a9066e155c6d6856e8aaf13cc6d68a02886b10d454e91470f4a0ea416e806709be061c3bc8899110a227444d807300ba50f41ba89b51a521c3411383c700161afc6cd81bd0326212442286f107da2e1c21f81490aae2ee42b6866f157e2c4c53187b5171e278c468466f86d621a47288a208adb28fc5868ae715922bcc1b585b10bd215b221ac07307520b740338017153a451c188905f109221140de86eb0dc200344138435093d137e54e914709be2ff4041905f0dd615fa26fc66f153a451c44c87ab00e6138c26f91b313da005c4ea89f68cdf2a748a38899110a227444d807305ba0ea4012802104c61e945ca866f21c20dd45018017109221140758fe50a8e46cc1f68827006648ac3ca898b1516307c232863512192a7644c8885113a226c03982dd0752216c5909093154e369c3138b950c4a097c11d8017061e0c54406800d108a15c454e8827006210dc9a64aa78cda063412f800d1662047c55383110d7a212442291110dd92cc60068087004e0c4484884e11092493a593c0411643184c0614aa78042047c848407385ba0ea419c831100e60c3c861818700fa280c0c6825f113a22146f68a9d85ba03c44da83ed1a51280e16e83a91405287e1ba8a1d936a281e0c68de293ef0b741d4830f062227dc2798083140749cc87049ed85ba0ea419b9293296a0c4403d80831fa603c40178145047e43824f5c47b0e8e35644f2ce6f1315275642484a293571e2c6ee48d18f6a23424d4c41f0895097612e821e87bb20941ee49a38a5a1d74250499fa0f219244d541d38eb2453c41581d293331b74635498980fe05ac06343dd87ba0dc24c1c61d0af125d630e8b2492bf1d1c5ed480f866e3ab20e9c015229e0d0440e89a9006200bc871880f23b2074c112494988f61662492c61b1ba510be419847b230e1e0c2178e310e36355c14c8fac9237005419a809d0136279400648f19066164c0a5864491af171c322814b2609231685c8866918711ec6838c6f0a0a31ca440c82b0d763acc43ad1f70e3521ce00b84a290bf30547ae809d173d206640f881d010642da406c4e1062a51642ba862a8f8f12ac3e3876c8e83152422c857d218a1bca262c32f19590d8e3208637152a056e0208a8681fb056c07e840284572a3454a87bb225d02ce059888d152902ce4268ead066e1314452804f114e218c05986a304561d04545422b90c60ce419b83190dee18d4774863b0c8235647948ad3146e08ac54d82dd06c64c9c360800d10be0e9446147418d463ab419c84c5114e1d045408a2f150a05742d58f529017008431747418d463ab419b884d10c602cc8698339063222943a088a71a0e356423d8bc713d61494400871902964d8c6138677101a20644058a7e90bf235c68b4819898a013c4538ec69017286c4698a2f10c60c1c7c48a8086b30df41ac47f79632) (ReplayFast.packedGroup 6 0x1d5601a809d0b31121e18d8b570722121c50a45fd9be61f3c655432792ca3c12190c32114661ddc5164321864e0c8418e8a4e864f29a41938a488bf32ab45598caf14650b3614e819d04ca0b321d1c1dd23d90d962a7800b001220b423985970b3a052c4c640138026312c5a8889d0eaa25a444d889906ca3162009c053189622743aa8969113602d40098a82816b226c544401380a622640088037110a29945a68b4f15de134c5778ae715d21ed451c80690b622ac418e815d03d63b245988a23144a289c51485f90bfa242c4fa89c711a602d41d1801305561fa25a7c0530bd22d3a5a6c03700a6004454388990bd2316431d8b4c98b3221454a4c4f83ba46da625c6bb08f63acc4c392a918410dce55e8aad06e62aca623ceaf1509016e02d800c986b3eec91540398072178c2ef8509096e1b046c7462d8c5a2a52617c5e9150d30a63558a7298472aac1688a7c98431d1c23d88f90a222752604c82d0e8e11ec4598879109616648df809d06852f969638a6497b310fc2e2478f8e9e1e3a46cca9f079a23625eac64918a121d643a8714979b0f3466f8bc19d7a34425daca6d1d0619040208a7c8ac3158466c4b21832a2c825d8c07d1cd52eae4f2898b0b2e1664018921897531d4c683847b1f3214144c548f791ee17025d2c75328c6206c40f832d171a0eec2cf48439a8e210a406c6bf038d1996406886080ef01dc006432d8f4a0cb2331c6630cc92e4e6a389de8b3f0ce42cf4b8d8ea60852332c66500692dde39d8b7697174f242bb4b878a1a052c01a4b838dc615f25c0c00b000e419438586ee96db41f417c908505fa0b541c7901296d74aa407147bd9f7e213a2c1c7230f7a160c3f84b65905a4aa42cd4443917a110c5b44b6385ba0dd25adc86918e24e7a148ca0f17a20a425acc391224124d62bc84e10af50616354844513b614d461887bb11e6219c0c28a21128e23b47e68045118224d43bd930b1746329c5d64b51866e2fca598cb3115612d3e29a9206969b265c5e88b311e792cf61ba836f028a0fb259dc7bb213d2cc65438a65145e14d48c64b219a8e4c9a58bc63b1a4901e603c800c8ceb19d45854aeba1fe1f3e61b905a87a71f3c1e9886895cb17ac7df8ddc8a97152c2a4800d10422b4e22f82b484bb06cc12e94b6954f11d454ec4510931290e52085ad15b527de36181e11cb21c5a4f6c6c108fe278e9d1865d13ab4c1447893a2921b1cf448649a3827a1a92486c04908824b222a8c0830c3e15e2220c54b0a9200340de8f848093536448688330422012441088250a9e154400684410e7a06f46cd92af1f3232443778349002e117445194230942021c3fe87088dc31edc52345cd948216cc5654441921a536441980491042153c2a8800d08821d2c3909410892705244414441a30e1c6c0ee801680930844a6c8833121a16749d1814b0caa197c02480a08423124c9e3404984221d2c48694d910664e8c2ce814b001201244d182e1000e260c31a84411602290c5668aeb0b622bdc2e68b17161e2c5434bc78b0be2313a2e6d08727591106108874b1cc63f22108c90d29b220cc9d1859d0296002402489a300a20b844c18635230e005c34b8211040a0c4494b83790a2246fc01a85cd0cee0a541bb8a910882094c7fc8307279e278c4ea469780122434a6c8833274616740a58983230e005c02489a300a20b8431a910f062a52fc1058379252e1ecc28891bf006a173433b829506ee0c1c2208ff9279e27544f18b150dc21a5a4f1c5b3150527565238bfb1489110629484411c25268e4c18743173e246c8c38719002e082c10292de93071aec39e891b8b8e1912489c8252145243623d94d892132c14578863b15c923560ee819c87b70f6c1b7484790663162409ca870bd22a223f0c14d1b21149e197852709b6138c26c84e5108e1f841d98813061d1f8629384db09c613944238bdf065e1f840ee81b50f4e21be3a282c30439211e03d854b0af91f8629384db09c613643f04813836a1f8600686c10a9234ea26dc32f1cca094c26d452785be0b8400684510a4e1d2c5ef87a7103e0b8416f8823001a11d43fd87148a4f1d2c40f82e105be208c0068825065e22842288bdf0fc21eac13685268fc3209441187df89b234ea293c7ab057a08740ef84751a761c5429387e5008212e23e6cde7043d1e560b7839e8dc32b342f88aea8d3f11e472a4697962a22fc58b405f95be1a5c51b8a6d14a632ac833805e8ce72bc43988a568cdf19c4339847b0c57029401a456f958e1cbc56544ff8106009a26fc0151345132e0408982895f48fc874447189c20484317443788e6246a21ac335002a1d5c0e18daf1baa1f844098c908617219c143886a859716a434842c7952a427c54241f98ea6266422f90d309461a7c592857f10420c2a0cbc5ad107d05ce5478a8b0e462a32033cca9150101664428059103a2fbc03340739b4e15c493a4067913a2a545458a8f0e461dec0fc4059a0021bdc01b80590106019c01881731dea01ca033c6f700b2020c0cb802500f6400429782c7001a019ca5a801721c613fc71a40678dee016403d8083032e009429782c7001a434c03390e3086e211c41342c7a002002c94981b90906005c484830e80e71bdc02c8083032e01ec8008037006601cc0069293002e06e41878333059610d430985751ce6)) (q (ReplayFast.packedGroup 6 0x2a2c53287810c9d030e91586c3104600e40209049067a2a4c33f854701d2021c31a814d186a07f47d185770bce18cc54a405180220144046c3411791015e6108c2c80a3014445380410186015c0288039114a249c42a835d276102164f48b9a80a3015c02080c30072014454a93cf01be2a4c0769313011a02140348f39063a193a06fca4101be2912076caad15a22a647ca83cd16b5037e52386e114620e2c519408d94d2472453e838b14cd014619e88a900ae0104061803917e62a540288a92810f155400480311afd02161838b5b14fd01469898051279e45bc3559453010a0e1c5388b1d14d902165188a9f14ce53ac99d810280af19fc0084051952a014472384fd144101465428641151100e6076803916e2021c02b8113077201440df833726da0c5c170929c80a303b4008874700ae00e430b80ed113200444158b7102260ee406f80410186183444e8051011a209c87c9327010e4c841838a8f15062a540428465241e14bc282803307c5023641182df216211d443a4057810e00e430b860d0c322dc444c80ed002220ac02080c30e761aec3d286ed1b7e02348648017104e015c5d4814080af43240208057085612d46394057a1920e5c00680570bc9050671c8fdb03c61c5a089c0ed0082030c2139313022607ac44e80390c1a021c020889901da030c88a8a8f0c2e3bc40bc8a9914622a7c53385b10c7e05045118cd9153505e6089889d007218340438041113203b40618a8f0c2e0c1c0a0911528d20b042998e9f1aa5050600887490a9a0d9447c847b1926199c5b34113913a00e43068041113203b40618f08810f00e4306808681bf20942a98555289619b2046c6bb0df500e644d8039010f22640768011105601040618d01120a2f248a78319060e4c4c0288f0928ae11bc3638a9f152e299c5268a9b283253bc6a987b7144a28a415686411d4a27d4469802a80a3226407680110e8e153447c89d7094d00e6076801100a219fc0768011010e227444d803900a215540468b52810b0214540408d802e010407680c3060e2264008874713ae1e0c990846515062a3c5408a95010b236454587710aad014644d889d010e15540768011105602142f185db00ae014441386a70c6a226407680110082030c04686670e8e257c23d89d71772082c4c5408d860e4c4c54a82c11c8e288c89288f2810b227444d804101da030c043855500120044415808d096e142428385df00a2168444c80ed0082030c18382c1152a2a243208084811b136470e403991362274043855501da0044415804101861aec5a9882700ae178c2ef80391e2a008c5bb4087913a03b4008922b010e20ac02080c302f21cec0468bfd04c22e4443086ef104e1acc6d0408d81da00440bc873b2456021c4158041018607840f2800b011a171c5d7889b0bc20654832811102260c54a71408d913203b4008808702f248ac0f080170046226c2978d07008203b404381790022079444d873b105648ac0f080c30282176c046882501be00d44fb81bd060e0c846ed4141810e22640768011245605e40f2800b11361cec16693210082030c31a82411c721b3c0a080df1fb614c40918659060e2a54541805d20ca21ac6488f0f14450b3644c80ed00221cec020811310ba17843778e3903163f6c32c41e58e7648ac415800d21921b3c2ed891b0b8e11fc0f241e1913203b4008873b1056010462581e121921b3c2ed85c703cb226c12041e18e7620ac0db81e503ba261c15a91ed09121f942c7821e82f3226407680112456021c02080c302f2226c0f08dad10c2044c2f085e30a9a154c71c800d1fb60e8c78441e1808203b4061889902f2226c008922b010e3c2444c80ed00221d2402080c304c220ac6e2882703c243240f281dd0fca47b20bcc89902f2008c6d6856282f3021c076801110560104061826102f200342a98c2482f303b400880870e8e226407680110082030c130882b0d86371444d9321060e2a0c5448a9502f200c42e38ce483c301040178e3919c905e64158c7308ca1dc45424087913203b4008882b0082030c2ad8861113a0d9c172802309663684043800d21621b0c0f084d516ee05e20f0c337167d05e644c804101da0044415836705ca12c4259800d0d86156c44d8861018622746d090b11b8a4c9c2ec85d3004612941f48179006a0e6c0f082cd152a1ecca158a8b144223b421d436781da0d9a2adc89901da0044415804109b21d1c172c2e519a642f41cb43bd88fe38c2172c50b0fca41b4017922b11d105d608e826b061a0ef2076d4352366184c44e80ed11362acc44c8ab900822afc1728aaf19b2288c6ba81750a8e10fc97480e50cf22ad43bd91a50fd22ada172c613113a01040768abf1132156c029855d1b260b9403f867918922ad2076c89901da2a3a172c6130a8e4cf20bac613000e0b92076c4271136184c44e855b0a8e22642bb8f1325d203940758faf02ea19e40768e2b0f9f31245454495892a0332076c55b1136109c30985470aee4ba407680eb1e263ebc44e80e502ea19e43e787b712164b1c545490b9e26156c30985470aee4ba47d780b90176226c075889d01ca05d4875805314951f3e3db8a7317ca292402987ce8fd3079c9e947cf814e38aa33cc46117fa4992172c547008203b41728b7b201a38e433c91e103f91dde1ba89b5047d) (ReplayFast.packedGroup 6 0x427a021c8a715161aac0e98e6105ea010c11a80170686229454480b3151a1d644468a9501da273c5fb82550da2213c21f85e71ff615da076ca2113b203b46068a8484ab273c5fb86d1109e10fc28f423580860c6417a8a8103a628bc54587e71cc207ac19b8a650d460e44355815d04aa2d5450a8a17143635d44a68fe913d2234c368922d034a387c8a08403127a24fc13c89311172110c20f8cb70469010e17a8a8115163984021875b17922a344528a891096223440f882d152a2a146068a2117ee161465c404394962a043ac888d17922a544258a8d1ed6207c41688a50f8a29945428a890086335a17aca8b05ea0f3c525872717922a321e7c2f515022a2c730888d17922fcc54a8a8d150a22943e28a89011a0e2c66b810d14fe28842f58bf7150e2d540bc8b9514c90bd60e98a8b05ea223454a8e61066e29945408b551436234c5078bd1072228bc3f388a5108a2a2470f83cf181a302c5428635081a134a1e7c3cf07a207ac5458837151a1cdc04389e1150e1adc47584ab17310bd61a18a4b0e4e02cc54641d38ab2398454586ab111a229c54a8a81114a2a2443781d306320d0419c8a4b14ca0e445aa81ab142a283c6ba894d17a21b5c17a82fd0fea10fc40b805d247a15ec2bf8a85011a151c2f38cd7150e1ef435b896f1add074e45387591d5a2f6c54681d30e4e292a437c759114e2a044468a95114a2a2442a8cf117b6207c0e98a8514963dac5328585140a3aa242ac3410672292c7b58a64906b25ec4e0480d906239c4070918f0069050619a81408feb0f44700443788e611dc00a84370196033497f816510691fa62398a9c82570f4409547d5a1fa214a3e6c47308a23f722cec8330f8616723e3c1b510dd026e41987c3260a165c04e809b12351f0e4198821168e4aa20a1cb9f102104d6328813481e303c40a1800681e351940a180f08f072a0c87f8a868f0319341e8886a8ee30e4482e45fd80d217f23b7c9cd13851d9e415847b11522eac00b833d20911c4e35d873b0a9647ca323c73b08be127c25184790dc10a96156815d13f227ec4e388d30d2a26f493e838d0549071e0c581c68893191c22446ff8e8e153402b46fb88f6153432a93a28d6718ec61586b28dc3117ca38852f0f421bd4012880c8d9f1af4006409f905a226437f8cf7114e030c452809e8d7318ec2f485350e462cec511899b030a1592359c63b1c9513ee27d827b11d510be4168bef002e341c3a3847b093e2eac217869b250919e62e0868f098e107c274844b1bd6147233ac7671cb519b6330809d129119661e88da88c831f0c31fc3cf10d1164e31a859328da219a221cf590da61b440d284428c332a2c30ac72f151d17e636086c327e11786769930c8bb31ae43b745d78a4e3e6a2e9c57900f601d22e7c84d2761041e0f681068b43168c3b845838d52160a0e9c8a503a50b2639882c88b2b0c745ac458f8d621f1a2adc54f1b95155e6fa85ce80d716c403545558e4650ca2a9d2a928fd0b362a382cc8a0f153c4f644af8a8e12ba094c80f025103862a2940480f715247b8400d80f60032045c0e1001901c6038800c80eb01d4006404d809a0032025c04b0019015602a800c8013002404540f1801203c2003c00701e1028600380a0814f001c05344fd82a21a9227ccb45107a1cb452e44d58bd237fa0f2c32f03c912d603f861f08be15fa258c7f70ce9129e6328a4a890b30dc2fc44838016120a21dc6491509109e5308a5121fe29521f1cb0715462b9c52d8a3f156e2bcc1568bcc87634bf4564410382064122148c041052201049e043a395e63dbc51f43978fe21fd439582ae86cf0de45fd43638a66169427c435d88a63552179c16f0d49097e08f8da70c2601ec12f8a0285cb205c2d7856685c30be42b4853d1ee90b3603f86150af10b062f58b16853b405417e42919a0222ca105c747182a015c04dc09b2455082661d82f483ef1d1c616888f110a30220f2c3b1083507860a68b888227014c089419592de25dc49888eb1172007c5d6863d0a863c6a0bcc547247e15dc2bc92e908b61c720a0c081203903b660580ed19b5044e416884b02070cf445940ed8c6a119494240e9904635b491540df973e1c62061ca2f14ca0c74540408d95120d8c542408780a2023401c80410cfe412419e80df010e030c4598fb709ee18249bb40c38faa1f4c061408781be1d2401c804120920cf407488b31002021c10587130941021e3a4805101be20ac01c804120920cf407488b310022a9c4018b9f011a19fc38d80ed0a8e209c043800d257a122494540ed8e92014406f80390082412419e88b310022a9c5cf8a930f6619fc2a38635029a051c07685e70206079c2e74103860e0a449cc40ed8a8e2d02074c0df00a219fc04685471f6e13dc3048faf2956178a06fc05120920cf401c867f0e9220ac04685470082037c076803501861c5c38a81dd041211d400680e90206182432d8b8a820700340208039152622cc081848510221de47fe82f31c0e16542eb8a1b11a618b2081c00d0a8e15ec026882681db11e438c820b0942148c29288b28187030c01a40df80a21d24824833d063219fc04685470072010401981df014a4a5c8f68823245603b454988b31c720aec0fb83e901be0a7424487cc81db151c7db84f70c123ebc7d840df8af601747d785dd2626))) (q (q (ReplayFast.packedGroup 6 0xac54a8f9d00ee061c53f8c031b6101de0158077002e0a9419083cf071a2a4c4c58ae8879f2a4c1e78aca871b2a4c2f885e1151d0c8641687530d76230a152c02b15262a3c54a82a505c310ec54342a5952a391c5108bf70efa1e0a0bbd48f144103f6294845d094501de081802b80ee226c44e802b271229945258a8f01fa2a0a015ca950ea601dc01c8f9d11362274363836d1ce6161c990832102ee00ac5718a57158a28ec56a8a71170a427c4cf85ef0be6288c048899b129a269c17084cd1e0500ae617832106da2b2c5568a5114d62b0451a8ac3189a0ab40ae89bd0bda289c51482a5138e234c34a8ecb00560e3491945878072226c03b85870b4e2a0c54785e914aa03f453745a78b4e2a3a2c3c89b00ee2a3c2c385a79506295c07e8a708b0f00e444d8e730ea62a547238a23144e266c4d389c7150615b654283e39b3e168c21f868f1ace3572196ca27138e288c4d3899b1b3e168c85485a682ef39cc1b6801702ee2b8c5628a3b15aa29c484f8b731fdd05de4338b732642219c5118a27134e271c36486910d1e161c28a8465093a10fc2b2817680ef00e401b8ba50ea601dc353881b0d76227444d8a951f3a29fc00b942b07c6288c4ed8a89151e2a041968bab08ca1bf43958a4a865b4c847398a850f1a28ba03bc753065a2e341dd86db006e1bc422990b1061e0ccc183831500ee01743778779087e2a547ce8ba5002e226c4228843175215b4a158a2513ea2a3c540879791a2292a36dc797113a226c3a98037174a005c4658a951f3a436436d48cb905a11cc5d547978ea60cb40de8b8d07762e948588077041a0c4418c81bd152a3e7401b889b0db620b495488268db70c1c54793211aa62a245128a27145227d44e388d315062a0436d85e900560ab452a46db9ce62e743484443888626aa14ec1ab06360e446558f6b041228543cb82d505a6253414e90b480af1d1c2a280568cf7316c8584443997e28520ddc1bb004d0a5e04088ca8523417454141938e36064c43a41a386de1b6c59e82970e2d04de019802f0cf5040e0818559026e110c0818559026e2a5402281a329162a1c5408187071629fa0d1c5591a02068c4548011105a37cc5718e750521262e00883ce88872bb40088187105624148a7942682072a4c08189fb150626641a08efd03f22a3c3a988a9008a292c5438a8114ca110c9838a8d141e1aec4c58bd1058d27ee40a8ac482072a5454780450cfa20540818acf15861df416049f795260a46547877d142104de5478045152617c468f8a0f17a204dc148882d058d0a46547914f0346178209bc0450ea61aec8a8898b058d040e41b8011030e2414081829081fb00e4543889d15122a5402289f70bd218ec29a845714422894514894713ea234c2e185c1151a3a1454084a9095a1cac16982ad06360aa407e813693ef1d4c2f48a950c760ba40f585590072011441586bb22a2262c6a2886714fe288c5c9899b1daa10fc6cf8a84931720ac23d88c318e602f42e3928e902b1b7440a81a3116525a60ca8d6e91f30cdc7114815933222cc199833d002e1b82022c045111e27da022c0450e2a2a12022cf9d152a2a2402289fb0e2a2a3c020889111f20d045408a87145e17ac40a48f99792262a42aca871506481c2d18ce92376005421f8515094501160228f9d152a06a64488a80808b292c54489fb151e1df44fb8041140a01144c5890513f62a3c0d489fb13ee01047eb8a15133637cc4c5882b12d21ecc54586bb22aa23e421f8d9f150506a63988855179101164fd8a8f109a1c544c589690f662f244f2890506324f3c545848714de2ed4614853b0bd62b942568731055a213c50a8a17141e286c6ba89f51276234c5a485c322121464479804501fa06a2502c9f7008227ec5448ed71409279641589e522a9281654789fb0e2a2a2451788158b562052501c033005e09045f44815811a28bc40a8d1e93f72a4c44289f693cb4b2422f86e50316324247cc6f103163b521b0c8230d861b0400683608e2b262c3d98715104231ba38ac9f713161ecc38a866f11f11c5638a89f7111e262c4b4801708f6279447c49f79f3a2a5238ac98b0f66082a240c82125521c5438b84811e5927b63378d5893c3023c068805a937b19645e28092931b1b04361800c82a70f440a992b093172a343da8a8e930f2ac42f58abc92f71ed45864969951e1d1c74d495f80ee016a49fc93f136a177c2f18509006924fe0758b7c926300cc0ed9130924f1edc86f490b904a15da474c331141923663c088eb0d6e3f422eecfaf0bb9232e3a081c5180a15ec188845921611d061898741062d22e659d8cff18611b8622f87530946127c28086e084171d1c61688210415216e5b78ed08e83208c3a090b09033369c1dc88188d9f1afc36748198c4e369c5fe81c510320c5441190b108b21bca40ccda7038a189c5fe85751171199616e88191b4e184c42d81c50cca0c5445cc6f30dbe1b3a40cc2dd0cea451c5fe87a301062064a188b83104d02ae2da863720de02ac165486f9066305404e898327450e8637886f50d7e1af43d4879d0742022c3bb47f58886292a39bd13b22ca154a368c5f1150d0f3e1e785e19502292c546948b1196234228fc5f711c5110e3be8c74879f2a1c17ac5f1150509e614d949084ab1e2c88c42358bc234ca076cceb1a5a) (ReplayFast.packedGroup 6 0xcd40b290b10fc6032a096c6bf0259178639e86bb106611ec616871b093232440c5850525522752211c7c50786108c1b445c78e421bb458f45bd805e2cf22d3c163239a0e7a20ac415044608940ee922e8b0f09540c3942a8b0b180c743455fa55214e623d886e8a63117c2a58ba08a3f2084954818b0ddd145e40c857d08c211647fc92e689ab152c96444cf8a962c9220ec2c30839109e3ab81c3061e208ca37441d867647621eac75724350e661cc83b1a2be06d437243998102457c0df9294870b1cf44f287fb12390dce5cf8f9886b719848fe4357864a065a18ed0b109b50bee830869084af2bec2d78ad083030cbc62b4131903a3072084c0271faa306a07fc0e5127d036e3d4879d29bd00fe21f857e80030ec454a8bf701b607ac01f83990001036e0988bf7070e036c429894b05d24e4c73e801d0212060201fc13117ee0e1c15180db10a6456c3bc8585128a252c168834b03d6000430080ff070a17dc1ab831f15622ae45568ab3084e41c417d93d680032fdc8ad838710a6133c01f8257128a0b444638915000104c65fb82a301b6456c1c38853099e00fc12b894505a22aec1e6930d18a605fc07f88c711be26e43b289571dfe13540f5831c81b70fc45fb838710a63d1406d86010839036e5fb915b070e214c267803f04ae251416888c7122a0dcc00e81eb000304c426a800102fe0d541ad83d501b5135601f8bf722b6095c1c38853099e3dda1b9c8ab1e890bee28b8fb683030e14168803f17ee0e1c429915b099e06044ab82570cfa252c17b855f02623de2084c03f17ee456c12b838710a6133c4a2894b05a23f1c1918c5305ee0e1429c855f021104c601f8bf722b6095c1c38853099e0dcc28f41098b7a3de201fc94b05a20e1c17d8d81128a2fdc8ad8853099e042401f8531118e245447f84d5064a255c3b2835506b604c401d858701b514e65fb915b128a0b444ab8fc70a7114c65fb878922b5107654488ab150100fe20e894b05a20e1c17d8bf710a6456c6c082a30f1200fc2af85310212179c267805d118e23fc03783251e4e2b322c3d05d00dd0dce5fb838710a617dc8ad84cf128a0b441b9818112ad0ec61d88f4489ab0a8c54843b19126056c5fb838717962a221b9c5bd1df605fc9ac42a3849e10720c0c257124206020d8c37303622fdc1c382a315de417456842a386e62fdc426888f05450dce02081b1152907862e381e0849f06c44a58bf7070e2134168824f06e6212c18c915b10a62edc17b87790bce067c02e86ef10421aec2bc80110fb21df444788a516250dce5fb83870e9a3174547431b867a388a127d179036306c44548373049e2fdc1c3831a86e722940d8ca8907620dcc127894517ee0e1c42682d11c0a456c4298779099e179c20e86c709aa067c12b8d9711ce248c00e81eb114e06c44c3817f0f824ba226ac41d070e0dcc4a58d810632266220ecbf71db50ec65fb838727ea2134431881506e72fdc1d8837320aa2a221b9c3b106e62b145fb8387114e2fe21d8c8a906e7093c5fb884d05d20d2c1b98bf7070e229418dcc5d15710a8e3ec8d32849f2fdc5aa824f0d8e3982127c2a317ee32ac1e68b550ef20b444a58387109a0c6c5db82f7033e3984792824f0ab2157c00894130761093e5fb8b5505a225141e6824f1956133c62980ff12960c6c4738bb7261a1d94491817f036207ac00f89bb063b2fdc6558945079a314c07f8b55099e0b4400e89570cfa16f4303431ba3622fdc6558b550ef20a8c18d83190bce0b444a5838706961d6c4528a8315162a244258f49103a2a1c28b8578863721342ac841c85472fdc6558945079a314c07f8b55099e4c34168824f12960e1c151803b11ce238c49188fd151e2d5c18d8d81063a1354037431b82fe06c4174834b03d64c1ca7742a385ee0bec18d817f151e239c5ab82a28b0b2fdc79b451780ba0bec0cf8fa30de90606365818089ab157c7bd44cda47e2f5c7f58fe5183d12c6228913b0af510a60e088e0884f1d1410743cf8a2e18e434743ab904a447c954438d9ab22f1c0a580a0869b1bb41a987ac86431cf410742e18c7a1352154c2d713f90a8e49181b084d709ac08e8026841b3e74086916e83db3d04438406b951e2a547ce809302ee2414217806b152a2a4c0f68255041a2a0212ac2e110cd08365108a2517ee27d4545878b1b66109a0f6ca95152643640c38a7f060e50ac5108a2917ee234c540825507022f3a049c17707b101ae4548a9502ee01ac3a38011113a024c3ec934708521c849e78a1116062c445768b0b09620eac0c28a2281274d1c48483210c761fdc0f68ae680d70ccc5ed8a9502ee22741c68d010cf60f3c0c38a7f011a4c8454a93cf1f3a13345118a21144a289c4d389f5138e08345308b0316222b3c56f947715f22914398809300d60aa4151420d91da2fdc9e78f9d066645bc1af884f06f253f492b820d1746161402e834d0ce61cc436a8a50899b219c54a43cf952a05dc9e78f9d1ce61f646928a92871b004473993cf08524d1c40287d90b4628445818b1115da1ae45854177952a00ac03b81770666389c1c683cf115239cc3ec89f6879f01dc0bb833322a10e360bb807706664544008417780ee05dc0c38fb314fd05de0158a93005601dc45487d9152a3e740bb84d310cd0c86574863b15e90a9663890fe80ef)) (q (ReplayFast.packedGroup 6 0x2a4c44c8ea9105a207c40e805907723fe46d38c1a85972a1c4168a85020e2a4c44c8829152a19244158ec9144619f451389c71336311c40f881b0dba1d4c0bb8a830d020c0a07fc829152a3aa44168a85020e2a4c44c8a8f059603fc5438b3b144e271c511899b105600dc53280f711362a2462383010dba1d4c0bb8a830607204c42a4301951e2a2c0b9830081ff0eb440f881d164e03fa180c6a90f762cec5118a251aea276c4798b5f13ea155421082d51e462d82165c10715260b2c2f3889d150200dc5328ea910522a5444c8a8f0f7620b4542882b00722a1c62382550d62288c47989db05aa0b4c1818173060210845ba430390362e343a9802517210b2e0838a93006e299444c8a8f105a2a147548829152a00e45438c470596192459d8bc3095a0b5416988bd1252227444d8a8115120c0436386dd065a2a0a180ca8f167628943dd8a8b1d4e22e45f28e8b03ad0b2e5428a87188e192447b8b3a820f041c36e82cb151e010c08342cb820e21347548829152a1f9c36e94ae820f20a454a884d105a2a14754882b103e206c0088a83150e17c43248107295e2a3c0bb875316761eec3408a21117e29944e683910605041e4168829152a20ac0088a85150e2a0c75482cb020e2a2a165c2cb14ca1d64416882b00222a0c54385f1150a206c1808a2117ee27346558303951222a45404301905a2a144148a95150e19246058ea885971d644168829152a20ac0088a85150e192454185f11036229c54091c114fe0b2c545878f0ca622945178a890ede340a165cea9105a20a454a882b00222a0c5438a85020f0b2c08386a285971924605428f9faa13fc2bc428b9faa364a130ca9b207a2a62107c6c10d86422a0fdc32f084d07163968b06829b217c23d89af217e4c12066c4c90a35015602a8a531a422b6a02ad03d107a294439a8aca805b00b402a883c8173151c54340558132292c390872d0e6602e2016c0cd005a4e040a6402d805a2a241bc825307660ebc549814d25de020422d84af00aa2a14046857f150e05442f38bcb1a360b2a0a6c789013200b45448a830b5e342c66587210e5a02e639a8a8b151a1b54547405587662a4c1d78379005a2a2497788e9095e2a140478a870b521bbc837402d819a05bc02a802d27022494129402d80aa1e244558a8f0e6a033444b8a83005a2a1ca8d816f0172094c45186fb038a0f6205cc5290c161a92016c14d0f122a0c4558a8f0e6a03344518a93112e2a5419885f10c9619243268a85005a2a2c3c5884f142a285c5078d7513ea2f4405c8dc9061d02e602a88ab112e0334451878907b2252423d924d151e2a4c545878b0e6a2a54198816f0cfa0264129839d075e12f42948a7f0d4a3e4c27088f50936265405c851b06261fc4895946c805b01543c488ab151e1cd406688a31526225c54a867d07e207141bc8253073a214c25e845d14fe285c50785e113ea2f4454683d30f7623d40168f83132a250428d877d072d07160b78331061e0c440e281bd25fe3e8495486bd089e11cc294843d09ae1a920a6c789150622ac5478735019a228c5498897152a53dc0fd8a870a6a05320fdc05511562a3c06688a31526225c54a83310df62a341ec87bb10ce28845fb948d0bce0bcc29482530a7d05360a68a8e80ab1e244558a8f0e6a03344518a93112e2a5431a8055150653dc32a8a870a6a05362f88697151605341bc8253117e11743dd85e115190536198830f062207140de8fa125524bfc22e86bd08e610f4252948b0f7901560b792ef01024e0447483af02961f8c94a80a700a903363c48765150602643c68e91115605bc04c82dd0f821e243c690b1104a208c1988a8f03f619ec39e8a8b0f16225c54a82610f661c2c107828b051e0a7c20d83c7274209e41f7887f019a05342f384970d490a3e54a8a8f0eca209441187f3199627bc0568bd1265e164c60a428b8f160de44288dbb142a07cc9cb420f8f662a3c545878b05360a3c20d86ab06f2083c1294261951e026433d873d15161e2c858847505be207c412882306621c7c0f192cf0516106c1bc82530d561edc107cb97089e129469d41fb909a07ec44b83d883f72a341308a8f02de1d9454190b110460cc441b84530de61bb4182820f019e225c543848f152a14d42f881fb0f7620ec25280ad265e18d447b886684c305bc42690b1104a208c04c833104c2094c1d783010606113c26c8495019e225c21e83d9091e1bc2130c779151e21343b290b105ba0b3c04c8837112e2a541908495151a0f643dd84530da21264543874d1d5612cc011826089332a0c2f8883b241202b428a847309311b465468779150620dc1078a870f0614d484b4495a1622094411867b0e7a1ec422787de86430cc404c816f112e21343b28a8321620b7c16e881f104609a420d83c727424b3c190845308560f6438f867b04f21252190ca950ef22a3c42688370f4e2a341ec87bb06a60c84368887e8f4f103c3d347c18eca2a0c54987c111462a223e0c7890132342c3c6c7210e5a19ec54647898132292a3b2d0b1104a02046a0474d88a6208c190834c8ddf2fd44d246db97021c6a36ac6bb0cf61e3c3f68fa08d9711ec3a587c31aad026e3a5847b01351a563a38d010ecd19ce19784270ea2070c129879b1c19181e1bc84268c0723840e08da68c0302048a18399002a) (ReplayFast.packedGroup 6 0x1445448a950ab217ec02c806302ee1aec09481ed011a2a1431985a30a6627340c3911b134a2a1c4338ddf0e0907b635d874700b211ec7cc88810e361fec5c040638e8e01445448a950ab2018c4eb86ff18de2a1c3d98e610581018e37b805115122a5442685590bf6023419b81ed00d6061c5428a8b151e2a1c1b685a313561e2c50a8ae514ca472c0318aea866f1bdc54a85590bf604a45428a8b0c66168c2998187150e1dcc3828e6106622b945328aeb142a018e0318b5f1d1d014602c860700a2453c3c64051890a2a2454a855900a2061c543863b066e229c106ca890bf61564106448595120cdc2fd8485144214de5fb8330890b12145448a950ab201440c38a870c76115a242c55900a2061c54385350c0e0ba419b8a890bf6213404d86950a6e229c242878680a3181c19b8a89152a21342ac8a7f036228842b6879b0c760144543479b952a1e6c4538e4a8f372a5434a8ec88adb2a243039055142a266c2ac81b1138626943af85fb011a15b2303ca6500b22fba19bca89152a15642fd805914161e6c453878d0f4e1eb4543863b145e29942d8815d066e181c68e47ad8022013c53247a7914e2a0229bc2e90a6d1e36174878d15111e6e426878911651e3629b8a808f13213407f4427884e2f7c22e825285df1aa43c58997133a266c4fe88cf142a303c17788568f07226c54946958d2a22ca3b9c9a5134e2f745118ce90ace111446242cb94460b2c51345f39442251c511899b0be6159c07d85c28edf1e041858b4a8e9b27ac6ac869b1a0d1d0619e871f80b230fa387c54508be1c2e09691f2859b0b34379c7a90ddd03fe4548059114e0c6c07f454f85ba016435f81bd1e961c3c44144cb80d2274c4d0895316d907de4eb81f687bf11ec446888f250a4b344f58879014a005a16fcb2d00a90906120888300b222da0fec02f07ca07f2146c6bd0a9e20c48d1426985be447a12dc45f0d760d4a02fc05f15a9032e03a93650195063603f83de82233564419847b0cd6246a032c0652972187443040f5960a2d0c589406581da52e430e889f00ca242c2bb88210dca36b408894b9106e0b9c57f883d0e422c7c14681dd002a09742518529004d019622884e30ae652e444f80ed111220dc6d681110f56132c03a826904da019478f883d0e42389458f8a951a8a0054873406580ea213441b851316de019407a4111875a2d0c52140eda97203b408e897517fa20842b98fc90dd903b6a5c861d01da044492a88610b5a2ff403f84cf145504464ba94b881db52e4088897529722224410854724aa15cc37986f11146227c2d6877917fa1c8403f8a391466291c52187b701d90446a5c88890c3a25d441292550dca19d4430889f0b5a06345fe807f022228b4523837504b628c237dc6251b4e184c93180f50a251bbe22f92fb0dbf208409645c98d7e172236ec8210af10f7e19d83de8dab0f348784141802a0cd45d881408da311e429284a08d731ed45098b8f1e4625a43f946a38442099411146898e4a2b5a340d3530ee50b2e4cd89a7059519ee02c8341109519c62a2855d174218ba1a9c3530dda128c65087ac8ca726dc7074241806600bc120465182ca47340634603905e1f748aa45d59eba35645e387430fa623c2286c50d23fd140622f849f094614048868ffb23e50a5e19c82968b271dec55a44178eca105a1dbc45f13322c943a98ffb0afe152c1db44f18eae13c229fc7571e4213c62988bfd0c0501ce03986e481c319c407044ed804a202a264c2df0d86209a261c33525ad12f62fc8578895f00342bc429781020a5c8bf86e4893322741a144978a8a47ca24acf652259123e2bf857b1b4e1b7c372446b81020cd491d90e888471b0469d43b1904a0ec2210c4210e6227fa210ca5d0e4e2c1a1fbc081066a070c3a043ef8bce364a1e1c46107dd0ede060801686a3117c27284dd1b4a2382182c0210b1a09945d342af8d7647ac3d04277a6ca031a126c82124f21b920f8c1c30eae23820ebc1750de5060e3128fd882731d3c470412380fe048a085c14b076d033639480cd0d621eec2768867144628844ed88ed0dfa13c450940cd8e521eec1578305189a042c4f488ed142e27c441d884f0fe21a0c066410b8e5209dc1a8813911de24ac5a587bb14262e3c0858a15142e276c4fa8ccd107a1fcc0c181f103ad042e428884f021609342618b68860b1ca45108a2517ee23b44fa883b109e284c3f884c30d12146a157c3510e5209dc3dd898f132a0c14475894310ce20f46af930b07a228840f88bf711da0abc428824d171d0d4639482770d621eec434887f07862d141b48a231442289426184f113b62fdc47689f5199a20ec4288b8f0fe61fc4344824d07ee07c41a843058d6225e447581390ca20f0c211846a84ef1ac43dd8277144a354c7c8827f060a34d213bc7bb13ea27743f9827719990a16022828487df1e6c37a43e3836a06021ebca3f0b5a2b621d6ca3d0b5a2b5a0acc87f151a05642ea4397903e208c23a8e5486633984427432d93be155a190c7bf07ad0c16a7289f0860739ec54842cb938e0f8a083cbf70fb2347a07fc81502ed02d613690d680b3041c5498039020e2a4c05a8107152622644168a8510522a545438649105603fc53f8ec91442251c6238a8f1d5219f478d82cb15160c0453280591506168c35c4059820e))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec00285b1003e340c0ae89c5138634744cd8bf7128e0e541c985651356017a002ca2f15120184049805100822a1c02c801f000a26ac3c58a1713ea453c38a8db31495001606480b300c20ce400282dd00a22244049804f008201648a780d506f2167c18784f306de2d8c43e8f4b01e24a3a06ac84d126d0326059805928c5007e0d48050800b2a2404980b305d201440208a870bf6016453f80050b62224400f878b0f261e4451780c928c621c2064c535142a283c4cd893b0b82170c78d80d7118e238c47f897300da26a42b5401f800a2a242d88a2f00a201045438a7f0a6a2a242fd85591fae283c49d85c301aa035c78d8a19138e285c4fa8a1513362b9400285b100c202cc17489590e4204a40aa801f01923f0434987f9127209ec7da41558bf604a426085190ad648243fc806d04f63c5a094c4e909ea482200fc0b30672007a064ca8900a2010454385350a3229fc2fd85591fae283c49d85c301aa035c78d80c911be399c35687b91d3903260288041151215647eb8a151aea0184049804f07120324083cbb31519032612887151b75007e02c8c6b15150016028889114fe2a24030809300a2010454385350bf6032434783cf0a32041c50a8a17141e266c4f4893b0aca17042e18f1b01ae0354002878b0e2a14d42fd8a0f1276170c06b8a151336159478d801f20261abc74e401f8a6a17ec507893b0712329c92d4005883e112c002896f12ee23ac00f87b904521e4c2ec410794fe01440208a8723aa2a02064c605138501860648a89009e02cc046806114fe0ba40aa40c991220142030c0930166014444882dd011a01045438535151217ec2ac805900c2518c3a993210252159c2b2805d087e032408384111349041e2ac85fb109a2a3c0f181071385032600b90d3241501860498045009e0234059805100822a1c29a8a890bf60cc450a8a191336269c4e38a8f00c20ce454285a320de159c348808f00ba054406440618bf60cc450c89c70ab24c845468a8115160b84391806083c71564990868f0d92145465e8d5c8253024c0948a8882ab2a345428a810d621b9a059ca6500a22244028888d016605540288041150e14d454485fb0ab2078c0f6827c83c701645478a0b008a2a04a4584a6837b1fd45474155809e2a34544805100822a1c0278a650126224454585350bf6156435481550ebe06f416a8173151e110c1779103033e481c1418341002a03dc12c9145203906f60288041150e14d454485fb1f8a46d20aac05100822a1c5448a8f1f9e110a059c04f1519024e446805080bf05542e0841f1e85013e02780511cc2082c02888910166013c11781e30ab2079c990808d00a201045438535151217ec1988a15141e28646ba899b1276271c2b385651502170c68190a7151e00ec2638a8b047a28aa027c0510e76017c448804f045e078c2ac81e7264202340208a870a6a2a242fd8059012610fc2b28129933628543464093909a1aec2ac93210bf61bc423e81bd109e21d450c8465138e0834364405f83ce017c2ac80510e76078c1178017264202340208a870a6a2a242fd8a650126265c5ee899b1276270c50a85c30d1e417469980d10a2a0de453f824307ba216a049c5590a6a190a02fc6c7045e078c2ac81e7264202340288041150e2a242fd884d14ca2a046558391111a285450c8a8f00be266c4d389c7012604a2117c1e30ab2079c990805100822a1c448867f150229942fe8a2e8417078c0208a870a6a2a242fd855903da3f5a0f3c05103ce07de3a4847b0f86353c43c866e83cf01440f1801700b21d1c23d888d1755078e0288559120a1d1c446889103c6026c0fb41e380a2224402c914f011a2a240288747111a2a3c022890500822a1c29a85fb00b2078c41088230d861b0435d941f0662168c50a8a0f1432266c49d89c719c645b42e191bb00ba10fc06885151402016a0f1c08d151201443a3888d120a082c0208a870a6a17ec2ac8059109a078c3ed87dd006a079c43a84750aae47345979399150a283c2d1893b1a3a170c0a8822e83cf014442680590ab2082c3a3888d03c61f6c3ee8035011a2a244828041150e14d42fd8d4703ce209c597939922a62a1450a8a0f0e36168c4d3893b08ca34742c485c302a2023c117c0d10791078e02082410e2e078c8a99162841701440208a870a6a2a242fd855900b22234448887b151e24143a3820b229e0234022822f22aa1c6438b8331283e119423a882110461b0c50a8a0f0b46266c4d3893b0ace1f5c2e1805d13c108be59092ce841b27344d28d5c825314d42fd905d1a3a28545078a19133624ec4e385670aca17042e183cf098e00ec20f8127089600144b7890f11d6018c3dc822f1a7d024e2d18d5d1d3246ea031c03b01f60362028c1291512014403180930eb22a542ac8011150e18ec2fd8a850596115a094ca8900a2018c0498759152a15640088a870c76213409480ff041a256422b85fb14422fdc13eca6519562a02106c129109a03fc5448a950ab2018c0088a870c7617ec5178a81106a340a094ca8900a2018c0948093114e2a542ac8011150e18ec2fd8a2f1502340c29b89c28253024c3ac88a712b22a3454585fb14ca292c54087270539024e2ac884d0125018e42680630252229c34a412982522a54046820d114e018a0f6c27d142904a63c480638e8e) (q (ReplayFast.packedGroup 6 0x3c424805918d6292c00787211516036454980dd1ed5003e0308059001e212a06cca4b11322a2c033ca8f008a4b1a030c06715162a0c0028a9311322a3c3c18a8900b222744428a81152a0184546801102e62a1c40984d30456453c5118a4b030a1712030c0611791019e030805918d5018654180051526221419c8341067e2a045328a4b15060014549889900562a2c41b815f1529017e01c8a92801f0d04525833f15020ce453281551526003c020805f11660b3406c405f80822a544528a8f090e2a2c033806114fd003e0aa8a930682292c19f8a810672299402f8a8f090e2a2c007888f0205003e1a08a4b0672299419f8a8102aa2a4c02f8a8f090e2a2c1568a8707220c6454485eb10a62854497894d0dc2124400780c109da236c157819f151a1cac0ff41558072055441b833914ca0cfc5408341149622644428a951516057e5478285258d05560aa815988be027a0aac88500be0d040bb87a108be1b7a07bccab1872056202fc899152605545258a8700b2229c425888d15020c6419c88a5152a299454484d30bd609f450a8a0f129a2f4449d815900be06ac545405f8342067c44c8a931502115c35d8f25174e1de407b8391238622fc3e4805e82b30e44104815f05fa205c16985c30b8222fc07d84f500bd05563ad867a82a72a04517888f151205740208a870bd600145418a8b111a2a3c4d58a19138e054c1ef808d19aa2a120a9c041150e223c5448a8b000a223454789ab141e24ec50b89e913ea28546ba878b1502016454681730642110c8d280f114962fbc53281ad02530694083ca130b1e12b435c40f180822a1c4478a89111a2a3c4d58a1713ea1e2c54080451b6503660028a8300b22a2c544884d229e292c06c8a8101e201044468a87151e121c4d58a65142a241419c80810eca35d45469183062503c64268005150603645408059229e292c5458d710672299424381d3151d03664538d011301035e5468b37031219cc54740d586560662064c8c925bd030e51488d3107e1a2c1fe40b38e9e117c29680930946070400b409f97fa01fc24740938e9e117c2968fd5099e21ca03dcf6f15e501ae25485ef0b8101a6404841a80bf32ac507893b10d60f4418583910ede23bc4888efb0b86018c0ec82d501b1014654a804f150200140288a830a8e3ba4543845714422fdc6348a8880a30014541804f152a2a0402f808d00a229fc03485e7195628644e38a89145e35dc542406987220ba442685790aee11445b785dd078e2a245178ebf1509017e0278a8107220ba454a884d00b21d7c459809f06ca2dbc02f83c719ce0fac0348179081a18d45fd877908523982034c0350cee166c8fe8fe50af215ec23889b480bf15142ee85790af61334270862f022a2dfa028ca9506960a8c5108e4a809f2a0402788a500a1013e54688a5151e223c54a8391009e229402f805914161ac47ce82e901861df4983838b142a285c5078a1b145e29fc4a689e917a2234c916815300c2284c22b8641150e12b425585bf0b762d2c8da82d31179019e127832680bf017c546406180b2182427b854725d201ec4ef94a080bf22940de404f800a2a0a00fc00926c900164268559000a223c54a801f114a03fc027805f150e061c34e8a7f1f3a161c51081b114c9017e00288a5151e17c468f8005111e016400f88a50ab205dc8a78a95109a03fc027805f06ca2a3c3a985f114ca28544a68061060e2dbc50b89e9133614d45408a2f00d216542b5819f087e178437a8779008a318c0ac4061941e2f4443588690c6a1eec3658a8c80bf299451785f115021dc450a82db1509007e00288a5000a22a4002888f003e29fc54a80611a8a007c03080050ab2017c34e8a87109a223c0278b2f20ba28544a683d914fe0b4404d8067145d01860028559109a223c0278a6480bf21342ac8005111e013c00f8a7f152a018402f8a7314ee29a43c58f9d0715017e2ac8005111e007c0308a7f0362288402f40619152001200fc0050ab2061c00f88a5000a223c5438a95151e2a2c21d869680bf2a540228586809f01645f7806a803f0014452884d0ab20014447804f07b21d7c454801f00b211ec04d859d0d96141c3e18fe50d3619743308b6f104e384c01a90f910da26d2028c88f109a0f62027c84d0ab2001400f888f07b2223c02c874708f622a44eb8bdb0a0e31cc1a19187017a106200fc88f00b22fbc452806a800b024c547805111222a040598051112201645f78a89009e17ec00f8853142e286c4fa88d3000a518c86c805f147e0574889405f8efa1e5a002ca890bf601440208a870a6a007c4298a15133602cc0308891000a18d4997805917de024c02780c90ace017454585fb10a6285450b89f51aea1e2c210805f0d0e035418c8313033e041a06ac5fb10a6285c4fa805f0f16286c4698559109a100c3f588dc819317ec4298a1713ea1a0c545805f8f161084144401f8166001431a8061265e01645f78a8900a20104543863d0c72024c027853506f20e541c9801f1356108450a8a171436266c4fa88d300be1a0c38a8fc080bf1e2c2fd85670b0a017446f8939062223ac3fc87f306321a1c1438400803f014402780b3012601840028635070229fc997805906f247ec545805917de518c1468753002e2eac23b80350a9e422c5b24005951201440208a870a6a) (ReplayFast.packedGroup 6 0x3b475840598a961cf422f84410a8a207435d805f06a6005c0608c6b00b1017e02f888f00c1017e2a5873d08821514372805f00c320742a5845f081e1cf46488441038e45546d585450a8e1b9435d87a10fca1c241a6813722ca03f405f892480bf1cf422f8c91081e071c35d87a10c061c241a691651942128c05f80590cc6249202cc3031522015ea5c883e808b15c402e854b08be103c39e8c910882071c8aa8dab0606151437286bb0f421de40f08b89053604fc02284a30d4a005c04f807f0b921f941f083e500ae2c54a20883e80af1024a5c8eb0808b04fc0a2827900ba0c0c4db877919421ff4297826b06ea0f2498983e91146509c9e093db1a42298c0228a4c80a70cbca3940518d7e2b4a027c1b70e7e092a022cd451491010e0a589a280831b942bb857908b601e401340378dca12ba015c015043e27240ee803500ea1942014c6bb0bae0fdc9414013800a1642007c45f166900160028a951122001454a800f152600ac0098a4b01e22a2a007cc59000b00a45468013149600ac54580431526226454787831512218c0228a870456288c4ed81d51452234c51389c709a600140078a2f009e179c6d3824700a22a04020927d1d96393c01b83d11cce0e3c5324051808617fa027c0431526227401480431526226454787831512218c0228a87045628a44698a2513ea2a343dd8013149600ac5458727001e28bc5408ceb19863b2a022c05f008700ac0028029151a213402194ae805700140148013001e00ac022801700b21d4c635845f01fe140424f83430a8a11cc97086cf09a101160028029001e004c00b888f0ea6117c446850109463ae426e855c805700140078013002e21343c188990dc2004622f88190cea15da002c01115060014549889900262214015401195162a0c0028a93113201147538ef10026292c0148a8d150600145498899151e1cac0078a2f0f062a242d8801110262a1c29a8d8d02ba0ab40288db303de013c01b89f90c7a29fc4e382c906fe0df46fe40518026003c6c68029151a1aa45258a83000a2a4c44c8a8f0e5628bc3c18a890b6200444098a870a6a299490381ab0995013e5438a890026292c0078a2f102646346818a651386272c01b894711a629fc2e1927d069e3b2a020ca81152a004c525800f145e0c1c9848e4a807312645e44029805201840148041151e003c0098017149622a43a3876717922a245428333113a224453286e115262a5454587310d0100a602080390f060014541888f152a19f45408a8f001e004c00b8a4b0e9a2f24542834303f22a2c0149081150e2f6427b403980822a3c0098a4b15020ab40078017145e2a240278a9300722a0c3a68bc9110a2a141a18a95006e29fc1838bc11cd900e60288041009e2a4c5408041151e004c5258a8b0e622a240078a2f007201140338ea7102633ac53289f9085e271c0468d0280a301040278a9300260144442807680a3004c0278a93001e005c32386752591013e009800f002e21340028a83009e1cec12d404f909a003c029404191322a4c0028a83008622645498005070a2a0a009c00f145e01040278a890026023454285ab00a22a3c44c880f114e2a4c5328a81000a0e440ae8a831a3a17ac5438385010d01460288a9300b2015c4428a950082003c517804f1512004c5428bef14ca00e45438c4709aa2a2c3f385ab011a1bdc0228e47133e288c5108091134e2d7c4768dfb1d1e437a02bc04f1512003c5178051152622745408013150a0234541805714ca00dc4428a7f152a39b451389c71a0600e4409405795060144549889d1502004c542804f011a2a240078a2f1962204c0c383cb14fd01463f38051109a013c007871f067a014e0a988b280a3001454187130081004e020801303ee2a52009c04100262a3c44c8a93000a2a0c26a8899152600140218a828027218c02780410e921f9c0898a83000a2a4c7788863009e01043a487e702262a0c0028a930026003c028842f14c9014602780410e921f9c08982e907e22a0c0028a9300262a2c0278a8900821d240f5800f145e11ec25f87c32746259c4e286350c5a340c0c38812809f01043c180051506013c2a280571ab22f1c34c84bc809f1e0c02088a5151e19fc53288a91502013c5458b57141e2f444478a95008a021c12a404f80821e0c00284d51505010602c804115121e0c44788a5109a0f6418d88f9009e2992020c74101ba179c06c800f00b201045f783b714ca014c549815300a1014e53285e7076e2a145468899110a2a5401c8a87188e17b418040418cfa0364029804081bb19f406e87410206010606c85451526003c02c871f0ebe2fbc53280510082054c592845f06a219c2081c00f145e1d04540815d01ba2a4c33e8059011a2a142d5869113862fdc5f7827c81bb1d040078a2f01b2014c54285ab0cfa0234540815d0d2227045e8888508ae2a5206cc00f145e2a0c0088005150e2a4c3c185351512204c0308a8101b229948c6863b18b103665418011150e00143c1881300c22a04544800f145e05742d88a93006e22143598a9480c32a0c00285fe801f018453280d91502340402c806114ca036454088a71122003c424889d18d60f62030c00f1092018402c808119920a5c5438a8b120a2a343ac8765082e2a3c1898a9307b2067c44784431511036600788490e3e))) (q (q (ReplayFast.packedGroup 6 0xb2c3ab84970d7a1b3c025882300ba117c2ae877902f2040437a8fd50242067c0028a650eee4c4c17c894d142a04b21bac8c113250a8635f82a081a714d44a380d31f9a29fc068837485530aa49654415804a00841db436586ba0d94013441386c2451a09bc751026d05d643081750af90fc61888315038607fa1cdcb6f006a24cc1cd83f080c305a40304411857e163213fc9850ca5073e13f81ce881f1af422c86ec826f070c62f81370de910360409169026e48f2089d2a90226166a204c6bb0e7a20cc2af8f9908f61b6a200c00500ee029a1f8c38f06ed0fae50e8b6287cf00bc503833887cb1d0c0a643e186fe0d4c01a43df872a3f841d143dd9e2a362ca4c839281a7251c06984ad0b81034e4a389571f9a0b5c06943db8b262ae204ac4eb0a7611b44bf8907012a3dcc2e140b3852a0912049c093096a1bca049c0b301261e7409c41959a3236244ec89db139e251c47689f30da61db45d1858f1e461fcc2568d6f02fe06521ebc09b0072096476f43d1936600d2195c09b14e9073629a901120b9029e5958178808b309c0224075955e07b414994b90b5a00e42968a3309be00541e484a308b600ac7ea802702d62624352814b170e029c15d81cd065500ae26f8479002a14b455382bf005609b40d9881100ea19445cf43cf83da026c23d8a330f8616742da93a302962acc7d680df83be037a13ac16b06ca1a920cac27503290d260be834880531cfc01443438eae0d0a1e5c0251ca504fe33a813e819b1df406643c98c02027a1e2c5b90c5d0ef62dc8676876f16e431840078b72001a1d7c5b909710eb62dc84ba81e716e407943a38bc62a1a1cac5db150d0e4e2ef8a86871f5284543438b8c222a1a072c0e5150d03ae0758a868713184c543438589662a1a1c1c617150d0dfe3358a8686fb196c543436f8cae2a1a1b6c655150d0d963078a8686c31834543435d8c162a1a1adc609150d0d4e3338a8686a3432454342498a9a2a1a0cac24903290d3e19a8436869b1c942194349889a1c1a1a3c4130829042e3b2810a868b14d42f9434386a2133a088c1111db1053604d814c86831524258433fa69e071a09fc819027d01ae29a806a867b00e4280433987b616f219bc3a90cc9081e3a1820685db1d5c17642038e96080a199c32f13a10cae3a589c8864f00946864321a75606f218dc7430da10c0e01789308603151440642ef903a1202171c6bb06c10b8639e835c85b71f4c34f42cd8eae519a121c73d04850ad635f82b4859715142684079866a01e2164c3ad0331040e171810283430f5c0d040ad815a05e2157c6c3189d0ab641983bc854718640bc429d8b9a078214dc56f0355084e35d8212852f38940d44293891a07b2146d3c3038d0a2678081a883df4b140f74287992e0662141cb2903550a0659981a883ef39ec0fb427d88a63f7a13dc5e5150d09e6377845f0a962e843d4427194f6071c18f8abc825b20f441f83450b6a16bc594845f164a04b42f3932a84d720f441f872507463c02002c0052095096e002830284b300141c14255800a5312128c0050b8d093e0028ee480930014024424b800a2432108c00504210906002935a847b0014a01422f800a3c7a115c00529b108a6002940e841b001492e420b800a2822104c0051a2507fe002834883f3001445741f7800a297a0f7c00515ed07b60028aba83cf001445a41e3800a0d1a0f0c005161d075600288ac83a7001445841c7800a2c520dec00515b906c60028b1a8357001456641a9800a29e20d0c005161106660028b00832300143b04189a232377454f418799a22a320aac155243d06163ae801521c505f60029283152105e60028a9082ef0174063415f8a5212720aec0050a8a15ec1888315086206440df93650691003e40d883302ba003c55b415d800a4f5455d4155a5a61384099915f25b2436c90b400f800a2aec39087250e5a2ad40078a4e821742c4997847302162eea0a9c5110a0a1a92073c4e501cd048609083c4820f05f408341458d9e04fa09dc83f297216d404d8a46822f1f345b7807526ca0a4c02d813b022d050615f8270827f15f428b84610dd6158a061c3810d0a21ac06191c0826f1b3c371950e826702043b541278d860f9a089c55b26c9040e31386fa80831b9495f804082031d5c21440ff9cc22fea07dc6e5257e00da078c69b1021037633a897481b30cbc21340c59ab22f1c1ad8d92818302041cc8825252a0ebc26140bf8dca2ffc01b409f813202460a0846a810f05bc00a874b031a2494351802680f3070c064843480ef0cd43ab85ca80770dec168896712ca25344a282f706aa33e41408133007603ec608406786f60b4418f8a23144228a44a6894511a632cc17b883d06aa33e41fe905707f607d40808275024e00ec60c4061867601c406240398e7a1aec01c91f280b33ebc1358374808b2e7c2e8403988be103c39e86bb0f4200e40228039103a152c22f840f0e7a324422081c722aa1ecc4db86bb0f421e643d48c8900b215fa02fca311ede2a7a02cc8250ef2179c7ea90c5022a3ba42378375155634945544045a3d615fa01cc81d0a96117c207873d192211040e391550d761e8401c845f0f521ff403f8872807320742a5845f0e7a324422089b70a8a209435d87a100b2027c3d18039002e3ebc75c8303008a0ddc45188892782) (ReplayFast.packedGroup 6 0x1eec394821700862a242ac855d1d4e0e246a9863b23ea288c5108a251f5635d44a388ed13ea3a2c0834009863205e410b825b002a033c002839f00d201c4047816715162a340308a8f00862a2454a81a5004e4dfc1e380090aea3a9c1a68e188013002423141a588b6113c8a2936482cf023c0308179042e096c00a800506321d5c176887702320e7c8ba92d4823305e40348a8f151a085c02180cba9722cda047c06100d201c40bc82170086096c002874b011e0b3435d821503a9023e0bc82170086096c04d8087a97201a4178406182f201a4547821700862a2412d8005031a2a0c2d782b702f2085c0218a89000a096c0c68a830b5e01a45478b3902f2085c002825b031a2a0c0348a8f00862a240388a95002a0c6404d804f150a09c42b08243011e0182034c179042e096c00a800506320b0c3ae841d044a062c04381190f521bac0b480cb00d23104403903f0405032e0bc821704b6021c18c800502321ea40b480ca82330b3408c875d083a0054161822503162044292852b0406009c62081690836032e08e8e02810f001412d8179042e046418c80430eba107400a82c3044a062c0658a8b010e449a08cc41d0eba0b0c14c81670fa6080a043c0150eba36e42928203010e2a32065ca89002a05e4a5c85af15061f34065408799a205e2038c005112a056c0bc821700862a2412d801514ca001418c8a8f010e2a4c2f58071297216bc41c85a901362a0c546811906022a2c15c878b1356110c3548a15142e067c0d282eb13b627d410d91b50b0607442a08543177e1c02038c179042e0014038816902c62a3c12d80150632256c54582cd0eae0bb4013883b0e522a34094c9bf07a101c6038808791160012038c15b02f2010c5448071151e096c5328a93010e156408c8a8b05461e2c4ad89ab2972285450b8a0f01360c046ba89f513d224ec5468273181e15540949240810f2a240ad8a930bd601740bc8a8f150614d42d7929080e3096c18c8e028087001402188971529010e0bc80430a460be412d8015000a323c18c886300e2021c04d809d151a00d415c8322810f218c038817905f2096c0028319008614a4451801502de033c6478a8503d2021c1ec875704fa08840db93f0810f0054647816f21d6052c980808f019e1d2c2fc80870e321a8c38d80ad0f66009c40e899f023e0e4a0f4c25b002a0c64002816f21d62a140bc82f9151e010c29480cf09161a8c110802700fe2a0c91a82a30e5206dc54684750b4d01c612d8005063205e417c80431146148c00a8c8f02de0af401a809d05e601c424181e885e7096c00a8005191e05e40218523063205bc17c88a3057a00d404e82f30e96077424f85a708a2114c05142f384b600540028c8f02f2010c291831902de0be445182bd006a02745478a8d03d20f64394805129ed0af600a802f03be076c87583d9064a4d92021c21705f2096c00a8005191e05bc18c82bd152a010c179802f03be076c8758a8d26ca228ca57832588e609f2179c015191e05bc179814b1f5a43aa179c01502de033c19282f3023e228c03881e907b201448a2407182de005404d81dd08ea169c8754043802a05bc0678c8f00e22a343a5809b137e1a8c25084a321d6228c5c38043010e047c27083b706c90af644b800480e300540b780cf06460af445194af0eae03f425082210946009c0db842b00e10c8e111875706450c9600a82f30942126c08f85750eae00246494323914652ba17cc8ab0009039607283a284e32a0c54785a91a0a20ec3978a8b151a19f48c9851504b6085c00a80050632013c19182f904e10c8e2d485810cfa023c980808d1e66269c4e291bb0d1e0d442f383a285f30054229806105d909c63ab8015137e1aec33e8271103a1dfca3880310a0a3232138c015009e1d5c35d867d23260b3421180611942009a0fbc55d25a611ec6ac801709361374281852e83e30d6c05c8b24838f01ec0bc81c7002e3f2419e41c785d20c8c0fb407b88be152c03d84f10aed0686105883e825b0a04420407b80f61d5c2a5845f03e22cd441186cf0afa101c4c8407b838e05e4138803900f604b40d0883e84e305e40e38b45151d071e08c8a64825b1d5c01c80150a0104663ab854b08be05e438594bc80f714fc3ab845f0aba179c24b882305961b3c02886bd00960f542a9846508ee152c9f8859b0c6a04b408c86df038e05e403d91a105f21d5c24b845f0dbe52f413842f992f62c4a138c54b07aa01441658757092e1af49f8859b0aa611dc29f845f0dbe15742f3805d0a62056c8c28beb1ce20f1472f82b909ca0d0c37a841b033e0de461e407b8a7e1d5c24b86a705961b3c22f86df00a20f5435e855308ca15742f38823009611dc2a593f10b3618d40968119151e071c1388b0d14ea28fc5f5807a84e31ca469786fc838f071c5858a7b148a2c441928b4482330dac4338a231442276c5fb8271038e2c2c08c8b1084e322fc9cd837922cd04b62a583d500a20b2c3ab84970d7a4fc42cd86350a7e1b3c22f855d0bce04b41b5886714422fdc36c81c716162c441388b44825b14fc1ea805105961d5c24b86bd27e2154c232804b08be1b7c36788230aba0174298812d05f22fac54a42f98eae2a540ad8a65078a0094272886d02fa1ddc37a9313033e0be4327894f038e2c2c58889dd023104b629f854b00a2)) (q (ReplayFast.packedGroup 6 0x9ac51e40ed81da040c08b408982222f1c6ac86c10d86208c0a593651fca022207ac00500ad03b660d857924c601fc08e40e180e652e4005816c81bb01cc544406580ca2aca067c74503ba1c62065c1ed152a06a40de8a7f049e0b4436a4095812a2d0c164883e812b29dc5208a4317c501ce444889f02f201cc04a800b001225d401c845f096a2ff441080b784a220f204ac00b00122de2039c89f02f2002c30e80731f1e01747d7800b1e42157422881830a8a002407a8a65012a4c4c183822f016e288c4a682f706f61ffc5a18ab4816f391c89a9250812b498c5b780cf1fda2182039c00b00121874007845f00f615fc00b833d0e4203b49e2400f9ac64f54164872f1485002e0078ff90c4a041c005406595f60f3454f40258a7a0252011ca3714622f54523400b801e3fe40bc80e10016060c0d0402190661322009c0b902d215e2005c00f1ff218941dd83b908b6042429480bf0172002c42e84e7075a142401881711249003e0bc800f110e0094444801301021d9404f8ff50042369c03981b90af61144011916902521b12011c25927d100863b28081020e21841e587aa8027004c0078889004a221c0bc80e1006600846d3862502ce058c40f90b108a2008c21181730216082c42040238046056a010c03310c200842be4033904a0514372402188b6114406e87aa8027003c012888702f20384009862500e606940ad882f131a13248ab800d05ba008c0654013801e0094010801280470ebc284850b27b9004e00788890025003e0bc80e1001e02043b2803302663fd401184f3033e01941c48da700e606e42bd843f08a202dc02b9365178e2a2454a92491d464dac5f640b7878e43841834065801e1d947fa80810066008c099817901c2019490f90e90dba03eca5c881d031619a4911871724922102007c00f0066008c05b8da700e615ec22880dda162058a05bc00f006604742bc88250dca04fc938406583ce00ce30e80dd01f615e42bf927508b6227c89f400f8322008c0328195071215d405b8ca3030605e407081b303a2020c013854510ca06fc3ae82bf0282358410e82ff0066066c413800f107a2a2c3928a3f19e62bca019c00d048a11cc019802f23fa0ef42cc41d1931a17520d9cca30aea0e240418183004e151416e810304be1254106800d0eba11cc3f48525075e00d421e8e0b1036353205bc02302f2038405b81a582e620f205bc54508f607dc4c6874b016d06560418191023b0474430419180ca227c0bc80dd0c3a03140b993d4831b08ec2898339000d008e01181e68027082c009416981720f7c1ee857680cb03840bc80651ac5058e18a81b902c5059e40c86251b4e040c0b3416382c60c520b3c2dd2862058e0df825482bb02fc0134145862a04fe18881b503fd04a60948bc68043151441880fb004207fc71040218a8a20c444380fb09920082094c98d02b9009640c8675111204fc0a2833701062ff42b1886108c2075a011c799103219d42b1813f028a21840118025061a397208ec79f03cd041e04083c081e70e14006405b81e6016a070c17d014e4b641e440a7814e2cb40f6404d80621432010c5451062060c08580cf1ff206fc18a804d0041033e3d580ce809b197c07081830a5e222c4188545009a064410487e9023a041c0bc411d801a3fe4710404d830620c408e804d1ff206fc08587e908e638d410c830e804300840c1888901c2221c29788310a8a35642cd8129023a027c8ff9019092504a60bc8887106215142cd859708e64fc40c1888b020e4cbc7fc81b90419047601088310a8a0474026859b1f964fc400a8301017606cc0ed82b3043504762398341002a38d2083c259262d013643c8e7110621514159866f020e08dc02641199ab24b343ee866e820f20c42a28e7110fa21e4622866f009b013466e40cf804e369c2bc811d10c1032e2288422816f20cc46b8596811f42c493d800c810f209493d86e480e31b0c6ad4061831a026c3a5801502de01843ca40699df63f0c460404f82de013a030d0eb029605244928027068e4dfa027c0151c060e7c02793f108ea09f2021c0150eae128a00fc6bb18f50026004808f15190026004817900d22a3c10b8043151201c412d8015000a007c545875708ce1c3c19e401f8dee2a240bc86c707b20ed46828a830306032a004c17900d22a3c10b80431512096c00f809b151a1ca49a08087087e02dc0bc821704b6007c04d8a8d00862a240348a8f000a00240b48071152a1eec0308a8b0d520f6439480150ab215740c18ea7071214bc6768194810f01a40388179042e096c00f809b00862a245478005001205a45468a950f7601845458729010d02de0348179042e096c00f809b00862a245478009151a1ca400a8477019e126c2818599016e48f49a040cf80d201c40bc821704b6007c04d804315122a3c002800902d22a3454a87bb00c22a2c394843f010f3a9c11e8cbb19a21a0c2774061842e096c00a8005059a1d5c1768027094613747908466803f00140bc8217001205a40b1825b002a0c6400f82cd0eae0bb401381290231007e0bc82170086021a004c17900d22a3c10b8043011e2a3439493e900d201c4047816707b22a340308179042e096c00a800506320e7c0678009003e15746d3824726fe0f1c083401fa28a007a083ca8b02f201a45478071152a) (ReplayFast.packedGroup 6 0x1b72036c8a30005002e1f288212049000e0bc80030016001c036816c814f3f949f883270e1901b60bc806d0016001c001c889000500962f485650ace18dc972914b237602ac012406d80da20fc0708d6280db000c44382f08007000c0bc400782662a0a001c007000604cc0b440039502001c0368a8902d2000c78384011ac501b6001816d02721e641098063814e20fa01ed0b125fe0c4a001c179152a2a04001816302721f9c003800b007a2bc456385e90b5e3c1c29a806314462884513899b128e271c33c8564807b002c09c816300062a0c67d85350fce1aac0af85e90b5e3c1c18f8063144628845138345133623cc4a389c70ace03742e0868f007a12ac28e806d12022652031c5e90a6a219c435878118a21f241fa876f0d2224444e289c31336251c2b380631f99000e001817082cf2a0c0b58a8880072a04545816902be058c2d78139000609240b340038b5e1bdc09c87e7001633cc8948f071a16358c5258319000a0c7c3908a85271e00543558dd9122e05fc1838a7f1c9616845118a271336269c47989c71d120b6416b90a71d1e000c1b487850d9a238c883856880073d5c3e487cb0006112409783591ed105fe1fc83a905ba1c341c1871d062105d631d8a8882c7058c0b8c15f00162a0c0b5ca8b0b5e061a0b3c3e51ac5058e0b1816702bd05a60058a8282cf002c54185af1e0e358c04d80a682c7001c046415f800e2a220a5caad0b5e2aca0a2c09b147904fea5c82f08273001c0f341338b5e2a22094c3291dcd02862d280a0823b0c64004921d014d045e1908ad6820703ac1be8392800f227c00340a18d122a32003c00702f101ce55c8a5d160e0ca427c401d802a09da003c01d060e01cc003800b0142045c0818a95001220f4141828101960dac4348a2115722a9458386b100ce14d47504117814e043e27c8a8c8207001c03980a1001601e40be80f5907a20fc14185b3053a2d1451f40a19f321cf423d86bb10661c6c4f18c732552147c018841901421e945fe862102d6054a00ec073000e0074081800901ea029a081ca8f0196007603980070e7a1784283845d16de498c00e40f585ba0ea4005875700f2070c1f8943d180e2d8c4da8ce7182e25846b08035043e05242cc8489056a3f4c37a401d8e7a11ec35d8833003a064c0d14073800e01cc004817d01c301e4053407382f2002c8e7406b9e562f8481540078016001c035807302f1034e1248d5680e701cc54a40bb88f602ea039c07301a62bfc5638aa114e600146a28eb7168a28f404d8afc81a737dc14d829702e60964397809b268902ee0528fad0d9501ce54586150cfa01cc5568f3915720f6c54b942b144628845128d7511da27d466080d31686249c5d187f10fe613a4118822d0a3607cc11940738cfa2a0c54782e90f6e1dec0398a23144228946ba88ed13ea33040699129124e2e8c3f882ab087101ce3db942a80d705e400580a2800f2a54035800700e605e40b98df680e71f3c00ec47b0d960abc3a586611f5a141c2ce80a516de519414a904f06ed001e753800b00d6001c1b58173151e05e47518a8b07520b7400e8d53144635d45ae883d033e4f2a00ec3a905ba0f1c8708227151a2e3c4f38d7517662d140cf8b22800f0ea416e801d1b5a001c82f830f002602ec3368419182a4a1c9544007803a36b41d482dd07d609b41f380270b1614a427180731c26001c3a581c881a71aac5ae401d87520b748a384130d3200749548d5680d701ac0bc8a8f077e2a2a035c17900d6002c542817328f101ae1d482dd001603848a384130bce188412380f5152a07840d582850332093c0de90810c9228844a388ed00d62e8c11380d281eb002c07a825929ed03d61d482dd001606fc1878b23066a03b6115883e81c305e400580ed01c22a3ca0e8a4a81db2ae455a829312b503861d4800f0e960b7419a876b002a0c3c48b83eb04da4bfc38e8475089e057a06ec535088e3cc2039c36d06c209241ca401d90c21884311818c8027448ca1e8fd2801705e4009801d110e00e4005800500e6032e11c883c80e701ec01c805989f22c1a00ec00b00e6001400980cb14d22afc02c8a97003a14fc02b40cb802601cc00580cb0f32016422f92fb0dde04e4410817509e211bc54f8cf31461016600980cb0f32002c039800525f61bbc09c882300ae0b2c0c1853f136e0162065c07303cd004e0bc8a8b0016004c0028089821e20f2009c00b00e6038400980891515004e4438012811305b400280890b6a2d0c1eb8a4081132d0c57a40658aee189475c4013952a02240058073002602e42a280dd0195004e0bc8089001601cc00280e10206004c55a8a97156611bc41e8f6f0e4a03b2009c00b00e60224070801301ea040c002855900ca045c5118a21129a251441e8cf3023a0b441e6837b196633e417b835502fe2ef208ecaa114623bdc3928a4d01362a8a08bc00b00e60224070801301ea392a081c00514e6299c237883f107a0a24392832a80cb00144668af1153e29c4032837b18a2288c514894d11a60bdc41f883d16860ff43928af501622bcc1f28a3a81eb001431a863b1ab22bc46ce8af2802702241c4801281db28cc04d8ab68113002c039808902f203762a280f4811305e40058073000a03840c1926301ba20fc41e85b50e4202240058073000a20f4390886501da)))) (q (q (q (ReplayFast.packedGroup 6 0x6120d5d03d15b104ae54a81790256051402681910a5a1d3c45581ab020a06b681e80f8835706a4597819114fe00044b28a21107e08ac14983cd18a2352c1fd86350f660a7c13a92a6835329ac81e8a6c825702dc026852d032a0db4597812b14ea29a453383cd12e2516c4b581a78bce13f2095c195165e01342c0867d14fe0c1c0958a8c83431cb4525419b952e2a8c0948a4c82570004510896507a62a040959046832b22ac0264145809a024c0c8404d82f22a2405b804d032205140ca883f0362066612b82111f3210243d98779058106560268145107e064e0d8821104920f920a2c1910072013202fcad11e0e2bea026c17915123c2c0bc80571512013402f8191107a20fc39085b508be01445158a33025228fa02fc057009a11bc0c8805f0a8a117c3a782cb00a2125c90d8ba113be1cdc411847704fe0e8202fcaa31dce2932026c14514ca013405b40518a8a1b7c5d087ee809b064402f805700a2152c13c8751092e3c8429882cb07aa1af43d48fcb0aa604042cd804d004e26141c5832d0779017e6ca854b04f2037c1c3805e81bf1344267805d0bce076204ac09501bd064600c81788007000c20a418f80060f120c6c003076d048600181208317000c314418780060d220c1c00310d905fe001870882e3000c146416980064efa0b1c0031ff9055e0018c9c829b000c0fc41458006074a09dc0031579045e0018a7a821b000c522410580062b3a081c003161503fe0018b1881f3000c56f40b180061eba052c00314c102260018aa880c3041405892b080332a2c6ce8a8d002300640088af114ca022441e8721107e3dbca5c82870a8a05140a6818f04810046008889316f100665a1801880570b445f34019803200ac030883f02c6026ca5c4061802202243e8883f13da52e2015ca8f1126004200cc01114ca022400c883d04b21ccc3e8818b14ad0066008883d11260962008d2f5152a2a3c00880610032022405b802b01be015a015c0f9011202e41ad8103173e1d14015852d01760dbc01a81df057602940f1822309124aea07cc089165e00ac2968307017618d407f40bb86b602e43528ee3072500465458011107901860308019151e022406f80bb00ad037e3a285d51ab211ec5e3820f01be0f8205dc8ab151d018654580611dee2972030c0610112006405c80bb107e20f43998a5707ca16d451540bb80ae0186455803f84b220f200cca8b00322a5200dc13b15f5006600c8a65011202dc41e883f0e42018400d94b90136058ca5c83cf0222026c1578d59178e03dc04a83911cc2208c10786351fca286c14f82bb238631b4469840a80372a3c00c8089015619f4030883f107a1c8405b801903d62994044855900ea0e440b88b55142a35d44a6803f16aa283c5e88781072228544a68a1b11a624ec50b89e90d5605fc48c893d02ae450400d84a902c22e6c3ba80b10f961f248b090850562073c8264061907a1c8441f80b70032022403094b90176026c0b140bb858602560018545022235645e3820f0bf21b742bd8b9f077a138429283c51ffa2042030c83d0e4202244558061012a02ec28382af1ab22f1c3d993f10c6a0fbc086406181120cec03040f78b0217545e383310bf2179c3b140ab8e8a14b455382af02d202ea037c5d501562f1a00cc00314ca022408b8b0315fe2c1452c8187031a4f9441f883d0e420064a5c82870a8a053200cc00316062ad45aa8a15141e2f443c08a1b11a624ec4a68aff0ab219f407c853b0c92401400c80f70bea12a43de40198032069c1538ecd05fa100c16a816111f601ba07cd0bb15ad03de001883d156a2c0c29d8649030617dc07b85c303ea03e4201418d80062bfc58188ab15e20b043d9883f297243041434187800639845814117952a2994044855902e2061c41e82590e66063433e88ab149e0e445aa883f142a283c50d8d75129a2f4449d88d30f02064448c893d007e45040ab801b02c20d5c85d8116807f091c0d6907d1faa3f8c02e803f0dad06460bf8a4e82af24f44d688df228217dc0ab80f90b6e14ec32485c282ff1e040bf418d94ae0b043d9818b907e3dbca5c90c11455061e001833e83071e0446f817f8d6e18fc46c41719cc202da0b5c7430a5a128a015c52d01721d1400a802b0946116ca6f802682d32f1c8458b9e811305e4545800901120b9a096c00307b102260bc800900ca05e4545812d001202220afc533215a45dc7cb412d82f204b407080ad02b319b43a183e5173e0bba096d0bb0259034e1b680d2825b05e411580e0816f000c549406d805a0842008c7331495000e00188a1002205e2032cf0b151100460088065005a000a032ca8f00ca01b4004816b107e16bc6908a5080db0194008806d001205ac05b883d1e0e0a0a05bc09b00ad0196004801102be00e40ac845f0dbe02da008c06d02d2398c0b6815f002205a4731815f00da0194a5c8039038e04b2032c54502d2005c0af806d08be3b84032416982be000c0b483b303f505a60368169297203820b4c00900da05a40b6c211107d05ae0368a8882d314fc0afca8f1516057c001802d00122d0a0afca8f02be398c97a415f80da057c10882f082bf01b417894b9050e057c0048b4302c729042da8af482bf000c0c184db0273207c0854133801220f2027c33b009d0386004883e81bb14d470440ab8bf2) (ReplayFast.packedGroup 6 0x572008ca8d1b3a2a2a004c38b1fb10016174800182f229940008011015a0382000c02b001200440008005003204cc39a803b00d6292a008c001000a006401c8009808605e2000c17900120074021801100a2000401c8054803b007402880ed008500760218011009e0072028c00900a2010c034801080d720cc365847b0cc2260a034ca2f19fa00e454140518002010c00886bb106600740b7866d0e7a3e6423d85390bc21024322845d02fe055c0a9401d816e010c00e800900a20042026cddd0099007600e80430012004402b80618e7a20bc2af8f9908f6327c3ed8e710ea9007600480570012010c008801d00a320fc01c8210803b010c008801d000220fc41e81ef007214e40cc8248809b43fc56240438012010a023cd21168a296a021c0cb00570004547401d801220fc0008009003201ec0034001801205e4000889300ae02dc015801d02d900be2f58ac4803b00ac000815b0322007400b874f0596117c790811f094614ac0c7401d805600740c88545000220c4532815b15020b2c790853107223ebc3d4818f01be04040c1802e80570074532803b03221d3c015403b9502001c643402f859e36544ef87768057117c028401d912a00060008145239e05e2000c19100021ce4026801d0cc20564296847b0d964a6a00ec37303210006000817880070a944334001800206540268191012606a404980030056534c6434003852620fa000c01d032a000401d804d032214b43a78093005e29d4030806b000500be0268191012600740ca80010076010c034800381261d3c2968661005e059404e90270d4a16640018121008e0ce424489b70de21afc11f404381261d3c296806b00862a0a035c66102ca027400a86a50006011e07e897d018d007654a8a65009a064400e804680d32a0c67e883d0e5a28aa030cac9156e28fc2d98c86808f00ac021ccfd145d00ae0498a82803b2a340c8804d0076065400e81a11079007604981eb09be119423b803504e62a3405b8a830a6a2a043b88a15141e1ac44ed88f317a21c0c1698c430f0224b2000c179003a00ec0268191032a000458680ff14fa308c55f8b2f0252298c0498ad10452034c2f88165013a00540bb81d88003000408b81950206007402681910126041475b81ad021a19840b2809d107a1cb4052801507d2031c6f4814e800329fc0ca803b009a00045348191012629ac2f8897128b5000653f8195003a049401d804d0002288441f8b2f0cfa06440498061008600ac2c0864918a20a4a021c00114420b445978ac9156e53a42f881cd1a961da411a402b8002288441f82d107a6310c47289b10b6e17c482e81d9142a011c50c401d82f2010c2f3803b009a0644296874f01260074015811701120b4407f80f90c9205c408281030d62057a015c04d0322024c00e81a9003a01340c8809301a60074026819101261d3c296867d115620fc53f806100fd00760268191012600ec00e8b0d01fe29f45558c2315a20e1c35881cc803b01340c880930e9e010c01d802b022e040c044810505a214d4455813b02d20dec03583fd07f63adc0a8829f021a20f439680a509be005423b847301fa00d40c6811f003a076c0db8858805701340c880930086179c01d802b14ea299c5358535115629a49cc883d28b6285437c83fe805716040c880930cfa29fc168883f00020e1c69981d9144228545078a1912aa22ac202864d00c2192c0238ac9156e53a40e6945b0ed200aa023c00114420f4c02388ee80c302a42d98060808f25b4481838705a2025c2db8047039a1ad403440d395a240f4570407f965e046a022ca31032e2a6a021c04d0322024c296803b1156011453e811714ce29ac5348b2f0be20f348e080430fa90186000896505a22ab451a83cd00c1011654a8191009a22ac01d8a7f008a0b44049852d020604ec0b4810506f614d403583fd02a21a9431a8bc280d7259c4b188f317a220f437c8d4a808b013401d8191115629fc1688093165e0004510883d008a18d46288867156e2ab437c81cc808b22ac29686a502a200044b2830707fa2a0201dc03b02f1010e31a84fc80770644021804d007601140c880d301b5019e0ef88ba808b01140b280eb06fa00c439c852d05c209d435287a906ba0d9425b827b1b7e0d42022cb9f0e721aec29682e1008a20743c7830506ca009c13a80e506de12da022c6bb05b61ce435d8045073500ee021804d032200ec0958ae1032e40f4523807f15a100ee021804d032200ec0698039035100ee021804d03221f9c455812b030a04ec07c808902d20dec0338c511a9619641688c130076375c1fe84fb123201ac0cb810c80d703e433e80a900fe0584082817100d50616095804d008622ac0c88b2f030a03b60c880db807203b203fcd4301720d6c06d85791e4a174c03f81ba830b02a439c867d0a5a00e408dc26100022594510883f05260f346eb83fd1a961f2c609829f02361ecc87692c282570134069804382f229940a2804d03220654021812b03562b22095c185107e06c4095822a830b2ab441f812904562944095c52d0e9e061426f801506de143c07e82750822009a021ca8d032201340a2812b150620f475b872d145e1d3c296824906da09d452584df002a010c23b847301fa362c013827b038203ac1c780350d7e0c0a0d8c83d207a1cb452941858a5a)) (q (ReplayFast.packedGroup 6 0xc1f0403180020044541847b016e00745458319011e4aa416187451066016c01880b50292422c09e82ad03ca31543d9805d86660de4227835f0846285c252808480630004161803105b649148fe92df26f20814103405ba552211c31a847b0e8a398402d80b506fe2bac001805d0f6630d47ae40b5973e18aa02dce61255200c43e9852506a60ab44088aeb02c6017402d408f800207743e34077800200440478b2d02fa0c1c54a80b5017601dc0568468817700040be83c9165902d600880b5165a05f405b80bb02fa2cb405ec00109be1d741a740bb80020e641d883f701024b4c40f90b1051610ac2cb84c30c6a39841b340b5816a059c000801102fa01dc59640b5800200440be8091165902c60aa8000811f02dc4558001002202ac000808f2972035a04cc0990001023e00080110156000404780d6815f205c16c82d705ca3a242b280af088a0dd417d408f8002004404780ab805a398a047c00100da004400082c30b02495418c875d152a01bc26d80090a56116c07387e9102215742bd87b30bce023c1bc8175117d01be09c800080ab000439f8052806715141f24011802202da017c033109d007600087390d76014a00dc5f1005d0046008801b003a00e402a8001002200740378061015501be008801d0072006c037805580aa000400e801100f202aa037c0010022007439e86bb00de006c419847b1f3231cc28285110ab642c40718b6b0f8637540ff928f017a1282055c24b107d01d608c805680df0004008804f00de004401c801d96f2006e00d88930002004400e807500dd029600086bb0fd901d600d801102b200748e74037800214b403c8335002a376425184e3016100ce0c585f101dd008e000852d0e860cd400a84df122e0c6c23a80a525fe194200ec001003a006c29680110e8600e455390b1006e008c0b18033002e07fc0b5845b016a02c2019c001006609b41378ff4806700047ea8107004d008e00080110036007401b80ab007239842968743154e42c41838073002e07fc0b58ff305c6116c23d807510221c4441392550ae600cc1bc883f10a216b45078a3317a2008a03ac0010a5a1d0c55390b100ea00043a18fd501760a3a039c0010a5a1d0c55390b1018620443d98b9f02ca032c06385e700e5031e000803b0d4a06e431a80c71fe9032e00081651faa041c35280270c6a051c09180c786f22fec54a40c3800202042968743154e42c49b88fd5252a02ee162803b103a326a055c0010a5a1d0c55390b101720d6c2a8803b21d215dc08481b903fe02ec22d820d21ae0df4133814280eb099c132820c806f0004008801b0a5a1d0c55390b1007200741cc80ab1cc2027401b82c70f6601c47ea81bf057e20441318407131a23540064071800214b43a18aa7216200ec36181dd019e01c440e81310aee0a3c244825c806f0074008874314422fdc41f8037223201d2052cb9f251a00d204ec0010a5a1d0c55390b1073202e41ad80bb0af2154401d837d131a006408481dd173e067415f826301e101ce43f8a94803b22ac00dc0110036007402b8001001601be024883e803b000400e801b002220fca5c9025001604640ff82e280bf06246ee8ab28037006c02b401f97ee173a00dc01b003a0c1c008805f030e000435d878f0e861fb4013883308f6007c322871b07ca027403e851f0b320eac3bc863506f220fc5fd825680bf00442e78a0f17a220fc0c98257029629fc66f8a888037015c0008011007200744198d590a8a074407b83e502160e3431a8a0f04aa2f44725801a803b000400e801100b3015c023c001007220cc2ea854503a201bc07b810b0d4e39842bd84e1142a10fca118d75033e395a008c011008e016402f80a5150620fc5a28072814b2ae45658cfb1481017e000805f00f200440874059814a0044023804f107a1ca41418cfd147d011e02f801100f6011c02f801100f60162052c011151d01ae41e883f0e4201aca5c405f80220692015c00108be0204268857f0dca09348628268802300ac449805f00ae20f439080a5002101460d08050814b01ac0b6405f8002004441e8079012d01465798f071591011697580008087010c0004037946216b454d402b816e00040158011006e2c1c41f804700f201ec05240378002017c015ca95151a0144183802b006e2a0453f838117a6283c1484037800201441838011018e011441e872117a6283c88c8c010ef2179c20782a1006d0116000801101861d441fb806b0089031e0288a80818701440cd40a5959201ce2d98a3e805700ac02880731546254455b4073800200ac02fc05100222d14039883d1c5a01e407a402b952a2a3400080a5002200ac41f822b00f206c4541402b80a20c1c02f80a506da20f43968bd3141e258c028883f060e004429680c3018e0e040158c00818f00045568a4f0b6601dc51940c380022a5c54c8a4d19f601dc518405f814a017c02880a5018620f439680c714a23c1c52b40c78002004403b816c814b00440f880a481872a8c55b94e901862bca052c057002220f4390806a80a302dc54a80a500a102a600081c320c5029641e8001002219cc04bc1a11519022627380f30af901fe0e28a5c80d7000424b86cf0595014654680cd151d013e016800080871d941cc403b81f60002015c1a707f90076036883e803300040df81b51faa) (ReplayFast.packedGroup 6 0x44a3c801c8023001c0278003008a0294008401d802a2a1200dc01d0036008a00ec01b002a001c0018045014a53da00dc005003a05ca00ac005009e005400d80610299007603c801e8037001400d801d003f00b403f401d809e004400dc079002b007404d801d004a007c00d82f5000e00fc32f8831002a044c018800502e6213c50a8a1713ea276c5478029151a1ed46198dc71a6900fe002812c804b001c1b682491aae00140ad812c803f001c0018045014a0072003c007004a1aec00f804f000a000c02293af0e42020c08e8f0b03dd00960038005003a026c09f401d809e007200fc02b009e009400ecb2d000a00fa00dc0051d4d002e02280b9104d001e02780050016006c16f8079000d006e027800b004a52e4031400b8016013c596883d012e002e03c801f02cd001600288930006013c022800b003a2cb402b800500160184001800b000a0114057804f003a2cb4028801a8003029c000401380260002043c087000102c609b8000815f1034000402180420002056c0bf000101e603c800081570f8c00040a9931a0002052c3990001028e0c0800081430b8c000409f97e20002006c00d0001026607480008093012400040918a4e0002047c2130001023612580008117136c0004089898a0002041cdaf00010206a18800080fb436c0004077a1ba0002039ce65000101be6e6800080db34a4000406797be000202fcc570001017662a800080ab020c000405386120002026c3150001012e1888000808b0b740004043874a000201ec3a7000100de1ce8000806b06e4000403383860002018c1b5000100be197800080530cd4000401b8002000c00582dd009e0074008400b800a224c05b8001009e000c002815b10c60b747308007001652e4501802900361ba402693af107e283c3908319165a023449d8127002a170c6ec80d10eee07f486d803503964ae41038201007900a600594b9009e0094031400b800e002c0024007809e059c00380258002013c048401f8002013c00182dd0162001a00ec001066a070c0648044800b00040018005003e14b40128079012e0072012c0010e9e1aec05282e10f1e436c013807d04d2022c00086bb0f1e436c3a780a50e19008e0278010803f0004027800500f22cb40158064803b0004002804f00f20046596883c800b02dc00e80050046013c596801102b220f400f883e804700140278b2d10ca00040408005009e0074296800305ba1d0c0618aa700463f5430d8407286220440dc8e61173e1a8434c80731bea47341e3814e8047000404082dd020e43a436e90db2862207427981a2803f007c2d29258803f29443998ac6803b013c0028b2d00ca013c59680110066015a008c04f000f2cb44324005816e0014003802308d20004011800305ba0e6400f80bd0141001e41d800100060b741cc80bd0159001654a80010eba0cd400a8dd9009e024400182dd0696001c00284690136019c48b823f167a0de41af8a15141e02344d38bd1150a2a24435830b0a660d8c09a83f312b90016000804f01222a0a001c011003a05f400e8011165a000403c801d00222cb400e80b703d6000c0ad802505462a3c545878b005219f4021802f142a285c5078d7513b627d441d80ad1062026c32f8a83022614d40bd8a7f151a00143c58c0f0d5246942c18425088a0aa4540891f131e06bc28d8d828053000404f93ae804b000400e80b70006056c4498e61013e017c50a8a0f1432266c4d3893b138e059c37b809b0006056c06e80b7003602342e18007150a39fc0978a89004a2a0a00fcac90e4a2b1a00ec011003e00040018031013200740148673151a2a3c394889726ad00c6000801d0ce601ea00ec01d01322a3c5458003112e2a244ad85b5145d007644a80038022000c5968011000605f40008079006e007401880a2806f00041e480318136000400e8079025900b639492a08007000c008801f809e398a001c001003a000c00f809900920bc4014c6bb00a9007e0008011003e00c400e8a8f000600a4545802d25da256a016c001006201bc062861b09b5000e00f801d002200dc02e800103860c64016875703f62a5405b8d9b12262a0c02982530d7a4b7c22e852900960dac054877909b243141d180030c6a40ba02ec01d025900de00e807b025900c60608000803f000400f80d9006252e400e82f08063000400f801d006201b4178403180021d2c23d87c300de04444c6893509b5007e00e8a9500220c6405b8a89025a00040e1875703f6014c129882125be11741b580a90ef2136427282c107bd0076008801d00ee007c596817d00471d1401b8022803f007454a80770002004459680b702fa026c04f8079011a392c00f8a20803b000400880ab1156000403b801d0062004418c802d152a02dc544805d00222a2405b8a830bf62a2ca5c87e71cc20cc450a8a191336271c53f8a2f0d5602bc58e8a84810b257c000405d8002023c161801d0e8a149c730805d04a6136c18e80e9103e11d41cb845110021c6c24e80b3040a050427f831680bb0004372852b08b620443d982c107160222018c001002202ac455803080b71f4c2908810806300040088099016e01dc00e8a8b152a0c6404792a905861d14419847b012a39840368a830062208c85890b3185a31ec32287b30fc2016c423813d03ca017462a405b8c6a))) (q (q (ReplayFast.packedGroup 4 0x2c54140118012006c001806f003e22ac00d800b00220192005c01b0012002c03d801e8017008400d80050006002c06a809300d5008600d8009000a000c037801f0126398c035401b885a002200ac54500121c8400180450082005403e8027022a2e844da806d08a20fb40a48084802b151422d852b0af61fa40064009907a0024008800502f90046001800500de398a007c005145d002e019875101620f0c3d480550101002605b80050022008c00d8015000a00240078003008a00dc017808900e6021c08493e900130044002800327aa15140228037005e02ac04580990096003422a847f087a135c05640018172000c00288330042002c5e380090d8201f4000401d875a01348ef87fb00aa0424013857309cd005600a8011000a0074011c049107500764558011003a20ea003c003006e0014022874501160b0c048805b130a22ac0038370803b011ca5c40118022006e00293e080230014008801b27aa000c0028045006e00bc04f943d0095006e00a812d0022001441d88ab042100460088015800a4f52008ce6100060114055808b0146067c7518a8b0da6233c0568a1722b9001e6e1805c800b02dc02780050006011400a801b00221c84003801d0d76020c16f401d8022001415140078022001c0028003008a029401582588023) (ReplayFast.packedGroup 3 0x22000c003000201bc0058005011a358a000c00500022254449817d00ca002c0008895000a05f444980748003001c002800b000201246b14007805e00040018037000a011402f804b287a287a000c001000e002c0048721000a000c022817d107e003c2968aa70022005430f8fd500320134054800d03ba477a00ac01100121c84005852d154e000c022803b00e21b0c01881dd0fa60072008c00b000601f4021803d08b6186c00c857f008201c402981dd10064ada007c00b000e00243908005297202541c682bf002900060058001000e00140be800b013a015a003c00700170044002817d001620fc2d9800e8017)) (q (ReplayFast.packedGroup 2 0x3a02001c00100120964002801700161c840018045000e07fc05085d5001e14b40b58aa708b601f403b804b00aa15cc00680350211003e0008005000e035402b40078002002412c8005001622ac73180588003001c00780030066002c047806709c60204002800100fa05fc009400f8072002a003c0010c32) (ReplayFast.packedGroup 0 0x5e405b80050002398c00580690002000c002800b0092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h53 h58 h59 h61 h64 h91 h100 h108 h122 h125 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2893 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z978,Z3837,Z978,Z978⟩,(R Z1612 u64 64),Z2345⟩,⟨⟨Z463,Z3256,Z463,Z463⟩,⟨(R u7 Z1126 7),(R (R Z4064 u27 27) u91 91),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1789,Z2437⟩,⟨⟨(R u6 Z644 6),Z3420,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1300,Z4150,Z1300,Z1300⟩,(R u71 Z1991 71),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3661,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,Z2170,(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2942 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1001,Z3882,Z1001,Z1001⟩,(R u1 Z1650 1),Z2369⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u128 Z3305 128),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1164,Z4083,Z1164,Z1164⟩,(R (R u100 Z1850 100) u108 108),(R u128 Z2477 128)⟩,⟨⟨(R u70 Z679 70),Z3491,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1389,Z2040,Z2647⟩,⟨⟨Z847,Z3715,Z847,Z847⟩,Z1510,Z2222,Z2794⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4028,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1698,Z2388⟩,⟨⟨Z567,Z3321,Z567,Z567⟩,⟨Z1204,Z4113,Z1204,Z1204⟩,(R u6 Z1912 6),(R u121 Z2528 121)⟩,⟨⟨(R u71 Z721 71),Z3550,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,(R u57 Z2081 57),Z2678⟩,⟨⟨Z884,Z3758,Z884,Z884⟩,Z1530,(R Z2297 u61 61),Z2814⟩⟩,⟨⟨⟨Z428,(R (R Z3209 u122 122) u125 125),Z428,Z428⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,Z2415⟩,⟨⟨Z612,Z3373,Z612,Z612⟩,⟨(R u121 Z1252 121),Z4131,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1949 70),Z2574⟩,⟨⟨(R Z761 u8 8),Z3613,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1457,Z2126,Z2695⟩,⟨⟨Z937,Z3793,Z937,Z937⟩,Z1570,(R Z2326 u125 125),(R Z2854 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z2900 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z3861,Z982,Z982⟩,Z1618,Z2356⟩,⟨⟨(R Z471 u66 66),(R u128 Z3293 128),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1139 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1829 100),Z2446⟩,⟨⟨(R u6 Z651 6),Z3433,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1307,Z4155,Z1307,Z1307⟩,(R u71 Z1999 71),Z2626⟩,⟨⟨(R u1 Z811 1),Z3670,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,Z2192,(R u53 Z2762 53)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 Z3026 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u53 Z1008 53),Z3886,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u1 Z1659 1),Z2376⟩,⟨⟨Z527,(R u128 Z3309 128),Z527,Z527⟩,⟨Z1176,Z4088,Z1176,Z1176⟩,(R u53 Z1860 53),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z691 7),Z3500,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1393,(R u100 Z2048 100),Z2652⟩,⟨⟨Z858,Z3721,Z858,Z858⟩,Z1514,Z2229,(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u128 Z3096 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z4032,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1715 u2 2) u36 36),Z2394⟩,⟨⟨(R Z576 u108 108),Z3328,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1213 u72 72),Z4117,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u6 Z1920 6),Z2544⟩,⟨⟨(R u71 Z729 71),Z3563,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1426 u91 91),(R u121 Z2098 121),Z2682⟩,⟨⟨(R Z894 u66 66),Z3763,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1536,Z2304,(R u53 Z2820 53)⟩⟩,⟨⟨⟨Z437,(R (R (R Z3233 u59 59) u61 61) u64 64),Z437,Z437⟩,⟨(R u70 Z1099 70),Z4050,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,Z2420⟩,⟨⟨Z619,Z3380,Z619,Z619⟩,⟨Z1269,Z4136,Z1269,Z1269⟩,(R u7 Z1962 7),Z2583⟩,⟨⟨Z777,Z3617,Z777,Z777⟩,Z1466,(R Z2141 u58 58),(R u53 Z2713 53)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3806,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1582 u91 91),Z2330,Z2865⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z2908,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z991,Z3874,Z991,Z991⟩,(R u128 Z1623 128),Z2360⟩,⟨⟨Z478,(R u128 Z3297 128),Z478,Z478⟩,⟨(R u71 Z1148 71),(R (R Z4074 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1837 100),(R Z2458 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3443,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1318 u122 122),Z4163,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2004 71),Z2637⟩,⟨⟨(R u65 Z828 65),Z3690,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1494,Z2213,Z2767⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u121 Z3037 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u53 Z1019 53),Z4018,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u65 Z1676 65),Z2380⟩,⟨⟨Z540,(R u128 Z3313 128),Z540,Z540⟩,⟨(R Z1186 u8 8),Z4093,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1880,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u7 Z700 7),Z3517,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1413,Z2064,Z2660⟩,⟨⟨(R Z868 u2 2),Z3729,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1519,Z2236,Z2805⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z4037,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1721 100),Z2401⟩,⟨⟨Z580,Z3337,Z580,Z580⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1926,(R Z2562 u58 58)⟩,⟨⟨Z739,Z3569,Z739,Z739⟩,Z1433,(R u121 Z2106 121),Z2686⟩,⟨⟨Z898,Z3778,Z898,Z898⟩,Z1544,Z2311,Z2837⟩⟩,⟨⟨⟨Z448,(R (R Z3237 u59 59) u61 61),Z448,Z448⟩,⟨Z1105,Z4055,Z1105,Z1105⟩,(R u100 Z1773 100),Z2425⟩,⟨⟨(R Z628 u69 69),Z3386,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1275,Z4140,Z1275,Z1275⟩,(R u7 Z1971 7),(R Z2591 u122 122)⟩,⟨⟨(R Z786 u72 72),Z3633,(R Z786 u72 72),(R Z786 u72 72)⟩,(R Z1477 u125 125),Z2150,(R u53 Z2723 53)⟩,⟨⟨Z956,Z3827,Z956,Z956⟩,Z1587,Z2335,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z997,Z3878,Z997,Z997⟩,(R u128 Z1633 128),Z2365⟩,⟨⟨Z501,(R u128 Z3301 128),Z501,Z501⟩,⟨(R u71 Z1155 71),Z4079,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u100 Z1846 100) u108 108),(R u128 Z2464 128)⟩,⟨⟨(R u70 Z673 70),Z3469,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4167,Z1375,Z1375⟩,Z2025,Z2643⟩,⟨⟨(R u65 Z835 65),Z3708,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1500,(R Z2218 u108 108),Z2790⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3072,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4023,Z1032,Z1032⟩,(R u65 Z1684 65),Z2384⟩,⟨⟨Z555,Z3317,Z555,Z555⟩,⟨Z1194,Z4098,Z1194,Z1194⟩,(R (R Z1902 u69 69) u117 117),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u7 Z706 7),Z3525,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1417,(R u57 Z2074 57),Z2674⟩,⟨⟨Z876,Z3746,Z876,Z876⟩,Z1525,Z2276,(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3184 u58 58) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1077 6),Z4041,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2411⟩,⟨⟨(R Z601 u5 5),Z3352,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),(R Z2567 u58 58)⟩,⟨⟨Z752,Z3596,Z752,Z752⟩,(R Z1452 u61 61),Z2117,(R u100 Z2690 100)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3786,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1562,Z2320,Z2841⟩⟩,⟨⟨⟨Z454,(R u128 Z3245 128),Z454,Z454⟩,⟨(R u7 Z1118 7),Z4060,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1778 100),Z2433⟩,⟨⟨(R u6 Z635 6),Z3412,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1293 u58 58),Z4145,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),Z2595⟩,⟨⟨(R Z791 u72 72),Z3642,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1481,(R (R Z2166 u108 108) u122 122),Z2753⟩,⟨⟨Z973,Z3831,Z973,Z973⟩,Z1599,Z2340,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 Z2894 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z979,Z3839,Z979,Z979⟩,(R Z1613 u64 64),Z2346⟩,⟨⟨Z466,(R Z3263 u125 125),Z466,Z466⟩,⟨(R u7 Z1127 7),(R (R Z4066 u27 27) u91 91),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1798 u67 67),Z2440⟩,⟨⟨(R u6 Z647 6),Z3425,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1301,Z4151,Z1301,Z1301⟩,(R u71 Z1993 71),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3663,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,Z2175,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z2943 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1002,Z3883,Z1002,Z1002⟩,(R u1 Z1653 1),Z2371⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u128 Z3306 128),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1170,Z4084,Z1170,Z1170⟩,(R (R u100 Z1851 100) u108 108),(R u128 Z2481 128)⟩,⟨⟨Z682,Z3495,Z682,Z682⟩,Z1390,(R u100 Z2042 100),Z2648⟩,⟨⟨Z849,Z3716,Z849,Z849⟩,Z1511,Z2224,Z2796⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u128 Z3083 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4029,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1699,Z2389⟩,⟨⟨Z570,Z3323,Z570,Z570⟩,⟨Z1207,Z4114,Z1207,Z1207⟩,(R u6 Z1914 6),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z723 71),Z3551,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1422 u91 91),(R u57 Z2083 57),(R u100 Z2679 100)⟩,⟨⟨Z886,Z3759,Z886,Z886⟩,Z1531,(R Z2299 u61 61),Z2815⟩⟩,⟨⟨⟨Z431,Z3211,Z431,Z431⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1744 u66 66),Z2416⟩,⟨⟨Z613,Z3375,Z613,Z613⟩,⟨(R u121 Z1260 121),Z4132,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1950 70),Z2577⟩,⟨⟨Z771,Z3614,Z771,Z771⟩,Z1460,Z2128,(R u53 Z2706 53)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3801,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1575,(R Z2327 u125 125),(R Z2855 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u128 Z2903 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z3866,Z985,Z985⟩,(R u128 Z1620 128),Z2357⟩,⟨⟨(R Z472 u66 66),(R u128 Z3294 128),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1142 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1831 100),Z2448⟩,⟨⟨(R u6 Z653 6),Z3434,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1309,Z4156,Z1309,Z1309⟩,(R u71 Z2000 71),Z2627⟩,⟨⟨(R u65 Z821 65),Z3675,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R Z2193 u59 59),Z2764⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u121 Z3027 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1009,Z4015,Z1009,Z1009⟩,(R u65 Z1670 65),Z2377⟩,⟨⟨Z528,(R u128 Z3310 128),Z528,Z528⟩,⟨Z1178,Z4089,Z1178,Z1178⟩,(R u53 Z1866 53),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u7 Z694 7),Z3501,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1394,(R u100 Z2049 100),Z2654⟩,⟨⟨Z860,Z3722,Z860,Z860⟩,Z1516,Z2230,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z3102 u108 108) u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1716 u2 2) u36 36),Z2396⟩,⟨⟨(R Z577 u108 108),Z3331,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1214 u72 72),Z4119,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u6 Z1923 6),Z2548⟩,⟨⟨(R u71 Z730 71),Z3564,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R u121 Z2100 121),(R u100 Z2683 100)⟩,⟨⟨(R Z895 u66 66),Z3764,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1537,Z2306,(R u53 Z2821 53)⟩⟩,⟨⟨⟨Z440,(R (R (R Z3234 u59 59) u61 61) u64 64),Z440,Z440⟩,⟨(R u70 Z1100 70),Z4052,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1768 u3 3) u36 36),Z2421⟩,⟨⟨Z622,Z3382,Z622,Z622⟩,⟨Z1271,Z4137,Z1271,Z1271⟩,(R u7 Z1965 7),Z2586⟩,⟨⟨Z778,Z3619,Z778,Z778⟩,Z1468,(R Z2142 u58 58),(R u53 Z2719 53)⟩,⟨⟨Z951,Z3809,Z951,Z951⟩,(R Z1583 u91 91),Z2332,Z2869⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u57 Z2926 57),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z992,Z3875,Z992,Z992⟩,(R u128 Z1626 128),Z2361⟩,⟨⟨Z481,(R u128 Z3298 128),Z481,Z481⟩,⟨(R u71 Z1150 71),(R (R Z4075 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1838 100),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3445,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1319 u122 122),Z4164,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2005,Z2639⟩,⟨⟨(R u65 Z830 65),Z3691,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1496,Z2214,Z2768⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u121 Z3039 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u53 Z1022 53),Z4019,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1679 65),Z2381⟩,⟨⟨Z550,(R u128 Z3314 128),Z550,Z550⟩,⟨Z1190,Z4094,Z1190,Z1190⟩,Z1883,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z701 7),Z3519,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1414,(R u57 Z2067 57),Z2662⟩,⟨⟨Z872,Z3733,Z872,Z872⟩,Z1520,Z2239,Z2806⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z4038,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1722 100),Z2404⟩,⟨⟨Z590,Z3339,Z590,Z590⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1935 70),(R Z2563 u58 58)⟩,⟨⟨Z745,Z3570,Z745,Z745⟩,Z1439,(R u121 Z2107 121),(R u100 Z2687 100)⟩,⟨⟨Z902,Z3780,Z902,Z902⟩,Z1549,Z2313,Z2838⟩⟩,⟨⟨⟨Z450,(R u128 Z3242 128),Z450,Z450⟩,⟨Z1110,Z4056,Z1110,Z1110⟩,(R u100 Z1774 100),Z2427⟩,⟨⟨(R Z630 u69 69),Z3388,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1277,Z4141,Z1277,Z1277⟩,(R u7 Z1973 7),(R Z2592 u122 122)⟩,⟨⟨(R Z787 u72 72),Z3635,(R Z787 u72 72),(R Z787 u72 72)⟩,(R Z1478 u125 125),Z2152,(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z962,Z3828,Z962,Z962⟩,Z1588,Z2336,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u121 Z2936 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z3879,Z998,Z998⟩,Z1634,Z2366⟩,⟨⟨Z504,(R u128 Z3302 128),Z504,Z504⟩,⟨(R u71 Z1156 71),Z4080,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u100 Z1847 100) u108 108),(R u128 Z2469 128)⟩,⟨⟨(R u70 Z674 70),Z3470,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1386,(R (R Z2033 u8 8) u36 36),Z2644⟩,⟨⟨(R u65 Z837 65),Z3710,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1502,(R Z2219 u108 108),Z2791⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1035,Z4024,Z1035,Z1035⟩,(R u65 Z1685 65),Z2385⟩,⟨⟨Z556,Z3318,Z556,Z556⟩,⟨Z1196,Z4099,Z1196,Z1196⟩,(R (R Z1904 u69 69) u117 117),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z714 71),Z3534,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1418,(R u57 Z2076 57),Z2675⟩,⟨⟨Z878,Z3749,Z878,Z878⟩,Z1526,Z2278,Z2811⟩⟩,⟨⟨⟨Z417,(R u128 Z3198 128),Z417,Z417⟩,⟨Z1079,Z4042,Z1079,Z1079⟩,(R u100 Z1730 100),Z2412⟩,⟨⟨(R Z602 u5 5),Z3353,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1237 u27 27),Z4128,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1944 70),Z2568⟩,⟨⟨Z755,Z3602,Z755,Z755⟩,(R Z1453 u61 61),Z2118,Z2691⟩,⟨⟨Z925,Z3787,Z925,Z925⟩,Z1563,(R Z2323 u125 125),Z2849⟩⟩,⟨⟨⟨Z457,(R u128 Z3246 128),Z457,Z457⟩,⟨(R u7 Z1120 7),Z4061,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1780 100),Z2434⟩,⟨⟨(R u6 Z638 6),Z3413,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1294 u58 58),Z4146,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2600⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,Z1482,(R (R Z2167 u108 108) u122 122),(R u53 Z2754 53)⟩,⟨⟨Z974,Z3832,Z974,Z974⟩,(R Z1609 u64 64),Z2341,(R u128 Z2887 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u128 Z2896 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z980,Z3840,Z980,Z980⟩,Z1614,Z2348⟩,⟨⟨(R Z468 u66 66),(R u128 Z3291 128),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1129 7),(R (R Z4067 u27 27) u91 91),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1826 100),Z2442⟩,⟨⟨(R u6 Z648 6),Z3427,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1303,Z4152,Z1303,Z1303⟩,(R u71 Z1994 71),Z2624⟩,⟨⟨(R u1 Z806 1),Z3665,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1487,Z2181,(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z2944 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1003,Z3884,Z1003,Z1003⟩,(R u1 Z1655 1),Z2372⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u128 Z3307 128),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1172,Z4086,Z1172,Z1172⟩,Z1852,(R Z2483 u108 108)⟩,⟨⟨Z686,Z3496,Z686,Z686⟩,Z1391,(R u100 Z2043 100),Z2649⟩,⟨⟨Z854,Z3718,Z854,Z854⟩,Z1512,Z2226,Z2797⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u128 Z3085 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4030,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1701,Z2390⟩,⟨⟨Z574,Z3325,Z574,Z574⟩,⟨(R Z1210 u72 72),Z4115,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u6 Z1915 6),(R Z2537 u117 117)⟩,⟨⟨(R u71 Z726 71),Z3557,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1423 u91 91),(R u121 Z2093 121),Z2680⟩,⟨⟨Z889,Z3760,Z889,Z889⟩,Z1533,(R Z2302 u61 61),(R u53 Z2817 53)⟩⟩,⟨⟨⟨Z433,Z3231,Z433,Z433⟩,⟨(R u70 Z1095 70),(R (R Z4048 u27 27) u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1746,Z2418⟩,⟨⟨Z616,Z3376,Z616,Z616⟩,⟨(R u121 Z1261 121),Z4133,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1951 70),Z2579⟩,⟨⟨Z772,Z3615,Z772,Z772⟩,Z1462,(R Z2138 u58 58),(R u53 Z2707 53)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3803,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1576,(R Z2328 u125 125),(R Z2856 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2904,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z986,Z3868,Z986,Z986⟩,Z1621,Z2358⟩,⟨⟨(R Z473 u66 66),(R u128 Z3295 128),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1144 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1832 100),Z2450⟩,⟨⟨Z656,Z3437,Z656,Z656⟩,⟨Z1312,Z4157,Z1312,Z1312⟩,(R u71 Z2002 71),Z2629⟩,⟨⟨(R u65 Z824 65),Z3686,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R Z2194 u59 59),Z2765⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z3028 121),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u53 Z1013 53),Z4016,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u65 Z1673 65),Z2378⟩,⟨⟨Z533,(R u128 Z3311 128),Z533,Z533⟩,⟨Z1181,Z4091,Z1181,Z1181⟩,(R u53 Z1869 53),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z695 7),Z3505,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1395,(R u100 Z2054 100),Z2656⟩,⟨⟨Z863,Z3725,Z863,Z863⟩,Z1517,Z2233,(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3158,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),Z4034,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1717 u2 2) u36 36),Z2398⟩,⟨⟨(R Z578 u108 108),Z3333,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1215 u72 72),Z4120,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R u6 Z1924 6),Z2553⟩,⟨⟨(R u71 Z732 71),Z3566,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R u121 Z2102 121),Z2684⟩,⟨⟨(R Z896 u66 66),Z3775,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1538,Z2307,Z2823⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3235 u61 61) u64 64),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1102 70),Z4053,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1769 u3 3) u36 36),Z2422⟩,⟨⟨Z625,Z3384,Z625,Z625⟩,⟨Z1272,Z4138,Z1272,Z1272⟩,(R u7 Z1967 7),(R Z2588 u122 122)⟩,⟨⟨Z781,Z3620,Z781,Z781⟩,Z1475,(R Z2143 u58 58),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z952,Z3823,Z952,Z952⟩,(R Z1585 u91 91),Z2333,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R u57 Z2927 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z993,Z3876,Z993,Z993⟩,(R u128 Z1628 128),Z2362⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u128 Z3299 128),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1152 71),(R (R Z4076 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1841 100),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3446,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1320 u122 122),Z4165,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2011,Z2641⟩,⟨⟨(R u65 Z832 65),Z3696,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1497,Z2215,Z2770⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3050 u91 91),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1025 u5 5),Z4021,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),Z2382⟩,⟨⟨Z553,(R u128 Z3315 128),Z553,Z553⟩,⟨Z1191,Z4095,Z1191,Z1191⟩,Z1889,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z703 7),Z3521,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,(R u57 Z2070 57),Z2665⟩,⟨⟨Z873,Z3735,Z873,Z873⟩,Z1522,Z2242,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z3182 u61 61) u64 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1074 6),Z4039,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2409⟩,⟨⟨Z596,Z3341,Z596,Z596⟩,⟨(R u57 Z1226 57),Z4124,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1938 70),(R Z2565 u58 58)⟩,⟨⟨Z749,Z3589,Z749,Z749⟩,(R Z1450 u61 61),(R u121 Z2109 121),Z2688⟩,⟨⟨Z905,Z3782,Z905,Z905⟩,Z1550,Z2315,Z2839⟩⟩,⟨⟨⟨Z451,(R u128 Z3243 128),Z451,Z451⟩,⟨(R u7 Z1113 7),Z4057,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1775 100),Z2430⟩,⟨⟨(R Z631 u69 69),Z3390,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1291 u58 58),Z4143,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),(R Z2593 u122 122)⟩,⟨⟨(R Z789 u72 72),Z3639,(R Z789 u72 72),(R Z789 u72 72)⟩,(R Z1479 u125 125),Z2161,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z964,Z3829,Z964,Z964⟩,Z1593,Z2337,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u121 Z2937 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z999,Z3880,Z999,Z999⟩,(R u1 Z1644 1),Z2367⟩,⟨⟨Z507,(R u128 Z3303 128),Z507,Z507⟩,⟨Z1158,Z4081,Z1158,Z1158⟩,(R u100 Z1848 100),(R u128 Z2471 128)⟩,⟨⟨(R u70 Z676 70),Z3472,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,(R (R Z2034 u8 8) u36 36),Z2645⟩,⟨⟨Z840,Z3712,Z840,Z840⟩,Z1508,(R Z2220 u108 108),Z2792⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,Z1687,Z2386⟩,⟨⟨Z561,Z3319,Z561,Z561⟩,⟨Z1200,Z4100,Z1200,Z1200⟩,Z1905,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z717 71),Z3545,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,(R u57 Z2078 57),(R u100 Z2676 100)⟩,⟨⟨Z880,Z3756,Z880,Z880⟩,Z1528,Z2283,Z2812⟩⟩,⟨⟨⟨Z421,(R u128 Z3199 128),Z421,Z421⟩,⟨(R u70 Z1086 70),Z4044,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1731 100),Z2413⟩,⟨⟨Z609,Z3359,Z609,Z609⟩,⟨(R u121 Z1249 121),Z4129,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1946 70),Z2570⟩,⟨⟨Z758,Z3610,Z758,Z758⟩,Z1455,Z2121,(R u100 Z2692 100)⟩,⟨⟨Z928,Z3789,Z928,Z928⟩,Z1564,Z2324,Z2850⟩⟩,⟨⟨⟨Z459,(R u128 Z3247 128),Z459,Z459⟩,⟨(R u7 Z1122 7),Z4062,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2435⟩,⟨⟨(R u6 Z641 6),Z3415,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1295 u58 58),Z4147,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1979,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,(R Z2168 u122 122),(R u53 Z2755 53)⟩,⟨⟨Z976,Z3833,Z976,Z976⟩,(R Z1610 u64 64),Z2342,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z2899 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z3854,Z981,Z981⟩,(R u128 Z1617 128),Z2351⟩,⟨⟨(R Z469 u66 66),(R u128 Z3292 128),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1130 7),(R (R Z4068 u27 27) u91 91),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1828 100),Z2444⟩,⟨⟨(R u6 Z650 6),Z3430,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1306,Z4154,Z1306,Z1306⟩,(R u71 Z1997 71),Z2625⟩,⟨⟨(R u1 Z809 1),Z3668,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1488,(R Z2191 u59 59),(R u53 Z2761 53)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1004,Z3885,Z1004,Z1004⟩,(R u1 Z1656 1),Z2374⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u128 Z3308 128),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1174,Z4087,Z1174,Z1174⟩,(R u53 Z1858 53),Z2488⟩,⟨⟨(R u7 Z688 7),Z3498,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1392,Z2045,Z2651⟩,⟨⟨Z856,Z3719,Z856,Z856⟩,Z1513,Z2227,(R Z2800 u117 117)⟩⟩,⟨⟨⟨Z391,Z3087,Z391,Z391⟩,⟨Z1057,Z4031,Z1057,Z1057⟩,Z1710,Z2392⟩,⟨⟨(R Z575 u108 108),Z3327,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1212 u72 72),Z4116,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u6 Z1918 6),Z2541⟩,⟨⟨(R u71 Z727 71),Z3560,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1424 u91 91),(R u121 Z2096 121),(R u100 Z2681 100)⟩,⟨⟨(R Z892 u66 66),Z3762,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1534,Z2303,(R u53 Z2818 53)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3232 u59 59) u61 61) u64 64),Z434,Z434⟩,⟨(R u70 Z1097 70),Z4049,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1760,Z2419⟩,⟨⟨Z618,Z3378,Z618,Z618⟩,⟨(R Z1263 u91 91),Z4134,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1952,Z2580⟩,⟨⟨Z775,Z3616,Z775,Z775⟩,Z1465,(R Z2140 u58 58),(R u53 Z2712 53)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3805,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1581 u91 91),Z2329,Z2859⟩⟩⟩,⟨⟨⟨⟨Z141,(R u128 Z2905 128),Z141,Z141⟩,⟨Z990,Z3873,Z990,Z990⟩,(R u128 Z1622 128),Z2359⟩,⟨⟨Z474,(R u128 Z3296 128),Z474,Z474⟩,⟨(R u71 Z1146 71),(R (R Z4073 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1835 100),(R Z2456 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3441,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1317 u122 122),Z4162,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2003 71),Z2630⟩,⟨⟨(R u65 Z826 65),Z3689,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1493,(R Z2196 u59 59),Z2766⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u121 Z3036 121),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1015,(R (R Z4017 u27 27) u91 91),Z1015,Z1015⟩,(R u65 Z1675 65),Z2379⟩,⟨⟨Z539,(R u128 Z3312 128),Z539,Z539⟩,⟨(R Z1184 u8 8),Z4092,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z697 7),Z3510,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1412,(R Z2061 u72 72),Z2658⟩,⟨⟨(R Z866 u2 2),Z3727,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1518,Z2235,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z4035,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1720 100),Z2399⟩,⟨⟨(R Z579 u108 108),Z3335,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1216,Z4121,Z1216,Z1216⟩,(R u6 Z1925 6),Z2554⟩,⟨⟨Z735,Z3568,Z735,Z735⟩,Z1431,(R u121 Z2104 121),(R u100 Z2685 100)⟩,⟨⟨(R Z897 u66 66),Z3776,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1543,Z2309,Z2824⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3236 u59 59) u64 64),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1103 70),Z4054,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1770 u3 3) u36 36),Z2424⟩,⟨⟨(R Z627 u69 69),Z3385,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1274,Z4139,Z1274,Z1274⟩,(R u7 Z1968 7),(R Z2589 u122 122)⟩,⟨⟨Z784,Z3632,Z784,Z784⟩,(R Z1476 u125 125),Z2148,(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z953,Z3826,Z953,Z953⟩,(R Z1586 u91 91),Z2334,Z2878⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u57 Z2928 57),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z995,Z3877,Z995,Z995⟩,(R u128 Z1629 128),Z2363⟩,⟨⟨(R Z496 u3 3),(R u128 Z3300 128),(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1153 71),Z4077,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1844 100),(R Z2461 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3456,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1321 u122 122),Z4166,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2019,Z2642⟩,⟨⟨(R u65 Z834 65),Z3707,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1499,(R Z2217 u108 108),Z2771⟩⟩,⟨⟨⟨Z368,Z3052,Z368,Z368⟩,⟨Z1031,Z4022,Z1031,Z1031⟩,(R u65 Z1682 65),Z2383⟩,⟨⟨Z554,(R u128 Z3316 128),Z554,Z554⟩,⟨Z1193,Z4096,Z1193,Z1193⟩,(R (R Z1901 u69 69) u117 117),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u7 Z704 7),Z3524,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1416,(R u57 Z2072 57),(R Z2672 u36 36)⟩,⟨⟨Z875,Z3739,Z875,Z875⟩,Z1523,(R Z2245 u36 36),(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3183 u58 58) u61 61),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1076 6),Z4040,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2410⟩,⟨⟨Z599,Z3351,Z599,Z599⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),(R Z2566 u58 58)⟩,⟨⟨Z751,Z3591,Z751,Z751⟩,(R Z1451 u61 61),Z2112,(R u100 Z2689 100)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3784,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1555 u27 27),Z2317,Z2840⟩⟩,⟨⟨⟨Z453,(R u128 Z3244 128),Z453,Z453⟩,⟨(R u7 Z1116 7),Z4059,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1777 100),Z2432⟩,⟨⟨Z633,Z3408,Z633,Z633⟩,⟨(R Z1292 u58 58),Z4144,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),Z2594⟩,⟨⟨(R Z790 u72 72),Z3641,(R Z790 u72 72),(R Z790 u72 72)⟩,(R Z1480 u125 125),(R (R Z2164 u108 108) u122 122),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z966,Z3830,Z966,Z966⟩,Z1598,Z2339,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u121 Z2938 121),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1000,Z3881,Z1000,Z1000⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨Z513,(R u128 Z3304 128),Z513,Z513⟩,⟨Z1163,Z4082,Z1163,Z1163⟩,(R (R u100 Z1849 100) u108 108),(R u128 Z2475 128)⟩,⟨⟨(R u70 Z677 70),Z3488,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1388,(R u100 Z2038 100),Z2646⟩,⟨⟨Z845,Z3713,Z845,Z845⟩,Z1509,(R Z2221 u108 108),Z2793⟩⟩,⟨⟨⟨(R u1 Z377 1),(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4026,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1693,Z2387⟩,⟨⟨Z564,Z3320,Z564,Z564⟩,⟨Z1202,Z4101,Z1202,Z1202⟩,(R u6 Z1909 6),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z720 71),Z3546,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,(R u57 Z2080 57),Z2677⟩,⟨⟨Z882,Z3757,Z882,Z882⟩,Z1529,Z2287,Z2813⟩⟩,⟨⟨⟨Z424,(R u128 Z3200 128),Z424,Z424⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1733 100),Z2414⟩,⟨⟨Z610,Z3372,Z610,Z610⟩,⟨(R u121 Z1251 121),Z4130,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1947 70),Z2571⟩,⟨⟨(R Z760 u8 8),Z3611,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1456,Z2124,(R u100 Z2693 100)⟩,⟨⟨Z931,Z3791,Z931,Z931⟩,Z1569,(R Z2325 u125 125),(R Z2853 u117 117)⟩⟩,⟨⟨⟨Z460,Z3255,Z460,Z460⟩,⟨(R u7 Z1124 7),(R (R Z4063 u27 27) u91 91),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,Z2436⟩,⟨⟨(R u6 Z642 6),Z3417,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1298,Z4149,Z1298,Z1298⟩,(R u71 Z1988 71),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,(R (R Z2169 u108 108) u122 122),(R u53 Z2757 53)⟩,⟨⟨Z977,Z3835,Z977,Z977⟩,(R Z1611 u64 64),Z2343,(R u128 Z2890 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 136904768684216) (lf 548869) (lf 548869)) (node (lf 6912532515) (lf 1089553) (lf 6912532515) (lf 6912532515)) (lf 35738356260913) (lf 68725987057741)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 98531217785703672605851654) (lf 141302345490593)) (node (node (lf 10330428900450345582600) (lf 3506487) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1387139475112755220) (lf 126455112319016) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 53330676293663) (lf 3408225) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399648939) (lf 139652204838996) (lf 103916399648939) (lf 103916399648939)) (lf 990910679573102740) (lf 140203907735787))) (node (node (node (lf 1122437) (lf 8523735135) (lf 1122437) (lf 1122437)) (node (lf 10920724719606218145828) (lf 14362001413) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 141300197744817) (lf 1826911)) (node (node (lf 29138736029715) (lf 3227925) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 13422362641) (lf 7449600047) (lf 7449600047)) (lf 1477220814650114056) (lf 15772475619)) (node (node (lf 6789122479188201341064) (lf 3359043) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 170428463513638) (lf 131953475846196) (lf 170428463513638) (lf 170428463513638)) (lf 16040730831) (lf 131407546245291)) (node (node (lf 2617548835) (lf 3506535) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 14630748250) (lf 33539064504365) (lf 33539064504365)) (lf 123709622509781) (lf 9372026984762365821102))) (node (node (node (lf 79791760533807327459983364) (lf 141304358904033) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222793) (lf 1015813) (lf 101716705222793) (lf 101716705222793)) (lf 1613893) (lf 105785658228184424664121374)) (node (node (lf 99516339658901) (lf 3522851) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416605737) (lf 16107044881) (lf 35737416605737) (lf 35737416605737)) (lf 119310502109321) (lf 1062977070778040516)) (node (node (lf 102265051635858) (lf 3539273) (lf 102265051635858) (lf 102265051635858)) (node (lf 35737953542185) (lf 139650460008506) (lf 35737953542185) (lf 35737953542185)) (lf 101553901283135817486237712) (lf 62129722662957)) (node (node (lf 29140078338083) (lf 3506545) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399665325) (lf 131956831289446) (lf 103916399665325) (lf 103916399665325)) (lf 136904298930377) (lf 132507192074449))) (node (node (node (lf 1679517) (lf 3227907) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 12886007872) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 53332690051153)) (node (node (lf 5838659603) (lf 3522857) (lf 5838659603) (lf 5838659603)) (node (lf 7084346957107568115856) (lf 125354526933016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314800843) (lf 1071984270166999206)) (node (node (lf 12684894365) (lf 3408215) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 123158724870216) (lf 106115288604825) (lf 106115288604825)) (lf 1744981) (lf 1080994218402152620)) (node (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (lf 8523358271) (lf 122610245001371) (lf 9445818463007429755056)))) (node (node (node (node (lf 9518817198302440767492) (lf 1024091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 11274616837) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238779568176) (lf 105180088500219139439820828)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 101716973740181) (lf 11275305000) (lf 101716973740181) (lf 101716973740181)) (lf 8707854109071898132676) (lf 136905372803273)) (node (node (lf 53330676293657) (lf 3514795) (lf 53330676293657) (lf 53330676293657)) (node (lf 105015911276699) (lf 126458199326806) (lf 105015911276699) (lf 105015911276699)) (lf 188022797295638) (lf 132507192058063))) (node (node (node (lf 1105927) (lf 141304358887647) (lf 1105927) (lf 1105927)) (node (lf 97318121824421) (lf 15033171973) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728433) (lf 53332690034719)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040468655) (lf 14362001425) (lf 16040468655) (lf 16040468655)) (lf 119310502125765) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3195205) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 170428463366166) (lf 105565599039546) (lf 170428463366166) (lf 170428463366166)) (lf 14966972615) (lf 131407411962059)) (node (node (lf 12013838499) (lf 3309933) (lf 12013838499) (lf 12013838499)) (node (lf 35738221977629) (lf 15705309280) (lf 35738221977629) (lf 35738221977629)) (lf 123709622509769) (lf 62129856946257))) (node (node (node (lf 7379382255801213173892) (lf 141303956250817) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6789194545579406164104) (lf 1187847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530505150531) (lf 140202833862875)) (node (node (lf 6641530511650192507012) (lf 3309861) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91880723694654925561987088) (lf 1187964) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 2214830107) (lf 3440975) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 119859653066816) (lf 66524279119913) (lf 66524279119913)) (lf 123709085573321) (lf 68726792429613)) (node (node (lf 55528357437477) (lf 3408249) (lf 55528357437477) (lf 55528357437477)) (node (lf 864795044787683500) (lf 16108044400) (lf 864795044787683500) (lf 864795044787683500)) (lf 9150593986187843240136) (lf 132507057856721))) (node (node (node (lf 9961593105864873607174) (lf 3350935) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 14228185172) (lf 837765199746654370) (lf 837765199746654370)) (lf 1026937276964839556) (lf 1585320401457348688)) (node (node (lf 83573018345606) (lf 3309873) (lf 83573018345606) (lf 83573018345606)) (node (lf 12550840499) (lf 136349643374616) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 132506789404901)) (node (node (lf 14832607389) (lf 3539287) (lf 14832607389) (lf 14832607389)) (node (lf 864792845361676440) (lf 131954818023496) (lf 864792845361676440) (lf 864792845361676440)) (lf 186922681532436) (lf 1957999)) (node (node (lf 8412490009117514285188) (lf 3359103) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228341791) (lf 120960977551514) (lf 3080313)))) (node (node (node (node (lf 1335431) (lf 745531) (lf 1335431) (lf 1335431)) (node (lf 1035920284480454790) (lf 12482723845) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691421881) (lf 123709890977949)) (node (node (lf 10134659219) (lf 3244303) (lf 10134659219) (lf 10134659219)) (node (lf 15906349229) (lf 11274616849) (lf 15906349229) (lf 15906349229)) (lf 1035945575462789254) (lf 8302034753247350751392)) (node (node (lf 119307280507017) (lf 3350935) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447573) (lf 109963242962996) (lf 103916265447573) (lf 103916265447573)) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 123705863938201) (lf 3424613) (lf 123705863938201) (lf 123705863938201)) (node (lf 855787295844221082) (lf 14362312790) (lf 855787295844221082) (lf 855787295844221082)) (lf 122610110881943) (lf 140203773485287))) (node (node (node (lf 581639) (lf 140754603065566) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 15435874309) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 69825498701903)) (node (node (lf 83417800140907063963435012) (lf 3522841) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 15033171985) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 195719848296484)) (node (node (lf 50029859659795) (lf 3211591) (lf 50029859659795) (lf 50029859659795)) (node (lf 3825639449) (lf 119859250413626) (lf 3825639449) (lf 3825639449)) (lf 1712209) (lf 1071986469458690250)) (node (node (lf 15235080355) (lf 3285391) (lf 15235080355) (lf 15235080355)) (node (lf 68723570810925) (lf 139653010145376) (lf 68723570810925) (lf 68723570810925)) (lf 119311441666201) (lf 1657386792662171728))) (node (node (node (lf 9887797121271134814212) (lf 1157564758855909568) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034123400) (lf 10201653272) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042054213) (lf 122610245099727)) (node (node (lf 7822230220957885309060) (lf 3227943) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 132503030849709) (lf 98966247473176) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769480) (lf 196819964190758)) (node (node (lf 4093878293) (lf 3342673) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023577) (lf 15705047104) (lf 66524816023577) (lf 66524816023577)) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 88255274378863047984037892) (lf 3506553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 864795044384964764) (lf 136355548954736) (lf 864795044384964764) (lf 864795044384964764)) (lf 9150593986187843141784) (lf 141303419314385))) (node (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 3288703019) (lf 14630838362) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 1585320401323032608)) (node (node (lf 1253401) (lf 3424565) (lf 1253401) (lf 1253401)) (node (lf 12550824083) (lf 102265856147496) (lf 12550824083) (lf 12550824083)) (lf 7315497029) (lf 136905372803303)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120665752) (lf 119860995244116) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 121510599237781) (lf 69826572574799)) (node (node (lf 1368103) (lf 3506559) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 53332555817037) (lf 25233924152)))) (node (node (node (node (lf 73733) (lf 8389369917) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 13422362629) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 123709890928797)) (node (node (lf 12013723795) (lf 3358995) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 12482723857) (lf 4228259887) (lf 4228259887)) (lf 40136939708425) (lf 9445746396616225063072)) (node (node (lf 101715094446217) (lf 3473729) (lf 101715094446217) (lf 101715094446217)) (node (lf 828761849185206420) (lf 123157382692916) (lf 828761849185206420) (lf 828761849185206420)) (lf 100949364644900102929465414) (lf 9150666052579047833768)) (node (node (lf 1008894837687255184) (lf 3359079) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1548349) (lf 126458467762266) (lf 1548349) (lf 1548349)) (lf 122060287959190) (lf 140203773485231))) (node (node (node (lf 1630343) (lf 140203706269886) (lf 1630343) (lf 1630343)) (node (lf 128104984289445) (lf 16107044869) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 52232909938719)) (node (node (lf 117108257235091) (lf 3211553) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 15435874321) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 130307766132933)) (node (node (lf 102814874558611) (lf 3408201) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 15704997946) (lf 8120705081) (lf 8120705081)) (lf 53331750395977) (lf 1071985919098699946)) (node (node (lf 1351717) (lf 3408241) (lf 1351717) (lf 1351717)) (node (lf 95509714816837451367415836) (lf 136354743648356) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 123709622493337) (lf 132507192107241))) (node (node (node (lf 1286277) (lf 3162371) (lf 1286277) (lf 1286277)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 97926681115943859833552900) (lf 1008928926708973774)) (node (node (lf 2080579607) (lf 3408169) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766697) (lf 116558433779736) (lf 106114751766697) (lf 106114751766697)) (lf 1486237360290627659) (lf 131407277777123)) (node (node (lf 10537361557) (lf 3473749) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184565) (lf 139650862661696) (lf 136902151184565) (lf 136902151184565)) (lf 8855378520966094717072) (lf 130307900350637)) (node (node (lf 99517413499043) (lf 3219847) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244511) (lf 139654620758136) (lf 35738356244511) (lf 35738356244511)) (lf 12765570287955624935450) (lf 9445818464107210014896))) (node (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 15436144742) (lf 4094009381) (lf 4094009381)) (lf 47834057990211) (lf 141302345490649)) (node (node (lf 31338296188937) (lf 3359031) (lf 31338296188937) (lf 31338296188937)) (node (lf 31339638464533) (lf 117659019165736) (lf 31339638464533) (lf 31339638464533)) (lf 14832738507) (lf 136904835915945)) (node (node (lf 6375858207) (lf 3277151) (lf 6375858207) (lf 6375858207)) (node (lf 11584834534455803985946) (lf 15705210964) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 990910679573102740) (lf 13503584177088541540398)) (node (node (lf 3154452519) (lf 1089543) (lf 3154452519) (lf 3154452519)) (lf 105565935583406) (lf 68725718605909) (lf 136904835801273))))) (node (node (node (node (node (lf 286739) (lf 1153058409375531192) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 1187973) (lf 6912598055) (lf 6912598055)) (lf 35738356260897) (lf 68725987057693)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 98531217821735768159698950) (lf 123709890961617)) (node (node (lf 88520954929301) (lf 3522871) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387141674136010772) (lf 15704850472) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14832738501) (lf 136904835899593)) (node (node (lf 35736342732825) (lf 3440993) (lf 35736342732825) (lf 35736342732825)) (node (lf 103916399648923) (lf 119861129461846) (lf 103916399648923) (lf 103916399648923)) (lf 1761367) (lf 132507192090831))) (node (node (node (lf 1220741) (lf 8523735103) (lf 1220741) (lf 1220741)) (node (lf 10920724715757726105608) (lf 14362386518) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 141300197744801) (lf 53332690034775)) (node (node (lf 46730922074131) (lf 3277077) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 13422960712) (lf 11879702699) (lf 11879702699)) (lf 1477224663142154248) (lf 15504007331)) (node (node (lf 7969714099905612644488) (lf 3391811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 170428463513622) (lf 136351522422836) (lf 170428463513622) (lf 170428463513622)) (lf 13893198023) (lf 130307900334283)) (node (node (lf 1306066984232058915) (lf 3539303) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 33539064504349) (lf 139652607492186) (lf 33539064504349) (lf 33539064504349)) (lf 119311441764553) (lf 9372026984762097385646))) (node (node (node (lf 79791760605864921497911300) (lf 141304358904001) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128105521225897) (lf 1089660) (lf 128105521225897) (lf 128105521225897)) (lf 46734143692867) (lf 105785658223678075989245982)) (node (node (lf 117108525703317) (lf 3178789) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672361) (lf 16107315312) (lf 62125695672361) (lf 62125695672361)) (lf 128106595131529) (lf 1062977070778040484)) (node (node (lf 119857237680274) (lf 3162443) (lf 119857237680274) (lf 119857237680274)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (lf 101553901350691461298487312) (lf 68727060930637)) (node (node (lf 55528357404707) (lf 3539313) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399665309) (lf 136354877866086) (lf 103916399665309) (lf 103916399665309)) (lf 123709622395033) (lf 132507192074417))) (node (node (node (lf 1679533) (lf 3252619) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 13422362631) (lf 129204361715875) (lf 129204361715875)) (lf 954875284611965060) (lf 53332690051105)) (node (node (lf 5838725143) (lf 3309867) (lf 5838725143) (lf 5838725143)) (node (lf 8855234388183685070992) (lf 126454038577176) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119860593524939) (lf 1044962122311188646)) (node (node (lf 14832378013) (lf 3424599) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184553) (lf 125357748158536) (lf 136902151184553) (lf 136902151184553)) (lf 51132995510293) (lf 1080994218401956012)) (node (node (lf 125906229469349) (lf 3473789) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956079) (lf 122060556427466) (lf 1859763)))) (node (node (node (node (lf 1204357) (lf 1024059) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 11275378728) (lf 127005338443943) (lf 127005338443943)) (lf 11806208975238779568160) (lf 105181121531399715726917660)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 127008023109831) (lf 123709622460577)) (node (node (lf 101715631349911) (lf 3211583) (lf 101715631349911) (lf 101715631349911)) (node (lf 103915996995749) (lf 139649252048936) (lf 103915996995749) (lf 103915996995749)) (lf 1695823) (lf 136905372803241)) (node (node (lf 87045020344130017658339344) (lf 3539297) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911211163) (lf 15705227350) (lf 105015911211163) (lf 105015911211163)) (lf 188022327394326) (lf 132507192058031))) (node (node (node (lf 73735) (lf 141304358887615) (lf 73735) (lf 73735)) (node (lf 101716168335525) (lf 15033475168) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728417) (lf 53332690001999)) (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 11745452199) (lf 14362484822) (lf 11745452199) (lf 11745452199)) (lf 128106595147973) (lf 59930162274341)) (node (node (lf 7969822190145161560200) (lf 3227973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1515577) (lf 109963645616186) (lf 1515577) (lf 1515577)) (lf 16040714439) (lf 131407411962027)) (node (node (lf 15235063971) (lf 3342701) (lf 15235063971) (lf 15235063971)) (node (lf 68723839311925) (lf 131956428636256) (lf 68723839311925) (lf 68723839311925)) (lf 136904298930391) (lf 62129856946225))) (node (node (node (lf 7379454313395251101828) (lf 141303956119745) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123428) (lf 1105937) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 7822122132367603810436) (lf 3326245) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494582086001678942224) (lf 17046683665) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7969930299079227113608) (lf 1892455)) (node (node (lf 2214830101) (lf 3178833) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 123158187999296) (lf 66524279119897) (lf 66524279119897)) (lf 132505178595529) (lf 13429734148748914294828)) (node (node (lf 55528894308389) (lf 3424633) (lf 55528894308389) (lf 55528894308389)) (node (lf 864795044787683484) (lf 16644915320) (lf 864795044787683484) (lf 864795044787683484)) (lf 8265118743802991411352) (lf 132507057856689))) (node (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 14362001415) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172896167501956) (lf 1585320401457348640)) (node (node (lf 963853893275631750) (lf 3326257) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148170915) (lf 10201563160) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 136904835916005)) (node (node (lf 8117414157133615939732) (lf 3359067) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116998273120764072) (lf 13422788680) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1531274456545656852) (lf 69826572574823)) (node (node (lf 8412526037914533249156) (lf 3383707) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341883) (lf 122060489179290) (lf 25233924152)))) (node (node (node (node (lf 1335443) (lf 1702429936700833850) (lf 1335443) (lf 1335443)) (node (lf 1035923583082487942) (lf 12483338298) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 106115691421873) (lf 121510733455565)) (node (node (lf 10403094675) (lf 3260687) (lf 10403094675) (lf 10403094675)) (node (lf 8707709976289488486564) (lf 11275477032) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035945575865442438) (lf 9445746397716005191840)) (node (node (lf 119309428007063) (lf 3375425) (lf 119309428007063) (lf 119309428007063)) (node (lf 103915996881045) (lf 116560312827956) (lf 103915996881045) (lf 103915996881045)) (lf 6375989319) (lf 9150666052579048063144)) (node (node (lf 123708011454621) (lf 3457381) (lf 123708011454621) (lf 123708011454621)) (node (lf 855787295844155546) (lf 139652339056726) (lf 855787295844155546) (lf 855787295844155546)) (lf 122609976533143) (lf 131407411994831))) (node (node (node (lf 1122439) (lf 140754603065534) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 15436128358) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 69825498701855)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 15033573472) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 1603340847750348836)) (node (node (lf 10404224882845128286226) (lf 3227975) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120639541) (lf 123157785346106) (lf 8120639541) (lf 8120639541)) (lf 53331750412361) (lf 1071986469458690218)) (node (node (lf 12013887651) (lf 3309935) (lf 12013887651) (lf 12013887651)) (node (lf 68723570810909) (lf 126459138850916) (lf 68723570810909) (lf 68723570810909)) (lf 136903762043033) (lf 1657386792662171696))) (node (node (node (lf 1286289) (lf 1157564758855778496) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034107016) (lf 11274616839) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 140202699612375)) (node (node (lf 1237015) (lf 3309863) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 102264782405656) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443753096) (lf 196819494158374)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 131954281152576) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353741) (lf 132507057873101)) (node (node (lf 95119098552483) (lf 3539321) (lf 95119098552483) (lf 95119098552483)) (node (lf 1564735) (lf 16107143280) (lf 1564735) (lf 1564735)) (lf 9150593986187708924056) (lf 141303419314353))) (node (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 15033171975) (lf 3288703013) (lf 3288703013)) (lf 47834058006599) (lf 123710025212121)) (node (node (lf 18143619768341) (lf 3473717) (lf 18143619768341) (lf 18143619768341)) (node (lf 837768498751226002) (lf 105564391079976) (lf 837768498751226002) (lf 837768498751226002)) (lf 7315628109) (lf 132506789404873)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (lf 119311307415701) (lf 69826572574767)) (node (node (lf 25841275035683) (lf 3539327) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117051) (lf 68725987057755) (lf 141303956185305)))) (node (node (node (node (lf 172037) (lf 68726792364093) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 13422862408) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389089) (lf 1008927827197264028)) (node (node (lf 12013756563) (lf 3522835) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 12483436602) (lf 7449485359) (lf 7449485359)) (lf 44535120453641) (lf 15504023779)) (node (node (lf 119307280490633) (lf 3506497) (lf 119307280490633) (lf 119307280490633)) (node (lf 846776247694688404) (lf 125356405981236) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 1008911880453062800) (lf 3408231) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35738222026805) (lf 15705260122) (lf 35738222026805) (lf 35738222026805)) (lf 118761685827734) (lf 140203773452495))) (node (node (node (lf 1122313) (lf 141304358969585) (lf 1122313) (lf 1122313)) (node (lf 101716168319113) (lf 16107217008) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3244321) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622121) (lf 15436226662) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035269) (lf 130307766132901)) (node (node (lf 120407060603027) (lf 3424585) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825541145) (lf 131953878499386) (lf 3825541145) (lf 3825541145)) (lf 62128917192781) (lf 1941613)) (node (node (lf 24741763391523) (lf 3441009) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115557187765) (lf 15301836900) (lf 106115557187765) (lf 106115557187765)) (lf 136903762026697) (lf 141303419363565))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (node (lf 102815948431523) (lf 12482723847) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 1144037465621479638)) (node (node (lf 47830836387863) (lf 3424553) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 117657945423896) (lf 132503030833321) (lf 132503030833321)) (lf 120410416455883) (lf 128108608643271)) (node (node (lf 12684861595) (lf 3490133) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 116561655005256) (lf 101716973658265) (lf 101716973658265)) (lf 8855446076609906966672) (lf 132507057823949)) (node (node (lf 125905692565667) (lf 3375485) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823350956091) (lf 17046683772) (lf 69823350956091) (lf 69823350956091)) (lf 122610379350219) (lf 8892402629997261095088))) (node (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 1916935) (lf 7315234853) (lf 7315234853)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 10330428900450345598996) (lf 3408183) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 33538661720085) (lf 119858042454056) (lf 33538661720085) (lf 33538661720085)) (lf 15906480331) (lf 128108608430249)) (node (node (lf 1318945) (lf 3318163) (lf 1318945) (lf 1318945)) (node (lf 105016045559987) (lf 131955623329876) (lf 105016045559987) (lf 105016045559987)) (lf 120960776315028) (lf 13503584177088541343790)) (node (node (lf 56628003282983) (lf 1106053) (lf 56628003282983) (lf 56628003282983)) (lf 139650863194286) (lf 53332555767885) (lf 140754200363224))))) (node (node (node (node (node (lf 548883) (lf 1153058409375531192) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 10200743941) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 68725718556749)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 1015815) (lf 15906218155) (lf 15906218155)) (lf 118211393167559) (lf 141302345474265)) (node (node (lf 84122774184073) (lf 3391803) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363464596172608667668) (lf 131952670539816) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 53328528777241) (lf 3473761) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (lf 52232641372183) (lf 132507192090799))) (node (node (node (lf 1351813) (lf 8523604031) (lf 1351813) (lf 1351813)) (node (lf 10920724719606218145800) (lf 14630469637) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 141300197728441) (lf 53332690034767)) (node (node (lf 46731190509587) (lf 3211543) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702695) (lf 14227767313) (lf 11879702695) (lf 11879702695)) (lf 1477224663142137864) (lf 15772442787)) (node (node (lf 7969822190145161576596) (lf 3490115) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 170428060712982) (lf 12080611380) (lf 170428060712982) (lf 170428060712982)) (lf 14966972619) (lf 130307900334251)) (node (node (lf 11208532131) (lf 3178861) (lf 11208532131) (lf 11208532131)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (lf 136903762043093) (lf 9372022478413690945710))) (node (node (node (lf 110512261243017) (lf 141304358772929) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289417) (lf 17046683653) (lf 128104984289417) (lf 128104984289417)) (lf 55530236715075) (lf 123710025195735)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (node (lf 62126769446957) (lf 16644186232) (lf 62126769446957) (lf 62126769446957)) (lf 128107668971721) (lf 1044961022799544484)) (node (node (lf 119859250954395) (lf 3195211) (lf 119859250954395) (lf 119859250954395)) (node (lf 66524816023605) (lf 116561118134336) (lf 66524816023605) (lf 66524816023605)) (lf 114912858317001) (lf 68727060930605)) (node (node (lf 55528894275619) (lf 3252619) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138605) (lf 15436054630) (lf 106115557138605) (lf 106115557138605)) (lf 136904298930329) (lf 132507191877809))) (node (node (node (lf 918828892453732484) (lf 3260675) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167055019) (lf 13422878792) (lf 129205167055019) (lf 129205167055019)) (lf 1026932878649892996) (lf 53332689952801)) (node (node (lf 84023517438318590189256710) (lf 3178801) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827497320592) (lf 15704719384) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128656686547147) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3473751) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184537) (lf 126457259802696) (lf 136902151184537) (lf 136902151184537)) (lf 186923151433796) (lf 1067481769849749676)) (node (node (lf 125906229502117) (lf 3506557) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956063) (lf 122060556427418) (lf 1851570)))) (node (node (node (node (lf 1335429) (lf 1040475) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 12080021509) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238511067168) (lf 123709890978005)) (node (node (lf 1812127763) (lf 3162383) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 963883583378350214) (lf 141302345375905)) (node (node (lf 119307817394327) (lf 3277119) (lf 119307817394327) (lf 119307817394327)) (node (lf 103915996995733) (lf 102266661453876) (lf 103915996995733) (lf 103915996995733)) (lf 5436465223) (lf 132506789159081)) (node (node (lf 87046200935750735069642768) (lf 3375461) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 102816351084699) (lf 131955757547606) (lf 102816351084699) (lf 102816351084699)) (lf 1540282755446259734) (lf 140203907735759))) (node (node (node (lf 188423) (lf 141304358756543) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 15301640197) (lf 128104447402149) (lf 128104447402149)) (lf 106115288670369) (lf 69825498701911)) (node (node (lf 46732801155093) (lf 3473689) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226795) (lf 14630469649) (lf 12819226795) (lf 12819226795)) (lf 110514274869385) (lf 195720318328900)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 116560715481146) (lf 4362543157) (lf 4362543157)) (lf 16040845519) (lf 131407411765419)) (node (node (lf 11476983971) (lf 3162479) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311917) (lf 136354475212896) (lf 68723839311917) (lf 68723839311917)) (lf 123709622509721) (lf 62129856716849))) (node (node (node (lf 368669) (lf 141303419248833) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 1187975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 7822230218758660702340) (lf 3162407) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 97318524526761) (lf 17046839422) (lf 97318524526761) (lf 97318524526761)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 4093911069) (lf 3211601) (lf 4093911069) (lf 4093911069)) (node (lf 35737953443865) (lf 125357211287616) (lf 35737953443865) (lf 35737953443865)) (lf 132506252353743) (lf 13429788193594314162220)) (node (node (lf 55528894341157) (lf 3449251) (lf 55528894341157) (lf 55528894341157)) (node (lf 864795044787617948) (lf 1917052) (lf 864795044787617948) (lf 864795044787617948)) (lf 9150593986187843240088) (lf 141303419347121))) (node (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 14362402902) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 12986944728738600452128)) (node (node (lf 117657945956486) (lf 3375413) (lf 117657945956486) (lf 117657945956486)) (node (lf 12148170899) (lf 139648178307096) (lf 12148170899) (lf 12148170899)) (lf 7315529805) (lf 128108608659657)) (node (node (lf 2214846487) (lf 3391835) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120764056) (lf 139651399532616) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1531274456545656852) (lf 62129856897103)) (node (node (lf 8412526040113556504708) (lf 3441023) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341871) (lf 1810525) (lf 25233924152)))) (node (node (node (node (lf 89070240841860) (lf 8389501021) (lf 89070240841860) (lf 89070240841860)) (node (lf 1035923583015338118) (lf 12885426181) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421857) (lf 121510733455517)) (node (node (lf 12013707411) (lf 3293455) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 9445746397716005126304)) (node (node (lf 88520954912905) (lf 3408193) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571364) (lf 117659824472116) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731143) (lf 8855486620552901755048)) (node (node (lf 123708011454617) (lf 3506533) (lf 123708011454617) (lf 123708011454617)) (node (lf 846779546229620890) (lf 123159932829786) (lf 846779546229620890) (lf 846779546229620890)) (lf 122060287959238) (lf 131407411994799))) (node (node (node (lf 1237127) (lf 140754602934462) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 1916933) (lf 128104447402121) (lf 128104447402121)) (lf 9445602264933595545760) (lf 52232909938767)) (node (node (lf 86321931657363) (lf 3277083) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 15301640209) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3342663) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4362543145) (lf 125356808634426) (lf 4362543145) (lf 4362543145)) (lf 62127843434569) (lf 1071986469458493610)) (node (node (lf 15235113123) (lf 3342703) (lf 15235113123) (lf 15235113123)) (node (lf 95507501207548606221221916) (lf 15705342052) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 123709622493385) (lf 1657386792661942320))) (node (node (node (lf 1417361) (lf 1157564758318907584) (lf 1417361) (lf 1417361)) (node (lf 1342104577880981547) (lf 11275395112) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 97926090784102505085681668) (lf 140202699612367)) (node (node (lf 1677910035) (lf 3326247) (lf 1677910035) (lf 1677910035)) (node (lf 132503030849705) (lf 105563317338136) (lf 132503030849705) (lf 132503030849705)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 106115288703145) (lf 136352327729216) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353737) (lf 132507057873069)) (node (node (lf 99517145063587) (lf 3187075) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592315) (lf 139654083887216) (lf 4362592315) (lf 4362592315)) (lf 1794139) (lf 132506789224625))) (node (node (node (lf 113261375783046) (lf 3383707) (lf 113261375783046) (lf 113261375783046)) (node (lf 4094042157) (lf 15033491552) (lf 4094042157) (lf 4094042157)) (lf 56630151028807) (lf 141302345490653)) (node (node (lf 18143619768329) (lf 3506485) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 132506789404841)) (node (node (lf 4228112407) (lf 3162463) (lf 4228112407) (lf 4228112407)) (node (lf 4228358203) (lf 125358553464916) (lf 4228358203) (lf 4228358203)) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 2751782947) (lf 57349) (lf 2751782947) (lf 2751782947)) (lf 140200686117039) (lf 53332555816989) (lf 141303956185273)))) (node (node (node (node (lf 303109) (lf 1711436585126035516) (lf 303109) (lf 303109)) (node (lf 26940786663433) (lf 14227767301) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744825) (lf 995415378645057692)) (node (node (lf 801725406134829203) (lf 3178773) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4228243495) (lf 12885426193) (lf 4228243495) (lf 4228243495)) (lf 44535120437257) (lf 15772459235)) (node (node (lf 119309428007061) (lf 3522881) (lf 119309428007061) (lf 119309428007061)) (node (lf 846777897163456660) (lf 126455917625396) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448519) (lf 131407546245347)) (node (node (lf 1008911880453030032) (lf 3424615) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738222026797) (lf 131956025983066) (lf 35738222026797) (lf 35738222026797)) (lf 999917878962077846) (lf 140203773452463))) (node (node (node (lf 40134926082057) (lf 141304358969569) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 16643981317) (lf 128105521160357) (lf 128105521160357)) (lf 4765294659) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3277089) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688745) (lf 1916945) (lf 62125695688745) (lf 62125695688745)) (lf 114912455598217) (lf 128108474179749)) (node (node (lf 120409073885339) (lf 3457353) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 136351925076026) (lf 8120639529) (lf 8120639529)) (lf 62128917192777) (lf 68727060930661)) (node (node (lf 29139809902627) (lf 3457393) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187757) (lf 139653278580836) (lf 106115557187757) (lf 106115557187757)) (lf 119311307448473) (lf 132507192107217))) (node (node (node (lf 1679493) (lf 3195139) (lf 1679493) (lf 1679493)) (node (lf 129204227498147) (lf 12483354682) (lf 129204227498147) (lf 129204227498147)) (lf 125907840344261) (lf 1144037465621446862)) (node (node (lf 5838675991) (lf 3457321) (lf 5838675991) (lf 5838675991)) (node (lf 132504104607917) (lf 119856968712216) (lf 132504104607917) (lf 132504104607917)) (lf 129206509478091) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3539285) (lf 14832345243) (lf 14832345243)) (node (lf 136901614280873) (lf 117661166649416) (lf 136901614280873) (lf 136901614280873)) (lf 8855446076609906933904) (lf 132507057823917)) (node (node (lf 125906229436579) (lf 3391869) (lf 125906229436579) (lf 125906229436579)) (lf 4362592303) (lf 122610379350171) (lf 9445818464107209818288))) (node (node (node (lf 401425) (lf 3260681) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 1917063) (lf 7315365933) (lf 7315365933)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 10330428896601853558792) (lf 3424567) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1387141674337476644) (lf 123156577386536) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 35736342749209) (lf 3342687) (lf 35736342749209) (lf 35736342749209)) (node (lf 105016045559979) (lf 136353669906516) (lf 105016045559979) (lf 105016045559979)) (lf 118761551593620) (lf 13503584176538181550126)) (node (node (lf 6912548903) (lf 139269) (lf 6912548903) (lf 6912548903)) (lf 139650796044462) (lf 68725987057749) (lf 140754200363192))))) (node (node (node (node (node (lf 548899) (lf 1040509) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 35738222010417) (lf 68725718556701)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 1106044) (lf 11879686309) (lf 11879686309)) (lf 127007486189767) (lf 141302345474257)) (node (node (lf 101715094462613) (lf 3178813) (lf 101715094462613) (lf 101715094462613)) (node (lf 103916265447603) (lf 136350717116456) (lf 103916265447603) (lf 103916265447603)) (lf 15906611405) (lf 128108474212521)) (node (node (lf 53330676293661) (lf 3490145) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911276715) (lf 125358687682646) (lf 105015911276715) (lf 105015911276715)) (lf 188022797295686) (lf 140203907735783))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218129416) (lf 14630821978) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115557105825) (lf 69825498701915)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819243183) (lf 14228267092) (lf 12819243183) (lf 12819243183)) (lf 114912455614661) (lf 1053968771944571042)) (node (node (lf 7969822186296669536392) (lf 3178821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1396149973103722518) (lf 139650057355316) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 16040714443) (lf 130307900137643)) (node (node (lf 11476967587) (lf 3195245) (lf 11476967587) (lf 11476967587)) (node (lf 35738221977645) (lf 126458870415456) (lf 35738221977645) (lf 35738221977645)) (lf 119311441764505) (lf 1974385))) (node (node (node (lf 6198790635083801870468) (lf 141303956250849) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160329) (lf 17046741118) (lf 128105521160329) (lf 128105521160329)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446953) (lf 1015825) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906121) (lf 1062975421309026468)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (lf 132505178595533) (lf 68726792429645)) (node (node (lf 29140078370853) (lf 3375481) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138589) (lf 139653412798566) (lf 106115557138589) (lf 106115557138589)) (lf 136903761928345) (lf 141303419347177))) (node (node (node (lf 647215) (lf 3326211) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 14227767303) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276696404100) (lf 53332555735073)) (node (node (lf 118207768879251) (lf 3211569) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855301943827497287824) (lf 131951596797976) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1679437) (lf 1071983720075411622)) (node (node (lf 14832345237) (lf 3490135) (lf 14832345237) (lf 14832345237)) (node (lf 136901614182553) (lf 15705112648) (lf 136901614182553) (lf 136901614182553)) (lf 186923151433748) (lf 1080994217999302828)) (node (node (lf 6641602578041397330052) (lf 3539325) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341807) (lf 999920078253801626) (lf 2039929)))) (node (node (node (node (lf 1204359) (lf 1040443) (lf 1204359) (lf 1204359)) (node (lf 783718705347707014) (lf 12080685108) (lf 783718705347707014) (lf 783718705347707014)) (lf 11806208974138999439392) (lf 123709890977997)) (node (node (lf 1234000593027235859) (lf 3211535) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 1035941177416278150) (lf 9445746397716005191888)) (node (node (lf 101715094462601) (lf 3309887) (lf 101715094462601) (lf 101715094462601)) (node (lf 103916265447589) (lf 105565196386356) (lf 103916265447589) (lf 103916265447589)) (lf 6376005711) (lf 136904835670185)) (node (node (lf 106113677893785) (lf 3391845) (lf 106113677893785) (lf 106113677893785)) (node (lf 855787295844221098) (lf 136353804124246) (lf 855787295844221098) (lf 855787295844221098)) (lf 122610110881991) (lf 140203907735727))) (node (node (node (lf 319495) (lf 140203773386943) (lf 319495) (lf 319495)) (node (lf 101716705222823) (lf 15301910628) (lf 101716705222823) (lf 101716705222823)) (lf 141300197630113) (lf 53332690001951)) (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 14630920282) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 195720318328868)) (node (node (lf 32437539397651) (lf 3162439) (lf 32437539397651) (lf 32437539397651)) (node (lf 3825639465) (lf 117660227125306) (lf 3825639465) (lf 3825639465)) (lf 8781650092566125297862) (lf 129207851638955)) (node (node (lf 12013854883) (lf 3211631) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311901) (lf 15033401440) (lf 68723839311901) (lf 68723839311901)) (lf 136903762043081) (lf 62129722499121))) (node (node (node (lf 630829) (lf 1157564758855909600) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 10200743943) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505183301) (lf 140202833862863)) (node (node (lf 7822230220957683957892) (lf 3211559) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106114751783085) (lf 92369177608216) (lf 106114751783085) (lf 106114751783085)) (lf 8560262138234951729288) (lf 196819964190790)) (node (node (lf 6241394717) (lf 3244369) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 126456722931776) (lf 66524816023593) (lf 66524816023593)) (lf 123709085556937) (lf 13429788191944442740780)) (node (node (lf 88253503491431971867082756) (lf 3473785) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 851282596235411612) (lf 17047568510) (lf 851282596235411612) (lf 851282596235411612)) (lf 9150562459341049888920) (lf 132507057660081))) (node (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 1585320401457250336)) (node (node (lf 117657878806662) (lf 3391797) (lf 117657878806662) (lf 117657878806662)) (node (lf 12550824099) (lf 98967321215016) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (node (lf 1116994424494424216) (lf 117661971955796) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 121510599237829) (lf 62129856897071)) (node (node (lf 8412526040113757855876) (lf 3473791) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96114251527134608856825886) (lf 53332555817045) (lf 25233924152)))) (node (node (node (node (lf 1089541) (lf 8389500989) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 12885991488) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 123709890928845)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 12080783412) (lf 3288719399) (lf 3288719399)) (lf 44535120453701) (lf 9445746397715736690848)) (node (node (lf 119307817394325) (lf 3440961) (lf 119307817394325) (lf 119307817394325)) (node (lf 846777897163571348) (lf 119858847760436) (lf 846777897163571348) (lf 846777897163571348)) (lf 7449862223) (lf 9150634525732254580904)) (node (node (lf 864779649611399312) (lf 3539301) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 855786745484361882) (lf 125358956118106) (lf 855786745484361882) (lf 855786745484361882)) (lf 999917878962077846) (lf 140203773485263))) (node (node (node (lf 1368199) (lf 1153061708313116862) (lf 1368199) (lf 1368199)) (node (lf 97318121808009) (lf 1917061) (lf 97318121808009) (lf 97318121808009)) (lf 9445602264933595480224) (lf 69825364451415)) (node (node (lf 99516071190675) (lf 3178785) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 15302008932) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 130307497681093)) (node (node (lf 10404369013426501156891) (lf 3375433) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4362543129) (lf 126456320278586) (lf 4362543129) (lf 4362543129)) (lf 62128917192783) (lf 1062978719843958954)) (node (node (lf 8338730055520019054755) (lf 3375473) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 95509714830349899919622172) (lf 131956697071716) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 136904298930389) (lf 1657386792527724592))) (node (node (node (lf 1679505) (lf 1157561459784024256) (lf 1679505) (lf 1679505)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 97926681079912863791333380) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3375401) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607919) (lf 109961363914776) (lf 132504104607919) (lf 132504104607919)) (lf 1486230763086635074) (lf 1612349146650951718)) (node (node (lf 10805813403) (lf 3424597) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 12885917760) (lf 106115288703129) (lf 106115288703129)) (lf 8265082710607389065360) (lf 130307900350669)) (node (node (lf 125905424130211) (lf 3195259) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356244527) (lf 16644014200) (lf 35738356244527) (lf 35738356244527)) (lf 6376104027) (lf 9445818464107210014928))) (node (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (lf 56630687899719) (lf 123710025179345)) (node (node (lf 18143619751945) (lf 3522869) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538930286629) (lf 116559507521576) (lf 33538930286629) (lf 33538930286629)) (lf 13758980293) (lf 136904835915977)) (node (node (lf 6375596055) (lf 3211615) (lf 6375596055) (lf 6375596055)) (node (lf 4228341803) (lf 126458065109076) (lf 4228341803) (lf 4228341803)) (lf 120960776315076) (lf 69826438291503)) (node (node (lf 56627600613411) (lf 1105925) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 51133398294605) (lf 141303956054201)))) (node (node (node (node (lf 565253) (lf 2089087) (lf 565253) (lf 565253)) (node (lf 26940786647049) (lf 14228168788) (lf 26940786647049) (lf 26940786647049)) (lf 106115691323553) (lf 1008927826794610844)) (node (node (lf 1220629) (lf 3195157) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 12886089792) (lf 7449468967) (lf 7449468967)) (lf 1477224663142154308) (lf 15369789603)) (node (node (lf 101715631349897) (lf 3547567) (lf 101715631349897) (lf 101715631349897)) (node (lf 4228177943) (lf 15704948788) (lf 4228177943) (lf 4228177943)) (lf 14966989007) (lf 131407546245323)) (node (node (lf 1335331) (lf 3457383) (lf 1335331) (lf 1335331)) (node (lf 68723839311931) (lf 136354072559706) (lf 68723839311931) (lf 68723839311931)) (lf 122060220711062) (lf 8855513644349823500462))) (node (node (node (lf 79790579942186610048679940) (lf 141304358969537) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 16644087928) (lf 128104447385737) (lf 128104447385737)) (lf 1450199766641705027) (lf 105784551419033653416149022)) (node (node (lf 117110136283283) (lf 3359011) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 1917073) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 120409073868947) (lf 3490121) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639513) (lf 12483264570) (lf 8120639513) (lf 8120639513)) (lf 101553310987325458780586000) (lf 62129722662989)) (node (node (lf 55528088969251) (lf 3482023) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557187741) (lf 15705358438) (lf 106115557187741) (lf 106115557187741)) (lf 136903762026649) (lf 141303419363561))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (node (lf 129205167038635) (lf 12885426183) (lf 129205167038635) (lf 129205167038635)) (lf 125908377215173) (lf 1843297)) (node (node (lf 2080563219) (lf 3506473) (lf 2080563219) (lf 2080563219)) (node (lf 132504104607913) (lf 123155503644696) (lf 132504104607913) (lf 132504104607913)) (lf 129207314784459) (lf 1071984270166999238)) (node (node (lf 10805813397) (lf 3359063) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 119860189937736) (lf 136901614280857) (lf 136901614280857)) (lf 8855446076609772716176) (lf 1080994218402152652)) (node (node (lf 99517413531813) (lf 3416479) (lf 99517413531813) (lf 99517413531813)) (lf 4362592287) (lf 121510733373595) (lf 9445818464106941382832))) (node (node (node (lf 663569) (lf 3326217) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 98530627489893313900199942) (lf 123710025113761)) (node (node (lf 10330428900450345598984) (lf 3473719) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1387141674337476628) (lf 125355600674856) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832771277) (lf 132506789388489)) (node (node (lf 53328528793625) (lf 3375457) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559963) (lf 14228095060) (lf 105016045559963) (lf 105016045559963)) (lf 120960574849172) (lf 132507192090855)) (node (node (lf 56628003266595) (lf 1187845) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 53332555767837) (lf 140754200232120))))))
set_option maxRecDepth 524288 in
private def p1846902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x40445488ab10d621b44778955131e260c1808569141a28742d28c6d0c4219ac2f6857b017e005417587e50d3e35bc5164d239aa615b2688c95513be260264fccfb12aa256c435887111ea327c49c88d9003e007400c8d2b04461294504853d1a4523763fd859b08da007c00c88dd127a128450c8d2d1a2135f629e84a49af718843374d79827e0e5a6bbc75b00c9238643988e091b7273446d4d75803e007400d832b06760cc419b8a09141a28546508d450ffa16942d78705143a28645168d73999231d26b8c631104d35be00f801d0d6135b622f86c09ad71d6c3f04d6997da23c26b3c76b0d9d359623b86d29ac71dac3684d619a7e23626afc6571abb1e6c4184d5b89121b7a6acc01d0036006408083051aaf350c4544d55856201d26a9c9570ce2354643689829a9f1bc43fd4d4d88da1b3a6a5cd43122935264578d4790e227443f64907920e0eda688c01d00321c3c6884d4586b21ffa6a1c9df11dd327e00e801b193d34ae00f80191a56129429e8a389a8319142cc4933803a006c49987fe9a5b16bc6964d3f93be263a69ec3211802235a69dc9d11a7326244574d379a5e1faa69ac7090ff534ce47c89eb122534b63fd8c811a5934c643689ca9a5f272c4e689169a571bc43858d2b146134b6518870f1a5707f45044d298e1e32f2693c2e9072122ce4ec88b29a4b1cf43574d238e1628e2690c2df0871347e3c6854d0fb934764e78d1b988e1b4268cc46100c9345e43788dc9a2b1944689c4e10bd534461118a089a1f17f42b64d0d8df2342e1b187fc9a131e1c4194d07939234164ef89dc9a0716ac680c84b0ff533fe2d2880099fb16943ff4cef8b5633ba67dc01f003615a2676c8f910ea33b267cc3590ff933de2d787fa99eb30044764cf387e62fda678c5a119df19342cc49fd803a00644fe822299db235c1114ceb99122862674c32119cf327447c4ce585be10ea670c9ff13ee3384671c65700e933864ff89f70b3e122c03a4cdf990e0bf266ec4a11431336e30685e491ef21cc47b4cd986c60b7c1284cd78b56321266ac95519a721ac668c9c90fd9333e3f789c913be23bc1804ccd90e2256a665c46d0b3533262b48cc7932626fc4ac4ca1907e3282662c95b1987262447a4cc1927232fe4ef8954997b0d744004cbb8d6232e662088f2996f141c30d4cb58b4216643268645148a203451249e993d627a2659c6cf196331dc4e34caf803e00743588cad989e1fba655c9cb195327344dd4ca78ca6167a652c93d137e273a651c83d194329144038a4091a327144684c9f92661ff264ec8751937271c3f74c99803a006c1804c97891232224fecc9711b927d622f84d292670d641808a0c90c71bac3fd400193fa007c00c800113ea01a4448886312661fc424189d1094224fe438893e992f21bc4e787ee992b16ec3fd4c9388fa161c28b86ce99230d6442487fc991f12243714c8d9122322e4e289328c6b18d423e85869913168c2cd4c878fde313662688ee9907007c00c8c82990b211c3fd4c83894214342524c81891216bc2cd4c7f874a0bf263ec32f03fa0c0463dc6d318f323b463bc9eb133131d622886b098e720f42e287fe98e31d0c3a2805098df0f140324c6d8b4a1662635c6c50d8614143ae806498d31b14361850508c5317e2958c5e98cf1e74295807498cb099c39c4c6384121be43714c618efe1ce262fc2b500e9317641d883098b71a8c00a4c1198222ea262cc4fb0bd1315e19682c703fa072c62ac6d1044226644f588d698a70e0c2f24c5184ae0e4a627c98f189b277c4e44c4b81c603845f94c4991fe311e4df899e985f027c2b34c11975e30bc6088265156629d44048b9509c201d2622c13f0bc9310e4e786ad188321bc4c94c3f81ba0c8a61ec4510ac930ee0fe83209873037461bc0ad186b16242b38c25984a257a617cc19185e3044132825f156629d45158baf10122e5409f813d185a303c60480650bc630ce2838730985f30bc2f58c168e4b1c943f24c2f982209946178c1698630e1c3f24c2f956629d460c8c2d8caa01d2615c86b11de0bfa614c6a10fc9309e0538566983f11dc2288c1f0aca309643a895298471b1c360870503cd308643a8c1f92be161a602c009039a3012608cc191842304460f87e3072e2acc53a83f700ea2ebc4048b950caa17aa610cc11183e1f8c1cb8ab314ea304c5d883f700ea138460b4c1f94ea2acc6098bb1181e1ce46088a2b175e20245ca84e100ea0fdc1cb8c1b85de0bc400a4c11956629d45158c1b02b6305c09f8c09182230763998739052213ec0324c1b983604fc60b4c1b945629d460d82ef002930465d788071821306e5158a7518122acc1c78c1b0e661ce427d8015182e04f4270806500ea0a3c15881b698372acc53a82b500ea1e5c60ccc131761305e5ca8c1590122eba609c807175d30465d88c0f8f321e5c03a488f911e3036028885f90be220a605c85b014e216642c800898131a9400a4c0780123016028885913aa2202601c9c7180327ac47c4bff911a27544a54bfd93321b3a5fdc4e117f319542f14bf785d20eec1c84bf5891216525f9c20104062fc6004806910ba27644474bef911e01a25f6c86d13c12fae062857c97d30ce43f64be7818a0c625f2cbe117c60cf419c81e315e52f8e195831517c30ccc19c8b0e97bf024c5eec1590281) (ReplayFast.packedGroup 6 0x187261ac06d1cf230d432e4e7980ae014c30f86490c3939de0a5866a9ceb08043684e7388ee39c629e858712be21d44bf86689cdf256c438ce1f10e22702736c96713122402735c69d157d39a608e81130139399e00986a69b2f365c4aa4e65810e02040368a4d00ae280c24984690999398e6048abe98b729345018c5a986b19cc61a4e5f9c922a3a723c33f0fd930d65538aab1c8e2b1461a86210bda397c5478e61867e39143f64e5f8106020409481230656027c7254e5986a206243f6866b1aa335444e54e4780ae014c72386750c3d391e72387fe9cab201c5644e47986a2aac55386210bda020c040832b1caa19d472c8a971c8e2a3c0918367013e2a4c3fd8aa71556397c55b81cb1b9b0c046e688f49cbf1c0c3758aa3157611dc51cca390acd391e7238e5986560d7c1ae8359151e2a4c54f80dd0b12257c4b2887510de235c4a9899f0ff63964551803d1cba30f455b4e5d8dd61bf455d8ac303fa396e16382249cb3021c04086f7157607f42b286d30882395e23684ca9cab015c029861e9ca703740c48589186f257c43a897f0cd530d602b80530c3e034c5538aab0c4217b404180811ca62a5c61b8ac50b1230d44af809f015a21d454789c71ca930de55385ed0c4219d47298a9701a62aac72b8c37151d395e0698aab0106020452680ef0026024404b809902560cac1b3836515262a7c72b890110e2259c2c44e5780d60154192832303fa0f4c1f083d515762b3454d8833072e1e441354e53810602045268e531cae2b14076835f0255395e0698aab01060204526858912be21d44e380ed1cab38740954e5381a62aac04f8c349ca328c44e34e459c8a271a727c87512be39363108e489c9733542b34e4981ba16226a3cd4712cd390643a80d31c81391e61c8a969c8b0374721c8751c83257c2c44e3f81ba02b42c48e359c6a0bfa71ec2c70f6538ee2f686949c73192434a4e3783561f9271aca3111d938ce3108e318ed220c2717c35d0ff938b60bf866e9c57366c3574e29989e1aba713c4e50bd5389635387e490e721cc48e4e2389ca17a25f6cbed1321388629e87b09c3f14f43db4e1d86561fb270dc44f0d593866222846f0941385e10d80fc9c2b0374709c3d5064538460fe86d29c1f17f45594c0398060c8a706c2eb05da0052705c8f913d6229a704c399062932a665488aa9c0f162c24c80fc9c0b060c05480fa919f0024467885d93b22172701c7690f5a35ec41c4e01830e223e44780689bff03742c54dfd84f209cc2074dfb81ba0c926fccca1093d37de23b853d1beb1ec44db8bfd93d62ff26f9c18107be10326f8c35d04a537be05685689bdb06243374deb8736102a6f4c76903e21b426f3c3451bcb0e6c17e4de383721cec3574881910201426f0c6210d29377e0e58c749bbb194c5554dd58c42189c6ea4ddb87e610da6ecc0ad0acd375e22886ac9bab178c557485b99921ab242cc85b10b1374e23b85869ba31fa40568dcd13a1373e4f28dcd999a159a6e5c0ad05fd37262288dc78d5a331c2b24dc599721aba4a1c9d512850f2e27b846887930f2c02f83c89ad7154c6b54dc3813203a26e0c50109fa1b026dfc78b1b7b08343704d838916360a6ddc50308c536e628184689b6f1e2c3ef4db58d361b126d9c347007a04026d8cb930b4a2e026d7c599095e167a6d6c5270a361f7a6d5c78d0a961f7a6d4c361032a04a26d3c5c30d2d369624386de9b4732bc4774da18b7a2faa6cfc6f30dc136761a287ec9b37313c3f44d9985521f5a6cbc86b130219aa6cac86b13922fa26c9c1d51b23081c1274d8f8ad225544358d8d93921fa26c5c9ed1b1334c43f4493d937e24f26c3c4a1127a21bc6c2c9cf0fd1360e3c486de9b030ba46144d7f8c4619aa6bac46d0dcd354e65f89c89a570d7c3ff4d2186be1ff2670c32b0ffd33763c08c5c996b21ac4778c7e995f277c46c4c2599720c1251ec9cd12c528e66128586946327ac4af4a2d851a0c62514c2c7044d288663b898c80030374000490d912626c44864a0988ee1b3a46ec69d0fc9000646e8a3d067e237451e87ed01a6237451e801b0032274443888af020205b43f68a2119c2285400f801d003600644e489cf13a221ac437887111de255449e88af060215a40808a0d143a32d45148d21148a2824518800119ba210c51c4a099a5632bc5048a2d06aa078c6968a1110162902690c9f7002e203c4068a11144a28d417487e5181233ae05f813f013933863f6801f003600644e489d110d621c44aa88af0ad2040450e8189196a28a2641c01d0036333a50cc575063527f61aa8d208003288449e817b1462337451c8c9714320004504835505be10e41fa8ce0800324f464189fd03f2000266ecd5319ba33aa672c35519c925d64ea89749aa7007c00c8d7c99bb007c00c846d09123372687c01f0036343a696c2e907760c52695c1fd13f933be1aa82df0861225e4be886980d221a444b48dd81ba2372651c53d0cdd32864cc89eb126d327e3f1873291bb034c5108d7511b924ce09f85ea91bb237451485ab19de29144068d4114492376650801f0036006446e85a50b5e287450c856912aa21ac45481010312327c50a48dd9942006c00c8ca30202062450a893311ba23ca651c8ad11bb21bc46e4ca1994228546958ca3145134ae4fb801f003a006c00c80170312)) (q (ReplayFast.packedGroup 6 0x4fc55b85eb0e7a1cbc40e8399072921d65268a03195d21ae5268a03195e18741f98a9f10560f4c392886b18ba2b1419c87ed153e0ce402980570c3e2afc4e3887511f21f8c3928a4d00aa014c5018c09027e17ac397839507a202fc727809c90d71f8c02980570c3e2acc5648a9f0e4a17b4526805514062b0c42b8abf18121a7409f8ab70bd61cf4397839507320f4440e8ecf13ba2a3c4358337031224542054edd827e389a75bc4cb154532be60d87e48c3b1c94657861c9d571e0441c4c5b88da3842436c86d013e23c417f4c3590122b2230ec61d0e4a01ac02a8053107236541c7839118b6050c0098c350fc9316e09f8c5b0fc93976683881c9c9f034c1914d95949a280c60d461d949a280c60d872500da015c02a80530c3a0f4442188451cba186a30ecd9510821c94036805700a620e47558e4f0c393aae76e8ac89cbf1cf43564d958e4a01b402b80530c36365441d8e5d9072393e3f28c5b027e17ac1cb872d09c9316e036806b149a280c62d8c090f3d36561dd88570e4a32be7658838986b1cac13547259c9e30d46ca8ac50e4a2b0c7608eab155618842f6806d1cba19d44168829156619642ed85dd153e32bc75b897f10ea257c72f8ecf810602041af85bf1d753ade04180810cd219ac29e818915462a3c2dd835f1d7532be54f8ac9010e020c040805500a62a5c1e883ab065a32bc76789db13ba278443a886b10da257c4c088f10cd219ac17f853d0312027c5518a8f0b761344091846d01a6163272eceab1556393c54f8d95158a30d431085ed1cba3adc3fd4e5d8bda188461a8eab15562b246ca8ac51d82393c54f8725158601ac5268055140632bc54b8e5d07320e7c54d82e91dc221ac4c78809155e17743f28395036a09ac34e8c09156e02fc39e831b1dcf06e43574ee58e7a2ada770ce4f153e3654562872515863aac5558c350c4217b44b089811dc22acc2db8d2b1cbd3b86334866b0a7a06245518a8f0b7634aa72eccaf152e3b845498335058e3b944ee886b122a26e420483d310661da472e87b29dcb207472ec73d1cba2ada657c3ab065a3b8454982c7195e0bf447688ef10ea21ac4af88d9122a08842048ee3863e1622770c7050df21c3c55b8abb15461cf423b881d1842276a657c1cb195e2adc55186eb15763b7e0fe84770b0e3b264b2886f90de267c3694caf8dee1c0c55d8ab703fa1cf40e5881d044232bc4ee4e5d9d6e1fec3ff8d2b0e061c141958a8f15462a4c724803d12d2238472e4eb78b7e16dc5478e531565393e7608ac91daa3aac5558ec11b2a2b1441f872515860214041805500a610e421b832b06b20d8c1b28399079e2a5c5498a8f106603743b48e4f13b627744f0887510d621b447c89b911e20c9417e81fd0372072c10c8abb156e1ecc375869b0e761b0a727c3990e4a2b0c56485ed103a202439d873d157e2abc55b869d0bb61f941c087369b2b3aac5558d95151e391c72789c69b2b3adc6ca8a9f0e4a2b0c61a86210bda020c04080c506ae04ac33985bd1d913ade75b8ac9186a3b763068ed990122aba75bc5ed152e39fc4e3887512be1c94561862115663a545518eab155630d43108087010602042c485871c92034c2368a8f0b7a3adc0914ed181a616226caced11b2a2772768cec10bda2b244058a9b0e4a2b0c61a86210106020402a8a0310122afc55786490bb617745598e951cb22a8c54785bd1da220741cc83ab152e0314174812b0afa0c6c1ca835b08be069c0f44ed18b7a021c040805514061cec39e8ab70d3a117c39b857d0d8e134c13380c50e0e079a392cac91d823aac5558c350c4217b4036806b149a015450187250cea20b4414883b10862acc32c8ac5153e176c2ee8e59151e0ce43f689c7139221d4435895f13ba3b44062880b15360ba41cb87e5036a09ac604858901a60272768cac9153e01540298a9707a20eac767c81d10161cec55f8a9b0e621f8c1c847258bda3aac5558ec11d9e2a7c5648087010a3b645628ecb0fba1fa44e4886b13ba3b441cc83ab073e202454b8a9b157e2abc17485dd0e4a0e5276ccecb1db13b6e518897e9db3021c04287df0de21c2c3848abb15262a8c0fe833508ee20cc36983d31daf267c43788ff06413b3e5648ecf1dab0fcc769c80b15353b3e5648085010610e421b832b07323b444ed8ecf10ea2b1447c836306ca20cc5498a8f0f0e037455d81fd06493b4604380851d9a2072767c32b19a53b3639d87dd1d971e0455f4ec995663a545514cd399a62772763cc7713b53b164f589b69d871e8c3984eab9d563b065648ebf900e2b3275ec08301020cac199833f152e2a3c2d38ebb818a04aa75ccd0513013ade2ba84ca9d6b0f4c1904c658d4a3192759c3d310653a9e04f8ea690e321c44c34eb18ed220ca757c0bf06353ab61b883189d57014c02b864d0ca6186a754c36b018a0dc2753c4410af93a9673387e49d47072c3574ea18b6634aa74fcc2f01393a7643a89c70fd13a6e1f088269d331cec3564e978d9e31dc4a94c8d991a01a274ace871d2735443f44e9189121bdc2d784d09d1f16bc4004e8d815a0c02745c70f15263a260fe86d09d0f14f433448fd939a23f2742c9ed1d0727344ce4e8183960bf465c8c749cff0ccc3f64e7d815a392a73dc6a10e6115ae04f856a9cf30d443f64c35986a015c029861f0c8a) (ReplayFast.packedGroup 6 0x20cc41a852d00e93ed67d288389f6718b42c44e439c86271a7d8cd0513713ebe22e86c09f5b0e5c1c7815b18393eae195833316260eec2184d7795ee082c5bb87f1139e26fc4cf81f11aee358c5c04d7795ee082c5bb87f1139627344c189cf137e267c0f88d771aca2dba7d4c069111a21da6bbc2b3056220e43268b730ca62dc43108e870be62dfa3b0c75d1aed1d7e3af80630ec13e9e5348aa71f4b303c5bc4fa380d22234472492f93aa24ba7d0c4770fd239442c64f9f891a147429587da847708f411d84d29f3b18ac3378f9b8a1a161a7ccc7eb196332c43694f9786320c540b280ca9f2b2ce41cf8b5098d331a47c9c0270d893e4628085569f1f0cd47c6c3d506413e2e3858e2e9f1320445cd4f87892e19a27c2c1d70d853b2e0fe8eca9aab00dc6aa4f838f1e3e061fb88329b8f371c2288b669eff0b543c787de9efb00dc158820e9ef7008c013857c9ef316bc69a4f778dfa1b227bac95b0ac93dce1978f6e9ee316942bd4f6f83963d9c7514f6d950601d27b5c78116f13da66b08222911b27544464f6799720bf27b2c47714413d8e5cf85bb16bd28863678a210d593d8601180270afd3d7e19c83229ebb20e441883f310ad26b64ea89ac9eab071c1d382fc9d3b3a744af4f4b8aca331c3584f238712050276bc1fd065e3b2e76b86d49d6f114424f8cc10ac938363a086ae995f18b474d4c098ed63a6a4fac83b0ff525564aa8ac30e4a2b244038acd1d9631724aacf5515761c9403589550ed21dac7068f5c93270b1c3db49558c3a3d5455d8955154611dc60449558c3a3d5455d8ac912aa264c2c189f51e462adc39e8c09195e1104356898d13d626647454c099eaa2aec367899b13be27746044caf810e020423684771d6d30265648c35140629344058a9b181232ba4c9cf55157625542dd8aa30c3a11dc61a860d156614f42df8a8f0e4a01ac2f689931e961b3c3b4876b1c1b38345664f4b88ee3d7a4c9c999133e27ac4df897f126e2594251858b01ea19c24aacac90c3a3d5455d8725010e020c02980570bda2a9c30f8f4b0d2e17142e08a8f154611dc4aa8ac313263d7e3678f5d8ed21dac4188acc9327267c4df89651bfd255655d847712aa2adc04380850dfa1f843a88abe92ab021c04284510aca254c4aa895913d6277c4df89991272264c36784a11dd61da401e8ac315261c2c3ef4991939a11044c886ac9eab2b2455f872500d6201c56687911ea93836706883893eb16ec4fa4957939a255a7adc38d0fc93d6666386ac9e9b2fb43574ecf939a2642455c9cd115539560e58c7c8c3b395430e8ac51556014c02b85a50b56187a72acac91caa36547694e63907e1ffa72acc350c3a2b145648725155616647a68e551406293476780e71cc53d5e4248d4e9d9f1664042808100d601545018a4d00da015c07480910afa3afc2cc8097002616543f28ed50bd61a74350872908ca07b410a88310956093441f83691001395661a8f4d0c3a2b143928aab0b3201ac526806d00ae3b3c0748dc3012e395456687e51daa17ac3948f55907220c4706c83f1c193d4e4248d449ea3102c69983229e9f1cbc2f54f4d8e4a18745628ac9010e020c02980570c3e1a5c7a5c83d1d7d24ee4e6893a8c3b18745554f498b462fd230ec61d1d813d1e47e83229207247c4814f45867232cc3f64ebd8d3a1b0230ec61d15863b2c75e4ed5812e389a75ec72515923c5c4184e0d90d60fe230ecc351c1a18345598ebd0b462a8c29e8ac90b4e2a3c2f687e9139627344c1867103122a7c7608ed50c3a3b4a7a1c72f07293d0639783969e7f1dac79ecabb1e771a8455f461d8e4a187441a4f3983c6092279bc09b02813296652849e9c1b2a9c75e805300ae2b2430f85a90b5a2a8c7068a8e9e671e444184e0d8bda1fa44e48abf13be263c7758ab70d3a37447064eeb8e7a375a75ecac90e4a3ccc75e8abb0fd2271c4f588f9157e1a8477583331c1b383454b4f3588a215b2775cabf01a63bac75f4e0d9406293470687e49dd71e447754ebd9e66034c56487250b2a201c5668ebd0fd6271c79a89eb0ed223e4775ceeb10713af639280870106014c02b8ebd0672187c54f88450d2d3cd62368cb29e671c942cc4f319ace2aea797c09707213cb677588349e570f4c2064e639cc61f92794c53d031219c2793c1cb06013c9662389649e47021c0408a4d00da124c2684f219e1e246248ec91d123e262c3354f1f95261c3c2684f1d87c20c8a78dc2e911b93c6637586e09e2f21ac76949f58e0627d278acd470b0d3c4e0d486c693eb021c04089f49e231ed4787c9bf13793c3623b8f0b8a7a127a784c2e90fc93c1e035806d0d3a1a6c3cf4f0588823c0e3f48d530ac93c063118e729dff0bb43f24cc38d36078c37786c492b7256c66182fe9dfb114466accd50ac93bee06e83371c920f8473683229df30c8c6258320912322440344ef788ee162a77ac4771bfd3bce65987e89a0f341c3f44c35986a2aba669ccd31d0d3bc63fc843892c7260c4e689631c913bbe23b8eed8b0e25944df899f0d9d3bae1e983229dd327ac4af8ee18c46392276cc34b0fd935461e9898699a735443f84c9d92be0ce464e498799ce0c8a43ac989130d21ae5648ed9159218741f98a9f10d620f44208ac515860ce443a8cd318131f8c39285ed149a280c55f8c090d3a))) (q (q (ReplayFast.packedGroup 6 0x20e43108e950cde17cc0bd8b71185a0b4c7d58d771f4d3ed67018b7d01d62d6c5b98a69154e404c7da5015829619c2809c6210ca63a54808c5f316e1267623b89cd1339403e34587e0a01b1f6428087de933b2674367500381ba0cc41928e6d0b193ffe68289609c07380c7ee4fa58b661ffa701ce031f493fe60c984369fdf19142ca485d90ba0022726ce4d10693e965348aa71f493f5e069846d0b393e9e7fc82b69a3b34743f540eb81d60cac1b18b7d0fd6271c4f5895f06c22b647eb8fdd1f4e3fba7fbc2c910bf014442f88e69fdf393441c4fe796f6210c7ee4c9f993e0e3a7e8c05108aa2214495c9c512553f26028888313b2239c1648fbb85320a5c1904fb78ed21eca797c399071d24a64ec892893bb110435640eb81d627741698a69154e3f6c7db8b8093bb3f5c4ee8ad901ba03ac219843907320eec0bd8b1306623ee45be87ef1392271c4e889df13d6262447788f9115e0bf41928f2f03723f427dcc70f0ff927760758fd713ba0ae416f82d316f6306c7dd8fc91fce2ddc37d8fb89fdb0bc43f24fe796fa2dcc3f489c713d6257c4e789bf133e26f45528a1d14ce3f9c5c08d631ace11f423d8c4b1ffd3f9e5528a1d14ce20cc41a87690c421ed436886cf0a6e11ec62585889f7703ac60d80451fae29a45538a1f01a63edc5c08fff0b8606540958fbb0869306e38788038b8e200a4eec04501d63f5c1ff8373154a299c219839907762c4c4c78b7d06661fa44e489cf138e277c4df89eb11de267c47c82fd0372094c12486fb0e1a07c45bb8b7b064a358c19080e31fed263e387900a921f024c0ac80ce9217069c0f643ef808a0482075cfdd1fae03ac4c789dd16ea0b4c16c84291c062df42c187e913a2262445789c713d6257c47c89cf137e267c4de89c913be23bc7f18b1306660b7c5bd842f05720ffc1b98aa5143a299c40f884516fe2dcc7f38ad90b9a03741928323053a306c797818502fe0fbc485890f13b225ec441889518e201a43d985110f6d306e0f8881f1fde1c1c1b98a69154a299c50f824f03ae400c5bb86e10f22306c7f65003a0061ed4367853108da1342801cff50d9a05e42c64fe796261c1c5348a1f008a048404f83010372093c7f39001835e06b41c74fef8fc61a7434f8fed84d60e3a4eec98f05be2dec16982b91c062df43f489dd1fb93f9e60d8fe700293f8602285c702513f4e6b18fcf863e209a4eec9cf137e26f45348aa716fe1cf43d98769107230b47e7498f9fae263c3838fe3162627741cc842b1fa527764c78fe316261c1c7eb8aa5143a2a9c50f843102f6380c5be83330fd227244e389d113be27ac4c488ef11f222bc797825304a206e40f081f105fa0c04192815101ba038456c80b3031e228403289c509ce221402883b116fd263e7eb8b7513ba263c1cc83bb08562c4c7e9cb7f1fa62df47d587e91392271c4ef89eb11de23e417e8fe1037207c41298325008a037456c4fd3907e3f624c7cb7513ba3f5c218817b1c062df43f489d1131222bc79782530372263c7ee4fb994d22a9c03a848716f21a843c986de931f27244ef898f10863fbc5bd4e03907e3f724eecfd7092a2a9450e8aa7143e1bec387870d16ee2df45bd87e91392271c4ef89eb131e2774477895f1c060e641dd83bf08560ef45898b7f1f56019439e82ff05fa139c356881d039a054c0288887110a26c44e288a312561154002847b1bfe02ca701cfd70e1e2df43f489d1131222bc3868b7b0df62ddc24a843102f63cbc7018fed1701380e218817b108a2dfc7018b729e5f00ec0228ad901ba0cfc07f4e039392277c4c7873d0d5e06e435689cb139a260c4e789bf133e26f45348aa5143a2a9c1248fd303e21da470186d310721edc23d86210a7619ac22a86030be624ac5b889c5185a22141558051071e07341748b1281d73f5c2c18a6901d610a479740eba0063f8c589870701a63f5c2c18a6901d62df419987eb138e27ac47c832503e2400412840eb94d2160c40085c701d60bc47dc5003a00610a45348fd70b063cba801d0031fb93eee0488fbaa017171c400500985020e3a801cb752006034c41f884316fa2dec5bf873d0fd227244e389df13d6263c47c86af0372092c12981f1008a2b6419f8324a00f1e4441c50039fae160c8018429200d3fb65be876b0fd23fb47e9500794d23cbe79780eea00b1da441c50038e1e2df43868b7b01a63f5c2c18a6916fe1cf43f489c9138e277c4f5898f11f21abc0dc8d2d16260ccc19281f10492400602280ec9fff2df45b9862d1ffb390c3f44ffb83e20c927fcc26516f13fde3688ff58eda1dbc486c069121a0fba7f9c70f0b5e200a7f8c54117ff2ffc0344fef8d5e3fb639e8b7e9fd7099c1c74fe985d20e3a7f3c09307213f961cc81b905f93f861cc84291fc13f8e0f18d2c9faf3f5c7ee4fe185fa3f7e0dc824a9fbb2e047edc80716fd3cbe1788f2e9fb3201c5c04fa59f4a20ca7ebcb6f1fae2dfa7e9c9c9139e277c4df898f137a267c35787b30da206e47e94fd794d22a9c4048b7916e2303c7eac65310713f4e15c8fd183e209227e7c80916e13f3645380fe9f8b11b47e24fcb82ae06627e4c045032a170c0944fc788823f1629884ca9f871c143fe4ec58f62266676289989f831c3c7474fbf8e1e200a7dec70f10013eee1dd83bf019d3ee646e8b789f6f) (ReplayFast.packedGroup 6 0x280c4a2492594022492019c021006500a64fc80289223005c488490b804a242a025c0210095011e010804680930084024404180f2010201fc079007d010e03c8042808300ac020403f805600fa021c02b008501d64fd80748023004403a400f801e01d200aca81002927de536801493d729a400a49df94c200524ecca870029275e53a801493ab2a0c00a49c5951600524d8ca7d0029269e53280149313296400a497b94a200524b7ca79002925b653b801492d7295400a496794ba00524a4ca71002925165268014924b292c00a406f80de005201cc039002900de01b8014806700cc00a402980520052488c9f7002901c60388014806b00d400a405192220142004c911001123ae48888ea9197244446548d59222235243fc91110fd01a64bd8068910f26c444348679362219a432c9b110c921f64d8887c90c3271443048c7938a231a450c9c5114121ee4e2887a90272764409492393b2269a490c9d912dd247e4ec8944918b2764462489f93b2227a466c9d5119910fe4ef843e920b277c4b648c193be241244ac9eb1129224e4f58892911727ac44548bf93d625aa0d1c91f0345023e48f808e9163247c45848999312226244dc98912cd204e4eb88128a33252428c443f924610fa44cc925087d2256490843e834723040d14893917e068a047c89b011d222e44c808e80d322540344887912601a2028c88b00a12216442805090cf221c028400990ce0022432c8650011218643080089af70cfc6bd4ff58ed63fd2625c02d18952fce0178bf29f3f00e47cf4ea581363a92446c69d111938161a18e0498370d9c60d50238e0a342a7f0c3671fc136fe3518dbe99070ccc6414c678072319a072c02d01c931863508c60859701f4165418b80f6062a0c6c07b031902ce00d80b2859301f416441cf803a073a0e8c01d03a10816017820488ff00c423f44838062120a240c0310901115e00f845688ab007c22a453f80fe14fa631c6a318c5010600c8040807f006401f454380fe150a2a0c07f0a81010e00c80428163006c05850218e063a3a485c2811215407e1ac8d2c9fc70d547f14f91810e3e426ddc0271b7536e60138db89b8700d46e1455d810e1572249c0390925123601c848c892300e4248448f8072123a233c02708cd012e019804a8abf021c2af4557810e155a2adc0870ab5156604385588193008c06440cd80460332065c0230195033e01180ce85c7021417142e1810a0b82173c08505cd065e0418196833b020c0ce40478066011a024c03300910666041819898bf00e462f40e9806a03a2076c03501d9084e01b8212841f00dc10740ef806a03ba231c02708c5034601180d085cb021417241ef804a07ba0cdc0830335084601b8210842b00dc10a4469804e11a2232c02708c911ae013846a83db00940f641e9804a07a20f5c02503d5079e01281e69f97020c7e5490f8046243a80ec4f709c90f2e01383caa0331c144004ffb83aa077c1354fe78d3a1d5c3614fb583120d0c2054fa782d2187c726c06307a1380e02281289af703744c34d7789c2178a671c4e10e6d31c62708730985b14b428f87de981f1f6429087e0939b07c467449cb89c21a843c98730937f392456c49bd808a13424cfc4e10a5d03ae07583f31fb9257e1988c3e921b011409548f983e211b437148f18e4e17a2477c9cd11e122be0ab8434911b1d5c39884f70d81220e3a9875500c9126e446806881d73f6c5c08c2d1c062df4607836106aa2b645898ed9138e27ac4af80eb16e63dac7268b6e81d7380c5be80eb16b62e04607836115b20d545898ed913a2262445789c713d6257c47c89cb139a260c4e789bf133e26f44e489df11de0cac6168eb114d22a9c50f804907fe0dcc10b8aa514ce220c5bd82df18e22dbc06e8323064a0a740f8890d09360e6417e81b9049a1bd46bb449b886e05ec41a80ff0c42126c2c64c71906a3e0c671488395b20ffc5528a1d0a7a1ec43da82771f760b2447389d911062dfc8098c70981f30b47018b7d01d6406458983330fd627244e389df13d623bc47c8d7b16e63dac5b78fa705a629a45538b7900ea303c32788369f4f29a45538a1f086610e41cc819505fa2b6402481b901ba3fec1244f6b8c9a20d26bdce0316fa406458983330fd6272c4e68983185a35ec39d8fa716f60b7c21c817b1ed620dc3ee86210a6219ba7d3c0eb16b6380c5be8c2d1fce2dfc6bd873b20322c4c19987eb1392277c477839905fa06e41de8aa7143e0efc032865f139e26fc4cf8fb50e7a2dbc5ba8b791f4e1a7439884f70d8d3f9e219843505720b7c0bd8fe716f535ee0758b5b1c062df480c8b1306661fac4e589cd1306273c4df89bd185a35ec5bd8b7920371e044194d7b8a7a387c3d882b90ed210e441b817b1af540667018b7d185a03ac5ad8a69154e0eec219843505720b7c169817b16f601d47f38b730c9e20d27f3c53d0fd2273c4e589bf139a26f44c187b50cde1da43108836985b30b47f344598946129421e8458a02f0a8414f8320a02702a41d982fe921b404c317862b1219404e337858d02fe11cc4864c2d96fe30b47ec488980a225ec4444fab9b1226ea616ce0316fa03ac5ad884516fe2dcc3f489cf137e267c7da8b6f185a3e9e3b48b790f2235de5048b76985b380c5be80eb16b61fa44e589cd130614f410b8a69154e)) (q (ReplayFast.packedGroup 6 0x29628e7c7430f61473636186c70e06118a8e5c3471b9547266b482fea11b01fc84651c793521d2a8e2ca31126d44ee1a1913aa38716cc40051c183e2358a536c5c714d946fe29e87b4a37b16bc5fa50c1873643028ddc1410bd146e62dd9160a36f3dc48cc85e4a36b1d4436051b3914202ca8d8ca4d0e6d46be52686c2a35b17fc0578566a35705b419150a58cd619a40b6818b0a7642928d4c39b1f69469e29e8e87029e19ba8d2c0d3130d468e35287e49aeb07c46ba51a1807a12828cfc18b233b221c45e519b8cde13ac335519982b2024c0644483807a128c24184a4a32f1bb46ad5195a1ea2fba8c9c1bd2295464601f84a2a31f1d244fd518d87b646128c5c0bd02d54626276888e99d307f4674518789ea155a8c2c39f230706242055181889a12928bfca97001e00444c4517d9d0e2f52808c5fd202105ce34d8d6c811b05cc0468134a2f714cc23984a2a2f305d40b780fea2ef05e43158bee92e318244338970990f321c17f5175802225aa8b9c8f3127a127a8b8c01113a9437630090dca2df022c2c4516d8d3a1b1a8b5c5330cdd45a62d285bf15b5000600d8019000203f28b3c45f0d9145962528aa0a2c723d469c80fca2c3117c2bb515f837a301a8aec16f0cd5456e0c58f9ca29345241b99054a2b31ffc38185caa2af14542c3514b8936452c5f7515589362fbc87a8e4b0aca114c2258881014a21728a9c6f31ab545462288f02a29f022c191514d89362fbc87a8e4b0156028c8a5c881088e21728a4c80f17b5451e87a8dd8a28b1a6c634514389362fbc4488861110243d42235141835a09a289fc8d9044144f60208222a2770e6c88c51398b8e449289bc95b0acd086e10d86d2a26b16c4244859aa26711442b4513180f201f4113512f85360a7c110512d8fda272465f849b11222fbc44090f5088e2184895c0a71c95111e22385649c833904090512988a21aca893c5af2155449638187faa24702b4890ca23140e3e961b28fa4a23f171c855511d8b5e134a88dc7b30f620af48465119815a3ed488bcd4b05fd4456352825d0e65444e1cd91118302102a887c0af05fd44360078036a21700f411250d98d8a1b040d290d8a2071a6c3a89102a2131a743ac86c6a20f00f425251058d36440e37486c2a2031cfc29d87b0a1ff072c66f50fd83961aca87dc0b31142224287cc525203943de3bf86dea1eb17fc2fd8c0ca1a70d248694cf599ea29a2879ccb9060143c61a38dcca1df034c63650ed8e9a01444d54483887a120a875d0990fd543a62d287faa1cf072c753cd3f1a861ac47538300a1cb07ec0fb8bf0a1c714c433450e18936249a86fc5f121bb14e433450db8d8a1b0486cc28f03cd435e6e08556a1ab0b1c20450d38742071c17e50d1858e2942867c2c70f69433633490cb979214f45b350c99a221592863c441037236d2862c0ad0bde159a861c533111d43061638341081142fe1b28804a17b0fac19150bb913a02ca85cc52b091942de34d86eb0dbd42d61638e1ea1671a6c36050b190ca228a857c6f10ff905262df8148a15b13cc44050ab8dee1fea854c07f00f619ba853c5c70ffd2abe557800f00222522525c2c71495002622b8009125905261b287fe826705b404681490265429643388bca147002449a50a18bf6427e2298564a13b273c68dc1fd1a35426e5b8862316dd37360568dcca13342641a7834515dd42665798349161d425e3f69095867a0ccc5774a69873629a231bd095212e2e5431b8b84a12f189c3168b82a12b2ec45c986231745424e12c8734a123147c29484d0a11f099c7d6508d8a7614dc447508b8b1203745725089897212fc3ed5087818e0f1c18b508581ba1632841c33f067a2b3a840cbb10be62e8a83fc76100ca1184363507d855e0acc0db507b841a1b9a83cc26711061cca83bc8830e6141d6039852520e71ce452a8268a0e31bcc36f506f90162ce2836c039006a166a835c51f0ab941a62948492a0cf20245cd5045a08a2f227c9c0251f25419629e803d0945418e5858e11178d4186296865ca0bf00940118318a0bb1a9482dc2eb0fc94166038865ca0af1efc3e38730a0ab202c829c807168141462c4904f9cda0c92826c45b0995412e17587e503560c52824c317063a0bac0f4404b8102012a823c335066e2b3a822c73d1769410e2bf904197be17a281fc00b001a0bca81ec013055609a402a800ea077037456e5039836640de2718738a06b1a9400a50338afa059c2bb4a838e4a184c5415031901240be4058b30a05b25242f989d69503004c1768a80a0571b8437384b30e3540a60308140a04f0094011831ca04b00e401b86e695171cc452a8766950f1b1c526c1a714992a0e2ed861514aa0192540c0bf14fb0c6418b828d03d129e6440816d093529de26f85db14eb11942bb4a718b7629b637b880094d30d04532c1cb05f929861ea8335081129762dd8a598e06200252ac731050a1ce2528c189069a103a526c28103cd292e1ea833503fa0c84521cd330811289e19a81fd044a392402049fb83921aba00aca3b002927de51189f693d7287c4f549df942e277a4ecca4313b1275e51589d693ab28fc4ea49c5948e27124d8ca371361269e50d89a69313283c4c4497b940e25ea4b7ca3312dd25b6517896c92d7282c4b549679426259a4a4ca27129101d65018074928b) (q (ReplayFast.packedGroup 6 0x4b466fa85c50016008c01092cf81de049a530c2c714c14b362db8f7aa597202c4ec529f8016003494f89d8a543002c00689d925420cac005800d13b237d41988a0718e64a92964cf6f12d5494e0e582c724a6245c20452c787a630fa6fac00d001637d44ec52c5833604aa864c45121923a1a961c1891b2e3762960c1cb12d54afe4b08e48a57b114495dc1cb1e954ae63c88832a56f1e6451b52ad8dee1232949c0750f2e28da6fad2930bda28ac5118059001a0174005861f1ef616ec2df8a1b12f64ab45178df50c4218b4523800d0016202c4d8896719ba0ba400a89890e7a14f47918a17256b0624958c3ab0ce23ae440e4f2387e620fc41a4df5944628ac94985ed00b2017430d861f1ef616ec005800d0b7e25ec6fa8a1b00420094791896f08ee4ac43b488071016374c523896712ca25a41748c4712062624369833101ba07c40fe832314160f4c12787f710654ac623b86cf1342226c8424f23a54a1f8c02c800b251e1b7c24686550a4620e479185ea9beb286c9568a2f0fc6016c006805d00161fe43f98df50de200543b3873d0a7a4ac474389851e1e1ec44d8880710161da43998a4712ce0e1c41952b18c4218b4523928f106137d65178a1b001a002c4b7847725621c2c00a873d0a7a201c5238e710c4220c43b48df4a5631c54952805b00b24ac432a80750f1e3e0c41983f5079a409c81f52b198ba4abe3c7878d00e94ab63f18027001a002c01286c50d8e1bac38286fd0fe61cec4b7896b002a11dc01e853d094624f449d898513763a1c3d886210c5a1da44188a46a5571cf400a529b8fc6009c01286c5255a1bf451d52939ec2287c005800d13b228ac2fe8a230fc6009c012929b142e4aac9498a072562262419683ab255e28ec95a8a2f0dfa1b1295ac00d00164acc3fe87fb06ce171c4b58a1b0396114417e8cc5998a1592959c00d00161c2c384896b1d02286a957c3ab143e17f495992af145d4ace50f85fd0fc6017401291cd255a1cec4dc8d0510394abe39e92aea563016c02c82e906be0f3481352af940227e400b83ab103a27844ab92530ace159461381cd038a02bc94ac4530896301a949c5fd001a002c06e8189252a25746ec880b25254ab63f18027001a01740058025239a1b14381873b0e0a286c70f82c712d54aae005800d13b23d8450f8a2b0bfa4a6c50b92a913c2255c02c80230042202c4b382e9033603bc4c48dd9140e04843fb8122a5531f8c013800d00160094405896705d226241d58807103a291c39d883b0d8e005439e8a2ea537002c00689d925364a9e41f92a5900e291a951c73b0e7a1b1c517529b801600344ec929b2543283c94fc2e9253b202c509529b94563d8450f800b001a276494d82f505e60e0c1bd8807148e017441a88330a5a01d432c87991c454a6e2fe8a23001a002c94d898905e6201c52383f3106a20cc310852d1872281c1b28433055201d294dc359204d4a66174880f14254a5e29285e8a52b0cdc006800b1162240c07d8323015a0f54949ca0f05d2259a948c5a51ef54a3e3c88a36a51b1d24945c3ad10394a262d0857aa50f1d643ab8064a50b031418b528380c2017c3b2528187320c6a764cec90b1549fe0fe80dd08ee00f46ff896512d2345c4588903044a03fc2028326a4fb1c24269527b88f611f45f85279827a17a293bc7510fad49d6056895b0ad149ce3159084a4e303745764c2b985623ea937cb5907aa2d02936c39105060e5a935cea31ede07f44c683ab18ee30043688325064205d47fa526996b22c2c933c39f149549963d8926399561faa930c1e30d85497e0e59252a44f489c356525d8fca02541778038a4b738f492ccd3f1371495e1d78183081d4956191923907be126a929cecf0d5d494644b860d23321794927ca770bd149364058c111665492e5598011001e275a602c1c5180943de35090f6a49316842bb5247874a17e489b524586ae34b2921c6570f3620e2920c83f1f4948fe4228f6aa47b1a8c4d8523b8a2605e45f7523986460a74192523788de162a91ac0a105fd48ce2228c069a3315ec2be81691a3131be8438c6ea4631c1c02284cea0e71f8c839522f802200d287fc34921fd48b63bf86e0a457008c0138580a453166c294848ea44f11042bb516580fe01e48b2522581220322911c2dd0fb948860568ed9189b313417f521f9a8e162290ec0a710c1486e07f9219916225a290bc73d0f61471e44491c69b970d0c6e552159ee215f430b92138956119244bc60d0af518fe44b863ea4231a4c34c851f0ab1483e42591258b824492906cf0f0f61482e0e58222a26301fc03e87b48c3b020c043861d0d292ad689881cb15694826226849ea40f481c04180870e4a1a62903c083010e1a5a902c031005a162a901c49b10ee0102900c05112a1302e1808c0b1101465e34d9196a3ff0e6c86a51fd8b6a18348b04bf58b522fd28fdc6f1100146361a6918ca3f30a6c14f8224a3ef303439f87b6a3eb0d348f9c189081947c63a087b2a3df07dc36851afa35e1cca8f6c4f708c947ae2f291e9a33215fa0b9c6ed02e5479e23b849ea3cb21ec44251e390e6262a8f0c53d08ee161c8e2d1c5093d477e33481710ce1477629d84f10f61476e2378586a3b3061c0a9866aa3af027c2bf51d58b4615da8e9c5a70af547462d1857aa33b46740c64a598b8e) (ReplayFast.packedGroup 6 0x409e0e58e299c521faa796c0751f0640fa509c00d001610544c48a1700ba27541a28a13244225ea509c00d001610544c48a17204e291c02e89d5068a0164011802114263cb44fb85ad25324b360cd8120a53316449664f2d9426285c006800b00ba275402c802300421fb44e389d3180228c443992990242034c2c486211e594a660bd840b07a620d433d819a9427285c0058059004600840958127033603bc7b583d31425409e006800b00ba27541a29221140e0034005805d13aa008c01083e10fda271c4e98c0110e60c8c2058f5181a605ec0904a1380460084095812702f6034c7a84415882a4a64523441594260034005805d13aa409c1cc80590046008420a92cd0cae193451580750f1e20cc1fa8a1703360ce496b8a070242164487e52d7801a002c02e89d525a3062420589171a6239e220ac415259b4abc41844159446284c81380590046008400580ef1af6281c09381210cf6066c20a92c89af70034005805d1af62752509c2e914260f4c1f58a4725934abc41952b390963512954c93f12354a9e36f86e30f16083a94fc00d00164b2a02ec05d253e283a94dca472247201c4ec5121a0aa276202ec00d001601744ec50fd80b2008c01092c4a1e7093c12982a505c93e4e2d98e6f86ce1ffa6fac2c7044131ee0fe822080bb37d49488a1f0b0600340058c7b1cde01744d387030e1e1c24517896b002a072c403873d0d5e291c7b78997075623dc4ef8301107e448a02ed2a91cde31ec6fa9291143e0164011802100ba28bc87987f525a628ac2fe8f93015a281c09592a7033543ce6fa9291143e01745178451255239bc63d8583001a002c3ff90fd0756277c8908363015a25ac7c981cb103643cc35950fd9bea4a4450f805d145e11447378c7b001a002c95980150e7a4a6c37c896b1ecf072c7b390fca537003400580151bea4a4450f805d145e114424a8c7b0e2a3bac1b3899512f6333405692cc80bb4aa46fa805d14564b4c94d52c19b86166294dca03100e291c7b5864d0b2a490662f883080bb00340058c7b0dfa0054375896f0fc6009402e8df52522473439d853d25824a6c3d8924113be1dac41f8a46a58300340058c7b0dfa00546fa9291143e17f43f1802500ba473439d89b91382341443a881d10163a1c1d5880712ce18844ef8f23148d4aa67378c7b1bea4a4450f800d001616bc3f985b30b56286c4bd8a2b015a17f47c98a2f0dd61bf44b780150a7a49044dd89570acd49063f1802500ba37d494891cd0e760034005929b0f62277c3b4876b148e20c4419865707ea01d27c9c00d001611442b6895912ba310447b83010396282c3858eeb002939be737832b1bea003400587ff1f26281c19689df24824a927c9c00d00160d0c95389de9cdf37d4006800b1cdd31ee6fa800d001631ec19588011cdf16cc198897a98f71f8c7c98a2f1bea4a4450f8027004200340058e6f0b5e133c3fd880108da12244b792a9015a281c1b3836512d6285c0e583ab03fa31ec17e52a9801a002c9548e5512d54aa66fa9291143e0034005836706c6285c1d582ff11de278495485f90bfa252451580e91a8139be3f18f93145e37d49488a1f1436114473788f311ea310466692c12592282c96688010b5615b42fe8a2aa59b37d49488a1f001a002c1b3856d0bf217f44a48a2b0c8a16ac0748598a5931f8c7c98a2f1bea4a4450f8ddf14354b0650d87e31f2628bc6fa9291143e003400580ad140e16cc400836506ce285c4b592a187563a02737c7e31f2628bc6fa9291143e00340058e6f015a281c2d9880106ca0d9c50b896b22c70eac5324e6f8fc63e4c5178df52522287c2288021001a002c01282ff06020eac0e589df1416340c1b1825314560ae416f85fd002a15b439e8e6e9beb00340058a231bea276495092cd143e4a7c4c492d112f602b49648a2f22c628ec42392d70ff61ff42e08a1b08a249d42b483ab12ba277c47b836325820c0296bc0ad001a002c37887090e1625bc50d896b039636cc18052c9801a002c94f89891bea4b3450f92d112f602b451192a10fc6009c01286c50e061bac3828a1b12de25ac01e847701ba37fc90c80fc9b6711dc01e80ad11e623b447a893d1462333469c84a31ba6159c6d985310c4217b40bd86950fe61a428b1c00d00164a7c4c48df5259a287c968897b13b24a848b192c924ea11444d385c10ff64b4e41e92a4a593458c005800d13b21cf494f89891bea4b3450f92d112f602b495083ab25a6277c519884b1a1a1fec4b585c10396286c180845111e6310487e5163801600344ec873d253e26246fa92cd143e4b444bd80ad14464a8496480dd25a628cc37c86f712d6286c0e5803d22c60c02969c00b001a276494f8989074a259c6fa83ab13be212c1cc873d254228044fc880724d6291c5058f2307e60d8c327843305a601d2964c00d001649d422889a70e1e4b22968c00d00164a7c4c48df5259a287c95089d9004600842e292d106ca285c1d592d30ff64b6400a92d702f603bc09152d98dfa4acc51752d79bea171496987fb14464b44006800b253e26244ec8365142e0eac1b3896b25420b1c207891711de3a0c17e81cb145e1c0c3758a1b12de4b5623b8e10a5a70034005929f131227649688365142e0eac1b3896b1bea4a843f1883d108e1fd452380151f260f84517873d24a5))))) (q (q (q (ReplayFast.packedGroup 6 0xfc8c0531d9402005c221846f0aca127c25084eb263a00fa697c7ed1a5e102a8c0cc0d25e64602998c17b024548ee006800b2476275298cce511ba537ae19683d51bd54b8615780750f2e09aa91dd293142e0cb43f689d310e639f450382f500b601640118021001a002c4ec83d107564b8491d8122a5c3160c969c00b01dd48ee9498a17065a017402d8059001a002c0bd840b07a60f541f08967148e0e441c781430c9220e441a82af0d1209ac6bb80749e5b39f4503800d001616e44ec922b0c1a3cb28c4c6f9100139f68c48a2b1cfa17b4005800d2526285c19692d313aa276491089eb25c2288c06e83ab140227e400b8ed91392271c6a18c01146248d417e832324720c940d0922b0b1639242da923b143648dc42e52e1804e008c2d085789cfb002c0069293142e0cb496989d525c239f450f522187564882970d18925c228aa8c4c00d00162764006800b25a627549498a171db2274c43989d110ea27246a18d0503120cb417a805d140227e402d8059002e0eac80983d105fa3ed46fe83d307aa0f741ef8967071e46243008c0d17de4c644d85189831228044fc80171cb22074338850f23114b4e9498a17065a003400592d314562764998933707c227ac9998a46a66f0eac05685fd226d4cce9498a1726620f7c1ee800b001a27641d592d3145606241968f7b252216ec5118a1b2666260c7b086710cd614f431093359362337451d516b8c5645aa999c0dd140227e400b88ef11fa28f491a82fd064a48dc0d0885d22ee2fbc2399084a6634a4c50b800b001a27641d592d3145606241969119081627ac48b929111fa30fc511532f828601d41578396a5a74b4c51180dd2526285c196800d001627641d5932f0b6e170450f8a1b1c0f02b493a82ff11da23d45188d391c0d4cbe9498a17001600344ec83ab065a008c99785ed12b627ac44b8f2c92b702b44ad8dd8a65f4a4c50b83ab25a6288c06e832d004e008c2c08a1f015a38fc17f862111da23d46008d39064603ec1f0817b148e20f434952d98ffe1fec3828368a5a716ac7bd8a1f2526285c005800d13b20eac2d580f1065a02b417f88f318824b4c96c532d8e7a207296cd293142e0eac19682f5001a002c3ff87fb06d24b64382870f002a28bc7758a1aa65703f47058324a6530c94993cc0112fd4c96424870910094c8e10786e0a643083c373531fa5ae291a98ec1c718194c6e29186e6a633142c98d531581b20c8a983c7ed260339442c54f619ec228aa949d30125264a9296dd2db004e009438086c8a603003400589d8876f0edc484c86712114a766258588a527003400589d9253a4c1c005800d13b24a4c98a89d526024c644228a2b1086005440589670fd62724682805d001a002c7b089b111ba28bc39e8809103a25241cc8655071e4c6e1328074a6334a4c419531792060c9298ac83f10654c4e3728a32a60f4a4c983531188361a4a987c36518e54c366e9896ea60f4c1c41c530b88fa1b3a8aec62f22b94c260718588a60f003400589d9253b0fcc94e530598020c921dac86712120ed2923c0ad248d4ade06e897aa5274adc949530383fa0cf468e530180ba0cac199905f141d4bfe1dd838ea05b178c81652fd8b4e03a297dc2a905c54be61e986211071444e1ec9112a5ef0d2c9104d718ee235c297ac40d029a1022979c4e909d61592978d2ed0816053c0a58566a5db05540a88566a5bb274443a89cf1e1e1ed4202867094270e041344415857e405c3d9405d801a002c20a801500ba2754500801713b24b74405896705d226241998a131392271c4e88d05146221d49768a2b1ec22074403880907660ec41d58a471292277c1f992f1107218843298a231c9242942c452f1801600344ec8807148e26c4977c7990f2e01d2976c00d001601744ea89d91016259c17489890666284c4e48d431a0a34fc96e87e3004e00949708a1f100e20245238949136219249748a1707560bfc40e85630bda1ab42f285e3145e0e24363871f10714bae16982b6a5d30fcc42292e78c9220d2972c6231d0d4b8e29e8670a5c300340058027004615fc306903ea5bf029c17f52dd801a002c20a80150fc64a8e013802525451056006800b13b24a9420a800d0016276496f89c91a0a4b74405882d12ce20241c483f7129226c42f584e100e94b7e006800b00ba275420a8843142e0ce450952dd882a2104515800b001a27647b08843142e1f8c405896710120ba44a489b113121e041d58839103a195439d8075253709943994f61801a002c2f685fd1ec227aa20ad2d7148e002c00689d9082a20c494d865500ea3e0c94e529b8016003481fc9d91e5b20244a44d7b87c20c8220ac4150656284c6bd8a17255e291c3b484150656273c4e38c471e5a28dc3b4800d00161dfc367896e9e5b11b460089e9001a002c1f08323104e034c31085850b3e27da6bdc41525ae291c957800d001620c441983d3207e0fd41ab807512f6195c6bd8a229c831dfc8a94a13801a002c02e86738fda275220ac00d00164a6c20a8f2d082a4b2481f8a17004e008c005800d142627ac2bf85ed1ef601744ea898900b200843c688310c4219cc32b8a2b0336288c6ce8e59138e39045034a13882a284c96b8a47259240fe1f9903ea5b71d4451b52d7801a002c8914a13801a002c20a8989142e284c94cc3ab13b1) (ReplayFast.packedGroup 6 0x25ac20481fd058e28cc51d805b908e353a02cd31f01ca288c5018a2b1cfa281c9498a1700460084006800b253e259c09b848100b223fc4808f0f1136016c1fb807501de048c09085c706ce1fdc3fc8a1b12d6083c49188310c4214a46e99312924700340058769255e0054467c2c7237d016e02c890111364a4c501800b001a04dc24080e5144639f45038023004203bc09181210b8e1fdc50d8833106a4a3c310930c80b34a4c501800b001a4a7c4b38137090239f45038a17065a01740118021119e048c09085bf0b8e1fdc3fc8367143e286c4b5805913b20eac02d8833106a0e3c296931c80b7009c012892280b34a4c17a805b00b20f42491c3d325c20c82240c059033504de5018e7d140e4a4c02c8023004204dc24088cf81ca4b4a240c19b0245100e0699330826f03945118a031456003400589d52526285c19687ed13a221d44e38a31180239f450382f50806287c09b821706d6233c24083dd03f20c82240d293142e0cb40728a23140628ac3f689c91a863d5488789c718024ccc4e88875197e28044fc801717de44b487a8c0d03ea4bcc1908325090219a2467c023004218ac7ce8f510b1104de006800b13aa4a4c50b832d0fda274c43989c7180204dc1ee8fbb2532102209bca0b2526285c19680e51446280c515800d001627543f689c91a86100c50f910f138e300499989d310e604dc191832101c2234446781a12671233e3f689c7146228044fc8017225a18ac2c3927b08f2233c10248d1874e0bf43a5c273081104de0728a030806172424a9293142e0cb4511800d001627543f68a1f138e300499989d110ea28c44e78c47253e28044fc801707a604dc070831f0902161c23688d112de49ec23e8bef12461d2c41987691ce91d2e515800d0016275450b87ed1392350c6828cbf13b2215c1d585fd0f4e0bf440e8565038a0704278874a91a328ac0138021001a002c37d84cd0a6219a42fe89d890fb082c372448187a61fb44e78c470c4216143698a33251e20e209bd293142e0cb40728a23140628ac3f689c91a86443c4e38c012666274c4398a31197e28044fc8017064a16242c5862322ee18ac4598891026e322c43e88d10aca10f45f9848091a3280400b866321ea0e9c6fe82fc90fb029c0474403a526285c0728a23140628ac006800b13aa0cb43f689c718024ccc5188e7d140e28044fc85bd143621f41ee92cd0806000c07083250b12162c315847711a22242201c7ed13a621cc4e88875139e24f44e48d43140227e42018879267a2fba201c561140227e444f840322d63e8c9714403830e100c05982fea5c7227c2b0800d00164b8c059929905fd4b8e02683a905fe103c0a992e305954b3617a9293042e0dac5018e7d140e016401180212682034c96653418016003443e83d301ca288c50189d52526285c19687ed138e28c4600832503fa28cc2c48621106a20e43c3885690fb280c515800d001627549498a17065a1fb44e38c011cfa281c17a80590046008419180d3267e21f410b836b25994cfe1d481871a5d21f69498a170ac20034005929901ca288c9498a17065a280c51587ed138e300419180e12666274c43989cf127a27246a18e7d140227e417f84091f7602cc44e88a3093621f499ec03f22f54b860fe8a331b6a3a0451752d78f02215a952c5a70af90396006800b01ca276287ec6f50dc10396952800b001a039432989490cae01d402c814300ba20444b39181146d3cb68f2803e914b169c7bd40e5a526280c02c819b0b0628ac73e8a07142e0cb417a8a0100b6003400b800b13b20f441d592e11e5a16cc2d885a713aa286c50f8be90bfa27244e389d3225632fc6828d43180221cc40e82fd221e0c8c205827b03021594072844d181a2292796d293142e280c73e8a07065a008c010800d001643f409180d31e5a261c4ea4f2da526285c1d58e7d140e0cb4006800b06ce25ac19189b111fa337448b90d50029280e02d805905ea4a4c1e892d7148e002c0068f2d13ee193450192e1a526285c02e805b001a002c1e983d512ce0e3c97088389407002c0068f2d13ee4b5c523864d2526285c4ec8e7d140e16b41968a03101225246a0859501a60c8c48189d3267a20c462f8f6aa67b0034005883d0ce523464688204a6770ad41fd532fa526285c02e8059001a002c1e983d5106a20cc4b3864f0c924cba98ec2af00e948ee02e8059001a002c3278649028601d44a488111362259c8c0c26507ee0e5a796cf2d25ae291c41e800d0016276440489b11292192497788309e5b3cb450f865f1cfa281c9498a17065a003400589d52476170c50d87ef1392271c4e98d43180221cc8879333263a0f747dd840d031a22e445d887b23014cce19683df01c60c8a98ed293142e0cb47968a1f001a002c4ea8e7d140e48ec2e187ef1392350c88789c71462273c49e8a1b140227e498e887917de11cc2c3858b0a1e038424f84a3089a110c01f933326734a6417e5333940227e400b915f838e457a98ed293142e0cb47968a1f001a002c4ea8e7d140e48ec2e187ef1392350c88789c71462273c49e8a1b140227e400b918110ee21ec24d84730b0e162c28780e1093e1134221888510ba0e9c0e082fca21f0ea488751818fde272465f800d00164a643f789c9139e350c49e82ff05fa029c50089f9002e4c7442e81bd0382)) (q (ReplayFast.packedGroup 6 0x10244e7893d146e060c4f548a5801a002c33989d509021fb44e38c0100ea0c820c1ca01002e060c60688e700ba008c0128059141e0c6448e867301ca4a4c50b82970596085c1b885b9114a0604515418381ca4a4c50b8187030628ac2dc8a06914b0174011802500b2283c18c891d0ce64a4c50089f9002e2204606849b1172239c1658217043a0dc407888a5031a45ec5114a37801a002c33989d509023bf2519ccbf1879286e02c8a0f00ba008c012928094072724491cd3f1dd5247648e8a2b001a002c33989d52526285c03a80e509020164507805d004e008c012831906361fc41cc89c9139e271c4e98d3f127a300443983230812102c1638a0b06b625ec06e80f513ee16842d48a1f1436248c5198cc3145e11446eb87af0949248e0728481001a002c33989d52526285c3f889c9197e24745158059141e01d44e38c0106460174011802506320c6c1cc89d310e610241638a0b06b625ec06e89f70b42287c20580f30b52286c06a8183058a0c84100800d001619cc4ea8481140227e400b8e4b0ad213bc2218c06923b0034005867313aa4a4c50b8075090201645078023004200945f489c713a630044398a3f0732102420582b9058e05ec0c48a0b140e0d6c090824901a607c4193407580b2283c02e8023004a4a0451b891d14764a4c50b83e1148e0f4c01380250f0220cc4208075145e1d448b64075801600349498a1707aa259c1f08a4700b2283c33989d513b22fa44e48d0507a60174011802506363d8403a491d801a002c33989d52526285c4ec8be9139234141f08a4707a624744d88f6124764bbc41c491d801a002c40e932d1ea119ce072848100b2283c9498a1700ba008c006800b004a0c6418d835d06be1fdc1cc896b12f6248c00a82c714060f4c1f08673148e28ac0c489d9106a103c7b086211239280e006800b1246005402c8a0f00ba008c012831906be25ec1ae896b06360e6407284812526285c7a389f7252216ac2d78a1f1456286c0c4803d0a7a102c48b891b115624ec43a8101140612927a3d293142e00340058059141e0174011802506320d744b58923002a0b1c1af897b06360e6424080dd14860c8a491d31f01ca0174011802500b2283c18c87f712460f4c96449238016003402c8a0f00ba008c012831906be25ec18d839901ca12049498a171e8e27dc2d585af1456286c4ec81891246102a7a3c00b001a3d1c4b78059141e0174011802506320d7c4bd835d12d603942409293142e3dec51585c124fe286a7bdc00b001a3d1c4b78059141e0174011802506320d744b581fd09020d7c4bd80dd064e23f482f4f478016003402c8a0f00ba008c012831906be25ec1ae896b01ca1fe43fb8481004e36d43c38a2f1ef6288c06e8fa31e8e28ac2db85c1143e286c228912d064e07c4372848d0c9e20c2896c03d11f623fc4808cbf127a34e444d8565220e03fc2c485ed0a6237860bd8de09e8f1204072805d0046009402c8a0f06323dec511800b001a0d7c4bd80dd0fee3e8c7a3905f922e0c6c1cc92932306285a7d1c3d31a113dee005800d00b2283c02e8023004a0c641af897b06360e6407287f709024a4c50b85ab0b5e28ac50d89d90312248c6848e7d87a6102a640c83b1a9d28fe02c8a0f00ba008c012831a929325ec06e832681cb01645079293142e01740138023001a002c01280e507a60f541f08967148e320418d839913b23d844a4881d00ea1cec517916d136125266408059141e002c0069293142e039402e8023004a0c6c4ec8f6114560e6418c83e1148e0f4c24089e113ca279c698887510e61fb451f835d06be25ac4bd8a5103120b1c3358a3b0c4220ec41a407587320174006800b103a4cb4404873b147626c44a487811072195403a918104ca178439a4c81a526285c07283e1148e002c0068c811082276400a800d001639f439e8f51a54626c434e8a2e9cfb0034005867313aa12043f689c91a0a273c6238059141e0174011802506360e647879293142e0f8452383df07ba0f4c50089f9002e207491d85ed107226c491587690f22287c93287b312de181c30282c50d9e30342868bee990303949498a1707c24cbc5234673a526285c1f08a47107a4cba072c0e509030164507805d0656417a072c059141e4a4c50b805d004600340058025090223ec47f88fd120634fc65f8c47122e274c3f68a3f06320c6c1ae835f073225ac4bd840b08120aec16382c102fa06240c18a3b145603944238d4f12de320451786d31cfa19cc4f54e7d940227e400b86d30da214545f78c0d08a61ab4279856499031bf43fd4673801600346a7896f2522288c23b87fb0e12269a240c00d0016120448b8d310ce61204190832301a601645079293142e0174011800d0016009418c835d06be25ac4bd81fd01ba28cc4fb8c81143639f46a0903e9cfb00340058a2b0312248c4ec4a038ac619c2491ca2b123621d4006800b1ec219ac33888070c4214f499a8a4689030c8402c8a0f2526285c02e8023001a002c0128481147e039418c831b14560d7c1cc918312f5120619180d300b2283c9498a1700ba008c010800d0016009418d8399081605ec09187f112f6272406e80f3031232fc7bd8a1f13b228ac005800d13ee04dc6a08948826f17e42b340e580b2283c9498a1700ba008c006800b004a0c6418d835d0732) (q (ReplayFast.packedGroup 6 0x2aba9bec5f9154d0af634d87e483e70af40f982248ee70fb43b98826a6f7021c04186210c5a1a445595379825204ac04880eea6ef03142bd5375892613429b9c2df0fb14d0e37793429b8b072c6e28a68a27b271c600832501c203741908175139e311c68b86d108ee405c93d849b037e21dc89e51c79a0a32fc2fe8565184e02bc8e3881ca6e3099c39b536986320c540b29368a6df0ba418a936d87820f0c032536b85d61a7c18c83150d861b140b2850526d30a44032536790d226d29b2c3f70f3220e29b1c265071e0ad4399536186ba0d7c023535f858e1fac65587b2a6bb1a7c363535b8b4a15da9acc50702d201929abc2e925094d560ab8142a6a715542da868ea6a31bd49a7c20b0dc1386e3a38e1aa69b1e749a5c3f510654d263069288a68f0bac176928ea68b2d5c7c68b3ea6871bd43b353418aaa213434c533d803e007435953399a86341465f834507563d846138cdf0ce6443c8e3c27b180a13c48e35335817e031c0a15297a52e1792688c0af263a34442b35331951e0044007897aa65f0cb4190531f8a7617ec7bd531d830e17fc335531382ca0322986d2e306420c8c0fe80dd15c54bbe5778b1d16422c3c5258b0ca5c730ec5c452e1897e36ea96dc08501020934969c7f904914b36162888e9437073450d52a3888215fc0c487ed13a234e49514c6f887a161a005c00b18dd48be005922ea50f002c9434d198016346292ec00b24b94436005910ca0ff002c83f5079801641e2847c00b211d01be005806ea0b3002c82c5077801641da541c00b150500d6005803480e3002c0384037801600da836c00b20d900e60058038a04b002c812476180161d827d6c00b1f59220e00588829f2f002c7cb4c6b801631aa611c00b184501960058064983b002c60e5147815a06241828101228e21e40214e39810e020c71c52c982d205741c9526b865e49aa957c50508c94a8e04f8a3ea53f16f406452998b7a048a947c00b251d4a4e27b84e294270a0c509529185120b92947c5a520d94a061a892d0a477056c0a0522b850209a28c1c15f086d45b60b18198a25f0ccc66f4f3986aa3ce2896c6a10f221b9a894c2c723ea25ea856c31706360d740f44efb8c5a3bea82fc63d07ca209a7bdc62d0cd13d861d5881c980b114c2258c049ea3065c34a4f478b16144c2c44a478d5e27ec5234efd83f644bc3684ead81b616240b880fa9bc316246f080fa9bbf087c07e4cc98392291e0df8c06947f037407d4a3b8e12283a51bc5c12155285e0568a16945f1c2c4024a2b8cfe132a511c6a10f2a4a6a50fc2c71c7a264c52885110a7d286e1d88cde8f7b1ef434a4a1788a233246ef4a0f8b821fea182c3a7039a0c12505c477140f188c2c34a01891e167a160c2c1039208824fcc47708a246824a4c43508621f4c427491d8a621332452c18901f519ce40a8f02890316dc41e87fe843b188c2c44219907e1ff20c1c5fd0ac903962f180758a5a1cc202ec7970caa20e202cc2a705c9009e41c87bf106900964cc87b48043341448a400d853a003200bc1a105f9003614b84088017247451d8017145e002c96d8a0a8017002c006802112de01d433989d5090233a2011cc011875008600b8a2f123a28ec01380250dd236d200bc00d001619cc4ea891d147601d42408059141e4a4c50b8021004a1fb44e389d3180221cc50d840908160ae40c189a7146e288c00b870d043a094c0f8835b1291005e9498a17090201d4006800b0ce6275407287ed13a621cc50d840b0306269c51b8a23138e3004452840900ba09dc4e888751462272465f8a0113f2005c4b580230576287c10c8a3f140e170c5158181148e2244442862b09da13cc3344a47801a002c33989d509021fb44e48cbf138e30045189293142e01d44e988731436102c02e840904ee060c4d388a5146e288c4b582bb0046287c10c8a3f139e345c02c89f9002e21ec4508041016215a4355844b044607d44304a3f80ea12049498a17140227e400b80dd02fa3924193858b0a2607d424d90ad229528de0729293142e003400585b10b5225ec0c48a2a914b01d4006800b01ca120419180d501c2281c2d889f684330034005867313aa12043f689d310e6272465f807525264bc450b405d801600340c189a709024a4c50b80750ce627543f689d310e6286c20482b9139234fc48e8a3b114a07c410e896b04321aba011c67301ca0164507929300ba008c01285bd1d59087601080250e1a09320c1c481001a002c33989d50fda272469f821d146e386c0c14a37801a002c33989d5143608742409293142e01d43f689d310e610244e48d3f04e61aba0c1c4812526285c03a800d001619cc4ea87ed13a621cc50d8409043a229414b840b139e24f44e48d3f123a280400b8a37029e303447381830596287c10c9128843b0034005867313aa120403a87ed138e30041908a01147e13cc00b84812526285c03a800d001619cc4ea87ed13a621cc50d840904ee102c0a78c0d129a239c4e7893d123a0a5c0c182cb143e087422884a50942199c2a1c50d0a8528fe2409293142e01d4006800b0ce627543f689d310e6286c20482770816271c60089cf127a0164507805d004600944528a37089e13b4252821d14160c641ad897b01ea0c8a51bc00d001619cc4ea8a1b114a4a4c50b848100ea1fb44e988730816) (ReplayFast.packedGroup 6 0x311c5188875231e19a43358809155e194c555856725e6324c763c14b1d8348042a04e0f929a150254bc053158a2a5c2bb8aa71c1e38e6035806d0bfa17e45598649155d2a5e3108053158a2a5c5518e391cca2aac3f489c71462374c79e4e6580d601b4329864d155e17cc5594e3980a62b14707cd07157e1a747728dd4952f4e1c0298ac5152e2aac310806b00da1cf43f489c9138e34fc6828a31157e1ab43528c6f128a37547048ab30c9216d49be8aae9c1313bc24a8053158a01dc03589ff00da17f43018aa708aa15fc2de80bf125a2a3c8bf80510696286a6eac6a5128a1f8c035806d103a20244058399155e2a6c09f8f430bd12a5e035806d0ca64dfa524c6a5157d27e62208053158a015c7358ab708d211944fc8ac308221c3425f8a930af61fa44e48d3f0d62072c55f8e09152d287e420920693f3014c562844112ab1cf4313cd9b0d59104604380850fb620a43f0405380a64e1a041c87321a1014e041895500d601b402b86a900a62b0c79d8abb13f216942dd841115562a8c04f8abf08ee1a944a280bf22fe189c50f870b1caa2a4a313c06d00d627e402b895501061aa42088abf0d4a251405f917f01263cec55d85bb1546169455584770b6e2acc39186270bd226345578a31140d287e043808514921f6a4fccf3b00a62b0c3548083154e27e455185af0e1239924fccabf00a62b0c50f870b1526020c3f984511e762aec04380851baa1f7439d86ad159226546ed893f156616ac2e28aab13f22a3a50fcf3b1576014c5618087010a287c5558abf08ee383c3b487810e3a3bb456687e10c5a211c5594e0f810e02143ed87df0e76211c6e48e0f1591287e0298ac30106021c04285ab15662afc6ea87db0e76287a6eac053158629263c08ec0929f1fdc12840538f4e1aa44aa805700a62a5c4a78f3b15921cf44038acd149211946ea8aa70afe2afc704c0bf0d4a25126eac7a7129e3cec564873d100e2b345248aa312aa01ac0368dd51bb6372455985f91c722aba524caab0d52020c2dd8e65010616ec55385c1156617f42e38a8f12aa01ac03687f90fe61c3c5498f31257e18843118831155e1e7c39485e2929f020c2d78aa30b562acc2d28aa72716287a029c08300a62afc350894f0b5e16945518aa71dd62b224a7caab1576014c17a86a90106292403b805513fe1a940f689450112253c551847715921cf470d8eeb1a4a1ab47518aa7039a07142228a930b6e218496d8ab3110a07c430183b30da63b1c40e46278d4a015417a86a903da020c035873b1d46189c549494f8d52020c2dd8e650e1e2a4c9c58ea280a71aa4041895500ae2654666805308222a9c4a78aa30b8e17045478ab31bb217f4564494f80ae255404186a900a610445538995127e11444a78a8f0b6617145558ab30a7a127c23b8f3c929f015c4aa80830d52014c2088aa708a226546668dee8c4f085496d44118b7611942bf4053932a24fc666898d18ee0bd4354808300aa014c55f86a10d4a2aec0f684111546189c2d285bf0b6e2aac5478ab308ee14f436984a303e200f496d8a928c4f014c17a84111546027c8998aa68823171c2dd80d081073cec02b8955129e2a9c2bb8e6b08ca2adc7048ac30af6027c2208411010e0204035806d15762afc3528945017202fc547917f1e7e2b34041862713da3b3c74186b11ace072c78f4f3f907e2a7c56483430e7a0eac356899711ee0bfa78fc46d1e3d38267048410929f10444a78ac31c1320ec760494f9cd62adc208938d129e2a8c6eaca1f156620f47604a1f9bb62b224a7d38d00ae15847358469156e10444aa87e3010e020402a849509a61fd43878a931baa2b3441f883d153e2b2455985fd1e6224544dc89930a762afc352894503d2253c62089e3103a3d84704494f81122a4c55b87e3149201dc4ff86af0d5a3a8c0df844b152e21845238a7d129e0ebc05b8a1f151d3cc63f18d3f1a0a1abc751881d037238226eac0831baa311c4f786269bab021c04084d309961b6c2368f308c4f3cfc55f880f24b22a6a041c087010601ac03680570c424dec3488aab156616643138dd5155e13942f286a5012e25129c6ce6b156e4e2e39e8ac8a4b31a944a287e300d601b4413880d07a62abc09f8f410bd13b3609f85e89c13382454b4e8b8a7a11443d892590d591046760920715661fec4aa805708222b0c37e8709156e2a8c2328577154e2b2453a8ddb8bfa372253ac087010a3b32208ce6b08222b249038ab30ffe0cac3fd8ab70e7a29d454b835906ba0d7c54f8a93151e0b1c0c48ddb0dee2aec74581fd0ed220cc1e991f52713244c60083209bb72a4c55b873d0f4e1f8c02a8aa30e2a00f470f86a3137642b4455809f020129d655b84111592481c55987ff06561fec4aa80571bb62a4c1b183670e1e2a7c547933714ea2a9a6edc73d1016072c54d86af132e23dc6ed8a9f1e0f0eac17e4ddb810a020c6ed441195921e9c3ff87fb149201dc035805500a601b420888330ed21b647838abb156e1cf4745917f07a20f3c1b1837324d62a4a745cabb0f4e0d641ae8a9f15261c5471e89991d1510461cc8ac9240e2acc3ff895500aa014c1e98411153e0f441ae835f06222a4c547857b058e2a9c8fa85fd122a34149969387957e1a7455b53859a7e258230ecaab0c9a18729c1d001041d4e06324937f9012)))) (q (q (ReplayFast.packedGroup 6 0x49aaa1acb3503962bc2977cb0f161a0e7c97754338bd6178ca18c15d028150be02f861ea85b2cec39e8b34a857025c0a0524180a6490441a5429961e2b445869381866e4e02785c4511e1548be029800f245d509e8088b730bf22e52a12c1b903e20ae4125542384c20e3a872c62f21c95086a0f85eb0bc6057427f861ea83f146c27a855aa83b0f2c2f585e302ba140c30f48a5815a0d0c452541b8f022f328ffca691a9647faa0cc657282f1e5c41854158f3220caa09c47708a214f48e28dd2a8230ad43cf540f865a03740568189187e382c07d540d8f2e2f326f0c0dd015a0cc461f88fb120232fc69c889b0ace17b46f04c2b985630faa05c799179950260298011001e2762a03c4cf09a213f42345405854e0942a01c83d106150060dc8d24a7ff2e1c5a38b8d15f24ff61d5873d06823dba9fdc04504a54fe60228250a7ef0acc886c0532219471e17d91c6a28b1bac8a253f580a6056403251c78036471a852d0a92149494e1a09252999300746644c05803a301293fc33524fd49ee018927aa1cb00bc872522186a2488271fc3311c7d467e03d919ea28b465c8a250398fc640e27aac3411ea941d62969074a6a31e2c9a8507b8d4641ea9b8c6a526e145061559140a7e7148c24746b78d6e4aba509c1b3142548ae0d3922aa7e3025c074523d8d4248f29f7c44109914fb6267851d09a54fae0298011001e25ba9f4c0530022003c4ef4da59b4a4f9e029800f002240929f2c0b9013935560298d54a21b004488653e38bfa33529f0cbdb1f662e429efc0fb27bb22c44ae4cc5837211042fe8cc5279d4f6e3158586a7b3117c2bf53d78ed64c0a9eac3eb06414f4e04f83169a93062406e8d4901f54f461d593cf865a0bf29e6c3e103fa4cba9e5c8751d0d4f2617787e49c03060470053c78bfa3c0a9e2c33305fd4f0e0dc912ea78340742f153bf9a42172a9dec33d19631fc40fe8cb0a777004c06451958ede46529dcc6fd19214ede056833105fd4ed61cf8a60a7671c149d553b1818a4ebe1ad83189be3078c6f853ad86aa0c529d5c5bf27530d9c40053a787c24cba9d2c27904ea08829d1c1af041d4e86107939f835e1f929cec1a5041d4e6e24690b6a62f1b5498b89a2a7331bac4005397907e05227a6c1cb1e993d9e1978f66a72b06bc10a4909834e07a21dcc90907714e4e2de857aa72311440dc856d013e0c729c7c2670e654e3665f85649ca31fa4728821ca7170d6c2de80c512194e1e1999026a4d71cf4935538187aa46129bfc3ab225d4df624d927388fa49ca9bdc781266f210c98cc3f310654b6e1a892cd8156392a951c76f059149662f78e4aa40f339c1924eb58ed23ad441c52019c6619ba8abcdfd0d5d44ce0d086ae9e874d9c3be4d9f8f0e367a79fc2ef071d27764ee857e9e7b06e47154ced99da0c9279dc1491a8a0322798c46526b53c7e01e834d03120b1c29e866f1306261446d893b1e1e089c88386ab1c3d3c5e2df91fa9dcb114c7814ed3893a040275fc27704fa103a735c4f309da19c2732c343266d38e60d281e89c130d3c3f54ddd866a07f436889a3120635ea6ead0f510f12b260a7840a90bf217c16540539592014c7694d95935a2202029cd9500a61f9261ac17917e530863d18732959b18142268564958b0afc9664ac38e8a0b143d94abf97e61b4a55dc6c10d8e08f438c4ab78dd61ff2559c477184224da524d17f066e02b41d58c2b14912aae434897d0c812a9e28b9156945300f41a68a289547314c3f24a9f81960c6a54dc2e906352a5e28785170f612a4e163840e94eb0cfc6a38dd294930f8461f4a1f980230fa4ffc45110d5014e0298ac8928b09dc204486b8fd21c9662786b08c3b0f4c7da40558cce103a029d38700a62b1402a8c350e4a17b43f188070fd22b344e48d051492187440e880b07322a6c55f886b1062251439589f9827e0e5230ec0550e7a2b0c78b8a74810f2284058406d874a0bfa035c11d01a1015655f86a5128a0154035806d10122abc6228ed2810310f470840778766337a02ac0551d7d015e627922680ab014c562805500ae01dc39d89f9157627fc30e8aa315261d943528723128a2a5c50f80811cca341c6ea4081810e020403680570926196426585e908d2024c2bd4a9780ee015c02a89f913fe2aec30e8aa315261d94352894500a62b1455b873b0c421fa44e489c71a7e341451886ad1baa11047328e3915562a9c63785b51c122aca549c08701021bfc35b84cd09a6163c83449ff80aa015c3b1869d0ecd27e602a80570d421a6c3b2461d93fe18840298ac51cd627e430e8a8fa6321fa24ffc8411cd627e60298ac515661fa44e48d05092a01dc39d805500ae2adc3b284651bb61a946ea8aa7128a39942bb857f082302e42e8407780ee3cf40298ac50c4201ac03687e9138e28c44048dd31bba2aba042c3ab05fd01de4fc8a97158610440298ac5010e0214035806d15461bfc3868ab7152601dc7328e3915562a9c2bb857f0b7a16d455f8a8f15661fa4352878106a627244a287dd1a7e02fc421917f153e072c95186b080ef014c56289f9152e2b0c2088aa30de62aec3868a930dfe2adc3108087010a27fc5598077154e15dc2de8abf151e1e0472c87dd10862a7a4ffc06b00da4e0203bc053158a188403b806b13fe01b43f489c9139e271c4e88d3f197e) (ReplayFast.packedGroup 6 0x5d4646559fa52e40742f4559d8afe566e04f8c86ab331f743eb82a304fe1c04170544783aa511aacbc5032a59369e2aa8da6ab2b1f9417582ed0071564e3f18318aad31a6c1049568ab231a6c36f86e70dde083aac7c1d718d1498e1a782c724c556360ef831cab1716542cc848b245d3cb60c381891e5956262d39376ab0f239416448bf917e271aac2c14b233d560e06292a4a4c7498c70f55818dce1b9434d871aaaff1a6c37786e0a1ab0d3c86a557d87961332abdcf49192e195c917557981ce0272a81c657221926ae34d95028e9f01444d5874eaaef2c24abacaeb17a641945d754678b46519aab9c049049155c62be9033019155be1698248a9db1e6ca7650fd8f0e43f2ab6c3ab0815558eaaf9562aad74fdc37155698dde1b8a3c5c6a30dce1e243c58010aacf066421b5565854e1f72ab1c52d056a558600789c4aabf14b415a8010aabb1f7c3eb828b05c1556e4638884aab31e1c4218836aaaf1e444d855558916003c01c555382c2065aaa8c00f002227daaa7d4e727ce1b6c2cf554d90ee010aaa5c857106934de69b95188a8712842a184a4aa930944127828705c9551e3cb8838aa8b1a8c01a4d3b86a600f43f88d3b01f9550e14382e2aa83147424651f78b7247dc2bd553f8f361e74917553d809604a2a9dc4850b3954e63c282d50fb554de1b08195024954d60d781a9049954ce61c80dd1d1a38fc2fe85ff0bf622940e683b6a4134bcc9045301a6021fa2a98c07300ca050c270952f05ce1d7c149552f8fa61f1c149552d878e0f14032552b8bca178c09e84df00c954a66908d2b0b8e1c526a5c4091a960bf2a93c5a50b29549619f833915a9548e572835116a154860cb8698aa3f16ec38489f4aa3b37cc846551b8eae1bac85b86e128f206b439c5519858e47d2a8bc1d5062942e637090b90dc554563cc8b8a84c7098c008551382f6102aa88c6591071543e37386e10dda1232a86c79d1065542e4078b92aa131f443495507970620245c85505877e0ef403255038dda3692a80c8091705251618a8ea9063509f613e89448e9709e43a541f5866a07d46bd54ff84b60e3aa7ec833106a0abc296800ea9f70e2ca4154f98f061e1400754f7a9ee1a944b554f78e621cdc157878322e953d62ea9030a9e702e49c95359975a17bc5cf405380a64d629b0c05326c14da60299368a6df014c9b7536b80a64daa943c053250d34660298d18a0ff014c83f507980a641e2847c053211d41de02990768023014c008400f80a6003a3b0c0530ec13eb60298fac9107014c4414c6780a6319a635c05318d5011e02980468093014c0244c5f80a6317a032c05300c930760298c1ca9e30bf418086b102a213c444254ef839a1abc13e82fca9db121c37254eb974253a64068bdaa9cf014c886800f002200e437254e580a618543098064a9c70c640ea8034a9c30314a6fc1630af5002e062800aa9bb0a340f654db868648d2a6cc28f063545c602991709edb014c32a8f6ca9af3d5460654d580a6078c93086c50a0a4da2a69cbd507c22d4aa68c59301d9533e63b8e10a99b07f45d354cb8d261a5c27f8558a99319347b594c79062531615a83f8a987211c7bc536d80a64db2005c053250a0c64005828d298305a41e654bf85220a3c18e54bd8ace19ac8b7814b01e6062c058889f11713b0633491d91d8152ee02986f7099a13242e380468f7b16542cf85b101d11eee3dd87bca2eb014c8ba54b98c423a1aa5bc1e3063152d629394b38bd6329c2f194b182ba50aaa57c599295b024407454ab87ee0e3c1578838a9530f841f58b57203e2cfa7b4cf690d61529e23a85330945241e19781fd03961ac44c6899718ee300447088f70da21b4c19083251dfa088417e83010a2a05d413a840102a2126c48354a58566083a8e2d1c50b15528e009846900c607b28fbc0530c2e18640324d3d858e47d4575835f08120e645638a85148207f48fb8b3f05d20c540dc8d3d044147de6f9840925ea0c841ce88ff1e1e311c36986d10a2a1dbc84691f717dd3a164138e850da1528630985e8a93f2764a4ec8071389526ea4a949997b6525e4048ba2a92b201c4068ba0a9272f4ca48c80717a9523e39b8731055e09a28f8c2c523e152360298011001e259aa42c731290a1cd2a45c3d529130ce477c548780a61e0483b8735106652163529483855a09a2a40cb3b10222e72a3fc167062d51f6029845f22c21b0436290330a0e0a3c032547b9342226c3168dd2945f0d8c4248a2ea8f3148c27154778df21b82097cc0d10ba0294097808e991f1bec647547583ae41f2a39c2f105de2622a38c79d107151be0af8196a8db114424f546b8dda1b82a34c13d0729519e2428594a7f31c349fc5465900e2c92858d0b10161518e3b7927aa8c3324c77c545f8a6e1ec2a2ec1fd0402073aa2dc3ad058a1022564c9d310e6272468283af15922072a2cc881082a126aa2bc1950d2d51563c68830a8a71c343f0545187ea45fa120c0530482011aa27c3671219513628d9186a8971cb42f554498ab21a3a33fc0530cfe064c44187dca88f082412754458b561652975c1a525d607baa21c80b161951061b2836315a22bbc0fe8e491e4a1b42a1fc0530aaa1704992868f06ca0d8c0238db924f950f62288f64a87713e42725439865a384aa1bcb3b166a2bc459b8a9914b6)) (q (ReplayFast.packedGroup 6 0x118ab63c9eb00e21af435a84410bc6179426f969d0282473425f84bb02ae275434893c7a78e492a814d02907fa40a4b428bfb28125a148148bfb2d8b202ca4656c3a496003c43587e91392274c69f88730d5a1cf400a87dd0e1a0ae44b581cb22fe4ddc063897b00ca47d491193e8abab178c2f291ed17be589a814c0572d0a40a422096b323da137c03784bf095615ec0488c892baa58b2b60cc87164d5afe5ec96bd900e2f5ab5dc80b17b55a567678d310d621fac19f8ae0abab02fca7982a7055a0f4c1fa9695037207ac38796bb17722c8c3588d3f2ba95aee43596b9966a5ade4058bbaa0530f2cb5990290bc614b42348063290940a61e590290bd15ad6031948ead670ad48499484ad630e243f256af988a59fc2f156ad801e149476656ab9d9a26c2b54c6491eda003ca04924b278e27aab53cbd92cf21faab52cbbf0ed62f22757c2ed1d5d5a4e4e7893d16ce2c0c5df8b8b2d262b92b51c5fd16f15a862cf85950b664fc2b4fc7a127cd4c4620e9310ad3b13dc231569ba45e2802b4cc7e9167a203c5ec52e3a5c62be2b4bd52d06355a5605f80bd07920a4c032569388ee4682b48c001140955deabb8b6aad1f01bc1fc568d965e3924569568b93b227ac4eb93c713a95a268a48b40ad0f01cc1fc5685ac46015cb41d59f027e26c2b40c8530fba1c42b3fc071203959f69bb857b295a02fcb3dc0390b3550d6a1a8b0cacf30ccc5935677817e01bab3ac4ab091959ce4058b3aace32f7c2bd566f8cee19e43ee566d8756494ab35c35b062d59a625d84fd0aad599e3e9870d108607ac1e48292accb07ac1495663946257965b395e5177d598637c9320acbf003c00a565da21e43b2b2dcbe1065a2d524c3c98717b140a6007902908d1596600789b0acaf06e41245655979642643f59605939234fcb025653967e2c945ab8a69161159060308063079946ee255846680af015c00896412375594634f86bd2c91593e5a683ab163558fe3fa904aa37746ec02b963ea377015c00891bb00220ab434f82b50e66588a2c7c58f091959361638b4cac9721543ff51bba37659063529636a37746ec009959f02822f74030962708c946ee02b91bb2c821a7c35e80112c930bbc158964784c206dab22c3f7002159068dd805707965902822d0451799590ea9287eaac834dc4b1fc01107ee5782b19cb0b1c122d628ddc0132c661ad423483cb00c246eab19c0572c664074b1b8010ac7b4154b1dc80f167d58e642b8830ac6f0ad41568732ac67178caaf9632ac6b2c2c5ec8b2706922c2c5e38ce917b158ce3989622ac6321343ee562f8fd62f62b16d0552c5558a60ec806480af015c039962907f958ae8a48b3e9acb2e4c5e38d6516d958a602b8bfb2c45589e25f857aac4b1ab459a4f67874a3d9ab11d06f17992f465e88bc116d22e346c3c4771b0d4e7e9cf86e6ac4321141fc561f824e04a40af80ceac3b2cec5a98b21175644ec5735531979a2de45d485fd2a615336a668afcac37452459c55f5abea2e4ab0cc4bf2be312ac2ca55e59ba62e2a71bd5e516e9015e03982ef00ae4a5c1c58e370d3e1af438086e92be138de02b8e370e12119427b961797f2579ab02cbb52bdb1ac458f8ea983962c0a71bce3700ae3aa4b0295ecac2b107420c87dcac270d5c94255ed80ae38dc75495ed0bc558464038bcca3e72d445d491f315c93aa694b813d0caa2fe426d85230a36119425f84c30e1a1654754960f90821a3a754c06507e6066c2bd8ea926f246640ec936e9c6f576c71b560d97b22f6c5c093c71761582e1d58d2e9c6f015c22084690796119c03086f30e1a38dab00d601164d58264038bc49c6f4dc42f485e306fe195471b560790d62eeab00cbd916162ef40e5886a9c6f0bbc1b980132c0238dc039831b019649141fd56058a4a579aa8bc35d2a2d580e1ae8314ac03577c483cbbb150a2b1c5e28b09120e2c92affcbdb172218b45d755fd95962a245858bbd178e49ac59355fb97aa2e343168baaabf311dc5c555f788ee2d9aafacbb116da2e045e385fd1ce557ce5e0847716d151be767946eabe3084c0db55ef9762060c5c055eb836e1c1c109405780ae57acaf6c4e12bc157ae02b95e6abd31a8c3f255e7a6e25782af2c5fd1749578e18a831b06b6032aaf0cbcd2bbf201c5e755319e062f2a02bc2ef00ae1a7c3f240578caa015c1f982ef00264a5c1c5837f027a178c3f284db0a4e06ac23288310e1e54c2aeed51910e6265a02bc0572bb71a7c9e455d9868a33a202bc0570caa178c2938830abaf2f3482295d2abab23ec4e487e915d2257c5c755d39a7e51be3568bb480af19542f183f310ae195426d84e10a360f2c23285b5112e1a44a3780c517962c7c5e6904516a22ed402b8d9caba312e427e8462ab9f04f40b28394ab9b202c4b355cb83fa37eaae4cbf30641571e4039560ab8b5584ae1c807281141de03284df20ed570617487330ea6220cadfd36d28d156f615883faab77025c07755b98c2a3dc2adbcbc50bf22e62adac06100c60f3aad9c12b2032012aad8c1cb0682088aad7c84d28ad56b61788396ab5719145c955a987ce0fa45f755a783c60d5418e55a585d60bbc59383a51681568e0bf866b02ee03faab0c0112ac1568639e8e2aa27b0b7c37a8250991b07f44e78c470da214544e38c01227a0c94190901708fe) (q (ReplayFast.packedGroup 6 0x1ba42209693212d582e5c88b2512be2baa960c65325821f92948c0571a6e18341fe83f30c2a066c1fb94e50aea4b8428183d30882484c23284c309765b3c948828d05025cd4b9c973d03a608f4ba0812b2e864cc400793e9249645fca0483310312582c4ea573dae7a4f240f5573985020a3417481df2e715cd6386973505d25ce618b839506e256ec94c529187e60fdc1e9949d2e725cd4b9e86fb2e82097c67182152e86003c917940902464a444ea57438caa1e5c4cf52918fc60db4b21824913924a4469f8395027e25b472f9034ae7b1f8c389836b18521b640958f5d2dde5cf47b657358de61c341b5812b2dde5cd412f8ce30f021cd4270800f27d645d467489d4ae730fcc1fb83d32e725d0412f8ce30e661e5c00793e9249648bc8bf940913aa5c861d581232e415d0658f965b2e7f2f2cb9ed0450fd6574eae989c8ae770b9c1bd87e4ae731bcc386836b02565cd4b9bc25f0f021ccab9ad6ef17961fa44e48d3f2bda2ecc6748afead9f194c2ca549d85d2527269bc05707fa36e46dd86b50dda1bfc69b96ceae675becaf0571d84b626c2b7dd63704be1ccc39b84e10f455b3e6dc84412be258dcb9796cf09c21cdc1c585eaad9f58dc3d196ceabe317b4a624d3780ae36e46dd86ff0e0e1bb426186bd0d6a4b841fe850308820fdc1f982e72be25bec69b861100ca5c6e1bd88dc9a6f0fccb8e971b06d60fcc1fb85ed07a6187c09e81630bd64de4270800f1a6e45c2b98cf0313d50dee1c3837b052557c632995f0ae5f176c398852d0f454b862b792e087fb0ff4b16572dadd22f5a990c03304910ff6b1183fd0d6a58dc35e80570a065c7499091cd0c2a15bca7287e52e4e338cb91572b96662cec5788b2915a60cbc9868d332a315ca69778b24ae4f0fe4b92c83f1a895c762ed882f0e614c86b1183fd0d7a1ad402b8503264218443068dbb25c212ec03296372e3a5c92b84c80b2e115c96b1b9724ae3b0fe4a2b952d2e0e0c5418e82ed01954c8602b962307fa1ad4b1b971d0c2a5394990972599c61f94b91c2f31e6e344c0075721a5024cc2990c0572c465c74a72857507fa117c35a96370a064c84b9087192e1a0fe2b90c3fd0d6a588cb1b86bd0f021cc439984e1050659a418e961507f14c86377879120ba5654990571dac460ff435a971d00ad5c7e66a89eaae3b58dc281861f02ba17ac27096c8ae370f4c3f2905d05da5c664b789d512d65c5e19e8ce8abe336ec97095f0ae2b1844032571385d60bb48365711ae121fa44e48cbf101615945bf53c780de4f1a7bacb3d16460e945be8b0715d22c8c05683471ee95c3e0b3816906355c36a9695a6ae170ad441857099e062cb2b83c41b083a1a5ab82c1b700dd5bee2f68441298b2f2c7818b789a6f3c0c5bd8b7315ee2b645a283511a6d515e422945687fb588c02b94c50bb65acc1fe96ed8caa5b22a62d4c52c595b6e8298b3e99c7097400886a519c5531602b96232dc636e42ba84bb098612fcb6d850324265bb4a6283f52de75bccb7cc7972d915316b7c94c529ca1854306911510621fd4b7d56ffadfe2cfcb81cb57164a5c061cd9684adff4bbcb7ec80b286d5bee0cd83f9025658dcb59806f01da1f8c2ef809cadf3183442b94c6adef0eac94056f5874a0e7c58756f3933e5b22b76c0572c465b8c25d85030f0211a4a7296ed2de3210c91156ed8f023174b7683f8addf42648238b54addb1c34379878107a60ab415396370fba1a94037966715020cacb75880b166e2cf46748af0add72f145eb8ce916115ba64058b3cadcf202c59a56e591fa34c43f58b0718762f0ab71c50308c95b6e02b850324265b8c32996daadc7588c02b96e30bb65acc1fe56e380ae140c90996dbadb612fc2ca56db8a0611ac8f686150ade5b6ab70d52d062d559615a9564adbf585418b56dd9092488ab6dc59d285617aab42cb3f16ae2f145e98a4b161151be0089658a2532dfc7818bd6a05351bc4f0405780ae5a1481491290d6a58dc61896d92db530c6b6d882f18621ccab6dc5e507122372b6cd6ad293d5b5e622949ead9f1cccb61c38711b9558e19c8ce8a93b4db418d5129a25240a4a4e96cf2d5a015ca4f5129aac640a4a4e96cf2d5a0dccb42805708820fcc416882f0ca6195432493e920ea59d46aa966909be47b489684bf27d625b4014892524960f4ca0496c313aa1c24387801512d61cf493586ad22fe265c9bb887322515b0ea04896d07a65b0c2bd56cfa93a558c81483732d0a015c2208073056a0fc41fb82ad2c6e288c03790750fc604fc26f91ed072a12fc25584bb29e64db42bd94ad017a322432e95212d9e1c2438796d5920e5b4e40396d1abfa2f52b67c8510e1a241c4039600a93b558c8148057188a178c037896d00e247b4a04949d00ae5a148148c4500de01c42f2837f281200e401a84bf0b3a0e24a95825f00be00cc2f183d308820fcc4ef87e50e5220c4b678997188221cc4e78be913aa3374387883d0fea40d44b5924b03364de489456cfa44e1ac439e81b92a5e0052ab1d0292d0a015c1e58ecd0bc641d441791232ac55b3638486f70f4541d639a838b0bd140a681480572d0a1ad4b1b96cd20ea003c4ec968520521ad4b1b80572d9a41d4b6256cdac6e5b2e6bb92cba596259ab64d6c528114f1e007917113d619249e34d779aee003ab5ad69d2d6a) (ReplayFast.packedGroup 6 0x5bce69796f32f271104bc8d6bf2d2e58aabc7c1d3036d5e3694c812706c2066ab79cd2f2c461accb4c8711097612ac02b96f2ad2f1fa44e48d3f2c494b460ef831b06325a5c1cc832b06b6590c4e48d052f122cfc5ab8baf15d60f549685789af122072bc5c79904b21ccab79c8390f325bcab91c0112e455896b129789901650b2b12c80b2c495a6637d89cb0d425e248f684650e62528403087952e9d1aceb118d2f00ae110438d871309561acc890d699200d1ace38986a10d665dec77f9120ad331a844e592b9105244b439982ab27cd1aceb4c962b22922724a168b35286a34fc35957898d42272c23483cb00c61cdc131948eaf0f1e7410586e6af0b20e4bbc85e2af07411422083cb0bc619245e594c50fd2272469f8bcd0d5a38dabc0c1df06295dfe4288f50aefb0b4c219577b85d657a2bbcc52720395dde141831aaeeb0f845944d2f9a5e58b2bb9c59b012241b2bb8c6a504c61ccabb6c2ed01395da6352825d0e6d5d9ebb39408aebf019413480bd00dd5bc68f687170efe39ea697d6230f0234bc2818db929ca119425d96f12c4634bc281921308ca12ecba180572ebe1e046dc94e5222a59442ba95dd2ed22a0c2ed87e30e6a424c140828306365d9abb4c057004d5d9e0079175291a45c48bf896d2dea43fa697d6230f02015c697974d908620ca697d767097e1c3402b96232ebe1e044198d2f0fc6415c39983cb036615ec04a96ef92de277c4b5896713aa599e19c97689a5f015cb1180270c421e0441997670e1a5d7c25f84bb2e9a577425596cf09861f94352976d033634bc1b593792dde116c2bd806517be599c39785e8addf1104b778f75975a2df42fe8f74addf5bbc3f689c913a2274c6a18d3910e65a44712880b249a2a6459a8b2f15a654cc5964d2faee215ec9bb80bf12f6277c4eb896713aa062419f839f07aa34babb8c4690796018cb2085e903d25dbe5ef831aaedb0184234857b0186031c05e96ef2ed725bc4ef896b12ce2754bb4c3d519d15d9e02b96232ebe5d6431086532e5a5d963f489c714625d84405976396562cbc6e98b36aec32e445e28dd316d55d7e37986a1257247b482b575d87d62cfa967ca81259d5d6e2d08d40aeb347b423285030bc55d5e59f83db16ad5d560e58b24aea70b5c3ee57518caa51baba7c00f02815d3632488410d1e5b563068db8abbb2cfc5eb8b0916ae0cf41ea96ea836b1a9c0da801103621e3c41987d3056d50a65b58bc517ae2e4423b95251f3140a61ea8b4c9c4b50a458c43fd8c4217aa1bdd2c106f5091e323852e80af091c1fe80570a065d1471295dd0d6a1af43758705239a539481496faabbb389402b8503048e5d141fe83730882484c23484650c1a18542ba94e5098612ec38786f704be5774b7d87e30d4a5d342ef839526da5b52ba6c735056a5b34296974b926601c2aeec3d307ee0fccba1819b19c6003c925922f28124fa48ba801512da4a6439e86ad2bba4cc2712c0570a06091cba283fd1c4a1ad435e8705239a539481495e0ae9300444d8574785e25cee17789b0ae37549cb8d859aa0530fdc1f9973a9c4b015c28182472e8a0ff41b985ed088211a4232857529ca1c3c37b90451c4a57841f9890720522c7c7b08b509c4b0ba4a4e81d91c494b0617492c0ae8b1bf43848464ae6b0ab41538292ae6717ac0ae861eac0b0ccc58d529184be1cda69bd6b10bd5091e1fe80570a0634dca72824725225944b0286b50dde5ccab02c0571a6e183412385032522594442794e50aea4b841fe921308ca130c37d9605077a0b64b9a95e104be5bec14987e3047a0e5421d95bb024e45b2b9ad4e5077a578412f96fb0d4a1f8c4fc906cac0b1834a7286152c0a5784b7d86a50fc65cd41fd83d32bc20ad4849806f0336177c04e80d301da24341958c032d4e1facb5e573d977a2f5472f8bdaae6b53941fd82b52126176c2ca56f797622f645ac8bdb164e5bdc57656518e021c3423252919a6e091c1fe92912ca20fc4b9e845f2e6a1c62b9ec24707fa59441f892910e265cd6af089cb2b895c6e328922eaca34a4412380571a6e539430692e107fa140cb9a86b50d7a117c38c97392ca2288c173971aaca30fec03996510cba3b7403757398fca5cde17882ef20d95cd61fe824725221c4caf08a2307f55816174936d293a0a040ec8395027e01bc1fd529180ae34dca72857507fa140c1e992910d7a1ba4a4e9605077a0b74149825f17964254b90cbbf19d22c0ab02c0571a6e1834123885307f601ccb349564a523015c69b94e50aea0ff428184412e420fc41de82dd2c0a0ba49485605ac0a097c6719664ac0b2f2cb029096ae43015c28184650976091c69b860d10a655941fd52c185de07aa948d49d03720a040ec8395027e47ce4b6886b13a9091e02b8d3729ca15d430a860d25c20ff428183d307ee0fcc0cd92910d7a117ca4e92c10dde1c042af88572d2612441238ce32e86003c9f4924b245e45fca0489d500665c82123cbcb0fd2271c8f98c010092091c58f81252cb6393a8f9c9c713a630044398b1f2cb60c8c19080d303e2048c1b68249057247cab49c6532d9e317c41852c19a6e4a4435e86b507fa0fcc1fb805729ca5cec02b8d3707fa4a4435a94e52e6e0ff402b92e11a6e4a4435a845f009618341f98615033615d428186bd293a0dac09592c11796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86c35986b50dda36ec7c786e90c1a17b43f489d110ea41bc5e98baf16d63a1c310883928e21e6ca044f8fa00e1e44541421bac5a086cb96426d83fa3e3a10dc05717864b8435997fb2e22117c9c494e50aea1af435a844123ce1c043f4821b139e311cb34878104da5ffc5e6426d85ba09b414956699086488c41b851f2cd109b63c787810f1a0044136421babba1fa44e78c47127a5ffcbe3880b16562bc459b8b0d16522cbc23b937f04361282be3c31b063a5dae176976aa3cf015c5e192e10d665fecb88845f271215d4281844123ce1c629c4d6cf1faa14ac24751e78abe17b49c4970d0fd227244e78d05127a311cbfe967323ce3dd4be383a52f91479e5e8881d0f52202c5958b3723ce2cbabffc28317a21da4399906ea713215c24896232e864e22bfecbc517222f4c5d78f0d16d55c46220972d0bda5c42bfdcbc32e5a18342f684412e215fe64058af126062cda8c6cb39179a2ea45a88b03231a2b92bfbc5b926ed053e0a7840eafeb19142f153adaa5a4eb2bf9c3992fe3027c18d57ef812e00d2bf6c93f13815fae59f8b330bfa2cb21edcb3707b62d3abf4c93d220d5f9e4078b2cab33566439957e5901e201c59f49499292090c21b40e589c20392bf1c2cf05255f861319704afbf098c0db407589c201d2beecb27068a2d62bedcb2d2fb3202c5bf57d78cc21ed25e1cbc32c595f5627086470bc53b463108ed0ae0b1ccc9fb97050f455f4e5a28b5703062d2abe8c7e91752273c49e95f9977e2d9c86595f9093d5f3e2f285e90caa4072be6cc7714115f2e2388bf2af932cac5998f0d166d5f1e5888b191e1a2c72be2c04906da0922be1cb891c922b8abe0d08b17155efe3da82770f615a5656c8af721a22d12b3acbc5172240f65048b6a998314f423b81831982127a7bac80b165d37e66fc86d497a3202c5958b3714122cba5e1c6b30d6a3dd42308bc30c921794b118bfb17a23ce6007813b1b0f5e2c0324d7d8f0220da652c01513ae27dc4ea89a712de1fa429e847719492f46b4a96c897872f0c7ba962317f61acc22f84610d7a1ad402b84410fca4e2442b97bf0ca620a4b3a97710e66448438c8f39012a003c81e857b054617441b0824900762f446be8bd7178a2e446c38b6a9afb5ba43f489cf127a202c5958d7d1665326664c8a0c9e7300dc037803305e609a416c8f38af7f2fec2f28839200e2f7c04d87990e320044b8682f2a7134ae441a88330ca61da43cc800f1eda0044aa893eb134e45963f48cb388ee32ca5e1d6230d661ad43c08f7517f65dc422f870100961ba435e805708821f940138fd51066188442196ef012a0bb404c800f0af60dac14a978b0ba25774090907f02f6051c8b28b3d160e2f0c5aa8b23066a07f41ea93891bd5459684b90991392273c4e389d11a8624f4600887522ca5ef44058a1114b62cac5788b33161a2ca486e916b2666535c5f748af82b622babb5c32b06d60bacbb557bd965e2d1c1ea92e2af630e7c52580149eeb3dd432486b30d6a178c2f2969d097e12ec34881572d8f3cdc3f256b5979a2ea40c18b78ad532ddc5b78dd316b5460e0b29182ac33017c09d806f04d13dd635986b52c462fecb5a845d0e0e130c25f97b12c3211043f296a910ae5b1c31088292ee21cc49e385e1012a003c17680992f160194bde8f7517ae2dfc5928aeb2f7702b46c74f75af7a5eec7ba57bd831e048abddd097138e28c4bde816b031e5eeabdec16102465eee405968caf6742a455856c78d6a1f945fd80570bca20e404d87992d8d5aa65fd8057088220ccbd9879900225aa2bdcc80b16655ede4058b2caf6b2e142fe8b6eaf672fec02b88370f32003cb63c0112d8e5022b5ad69d2d6a5e4400857b18d6a1bfc3c097712d694f1e32a93c713b15ebe80e97790caa20dab0cc6530bc65864b4e57ad90d61ab43a0955baab6073abd5cd8f02a63c0ab26d64d15fd5ea69f3907b20495e9e10180e124f55e96352979eaf4743fc4b657a19c922bb2626cd9d06723132bcfc09100695e761ea8b44af2f0f54bcacb471c922b52bc9c37114f95a662fe8ba69a5f0d5418c46b39a5e1accb4c9792af231cc41578736ade7203c59a5699adaa19242f195d507951ace69784410d665e42b4bce370ed64b464078b3a9c6f203c59b4d8d97c21faa359d6230d665a646978711097e12ac25d97430986015c2208e372e5a4b443f18d8d29ca5e2ca51cd9b1cbd36362208d2f2c461accb4c8711097e12ac25d974300ae130c71b972d08b615eca518d8ca5a334bcb1186b32d321c4402b84bf09865bcc25584bb2e8638dc22092d129ca176c9e2969728114f163cc9092a5a334bcb1186b32d321c4425f84ab09765d0c02b84c31c6e116c96884410af6363604f979500ca363402b84411a7e350c72f8799059a096415b822d05260e64bcb979b2f324f14592579ba78a2c6abccc73d244d5e5e9e28b209cbf003c72f5795817a1fa44e48d3f1cbe5a563cc94fdaee201ba968c441294617b42ba92d129c9528e2bd80bf018e01943f489c91a7e397c3cc911500dd397ea04801112da397c00a4e37888236e423483cb00c2018c2f490412856050479b974f0f321cd48a094fd0546215cb9687e9139232fc71b94a304920d84b4b960796fe2c946f78aea9c6f0d5418b8319024e0e640dc886b2c0e5a5471b89e12f11) (ReplayFast.packedGroup 6 0x34be174937113aa25b44ec89d70fd221ac4e481b91a7e34bc9d786ad13be25ec40a8e58ade35a2c83f84bf1d8615ccb3e97590c4247b476697f70b42191cc0098030dea5bc432495e0b0071c6cc1289d512f639844fb580180ae5a2c761907f097e15ccb3e85a12fee47b476697590e226004af38621304559f635e84612939585e4588996a0ff5a2c2bd80c7302e015c761907f248a02fcc0e9759302200e403780712cfa1974890946ea0ff5a2c2bd80bf018e4ddc7618057300613dc22d85e30c4241fc4ea806f13b201c44bd95c714eb25bc038806f134e4e2453a9550a0ff3b0cb45805726ee15ec06380bf20fe600c27b845b00921c5cc0696173041600e1749804a0ff603417486b50d7a118483f936d300560361748441301a1c4422d94a326da53fc0325817ad1615ec05f809f26ee3b0c02b98173036607c37986f523da5fd4c0889d5134e25ec4b589f701ba34eac0fc0571d865a2cc0d857b302e02fcc0f871b2eb21924323949f304b0ba435181d50412591ac0dc57b302e02fc9bb981b303e47b438b80492eb25fd431086473042608e4ea89a712f625bc53a89f6b0430ba40ea801104c2081c16a838f06220922c0fc57b017e031cc0ec2e908b66012c0dd817017e031c174871108b64db4032838f04be096ca4f86492d5d605e05f80c7301b0ba42309805a6da0194c01d803071d5a2e76180572d16140c6dc8dbb26da349c09f9804b003192401342e585ca0922b45cec300ae60047668441301a11a423380612d161c24c0b8f5926e2606c1cc9819a08a2ed43568c4113c660645e6581b85d20e3c0d391e6b0332074b518c109eb327ac4b6801513b2275c39e8f590305605e7668bc3302560564d8981185d257a2b45cec300ae6004c0884411d9a5a2c9b89530a9472754037807129456046761805730023b34c089813abce527ac08c6490bc5603e04f8d8eac8f591c008580d9d864916174980a953f0ba41dd9245153d602e35a87e4ac1f1924b0750778f0241dac04d37100e2601e39897910f45601635e82e908ba4db4a4e838f1a4e4fd4c01c25f2e39600617484f707964db435e838f1a4e527409f93f504be096cb3f57ff80e61972bfdd0410af550de5e28bd316122d5c934c76b1bb91b6636c8bda9ecf41744e24f4b9d122bba761c21b2c5930965258b0e97db2f7cacf4bd196a22efc5258b0294c35e440728ec28db32d045e3926917a9086e10d805714c21bac37b91ed08ca119c03085031f1e41043f2857b0db22fb2530c05704363d2c53097fb184a12fc255870f17a25b3c731883f272e0cac1ac88350c424afc5dd8b0917222c947b38aeaa57f202ca1b8b0c9ecf072c75392be99771cf47b34c25a3da1194bac80610a06528432a904102825d3c2bd8ea50f322fb63f9883297a3298402b821b1e965fec5e884410e1e2fb465d8b3e97db086c38780571e962984bfd8bd1184a17b44058b35286a2ceca168b0d165234945f68f60984b1c3c25f97fb17a215ec04f880b166a2bc4a1a8b3b161a2ca469283ab06823092bfdc7092e8a20ec01391ed00c2528441986550f1e5d3a5e8cbd123da119438a80610a0659041ae8f8f20820c5a5e8cbc30e1e2f4459f8bbb175e2f145e98b092f932d5c13697c787aa0cd447e89171a792f46387844110162f42970caff24ce2d325e8cb3515e22ceca168b290d5a34fc4dc8e3d0ed220cc59c87f520ba2a044b34a6184363d2c02b86b50d7a11843f28a61107e20d4419865517a24b84be394e50bb65f24b1152e1907e4b843fc97fb1f1e22bc2f457c9af225da400782f2af8f15ec82080952f5e0bcc95dc79900212f466a283592a5a15cc18e4a6184363d2c35a87e50e061c1437e86bd00ae2f0c22092bb0792298497094e527125f1cb818b2b167e2ccc59b8b3b165e11dc29e849f126e31dcb118bd12f225da43b49072ae07202cb8157c78bb620e4bbc87990e5a56d6173829294c3086c7a586b50dfa1c143f2805717864aec381844114c25fec7c785e902760bcc0d997c894c34e242bd809f14c22cac5788b3f16662cdc59d8b0d165e2ca423b853d07565f1a530d703013e5bd45308bc1160a2d4c590834105fe23b4600826c94c35bd404f95b516022d3c58e834105fe350c48a8a60aff71fcc41a88332f5e19543cc9699801e004417955b5adea027cada97292d322be45258b46ad335fec57a8af308ee14f41969698aff7292c5a184770a7a0cbcb4c57c786825a668b982feab6b2e9cb4c8baaa5773bfc175896b12ce00544ef896f24ce27627a5c05704362f0c22097c71b7211a423383cb00c2018c25f87090e1e3d2c41f8d45106656d497d8433086e0d940cc4f4baffe5fec95d8b35286a3d2c59652bbafb2202c5dd8b0925762c92bffcbc32fd65fecbff8b7516fe2dec57b8b4516261cf46e257ffaffe17f465dcbbb16122d5c59281cb197629a2bffc80b175d5feeb2080611f1e018c3f29041063606ac85657c98e6e588abe3c21b0d6a1af438191cd1b765a740308f8f0fc933065958b3f16662cdc5968b3b19822cbabdac959127a202cbfe5711af6a2e42b80d70116ad5a665d78afd16965bd4525566997a617f45d552e7ad322f128f3c31b062a0d7c0654f8f9e6e17a25e1c83d25cd1ace1368af6843758b4359821b17861bb46dd86b500ae3e3c5e580571786)) (q (ReplayFast.packedGroup 6 0x17a41c287350f022a8a172ca131d8634bc02b8feb195a0b9462285e30bca54ac4c4803500de00cc038803913b204f412f8c9f0b3e1cac5e18f23106a275c4ef819b0fe61fd49bc80c912f615ec73289ea8e571e8cb6686eb23d90b963108cad00ae3b0c7f58a1306e634bc80d8bc32242194cb8289d712de27dc00a8989006e00a4492806f0066276483e896d2d0617a47ad87e3071e242c12f872b106649ac3fa883f05ca25aab41c96d124a00a41b991ed0e1e4786935896aa0fb110438191e1134d406e02b8ec31fd660c27adcf5b0e6d32b602b8ec31fd6284c5518ca59076406a551ca130dfa3b0c384982494275a0cc098ec31a5e015c2208aa314264d04652907d2db23d0476689d5131201bc0388cacadb311049a096d92e0a528a83eca13194a015c761968315464d04220907d1d9a528a83ed6831426329402b8ec315464d0422085e107220bc4a514ca580ae3b0cb418aa32682329483e965109ee3b342f483850e6a1e04a4f507d994a015c761968315464d045098d2f20f94d069b885e1201141f61cc907d1e823b344ea89892f4625aa7a0c7e30bc23d0283ec441305a13dc83e87812e0a1ccc392825f077e019283ed82d0bc260741cb825f04ca01941df96ad0e49329655186212d06604c7618d2f00ae11047f58ca52ca21c3427b8ecd13aa2624488892500de25bc4d389d900e20ccc3f589cf138e24f45188807138a194c324955113ae11dc7d091db1f32127c2998c4a9fd70bbc7f54ca5b026284c38b84ab097e2a8cb418ec31a5e015c2208ca50f025c14ba68724994b1104c0d84f70bc20f2c1c883930af60bc412f977320b21c9403281932681284e551968330263b0c02b84410d6a1af40728a130e021c1c83e982d0bc2402465296d9b05a178480480e507020e5c13296d887030bc41c08c2180de308283ed83320fa329632986492e0a329283ed82f300d284e35e86b515465a0cc098ec300ae284c83e86ff303e60ce1778267200206dac0fc0e5303e60c6c0d982f8bc260741c8581f8f02194cb82977113ee27544b793bd92d6269c23b93bc94271ad455196831d86015c83e8a13305a1784804981eb05b17a41c2873694271ad40728ec30f025c14399977100de284c46e507d8d7a1ad4551968330263b0c02b84410e32117c072907d3043601c2f0982120130bbc804507dae0a4f1c177907cae0b0bc409f91812d592a8eb4198131d8634bc02b8441188a178ca9584f709c2097c551982d2ca25c141c782ef28e627540378cad866632b2b82c25f188a314c1de828d305e5c14352949eb05f4d948b88be1195b32b472f582d954634bcb418ec32a56097c2f184e13026015c2208713305a0e3c64f92c10f860a4ac16cc4518a60ef414687250d4a41f6847907d00211c964ea898912da25ac87581cb0e492a8e69796831d8654ac12f85e309c23114c0980570d6a1af43998769305a1c1c551838f05260bbc16c82cd2d3627544b789a717c21fac65989f6b05b3b0cb41952b04be1ad43998769188a604c02b982d071e0bbc4ea896f260625aac16d6831d86314c46e582b85c21f72c14cbcb2f331fa4b31d663138d5e0e10382b6ae7f57b45d95683abc25a0cbcc8ec300ae5cfcbc1870d23da2fe4008878f04c2081c16a82b6af073b0cb4197991a5e015cbc182ef2ea20984c0b838eaea71e3c4219752af07015cbc2573f9d865a0cbcc98131a5e015c389871109865f3cc1486550022081c09e84412f06116c03281d3059a0924195973eb0530bbc220982704b60e3c1de9740b04f178c2f284f7027a0192b41d6831d85608e87c96aab0273b0cc0989cb14460044c115825a3da606ac11d81322423b0c35098219fda527a890c9cb00ae44843c884ab1faa1232c0fc8dd303b0bc4a4f581b9d9a527ac0bc3991d516056197803d01ba33b2c09cec32b3e04fcc0689b0b02314a429686e6b01b1a8c9e4580585de600e3519647041a0042bcccec30d6a5e64acf580184b606dabccc13f2e761f92baac7e52de30bbcaf34df983fa37e2b4fcbc716162db45c98b5924fe2bb2754cbcb163e2ed4754912ead1708b415b567daeaa2c22af3c06f00e25a7a9efc0dd27bd4916b348b7aa0ff273c6238b67177e28245c54a9397922d445498b02a013099c1cb4d2f9d86015c174968b1a5e140c2ba94e526da4024a4e4d2fad163b0c1748057088234bc922907f2bce12fc2b985a50fe61fe48f684652eb20c643f28ecd00c606ac0f489a700de25b44ec807113ee416437c870b27d620cc00a84770ed21cf451055e79d865a2c174857b017e579c3f295e90d4226c2af3d68b0af602fc9bb907f1d8634bc92280572cfa47b4232975929425bc4bcc95e720b15e66328848f27e2166aaf3cd2f1d865a2c92280570af659f4bac91ed2bce5bc6310857b017e4ddc17493890caa1f94b7889a712da27644b7897b13ee1a9c23b908512c2259469f8c472f32384400a870b29ed5bc69b881b5208a2ed49139663131959f6063924505d2116c9b68065071e1f9412d825f0d4d41feb458d2f0b6e225c05f80c700ae2f0c761924520fe47b4c09507f85d2116c9b6806529fe527a697cec32d160ba4220907f097e15ccb3e91ed2eb23b34b788d2f185260528f9c2e90776584a697c62105d21c5c6979801037207548f958018e2e4ebc2e886532bc1) (q (ReplayFast.packedGroup 6 0x11ac2f59291027e5bc4c05438184361bb435a846b05ca140c2f684412d3a17ac0ae91212895086e1728503043611a41c08ec2ae1305742f5565587d649baafbd7092251512e89497092dd10e0610d846b05ca140c02b838128961c0c5e1969d2e6557c65b9853d16b5512e1c086b5043611ac172850300ae1104afb84ab097657c4ba196550c3e04f4964944b107159569b285ed0c22019494885df24da0bc49c455f78d6a086c23582e50a0617b4220969d0bd60574890c065252253121c0c6b5043611ac172850307021c0cb4e85eb02ba4482adad6a5179d47869b682e923cd0e0610d846b05ca140c2f6805708820e04032813d02d24b241c882ef05e217acb3f84e104ca4e221c0c05705ca1ad48f08381043617b422095df22514e268b880112e6147862358057004e086c17285030dfe5a7423585eb02ba1ad4890d65100c937e60fe8af69a5f57dc36a43838a9a091a10dcd2f0706086a35ec80b166d0e0e35e846b05ca140c6fc92131a5e015c41c8769106a20fc01394e50aea17b42208373195a119425d870f23c204fc2ef9389208a0e0c3f286a704b60e3c1cc8907103a27847678e832bda44821c1d2c105de0e0c1c6806f2b694e2609f837326ca5d0c7ad976922ea50249f5917f206a25b4014892524d547861b9973b24da51cc178890712da00544b78029124a47826fcc46b1a5e015c35e88390ed2009c172860d0ade1104382870330164e2476182ef05e200544fb89a712de275c4b5853d08ee37e2afcc1df063134be76182e51a5e015cb2a4cada93a0ba41408cac9a5f5d1435ec2e529ca11ac281805708821af4afc982d1d8634bcc189813027e528c177825b071e5414ba05831a9ca60c43f186a524da04fca5155f98d7a0b94306856f08d6140c02b84410d6a117c9c48ec3305a60c45e587e9139e24f4afc58318c1a539412f92910bbe4734aa5582d80ae1af423580268d7b0b9402b86bd1d865956b2a95e0ae3b081cbc75655a9ca0e043f186a524da04fca4f4381a522097c2ef84e12e7649b41c08392aca34a44af04725807200d42ce46bdae3a0b9435e850300ae11047618d2f2ca21c94b2a58138bd65cec93682f12cfd1c96a72825f2e3e1f8c352926d027e1c92b8ec6bd05ca539430a850300ae3b0c69796512a0a600cc098391071e04fcb8e5813a5820bbc1788a1300e251bac01d50504be3fac0f593408d7b0b9402b86b51d861af4af0971fa9ca1cdc2ef973b303a49b29a0c2dd2a0a0a4a35ed4e504be5c7c178980a88d74d041728503305a11ac381846888d760b435e86510ca64d04c0182e50bb6140c23586b50dd6604ac17cc4904d960b635e86530c8a0b942ee80570ade5394761926d2e760bc4551581bace62f4a8e6d50507253c4629e82c71e22261283ecb67175239cc5df506196562ccc7398b368d7b0b94281906108d20b94281934120c21ad435e91cca0c341849a0980305ca140c83e981b304b1bdc232581f9e3e2baac0dd80320c241f417294e52682015c2ee850304360dcc93682e92e760bc4232870f28e600a4492896b002a27644b6926b12dd41f617294e500ae4d045e185dd0c421bacc058ec32e760bc44eb801513ee41f44b7506185ca140c830846930360b94c0f94e4b04701d432e581f85ca177402b981eb0374184b6a82e4a0c30b942ed86b53036418439895e0b03f3b0cb9d926d05e24162c0dd3410dd61ad4c0182e50bb6191cc09d8072bc1600e9a0974585ca140cba257e3af722ebabf0c2af05561b9a9e3c12306e14d0617280571d864d0428184412fc211a4c0582f105de4f1ca4f57e18bba5394b9d926d2f470bc44d8573b85de096c1cb571fae76602a9a0c2e500ae3b0c69785db0bda11049a097a30fc60bc4a39873713aa0ccc12f94e52e3d5e8e2ee83973016097ca728db8aee716fc9bb52fb907e10dc97d8832ae371694b8d55f9abf23042b51d6a317515dbe17483bb06b25cfaba6c807286d5cfe1c782a308655b665da8b6716062c7c5bc8a1715c9284ea828a1300c93cee8c18f3aa47748ecbb75509aa121a42b41c2932a5e1f5434a55739bf62b62814d029166908ce169843104660adaa7fcb1303962bdaa11d7870e35406e4e38a312ec132b69b6838e9427095cbf1472b86720cf457944678a3e14b43ee42e580ae0b9423397852bc113dea3d8a0888cf3b0c27b82e521f217a41c1813d0c420e6450983731a5e608caf48cad0caa194c0088f5930161f940d581b1203611a42338063097e0f4473183650e562c7a80dc44120361c3c4838b1f157a29ec5df8bb5160649ac5e45121ae7e3a2457f501b88ca1c5403183d1272e0b4c1b195729eb320ec7c14cad85ca5782395cb79171638fc57244f785ca3b0c02b84f72d5e609c17794fe89ef43e476695e10caa26c4177942300210b965098ec300ae0b943958c450bc654ac629828d09ee20e439487e489ef13dcba284e11d86527c35298032fc12a8e83690588e57015c76193410e5618841728399142634bc2208aa317864484329970513ae25bc4fb80151312276483e8f5912da1cf4356898d132e28c447b8dd3134e12fc387857b12d6027c0e583029547015c761934130362a8c02b8ec32682284c2928f4123da1bdc1c087e49547015c761934114261ad437580e507022372395c2e514263b0c37e870923da) (ReplayFast.packedGroup 6 0x1940c9983eb10f097c032521da22a27da55ac75309be183c28449a5939e311cc4c89c91a7e35bc68b8d430c421e9c55a8807164a2dfcb3e8349243a53c49c38efd0d621da43ba8b5709e2621c4d2863d17216266018802f0da52ad654a83491569625e4279895900e2eeaad7c5c32b5d624e26f85089faf16a47eb41f7991607dac43c84d0aaa16a4c43868f0eaa5c52c09c5b5302562462208e990435444660683b922222fbac47c281121109f613e89fa9faf271c60089cf188e07f43698fd7064d4556319915483ef001c0fb847f0da5623622987470d59597687a89a9830e19c23a6c3490e9a26a444480af060148760e583490fd6272469f86b10896273c6238d43270e47bca77921ca9e3072c1a487eb139234fc358938709e2273c6238d171dfa274c4398d4329e21dd44d283e504fa59724d2c34909362694a77874ca9e3072c1a487eb139234fc358844b139e311c6a1938723de3d5490ed4f1243a0c02c45c157032d62263069352b10f21342aa85a90c8a488cb8a868eb10b336c2aa85b50c1a4d4ca8487c702ae015c0cb84cb022a15e2c41c0bf0afd62063f489cf1e1e61fe5e48ba921961ec2c3ac32b30ea420ac3ec33f15a1619671e8b02909f213cc329688b0f719142d48596b0ef1aec3ab9368b0eb030418e44b38b3e12cc2cc519190f64642c38d85b29ca47a2c36c477260161a60dc8cdeb093031cc245865909e58f2c10c17702e203fab1ac60d2fed56ae19e8af092931ae410d484fb0421aecaf08757250e213c09e82e926da5c3c478c8f10729213ec1095e1250e1d643ab98690d72252438396bf027a051c39d90971392273c4e38d051a863c3c4f4884f27ae56acc3a8acb148a2a245ed8b0b16b258d45938bd5058e0eac9e7899307be0f743d981c70a2213ac44753d7aa0a17a439391cd072a27e41e982ef2e31213e84b89c91a0a17b40b49715109e56ac9eb963507a6619496482a305c54f5e4038bc516124f5c5e955abb0e2201c890920d87c22d5a4a4c9492d7d261e29e920c929304f439d95ab2a0a25242f4872709c247341f895c492931c640a385ed02c61854b8a80eb109e1fa44a489c9138e0f4c1f88cbf1a0a3004c368acb148a2a245e38bdb16da2c9cb3c8bd51762558440e8c27130e0c8474a850b076205dc1018201229561b6403986d30e70ccc59255ab8e762f843f589c9138e3414518987330ee2f1c5ed8b6d16b22c9c1d58f612a561884ace8b810bfa374cad58c10b0f3374c5c958778e762f84c3987eb138e27a4c3acc090c4254aa604d493100e2f146048b56b0e71fac4e48d050bda5c54c36987197b62d647b08b26b0db201c5e28b6b17a62ebc3b5986cb0df0a141c7586d8a7a4992c35c5ad1b855dfe428868f0b865dfac34d82130cf1d44af05865886610dc0c7836eb0c703041b858618bfa2ec2c2dd4e50bc960a601386ff0ca61884c145845b08a2daa761c70130b60f4c1f98ec2b0bf0fdc0078cb2b0b71a7c013865530b6210cc2ecf832cb1616e3f19731027e49b41c883d100c205a4c2cc4e51d99614e09e83d0b08b2d6c2fe8b60a2e35ab462242119e12015c36387010422614a233c78f05ae0ada108c701149a06e437f9821050e0a340ed89f9042201c4659802708ce20a442182b727d245fca048f6d07566112659c3d307ee4fac8b8971722e9119e52689f9004e119c3298f8310664fac8b891752aa21da419e87ef1966269ac2bc65528a9613ec278390b0ab2dac23b8b90b0a74f240f3585187a65c62c27c5dd004d61368ba8ce927d560ce15b801093f30bc44fc5821b066578434e985330a2613c4e2984d00ea6084b1b9560b0a3614403a98212c6e60e2c29c69d05de4dc4133984b09be138439981db00ca1e8c09e963720116146c2689d4b09f578434e9833309e01d4c1096372b85608603a9820b09f5784c1987e9139e311ca498807178a1dac36881f10d3a6134c0489d909be13841778267036e076c399952b00ca1e8cb1b92c8b09b0bc409f98430bd658dc270800eb0974dc413381b709c21ccc15987a2b09353942bf565185d204fcb288c44b08f5e7c2be5845a25e2622c21c13f188a49b41c885eb29ca5c540b484f90c3d6106a72929f8afe4a7c2bb583fae2a60eac1ec3bd20026002c1dc695098a1a4ac19d5e130661a74c12929b2ac160e60079170b067578478d98332bc159d64e78c47100e59d2c1bd2c90c3d4a6e3c2929aae2b183cb8a58338e02015cc195835900e2daac19c69d304a1b1c52688070e6660c63c29408b05b4fcc2cf582589c21e0c39858138c1a15dac05c35315d55d162bb857f018a1742ba0c2e9002604fc62280bf2ca2184c0f2949cae67184ca4e4893a4da53920dec1bd03ee224aa17c063285d5cc634f89b0ae4318b44eb571f8702167ab28c5eb09f24db4aeccd27072a0ab4135544ba4460192890cbc516122f5c5ab95d916493b0e5e58be12e4111ae14683d087031a7c01a42e586b229f202bc21b00ae0b9428186eb3049015e02b821b08d60e0480388390f3651c4a3746b596da2ec48df8bd4870358b4172846b00ae0e04a7286b50bbe49b4c0987e328951ad61c0821b08d60b94a7285eb027e48f4b284381870236e4172438188d60b9402b86b50702539476191210bbe604ca25c25f2e3d4486172838104363b0c35a94e50dd2)))) (q (q (ReplayFast.packedGroup 6 0x62960ab85e4b1475394c2d85e309be4fd42bf589b8d4a6094c4d8010847b059cb87823d062d62764ef93e931371e14bb85843909a3392410c8212c7909760e9825d052560c64058b2a9043188442781550e1a208439d875503ee1fa44e48d3f100e5e3e5dd95bf96d6375c5bf4821909e2084c4a4de989be4dc2410c1550e1a20846f496090c4207dcb32825f00c656fc35281d305de4454bc79341306156fe31081f704be018c891813f05e2610c4fc85eb077a138442985572aca003a6f4c6210c1a5f54622980b224520860aa870d0c4220843f489c9197e273c6238de92b7e54aac4bc9eb0bfa275aadfc6212b7e099c13298970c3e137c2f5813f2245625e09e85eb09c2003c89155bfb12e56fc30f5897827a05a41ca87e3304a4a6cae25885a2a2137c39b580380ca4db40b3831ca8ff51fc0325721827a17aaadfc4df0e6a1e0c3c295c2a2a30ba4adf80649bd350bc6228de916ca2ddc9738c3c9bd3097c89186a505de44546f4978e9043582402b862102aa1c3441097212cea2ad4310825f05b6600c8a88c4522461a940e982ef222a06dcc18c76903e22f8468e580b8d4a4a6c00851518bda4542c01d505300603aa8a8c80716d645445bf5803852627e40dc81d313fe269ab90c057156a59949b680652e42064c6724ab58aa62ad2b90d7210472090c9b7566587820b6cb3248218c42055438687bf104259d6b8a952a9043188412f91150e6a2084622912290434fcc31086850b2a1fa44109674ae430ba4c54936d2cca019409e8395055a0feab32c25f03be0a4a478c2e926da23c231ec669181a14344a6863c82ab0554b5e5627a11e2752a84c13f05e234541cb8265001d423e35282ef211d4f5e9b88feb09be5412985c2f1308538b60288c0d12a238b290ec775261538b65f785411c59208e63784548c7b2fbc2a081810cd90ede9b8837b827e27520aac84f02aa62520fbd4e52a55055642787172bc207dc88887a706f60edc39d87550f8e1f2444194e50c7a1d340aa8b01270e2c720aac84f0e2e1d348a494e50e763f5c411815521d6313e62798909faf2c349c38af0904704f49eb474da9ca612406396268c7b16d434c815f112d0edeb0495e103ee487402b837b109e1c5c88887a702aa0ffcb1e880f100e29045638b090c7a2c94b3e8349270e1fac4e48d3f1a861ac4a77830105fa13c40a883b68c7b3684c05882284fb61240324155900e304c5208ac716122d5c70489cf188e3f5c0aa8b252cfa1d320aacb0916ae38244e9887313a221d41a78ac7150a290417a863d1b422bac72c81892336102c0aa827ca43b015c42798130e2d0dee42787172bc207dc888837b2c1144463a984df0aa2116c309850886f757840fb862106f61d54a72985b27ea366cc48857e86f7213c38b95e103ee188488880572c7a201c4108b091bba2d5c1bd878330610deea828621243a0deca9582dd04be4454b32437baa0a539431d980305ba0deaa78c07b00fa10325eec5e531062f742bf5353881a4db417483d3314d4876310936d05d218ec622952b23aa4454b90921c8c77539412f863b0e6944462da860d19b64d4ca8497d50f8e1efc426815700ae62140cb97710af202e401c41f783ee5822749c00f22e91d369c3834f1c12272469f8d4305fa3d5435883a909e243b233fc50d0d9d18ee2ef839487cb137c2a8850883ef213cc4a863b03ee19fc1f28e932f650f967ed83e50cfe213caf087172c7a201c60987e916ae272469f8cbf3122428419e89cf188e27246a18d3f150a290424a87a70e9a208c3a984df0aa214242f68f031fe3112c6468e108e9b2904592967d1d4653bc3a64823b1460f4c67443e58cfe07dc42795e10e2e38244e489d11a7e21d4c4897b31fb638244e78c471fae62644e48d3f1ade274443a8cbf069e0ffc24a87a7100e304ca788b25263a428413e83e5104618f4367875309be154428485ed0cd214347f8427d938e27a440789d310e6209c13e8775222119fe19e95e1109e1c5c2aa95af3136191cc4e98970cfd512e441944ab14754b417498a517ed19feb1e880716ae502442695050f0a0b5c1f8867f086d62764038ac6b12f1e9c7ed83ff0fd6273c6239899139234fc6b79896b137213c3f589cf1a2e578438b989d31461fac4e78c470aaa56bc403989b16ad62a69b682e9314f0e44c52c38f027a621ac51cfdb0fd60ffc4e78c473132272469f8d6f0aaa56bc3d39897900e53c4592863d19d139ae4e88875139234fc0c48e6b0ce213a435641f783ee5822ad7c75300ae2ad24fdd88d181907de0fb863b900e2c220fbc7e90c76625c4278717067a07da13bc5410ce107de4e789c91a7e345c24a8807158e2dfc5d781f713f6072413b8c7a934b034c07d41f7939e311c7eb9899139234fc6b78cbf0c5a18c4319915503ee224231dc7e9109e1c5c2aa98970c4257844e489cf1a7e345c6239891134a2ad4ad788071fae626c5ab863d069e18eac4dd89b31431da47444fd783f61ddc368463d87a65d5c174936d071e3fac1c8825f03d24fd418d463b939e311cc4c89c91a7e35bc4e98873197e188413e8fd7172218ec5bf8b91225218f4978888e84fb274c43989c91a7e09f2894cb7f08a644a4c4fc4f30d5956be2aa989d069e0d4c54e95af1519627603e807903fa0892c4dc555109a626c3aa9222b137) (ReplayFast.packedGroup 6 0x97c4fc95e282ab24cc0aa8bdb0cf61c346c4905517b22f1c5b687e9138e28c431098790ca255841f88bcf0f0a54247b3d08f138936260aa8bdb20aa05544278bbd1266188433d870d16da36245ec87e913922f6c5e38d3f16b24b044299891138e28c47b38b272fba61e41d58bcf0ca2558416a878504ca580444186152b3958063ee91870e693d9e5de870d16da2d649608f672e8a5394b328bce9ecf2ef43108b6d17b22ec4960958315da39642f698831ece2f3a960cb8108a2583270ed6790c1a5fdc9604d898cf60554499870d16da2f1c3228b9317b21884547467b82aa2f6c33d90549467272469f9891302519ee4278717092a05545858bdb126618845de8bd9148a2b2c6c4867b176228cc2b08e1d164e2f3c0e58349270e44443f5873b0e8e1d24a8289c9138e34fc51886b11e4e2e4c6378fd180ee3f42793c651318138765de82e907761fa4c5d89c91a7e6244c4191d50cba14942968bcf18ca2712519c9330c42213c0aa8bc717b22e042fe87e913a221d43358bcf1c3a2c9c1a48a329c3b1fa44e88875138e28c460089c9197e387409e813f1106632a70ec3bb05ea0ffc3108d2707a60fc419e81fd2ac20c9c328816d297a2e4a33dcd8902aa213c38b893317b2191c42685552ac20b5c70e8b0b177a19ec9c38b269c3b0b5c39d8bcf0f0a58c233dc6472ac20fc45de82e907765cfc33d8e1d08da273c62390629b13213c38b849502aa2c2c5ed89330c422ef45e38bd9148a2b2c3d38b591b1258cc1a789831392273c69f8d43188e62448c78f27176258049c88aed1b42458c59353919cb206243008603272219bab00c621148a2b2c5c0988d0bfa4c743349391981a25342a085110cfd3c9e5ec963313922d645ed98130c8e55843d38b81179e56bc793936d27213c9e5de8d4316162f641a78a89148a2b2c59396012672158c793539185d256bc132839522a2178409e9680926705545ed893320a94d062de9376a5830cfc576493382aa24cc9608bcf188a631ca8289c50ea637a2960c1551266213c9c88b8129ca184c5e783bd0eaa097c4fc93412ed227140e992c107294e462f6815527222f6c4278bd92cf228ce5de8bd90fd227245938a3316da1c3458593870396205c66f539182aa24cc17483bb27226324c5dc61529ca2f3c441825f2ed20e529c8c93307760554c648155170224cc1dd8bdb109e2ef45ec85ed31762ec43f489c9197e62fc195833d16161c345b6939113fd62fe0aa884f177a2f64c5f870d16da11449f158bf909e05545ec8717092a2f1c5de87e91616273c6238a89148a2b2c9f1844b191a418a0d3c1e90356069cc4258bbb1762f3a13bc881181a126c4a6818104ed618612d81d92a5d24ce0aa884f177a2f6c6c489e1318641541cc8bcf17b224cc0fb875505120f0459397dd319a2f643f589c91a862f3c0fb875500c6183442982fd03962c2c38697690bd613842ab98bf0fb960061779800aed3177c09f9769138924ce5ed8399179e2f645c08933319e1cec148881d2cea6182c67cbcf319b3114c65d89b138924ce1cc8bcf0bda05a444198cb26da13e49b889331389632e59397dd0fd6272465f8d43187a0bf45b681cb0e1a2c2ac61c15517b641544278155318663265e798c7988a271413382ef072a04f4c62c8833135630e5ed8b59177a2f645e7880b31862d026c4c1551b122f62c61c5ed17b62a245228acb0f4e630c39d8755110607dc0b38b810fd2272499c8e2b164e06e454d58c3b13663044e284e112656306c4d9561138a09944fc58bb8c225c5444198bb0f0662fe3c29560b17b0bbc1ca58bb84be44544fc89c4b1731ac465c93ceb16f0ab41c858b580ae1422b5ec4db0a121ee429756ad92060c9a627c257071d19ee21b84330cf6065419580470fde313c265568191061e14849566f86aa077c12455659cce3fb2919c3452b39448e3868b66a0371fa45da89c9197e366e5b38c3d16f1362e6e989a691e301fc03d867082ab5784b5e884f312a0554b1e48218c1a15dc2bf80c7110601945ee82db2cdd086e30697f523da49220aacd8b1042055438688070fd2271c5189761043654244ec908f0f72626a10dd8b50436201c41087e9138e28c40aa870d1b3623c44e48d3f2ec2274443a8c011a862c941e988270ed2406c91989d9188a5ab41f88be116ae214ca779122a4671a941338c6505de1ccc270873b0d5e06e46aa9646a2470f4c5638a851482022409f8c451d9a3454b5684df0aae559439d8883265e1ab48998147089e48ca80dcbaf0e1a213c2f694e50cd21d5416d825f222a14c44ec87dd2d02105c4fc48f19b360554b3288f129ca1d4c26f93711d9a448a10dcd9b1042213c0aa870d0c1a086c924880720361fa2924c60d24912aa603f8079155211dc251527988ee421210dc21b23da49e444148f1acca23c2c5ac1550e1a60d2c59d505314d23c6a7298a922a201941c5984911e2086a6cdcd9b2d7956be2a995ae9b37213c0aa870d0f4e201c5208ac717762dac5bf8d9b08a227fc3f4827b139232fc61e97ab09e643b2410c8212d7955e605c9578b163080c36856658eaa59921dbc3b70bd562be1e081df2b7f0ba418a4d9b9b3656fa410c8212bc118fe0bc863e8a871d1c40d8abd146a2d9c5bc84510c0e4bdc6068879129a00fc2a158ad80e21392c55d7150d2a)) (q (ReplayFast.packedGroup 6 0x1c4c33d801f009a2e4c5ed884f177a2f1c0aa8bd5139234fc69281b93122274c43989d11a72271c51889cf188e3c3c32f873d1512291456596bf0e221254389821716b2214440584bb16822e04c468c93125e2bb41a8897712fa16242c380db01ae28ac56181c328c528ae4408c0d093625343b7853f24c925f632f84950baa188449a826f1bfa05ecc1f49778c0e4b6a49ac881181a25d443c864100866082497c35b0b86011449786210b12161c069846d145604a2497c5c306b636249b7404d909e007c5de89c91a7e62445ed815517aa3494b9e89c71802341432f873d2d7e1c4438985d50c8a16a40268b27101607345a088252bc224d45768973170218344978cda92e74bdc40c8dd091d725dc4be8c0d11d613a43d892a30f6d24d659385a906c20654022812b025259e404f80d32f3e0c8c64395a504ce0f4c7974825964e29145658b592fba0eac7b08c8709de054c2b18970809b213c0aa801f17b62ef45ea8d3f1a4a06e4389804d0cf70d54067cd2d20a9013642781550e22191400f8bdb0e26214440584bb0cf62d0200fc84f312a5afc3f48155019e007ca498807138e27a44e78c47178a57fc5c8876b1ac63f3c721401f82aa033c00f884f2d7e1c4438989350fd20134a498825139e271c62389e9100e2f145758b25179a1dac6b1834b104e07c4b1e83d32a1227643528feb04ce0bbc1cc9869036d2096b04876b100e2ebc5758b2506963b644e489cf138e350c6238c011ace11b44128fdb015a363c7468dd10d5619849324935909e055438987112d7e007c067804d100e2c9473f884f02aa1c4c38896bf003e033c0269493126a201c5e2876b008a16c44e489cf138e34fc7878c4713d262446b3882708da5844b1e83d309965424298941f293e1ec439d9370926b201c5208a85158e2f145d78b250ed618c41998d1d0fd6080c10089c9139e271c69f8cbf1a86311c60094ef1ace4554236882516fd013602694932c121dac40387e9138e27a441396112c7a0f4c1dd95091fd62762498c5b12e2624d2026c973126258241aa82f50b06125410b876b100e29045428ac7175e2bac31886330fd227244e78d3f197e3c3c62398912202359c6b1880f009a2cfc5bf85a3315e53942bb404d867e39d4101914d1122013464597ad089611fa4b9c5b1008a5c4c49a96090b62188449887e91392273c69f8c473122359ca108e56926b560c9a095972c2524c64038bd2819f213c0679894925f46642bc40cfac12055442796bf0e22201c06787e917a61dac4e789c7188e27a45188d671ac6209c236892f1dc624ca497c6450b521652067c155109e5afc388892f2d7e033c3f4463f840e55ba067c1551fb6201c5e9876b158e290400f884f2d7e1c4438985d51392273c4e38d3f197e3c3c6238c013122359c6b1846d0a2624c4592863f126644a42c289350cbe0d840ca85c3008a04ac09484cb013e024406785310ace051cbdf860b80a225cc305463f958e2a1432f85d50b0661ec0698597040618fa498c621126124d6575833f2c6124c61aa880f167e4b04696492f94661fa22cbc333064512c613381b6803f055442796bf0e22007c25898952c12201c5e98b570b2e2c941a28d9d139e271c62389e91802359c2368c09104b1884aff88250b46393c2ce45978fd2201c5e989c9139e271c69f8c4713d262446b3963b1b4211b4b0885970c4230222cbc1f70782097c4fc80e9181257fc2d185968963213cc4a884f02aa1c4c38896bf003e12c4b048fdb0fd227244e789c71a7e32fc6a18f0f188e27a44038bd31ace2ebc3b5910116ae2c941a28d1d158e2a14520910f29de220449795ff1266209c90e905f07c6126a497c4950b0630243b591010c6218cc24d892f057e5f5a258d609126218842584931b12a3f6c4038bd316ae1fa45d789c9139e271c65f8f0f188e27a46b38d632c7624c4aff8c0892630ba40f88bd30ed644045638a85148212542c183e1104e35c43199611125e17b4622952b293e077c12f86a5036d24be2b38f03089611fc4988935125e21a415f81ff0f6621743a080a51101007e0aa8851109e5afc388801f097662544038b57164a28cc6ce44bb8b6a1834b1a88970aee031c25d9520803f055400f86212d7e12c63f489c713d2302200fd609109e6254b1e95cf02aa213cb5f87111fb6007c62284b112661fa44e489cf1a7e350c7878c471ade6264a499611100e1dac8988d671ac62d5c8948b2508f607c4a4f8345033e0bbc3528267036e53bc88781b9181512c642781550e22007c42896bf0b521a3c258987b17c2034c3f589c71802201c78e8b56803f5afc2f6971504de58cc49987e91e0627244e789c7003e114c2258cbf1e1e311c4f4856731324874a4988070ed644c46b18b57164a417c61380af110221640ff849aac675afc3f489cf138e311c4f48c012926201c6b38b57164a11b41a2987b1812034cb18c8250645573eae7963cac1b057c0b08316abc72b4c4058aeaab9f213c0aa96bf0e261c443f489c9197e3f6cb0695cf26da0f0c2a7977eab9f578462282e9293e075413395e32b9e0c6ab06c2e90bda183cb8a856726da077cbf8467b8cf65782960c1df03aa5c54b6b4d898c1e153c3474933900e2e4233dc67b188a54acbea949f0782077cae286a52c923faa33dc2e90c22183cb8a936d03be) (q (ReplayFast.packedGroup 6 0xf4c83a826722e213844ec89eb12de00a4488892513be25b401a8039312e1fa46538339139e271c4fb9389188e3004518844b28c130be11e801f25ee599461752f780ae1e0403284df312641d43e88832985f08f402b871707ca019400f82e90f02018c88a83c11816629c4b789df12d60f4cab1423da546007c3c0823d285e210c53a8c2f02d2058c67294bf0e661cc42ed88373136520a768c84319ca0c74c4d81e8985f50bcabc861e94eb0fcc41b85dd17ed08f6951801f047a2dfc768871710162cb497b8c2f0ba629d297bc2e900c205740b494fb314e4604c128e9fac8a3a7a617d42f20ee30bc3528f8330ae3a7a768c23d16fe4a8ca17801f0e1a202c59682e9034e55bc9c9970f185d3a7e00789ea985f0ba4a17878120ee187c35284df13d61cd496d80b7027e0274132805d245d08f6951942f003e1e0476887170fd2272465f8c2f0ba64bdc74f816929f61cccacb82eb04795696c188b6aab2f05a4134806f05da08f2a7dc1690fc608f274fd42f0fd2272465f85ed0f0241dc30f87e30d4a137ca428735004e3f5413485dd00de03b474f52f785d229d40b4823c94eb50bc2f6878120ee187c35284df0e6a099453a94fb25b617acc2b862126624fa472c924a94eb41dc352805d004e1884998800f14e930be1ad8c2f25ee059c0b48163063a075411f812b02421724a90c0e700694bdea17835b0f0241dc30f83cd0fc61a9426f83152cd61cd497b922a985f0ba4617816702d259aa617c2e906b650bc2f6878120ee187c35284df09fe1cd4a908c2f275d548611c823f0fba4b6c7ea819b0b924de2768d2a3285e007c3c0870d1da255bca90816702d252fc399890906e20c72a90d42f003e187ca90957989be521aab7c70d285e007c0d393932a4201841b89802aa431f443868047285e015c00f878120ee187c35284df0e6a4b6c0138fd520d2518e2e684ca9da31c34951801f1da2518aa7bcce915e5518ea17878128c6059c0b49049297e1ccc484976b063552fe3f186a503d25c3aa31d42f0f0241dc30f83cd0fc61a9426f81e90e6a0c6c13492f7816e01ba768c01f25461c343f489c714622724a1782e9034e4e4c97b970f05d250bc83b861f0d4a137c4b692c1016e04fc04e8b871da217aa9c9c2e92e1e50bc3c0861f0aa23e0cc1552f7997e1c34951942f034e0ba424a801f0f025c3c83b861f0d4a137c39a82650fd2271c4e88a3110ea304496092db00ba009c31090a92812003c9f4955129ee161c9f58d0f030600a41a7843d19194b6e41694fb0bd54b0632985b10e4a039c25952a3803e48763c0864923bf2104418515587160fe27e7c0c327250a5e6238f0f0ede1b4414b87b29f8b0c0435585689e5f1dbc3d491df17dd3c7660589c4980b029c6024ee384e60bf272bc6af180a1ab243fc87f1259393e8cc857a9c870ce41ef8ef89ae32c341a58ad29817097c4fc4a339896358a515c9ed104d23ae23d8c4a909f04fc038429d8b7a15da0aac28d05120922067c76b0d5e263469f8c7713721b3c7e287b0809b156c265401f909e055438996bf003e2f1c5de8bd517b61cf40268bb1053a033c59384bb170223ac576834b1db238a440589cf138e06e45a08c471802578442889c5027e28aca8284df294128ae178813f13f20e44156825f29ca45c24bec9c5027e542468a83f12ac123aeb5f87e9003e213c0aa96bf177a2f545ed8bc7009a2ec4389829d019e2c9c25d8b81148a2b2c4e489cf138e34fc6238c011462349440581b91682578442888eb1726324c4e28089027e0bc405c809d01a61624317967912eb4c1c23d897397e60c92497ca5503ed23ae41289c490a31a9413382ef036e07c436896790ed20c841e98fac904b04fc178957889771cf42fe87e92b42272465f8d050ace0bec40e40cf97aa2ef45ed96bf06aa56840dc80ce853b007c0268bb102aa2f544278bbd17b61cf45e38a89148a2b2cb5f8711092a2d6425d8b272fba36741d58e291392273c4e381cd1a7e34146238a312e7a62447b085ed0bfa18043018c8717022214606809f125615e422a85bd0b4610f4b7b8b930b0e1b4c14e91768977007c0268bb102aa2f544278bbd17b62f1cb5f87110e26085c25d8aed03121fa41a895a1139227440dc8d3f1a7262444058b41104a2e4c4288b81147e027cb99857e90a31fa44e48d3f03121cf41a889d310e6455c4e38a311802273c6238f0f1512291456585fd12ee62346498e590c5e5162412c7e9139234fc68281890e7a0d444e9887322ae274443a8d39139e3c3c5228acb092a17542c188251702168c2be91d5013e17b4080932d1cd6010c1d791e4904b0d4439e85fd12ee623472c8881110a2a5c4ba887b0c8619ee02195a28977007c0268bb1109e2ef45ed815517aa5afc388871306b61fa4ad089c9037234fc65f8d053122368425d4641a97e539225dcb810bfa4cb41cc8c2f06390136b5f87e90cbe055400f8bd5109e2ef45ed873d178e291456596bf0e26085c38885d51392273c4e389d11a7e32fc6828d431e1e311c5188d392e7a3494c48804d172612ec59381cd104a0ffc33d8aed0696404c4b98c9311d62e0430685b50af2027c75686411c9119ee5ed8361032a170c022812b0cf6604c5c0467b813e2c9c2b388192cf2321a25dc01f17b6213c5de815517aa272469f8d250372) (ReplayFast.packedGroup 6 0x1a943998a6583661f921f2d0eb1392350c84c95dd07ca57dcb7386ab102e202c17e8b0c904302ec87589c91a86208400f8781185e4bdc09e8bdd0caa487400f989b17ba5c1432a90990f024a044168399254609948bf917514ca25b2951c7330fc60e5a940c01f0f022f7432a9705105a327c132940922fe4fa48ba896d03964dfa617c01f0f025c547d38c2f30ae4876c2f8832985f007c3c08c2f00c2137c6f490770e6a1f8c96d984e985f007c032813d17ba20b42ed98a70fc6415a5eec01f004e344cc2f4821803e1d343c0911503d60f24410985710665cd49c94821803e4874a17874d07921e0488a81eb2a5e0964b6586552ecd1d3600f8781222a097c399873509c208b41e983f70c77003cb8c422d9e82009a05dc0bb045a220c3aa875312121d34232422d803e02ec3c08057045a1fa4484863b10862084a7292f70ba520861aa890900c659940ef83c51042339418e80c50331242602f98488c771c3402b801f0c76018c26f861325ee410a31dc78100ca5994410863b2e8a194c5ee463b83be59943c09115138e300431d8283183a1cd496587e30bb6177c05f809d1d564ebc06983d32a4a0c8a31dc1df222a18ec18d82ed259518ee05f92ca845b015c05d801f0f021c5c88898131b4208f402f822d108654b416e92231da206642a584c5087610dc2be87e906560f4c1fa80bf138e45d4600930c847b1d34032422d803e02ec38b805722221e04116801f0f02445402b823c88cf176c9e29392847b1c5c6d092cb06e22a02116d1151b420ba4c54936d181618ec1e983f700e245d48ea9643210625bc4fb897b01ba07f44e38c01064d02ee00f8781045a1f1c3e588830eaa3b443f489c7146202ec1e3823d0e1a0d54672843302be0fd418e81d5185d08f63c0823d1c7207a40d589090e72138400883f508cd08f61e3883330ae61d41e983f5001e613205dc01f25461e0411687c71da21fa44e38a311392341469f87530eaa220c3e4873b047a1c342e4928126d25e3c824839901760bac0ea86a509225d0c4198d552fbd02ee05d8ed10d6620c4310858901a64b9c0ce816b02764b2a973c35b25ce049a05dc0bb25954da63aa88830f8e1e04a7d88331062615c2ed873904c6520a973c23f06394a06386878105d204f48a8918104ce45367688c2f9062615c3108469801e55446c593ea847b007c9518781045a1f1c3a9875511061f2439d8717092a08f4617905d08d1412640e8a4790165faa234ced10fd2291c02385cd08d2132c5fd8492985f059c0b48c2f20913b463298830948f03044e38a3125960bb409d809d0bca034c0738621148d30be19583e58fd6273c62389c91a7e577435e96e71ade1ab4405989915322cb47f88af0847b1d4c3aa888305d20f0c8a8890926d2618c18d422da546007c3c0823d045a210cc4d83e50e1a0b7c3ee8c2f00c22fec2ab4c2f90864dec2e983c52ac6066467245d3aaf201921f2c01f254608b402b823d0e2e0f94a9685d31da21fa44e88875008e4dec02f878103d230bc399948328c530be42187e3062a20ccc2b96150a6230ba768c05f06ae03040c78ed08ba708b402b823d0e2e0f94a96801f10864a8c3c0944b00ca14c43ea854b222a1fa44e888750ba630be42188331062420c1e983f50c425bac007924b312e19a22e9c357087610cc0bd83f52812003cc4b8671249508b611e801f0f0230bc2e9822d0e661fa44e38a31313641d696580bb2c324b2c17685e5013a188432980d3148f1624359cf75172108b661785d3047a4a8c00f87810fc61a945fd86b30e1a4b2c05d813b0bca17a404e86530e5e003c16a9601105a0adc11694f701d91ace35992cb01765e4a359c05f03d21c5c00f80c1258229f418d92cb0656056c3f485e5013a271c31080d3180228c42c497bc8ba730bc11e8057003e174c03284df31261f44a4345d3803e4a8c83a87e9138e28c4617823d0f02445452386b317f64b2c38681df05b6123c2e996cf229a009c310800f04b20adc0f8968d101650a28a6d2cb04de0f4c00782952e6a0e648a68b73168a4a0456c514d8fd2274469c95252d22271c51889cf188e24f44e48cbf28c24b9cc2297111552626423b8ef71412374c9c486d302ee145c5758baf04024532a30d5a5187a5ae2523c781222a5182359c717092a011c00f8781222a09bc95187e9139230bc11e80570f4e1f8ca3183d325960224841964306e25b944e789c713a229f448b8d17188e300451880930bca1884329968d2f7a291c5bb86b31689518e00f802710663f5483487d128c541d6617823d003e41d4ab1907700ca0f343f184df208259aaab1c781222a077ca3094f786b6564c05b92caa0eb30bc83a8b77168a2cb4b338af6a0eb007c3c08057047a1c5c1f28065222a09bc617907528c36094bc59393801e4b2a83ac01f25461c5c3f489d310e6274443a89c7146230044e78c471a2e272465f8d3f092a0bd43d387e325824b2c04480b714fa0cacbde8cfb148e57741e99389004e159c35e96e72f7245743108c93311a5ecc2c48ec12979291e9028cbf19f621d469f96eb271257dc35e96e720ea53dcc46844b0d5653c440592f1148e2bc29c4c5fd249941d69028cfb0d7a5b9cbdc94f719266234a78880b25e209dc77e8af0985f08f4951801f0f020ba4617806100be04f4c5491512302))))) (q (q (q (ReplayFast.packedGroup 6 0x44c08881ab03620922973d6a31799458e00f885f2036311405d85e327e6458c5da8bcd163e2d441a287e914364b9a8b1c3e525fa165280dc0bb0bda458c80d544b979a2c7c55e8a7b146a2d4499c8b78a2c71c5c3e380570f7e007c420885f01765394309826f22c61fa44e88d3925ce077cc57949d06560d6c9c8c09f26d14e265ab8baf1722243c575536993ae2e2a973c9d310e6271c5188c01139e311c4e48d3f10822f845df8b8b16ce4b9c23b86d3063e3bda973cbbf1716324c8aa51638c26539438b801f1faa0f4c1fb91632b06077ca4e921d8ae252ba8b1d69b0a1609bc5f087eb1392271c4e98d3f180221cc8aacbb5177e2f3458f8abd14f628d45a88ba916ce55b470d932f040638028a6ced10966615c3c7922ea1ff1da43c793eb0022003caa88a09134d3f5e5048b5a9c4f5d3c7134d9b9b362ed2755c6531da2615c3c7969a9bcb1554324983b2c1e170c6c5d8a5032d347e3298ed130ae009c3c796930b465a6a641cbbf146a2d445d48b0315ca463c9c84bdd86b60c724ebcb5117522b94487c189147d217e05d962288cf0e6c91943e5896660b205dc01f0f02119c3e380bb26f60f92262c6490c22064c34a43e5803e20c432a934b2d9102ee2338755003e0f9405d86492ce902ee00f84670f8e0f947c187810e7602ec3d384c50fd2272468288310caa217cb8293e9281245fc00898971ec1217e32a85ed0bb620cc63283f726d11316233888307ca007c3c087c71da21d5439d80bb0c2a07dc5fd86212e0a20849f4917f002213141a2896d0e1a409c8ba44c58fd2271c51884c490430fdc3e8d08f00dd13169f595510022362a1f2c4670f8e007c3c092e7098a119c39d80bb0fd2272469f83e52fd6202caee870d2f1d13162628467003e1e043e38ed10e7602ec2e986212eca1c3431dc63b1016577231dcfd71669174eaea8c2e898b119c3aa88830e7602ec2f686152e2a0f9626284950e1a0f92262c7e91392341465f8d3f2f1e56949c496e7103a453461e82fb1625119e233921d003e119c421989b1042015c05d94350ba62fec61786490c761c34262874d28111316ba984c50aed1d36007948d22fe45d44b683a521fd18ee00f88430f021c5ca3082df0fb9174e00f8843286a1e04c4d860d0c2a5394a2594610e1a152c2e985db278a5b222e9c63b106d119e41080bb003e1e042338ed10ba61d3438687d117f620c431086492e0a626c3f489a7313a24944c489d7005225b448889f713b227244e389d1068a0eac69f8d43146221d417e8c8729de386c8ed81c523b245bc60347d18f021834a72861328c20b6c3ee45d3803e02ec41084670fa2217cc4d86490caa50d43c08057121e1c34bb3989b03d60f240378bdd1d56174a5eec3c90f025cd4419490f8e2e155c3ee82d52d91217ec4d86490caa50d43c094e519061c345ee47d1803e50a4233c82100ae02ec00f87810fa2217c1e4890f0e2e379432a882d3136119cc4996c900de347c03280bd0afd347e3e98d1f04b25a2a233c65508ce53926f2c85f1042015c6f28c2f985e17926f2c85f003e20843c094e5222a37943c0939309c21cd42f5915500b9379641094e510be02ec3f489c91a860f2468f81b917c245345ab8b3f1bca2c928a6cd3f2dce1abc4058817225e2c32755c13b017a15e40b585bd0339347e12c952e99071954a7285db278a5d9a617cbdf0afd243e05d885f0e1a30ba42fc01f104202ec3c0874d042e1c3442f86210ca620b4c4d87e9138e28c44879705134e25bc6e989f6921f53942ee825f2545217e42087810f4e07dc9b2826f222a097c39a8eab09c20f4c9f4940924962f843f4917f27d65a6caa8800f267e27244e789c713a6320c1d589a7124a25b469f8c47180221cc5048e1b265e102414f885e8e9b208405d801f21d642643a689c929ca54ac6a1970517f66274c4d898912da25ac8b189d89043007c3c088210e1a4534487884305be1f74a1a8d1f28c350a432a8556a86b018403185d29a3f1e0442186491a3e20dc1fa96c897bb0b6c2ab87dc921f007c3c0890f1da24534410870d0fd2271c51886b32b4a50a43108bdca8531e044185389997e159cbdb490fa29a2084386801f0fd2271c51895a5121e009c31086530d662f765ee92f79ba62f125eecdd30d79243ec4d801f105a02ec410870d229a21043e98bdd0fa2015cc4983d30fd2271c60083c92d964b2c03982ad091e17945f0890f027650ac032819b194e0a4c35985c9047e048c940cc3f2bc52f761e987e9138e30043c0942f17ba4b2ca42948309be177c39980650fc6059c04e80d317c20c8a8a6c01f26f6208438680bb003e1e0494087e9138e28c4419878107ee626c8a652e78c9220c2940c7810f4e21043f489c9139e311c9409389211e50a497b813d2546099401386552e0a4b9ca0454298f02423c3d385ed1f4e327c13280270caa4da60079368a71321043d383f7105a626c9c4917113b24b9ec4b92e6a71317b47d3936905e23d3c3f25369a5ce27627a7c13f1e9e27e2973c925131227ac4ef802912224ce2940c7810f4e445412f87330e6a138411683f722fe4fac007940927d2626449289eb1222625c99c4821803e20843c088433136615c419863b87a60fd431d521da6f6007a410c0bb104230beaee880b286a2c349bf8b2887cb577452383e497bb) (ReplayFast.packedGroup 6 0x85418b8211051e092426384c30af9084602b87350afa242c263824880ef007c11687bf13ae007c03b87bf045a1c041db8e6b19660842735c077045a007c3df9857076f007c1db8f7319674d94c1c43b78f8e0edc73547bf845a5cb23dcc78f07ea20da37fc47708d309b46248e10845b01dc37f801f0f7e1ee431086550ca61fa44e38a312bca1bfc3a8822d301611a23dcc0770f7e007c37f87011d8e3b0c7b982119fa208443ad87b91dba32cc41b4fd19ee6007c34f985c9ee7007c3e382110d3e60a41fb96589d87007c03b87010dfe1efc76398571cd739ac00f87c71082084434f8ec328c601c2763c69d0f021d449b287331572099cb4d9551001e4ef49f54e6b803e3aac73582110d3e3b0cba089b09d571d743b0813d30b539ae34e87810ea21ccc12f81f695731a74c1247bf803e2ae432480770dfe194c32a86210f7e1fa44e38a312bca2a1e34e87810ea250d4a3087332ee25664911975304d11efe03b801f12921c0455c87c70f7e588c32a869d0e661cc4bb885db0fd24b2c4e3800f1462096483b9075150d37960ab974e9b2b0794a7297449573007c013801f157201da68fc4f90bd5320e6fc8320957325244ff962294eb45fc1d2948c93ff1e043a887cb8d3a58dc3e1c73324561b1a03bc7c300ee007c3e589d79eda08b45e549af877647ccab3422d845a1f1c7c1422d84ca1e3c1fb929b045a1cd24a6cf6d0f1e0fdcb139705125f0bc444947cb803e009c03b801f0f860fdcc1c87cb30ad217e270823d2e122fea3eac4e1125d1f2e00f80770f860fdcc1c87c7076e2f2a3e4c3c130c10ede27083b68f8701dcb964717874a3dca1f2c62f17e508f64419824836b188433440bb8bda17a203bc0bb176a007c0da88431b3602ec03b864910be0fcc42188370ed22efc5c587e9139e311c11e8a0922462c0a03bc1b5003e217c1f980771086366c05d87e913a221d44e38a31139e311c49e89c9197e34fc42187a7177e2af451a8b7917162f345d492e72d6a3aacc46856708a21c346498b03231e08f4310866b1d8e19a211ed8a1106d01de00f81b51086366c05d8bbf171601dc324860d3112178c5b391ed0fd2273c6238a090ed220dc1f98c2e80ef02ec00f81b510862f346cd8b8b176a15843d3881f0fd2272469f989107ca1c5c24a962307e601dc1dd91f317ee3f2c21b87cb0f861f5416e883714ea08f427ac5e10a1101de5df87e9139234fc581918f138e28c44e78c471a2e28d455e8b1f2bda0d240e5938700ee3bf43a38c0d00a226bc4968455087a324c3bd86ce87cb007c0da88430176366c5c587e9139e311c5df870d16ce28243b4962307e620dc310966283f72ae45548aa0836b007c1f281b503f6366c05d87a7103e2ed45df8abd14f628d45a88b7917161fa45e689c9139e271c19c8d3f188e28c4c468c9309ea2d9c3868de5160617b40fe94c50da6112c64644f588ee28242288dd70da60a7c3bd97ab0e9236521f2c3e50e1a12540fd87e901763fc21f2c1fb003e06d43f489c71462273c49e8d9b01763aaa0fdc3e5036a217c00f81fb0c92183466d98892fee178c09e8717032e1a543e487c109ea20dc9b680650716077cb4142bb81c649ea0fdc01f036a0f946cd885f01761e9c5da8bbf157a29ec51a8b5117522e2c5e687e91392273c4e88d3f188e34e443a989113ae12543868da11606320ca918ae5231e18bc3158189057617b430086030afe303404f8bef01f607ec2c286d2857706244e48d3f231e274c43989d110ea39ac33885411296253424d8c0d0576495a4ebcb8b0e2e5d14a72861303be62bca4e832b06b6027c4eb43e5803e02ec3d38d1f07ca1884324901a8a8700444b643e59a3e007c0da80bb0f4e0f9438690eb1392150c6f285ed2895150e1f2870d1a3e02ec87589c90f4e4bf21f2cd1f003e06d46cd80bb0f4e175438b821707ca197c5da8bbf163e2af451a8b7916ce2e2c3f489ff08a211dc4e489cf039a5314bd58d3f197e24f46eb92090a86182a755cbb5177e2ea45bc8b671716579423b845128da1984a6243e5803e06d41f28d9b8ca645347554d1f9b36007c05d8d1f0c9218342f191ed179a2c7c5a883ab2465347e00f81b51a3e02ec7e891558c425e627e8c01f036a347c1f2c0bb0fd2274c43989c71802273c62389c91a7e2ed45df8bcd163e2d445d48b67171628241a28769143620dc1e996630c5645520dac85f01760f947e882e9003e20b432a81b50fc9224e2ee88929fa3007c1f28621108202ec3d38fd120371fa44e489d110ea5ecc5e68b1f14f628d45a88b7925ce4ce27e8c01f07ca194c31080bb0ac21fa44e489c71462598c24a870d213234fc5da8bcd163e2af451a8b03171657b48c79027039631bc3a38fd087cb007c420885f01760f9424a870d2036458c3f48ff1939e311c5da8bbf157a29ec51a8b5116f22c0c97394c506723fc2a31cc45272350bcb28516385d21c343e3805710821fa46d089d106e2420c69c8a8122c64e442bf8a7d06320764a72516381d212ca80dc3e51b371c3405d8bcd0fa72c7c5a883ab1d510f9600f885f0f7e1f1c02b87d3108202ec38b901b22c60f943f489c9197e4b9c6cd43e5803e0f94ba25163803e210405d87a717c21fac4e4916325fb4b9ca2543e5988a3f542f285e307ee0e249f983e52d361f942ca80e900e2)) (q (ReplayFast.packedGroup 6 0x2b62a43c70928db1c2c025946386ca06542e293789ae7114418b8315013e06e46b95461834a00daa06d40d0b31512e0d1962319ba58f29deccbf277a15921f5c3eb16594ef69de8568a86b16ac6a0940d8b2a4fcc97e46ff967e2dac58486ff16ad4c86418932110694ef60a9860aa6cb0cbc5915321933e504297ec5e3296217aa960c0dd06760c92955c3d5227548ce2b38c05815e30120d1c1a32e5908461088b1ea447149c272512397822d4c1368b049f2b2efc5a8826d16053b564e38c01171630fc5724ec3975206245724ce9a82220d263dc3d5180531c619c8b50921f2ccc5948b2f121e2b4a5eec56716592f46146815b00c91c0659b8b3b15e22ca41638700957f11ec6498c4a94cb13bcc4f49d7ac82139235dcf9517a108466f38b508347068cb1141bb85220c6a0d1c1a3037608443b489d68423068c3b481bb2ff1068e00f81a30376084441888452bb9084600f81a304221a7403b81bb129220c441c884507a63b1c30886bb0fca179404d905d2ddd1aee87589d310e6202c59d8af1161a2ca41d590d48b9f44a4b8a85e284d31e5c63841bb84221c1c03b81a30d3a252400f85d503765c54bea848f157e09a45e98bc516d62e443f48477139e271c9808f0f180228c4bb081771d862b1c542865f103e299441c8b5707a61f2c39d83390642080c54b8aaa84d3007c0d182110d3a25240dd87072e2a01dc13497d5091e2afc2f185e509be2f7c2ac8065028e62ac0ab815b108a1a442e786bb0f325b2235dc70710721f2c63d86bb17b931ee3f489cf127a07ec4e98873138e28c478789c9197e0f4c3e5873b1016284452d8b3716762cac5968b2f291a5d8c5868b29159a3bdc14a8177152e0d14a2d888e957f167cb67986b0fc9291e2d680e884d325248fe82690e31267e29594b486ef025c76a85eb09f217920d1d62304220ddc38381a30ed2267c4ebcb0926062f124cfc21103460ddc38387692ff11c0663d8af086ef007c108894900ee1c6413481a30f321e5cb4d8abf003e1e5c4eb4269b14606ee0f091088347291c5e682111292448c523807704d22c2419e8bc503fa1c6459f8baf158e2a145208b7f0fd2267caee8ce91392273c4e389d113a62e441ff83e907ce32fc6238c01146221d419280e119261b4cad4927b06ee1c040d181bb21e91c060fe833d18020c940708a3107ce0fa4708837724f616140de94bc84d3291c03b821112921c1c134870122462afe5b58bc5172211dc5d78ac714822dfc3f49301139e271c07180e1127a311c51897fd25ee110c3158abea2471a748b18c2e948f588c10880772246488c383899f0fd2274443a92ab148e0ffcbfc880b249a48cc52d8b3716762a64597915d1fe94aae03b922304221c1c00f8857106e0f4c919c80b166e2bc4ad58ce8933f1c042429421133d488eb11801f0422252403b871904d22994b1c47c38d3a1f0a79cd7711e7201ba532c83110720fd4210841d0f963554008800f0d764c82380c01f10621c0442b42698d3a01cc27091290e722994134518f95320ed28b1c61529ca4a1c88482810e651c067ea870107ea12ccb4d5123803e08444a48c2f0c2a448c41c512989c22952891d6231d8f4a1c3e54211803e08447638831281a3b0cb114f5f8f2e588a1e6c3cd10692a2e2708a8a9d8f084400f883510620ad4b1187bf8f2e5b121e6c2b50966317ca5a922e84231fa41088bc51776007c3df884516ae3b1c5bf8b3f158e2a14520807717a6197c38982170e2217544e489cf138e274c69f8cbf1a86311c6008a3110e60f345c8912919260ce41ea948b25e2001c2258f032f5a53bc30543cd938e30044e78c47178a16a4b67859908da034c367876910720f4c7af42118d7a007c3df88451d8e01dc3888211079a1fa225bcbe927d10f363b4865f092a12dc4e78c470b523534b674283983a0a0c1e644b7938e28c460089cf188e3c3c4e48d051a7e202cc4c8b3514222cec54c8b2d165250b45978297311a1ab46498339089652241ef886912a214fc3db82c50802516430397888423007c3df88451d8e084403b8839096e1fa441c89c7146230044e78c47139234fc1e9880b31322cd45088a99165a2ca4a168b2f0d5a324c2259488896f0f4c03b87110e26007c2d484b32d9e3554069922f096e0a9c89187eb2c860cac5f092c103aa0922891c9c71802448a8a6c5e50d2250ac0c893f0a247202c7af8b288f7f1efcb11507784e61eca83ac00f00224aac4b6501b84f20ed27f8c3552dc13f4613c8f7382a20ed2619c4df18653b1eb1187bf1cd718342e947bf842201dc00f88570f7e39ac761c799281139ae41c8cb387ea50223dfc01f00ee1c4c10887bf1072275e3cc96c48f7f215c1fa8421083a003c886801112da00cc00a96572b411c061fa922e84230844b11422d97be15e2108c077003e1384108822d048e1d9c5fd8701108a50ba380c01f0f2e131eb438838848f141c2f1422d80ee0844270801f0f2e01cc38887310e6a1f8c352922b04d20a0c41c8bfb0bd601c402f83d30bda50bc343942b17be022442282470d0a1a2418d84b702461fa44e48d3f197e578c1db880b285a5b9c52d8a99161a35c411643b796fe3764592422d965a2ca45648e568423138400f879700e61c443898bfb0bd6183430a94e51e6e2f7c0a0885700260b6441c841d082e) (q (ReplayFast.packedGroup 6 0x548ca014e6ba89612cc0d1956f10db33d4259944b03465b94735886d167e2f4c5dd8b6b17222c945d7853d2a462d5c1cd96ef1412266c4d08e831a8624fc4dd93cf2ffa1aac3d856ef896621b459281a3289633d4b728b3f2a462d5c196839b07aa2dac5c88e6b17762f4c5638a8514821da43b688310fe6174cb71857d013e0bfc47988ed127a3004b7b97fcaa4755e45e6486dadce5bbc0d18cf52dca12cc7ba873d1cd6202c5958b0d166614f4a918b29065a21b43b48ec490db0eac41887f30ba617b4b71932d0afa21b44f056f7888a3be2a91d52316713126624895e9d8b3b1450456efa89659cab75c95f18922822b72c1a319ea512c82a8bd317762dac5ed8b9108ee359c4cd947b1a7e2ebcc488eb499eb12cca2581a32c5a33d44eb870f0b5e165492096ad907e5bfa8bad175176d500eb808b3e93af275c0d14cf5896658b4a2581a328061c3cb568b3f17762c24592832f03fa2f34abc8b5719ea4d12b56c1a32adf1c3c95f5403ac5a068ca2585d5280629045638bd317762dfc5b58b91232a197c41e8e312779500ea25962d0346500c5da956f2d5a2f0c41e96e190621e641fc56d781ba381aa01d62d0346512cb39873d10162cbc5968b2b08a233047b2876928055b2e007896cad5b5b9cbdb96730e7a202c5998ddb16555a8e2f285e327e65a82b45d2d117a95a0e5bd8bb71b922da2b3cca41158e2f4c5dd8b6b172258c49de566785620852b18cbd30ed62f6ab0ad055167e2dfc5ed95f9975e2bac5ab8b252eae44ea1dbc3b715d5412e28387668e2f1cf438b47cb9702256c57644c390162d02067cbbb17b659f406744b38f9612cc4a48c2f098612cc4a487cb0346512ca7281e52212412c3fa835925c1412e3e594e5096625240d181e52212184c26187052896412c5e486bb1799130e3e584b32896252448484c32bc11f0e34f905a8987252494387c289671f2c25981a30e1e5d642619622a59701c40378e26a097398ca9685710639130e0d1905d06ba4b2cc4182ed017e57e4a7244b38f96068ca258715209612cc2619622a5c320d441896872821130e82e92e10882015c22d84c30e761d9c148828f259e3abc4fb896d12d625ec356833b01ba07f4982898ca5c341742dd8eb51b4215dc2be80470c2602fc0265175a5c22cd2026c03900e20132825c7cb0346512c8ba961506b2412ab0ad74d179d412e3e581a328961c542dd91750ebe015c2be80bf0aee184c75a87ff10aa54b4825949ea2eb512c38a961500ae116c3b38291051e3abc8ba5615a896068c38a85bb0afa02fc8bad05d293d3ad630685b70aed1f2e0d1944b1d6a58c43e58b3f17a62f343828b090e062dac4a495790d3a2d5c16381fd04da0cd447f8f0f1a2e088411281b9007a1b1c575873b250e387cb0a47cbac4658c40d18eb50e0a1c0c3e59435178620f441887990f2e0fe45e183d3261e0044007955122ea4cc44d394b588ee07f4a5a47cb9d6a1a74b1881a30e061f2ca0687e50b66595eaca8dc3194d1f2eb18944b1d6a1f2c3b481a30e0a59cc381963d10162cbc5998af116562ca423b81fd004b14f416380250da91f2e0d188310fea1f2ab1fcafd24ce2d2a3e5c1a3129220c441c87f30f9661dc17682eb00de5c9aa7fd4ff165958f64059522ac670044b2f46bb8d762ce2b18d62303463ad438287031292512cb1390550f862f4c5c88b6b16122f6c943876b08ee07f4bae86d5296a51ec5759615ac2a2ebab13c69d281a1f942d995952c33370c2cf4f25965e2bc4569847703fa37fc79286d4ac2b0d7c2e280c1032256cab04c0ed01391f0e34e86c703ca0774a4784e10f863bfc03747c38f461f0a75aceb52c1212ccb1556099d6a4154259c1a3289612cc38789d7a81a1fcc41a93211062506415a969a8967068ca2587150b5e12cc2ca971325fa121492087e5107e1fd4afb86a513ae58faafbd79f14f957562288b6cab2f0a1c144831a9d6b512c0d185d51d6a197caea8b3f14822b1c5e98bbb16fe2e44acb883d10621da49de8b6b0e1e170458492b316ae5796c178e88ab2f2eeca258bd3158e290432f81a30baa2f6c3b593bd16d61c3cacb53bd88a228247b2899b0e821cfc9de5597a8962f6c0d187152b2e50daaead6e71d6a068ca2595d50e1e415441e88310ed259cc39e97b710162cbca1e8b2aabab3ad4a2581a30e2a170482a883d256620c43b4880b167650b45788b292b9f38f44cc8e88ab2f17049594eb5a896068c75a8bbb16fe46543879597179946565d78b9117a62b1c5428a4116d6114423b853d28265ff475b862b0c5e24e449b8d3f18ee31d43568a0904f64652acbceb5175e2eeca258bd3167e068c584962b2f9255e641f883510621e5c6594eb5ac46512c0d18eb50e1e202c5968b2b166a1144660556f907e20d441883f50f2e150e0078542aacf2e345c28b5d16de1cf46ed4eb5900e512c0d1880b14222cec5788b4114b62cd4a168b332fd607f4a918b29066a558c47e8e831d6a3a22ab1c335058e245c4dd89e11be638f44c9932d251a1dbc1d7908caa4720fc41a883107ea1e5ca4654ff96f62bdc9338b44a9f7201c5e354f79c6e2f1aa25c1a32c463374a259688a97b34cc13652cf818a0d7c2df92cea3971694a064ea79d4e266a6d9cdb3239552d66ff80dd06765ab44b454b195ee37e458994ff302a) (ReplayFast.packedGroup 6 0x1a7422086c50d8206e40f1873b15e20cd44c9870111c2270a9dfc9f510764efa6b4d67f1b4e068c4058b29161a0eac59c8cdd0d3a330422086c50d8206e439d93cf1ad24122b9ac76f233d5cae0f18c68ae0348ac39b567fa0aa369cb80880b2cfe5cacb99c35f14b15cae6d387c32e561a743f282ed12cd5cae0d18da728424b845e887f726c25302b3fc80b16522c341d58b33165a5c0459d8da7034650841968e6515a629642e3836729822bc401d82c703fa089452188d707a631dcc508838a9831344249852b098d2f463e181a329822f443f182ed1e6e018402f815d0ec659fc2f154c18bca17aca1784f90c3e53043b18167062e1f8c176967facfe1b02b84c36714b150ee2f2943b0bd545d68c290539a6638526d3d1751b4e414cb6a962aaaf355e4b1550539b4e2e44b158da7178a2eec5bf8ac7148245d432f81a30baa20f441887690ff617045b593bd2e022f4a6d3d1751b4e51144059052adab5b54a225053a0a65b5641e9240a17f212c2e290be9b4f5b9cbdb8da722ea068c4058b37285a414c597883d10621da4a1e8b2b0b82381c8294e15866e3852950c1a30ff5381e41e87fa9b4f45d40d188472e120cacbdb8da7287e0d641b183651a064a8459a8b8716362b845b180dd074a381a950c80b161a2bc45698a171655369e8ba88470346369c2d587fa9b4f45d4b8497b70656202c59a8b292daa17141af83671b4e2c3457892a116555b565948b2f166e2b4cb6a8b2b0b825caab6ac45108ee49fc6ff8af112c20d7465f8def1619369e42385551b4e1a3c08f96d524f95cae42385550d2e5c663478163032d5c268ba8847034620142e085ab0b8a01244058b37165a2cd45698b2f165611dcb848b29166e1a2c578970f81ba07f47645709908e20142e08b2b0b562cbc2e28ad3009211dc06e8dff24fe3b244b08af103e234fcb87824ea01f0b7c1288253034a53740f6843b051e403a345c2df04a2094c0d2821505660ac43ef868b08715076196833115a945d6b169175283a55e6abc9622a83b45d4b84941d06b20d8c95f541dac5a45d441f81a30ff945d6b849175167e2f145bf8baf16ae2f4ca0e96ef164a0d741af8b0915d60f54a5e9518addf2d5c5d78b3f07364aac57583672d0950768ba8b5717762dfc59f970903462004a7f8aeb283a58fcb84917516ae068c4008b7f177653fc575941d175e06245e98e8f2dde2dac2f6942f0a7a1144a6086711a46260c04f8ecf063a5c3e0dc8c74ac7f0cdc1ea8bc5175e06245e98ac714822e448ca8c3f01ba125447d890111fa32fc69c8917214203fc69e840b25e2010c1ce91e4a9ff2f142d985c72329507659f8b25175e4aac5bf5175ae125c3cb8c835d0d7a45d4b87971906ba5c24a0e8b332c7e2eaaa0ed7092e1e5c641ae94ff06be4d840d1972b283a508488e880b165650b46ed572ba9fe202c61acc3515a553fea7f8b76ae335b9c92681a310025c24b8c85b30b8e5edc35e85fd2ace59cc75b9830ae335c6435e572793ce21cc9c05719af6e068cb84880b285a2b4c6ed8b2b1d1e30d65978b2903122ceca168a5b153228442fe80dd066e5c64bc4928d075e30d44c186710cd614dc29d862f1102423492a829711fd30d659780dd15322844767895711fa28f43568bdd064a0c8c7248f4718695c6659780dd153228444f089e51d9e255c47e8a3d10ea1ab45ee832506463e747248c358896028c61a570fae1e5edcb9397b8ae1f5c24b8c970eae4f510c405972396523994569571986ce4afab87d24d2e12068c4058b2d166a50b45948b0d1bb63994595900b15a55c26b16970199ba588ab7fc5af2d355bde5ac961d164d2f46b728317063259045e856f5851a0192b77c1a3100216bcb5156e58126056406556ada4f6161ab1ec80b164958767328aecaaeb4b0c575556f983e2daaa7dcb5924de2bb489d8b26a9a7124c266544ba9f62f12987d24d175d4bbeaff97609d6f11dc29e8eb6a57b2c4c58d8dc9162149a67528c789daf159c0568ae498f3488c2f54c2597fa26dc3da49d796f6534cb0e486da2922bc459494f724d25a2a3dfcb2716da4af458541a3834612ce35e8bc48347512c0d184b310da1c14b16956f2c46512c0d1886d0e0658b44eb84b312921efc75a87050d3a1f946128c791b661fcc2df883507a6202cb954db38aee15f4a7280952212076c1794c79907e20d44188c2f07ea1e5c30a9722984b2c84977883f106a20c43cb8c248f7f512c0d1886d0e0658b44eb8705096631e45e1883d07a620c43b487bf16d62c245c88b2508ee3b5a3dfd44b034621b4381962d13ae12cc3828c79178620f441882b50ed21efc970879f16064c3c29385e30bda2c7c5c58db3074a3c967928b2a9b670cbc5bc895b1b662b5a3dfc1a3178620f441882b50f7d30965868aef28a25bd46124db39b662b9263cc4b32896068c436962d0e0a55bca2581a310da1c0cb1689d709661c14b1196732aea58f440594ff14222a645978a5b15e22cac5998cc12fd62ca4830832f03fa113422182c7075644dc05380af14860f4c1ee917710722174a6b876918f239d2521ca43265d55d60d1963d25dd4aa65e982c7175e2bacaba92a914a139ae4ad8ae499eb5fb4251486d8966512c0d18cf510da549cb1689d724821c3cb56486d834612cca25886d0e1e58b4735956f964a)))) (q (q (ReplayFast.packedGroup 6 0x52ca99fc345267d131642284c49f9f18547e7560780be5a02410c799104157e616c966eab6b1b2cada5579ae0a31127f7c5a11fdd545e1759516a8d71a6ca3555238a0e1d8aa3ac69f28e941e63529078aa170dccb2a4cc187fe3302a7dc6452da91ee642187b8a9ef0bd4b2d458f8a52163aa39c2e928e5014e1488052a98f30344408bef03fe2162a1ac62f26114fee1b093fa8317376433486710c5e062aa10d1dd08ad4c8629b866880fb01ec03e840ea62f02bc2ff9136a55718bc8c2c1810cd507fe3b781ff0da145363b7800d0da144763b68bee9133226c44c85870c5613621f1c3e30eee209a805d1c726fd3e564058b5695731d4455c4ecb97022d04a7d8bb09b4f0d9c805491d88da2472475c8eb0da135a65c08d6917a91f2e3e58b269ad32ef45c98bc717623adc5b64a018fc2303c2ab43a1a35234cc4af40598346369c1d08059288a16acb6a8d0308da1fec4008847065628041ae8d690d3a5c4c3f24d698db25a944078b3716522bc41f08eca94030e8402c85ab0b32369c0d196d5288a586c34e94350fca026417981a90d8a1b0c25387592e2a453202cc3a103462804195805906c635a4a7b8f950ff616642ca884901a611b4b45968922921dac57881fd262d3e5650080591b4e0e846b4836306b2068c2d7961b0d3a5a8c3f28c69285e06a40f34d69834620fc3fd83d91f29016650083a11b4e068c02c93611ad21fdc2cc8595230a5084a0692fd223a5c4c24288dd203946165008d690fee0e846d381a317a22f340d18da7074228046b487f717a241ba6b4c0590742068c3fd85af230a2f3402c83a103461fec2d78d691f2a577c8c2c3a12c4e369a7cac831264250643cc96fe9ad30e846d381a30ff616bc02c8d69179a068c6d3805914020e843fd85af1ad20f6459c835d06be0cac2598f9520432d645d88aed24de2c2ca5e918480b328041d0805920424dac95587f728194dae5bf96ef16494aae82a83a11b4e408402c936b2641408681081a307421fec2d9961507b320c4c2b878f2dfd0166500832b0742369c0d185af0ff616642ca84852556215497e83d90d3a1f9404c8725035206bc36286c3095a1d6438f883907a60164126972928065ca435e93ef90162ca459d8af1075607f41638a4287b30ddc80e84e507020f62955c3a10b5e068c3fd9021907658b25e8c5990d3a1d443f286c3013206a43924a0194022f345e88a018742369c50090212c4d2f465e895dea31b3c940f18253049e0b4c10a4f9580925d5c7ca8d3323192f4650083a11b4e068c40085b30ffa20fc41d8bd10d3a595c3f24a0194022f340d192ab0432577c500c3a11b4e068c810869d0fca31a40d482f30136026468a8a00a5570e840d188010b665f6c95593ef20aa57e459f53ef96b22c9c5ed961d17614aaebed83a1034620042d993ef167e2ebc5ab8b2525562baa9f7c3a11b4e068cbed88010b6640849b5880b163e5c8c599536b83461a743f28c6903520bcc04d80991a2a38ee2478ca687b313ec36043a183460e841ec8359043238ecb1549bf937e2dba792c1dd26d539ae7448af69c77068c1ec83a106b2086482a49db93c2276c4ab8bfd030611b49f743a3884209421d0c3d91b4e068c2ea94c70cbe42fc71d8b3f14822b1c5bf8b91164a2bac19880dd2a462f6cbae90bd185623ec1d083a3197e3764305d60709de182a71dc1a3217e38ec5b78b2f162a2b6c1d280ad06620bfc4768c012a16212c5e1902307a64b8a71dd0552af2068c85f884b178620c43fd87fd20460f4c1fa841b0b820cac71d879728a200440078a75266230ac4f54e3b8ed23c94a088b1f0a4238ec7354f259e4a2cda735c3a51cd62de2abcc1a32af24152615c0ad066230aaabcd0bf10962f0c4fa87b90ffa615c008800f14ea170419594512aa24cc44f596d7134d531e1ec9579298e4152a27c5c7289d531e1ec81a3107e20d441887fd07ea0cac1b296230f2e531abb3c849145e0b7c25c87e0a98f29d4a288011001e4cc4c4b895b13d54efe93f8b0887b3531c1ec93bf2c555d968d88bccaec717146a554b5969e2d1c56a8b43296a2bcababc1e306ba4dac129824f05aa0852ba6c5c506be2012a63d4c720a95cae0dc93cea98f4efc1ec548f8d2a622c2f353bf907a531c5e151b18d3a1d4436086c32d3a46c26a5c36710093306a0e833715a10f66660962b0346369c66083d9277e352c5e98b57178a2cfc5e6869d291e31a458481b9066a0b1c13681fd11fe59fe68b82209a972f4c5d78b9116ae2cfc6a58df187aa062406e83371c2a240447e8d39122e03fca8c840d00762c2415c8df0a91f1a74b954d4bae662baa1ecccc11a9658aa1ebc39b031202b41a1913b1b9644dc1ec83d711da23d46a18a3110ea24547ce840f17de0b1487a4d4b9b4e068c6608b7f164a2f145d78b57277e5bbc4008bd3167e2e445638a8514820f54a078aeb0b8e2dac5e68ef90d3a2e445bf8b3f164a0f54196839b158e2a145208c6903724f3c6a588f311da0b1415f8c47180228c487a8c9326662fba77cc3d5065a0e6c89b8e73015e18ac3178ef9122e102416282bf17de303422697b50ac93be64ab88fd0aca110c77c53bf99ba2f32660ccc1096535a634e87510d821b0cb4e81e503ba523a660d0552cfe369c0d18d6910162ccc5948b2b277e2cec29e8b391982) (ReplayFast.packedGroup 6 0x17b462289d9033e5c844f688270ed241e402f952aae430cb447e8a3d26664cbc19197a70b0d5a1619683e1183e5a144c189ed0cd24aac1f188270eea126c4a5854125e6254c600978b000a5162b42c95711fa28f46139333265e161c101976aabdf58fc40387a7178e2d645de8b8117620eac2fe8acb151229145c9832d226e4c5caf7898313c24aac40e928d2d0a1d1c440862b0936080c1ee932f11f6350c8e382fcad0b307c33484ed1d8214442868eecabdf2e045d885fd226e2b2c544895711de57bc60282fcac7f1f9c1368f591076615cb1f862122fe502400793eb13d60044aa8896d312e307cb4289db2e095b6e2709721047958fe41d8f59106a57d666e9451ac8a5962a0ac5c10e0620128dad1b500b21924b6d51b5aed20162830c1e31e4a0a92136c26d20c22f5a152c253049e0a9410a51af83120cdc70a8e0b147d418613696e891d71a748da426d91d609b27dccb0b15da5e840fe833b01ba413a61ac655107e5144a0a917e97bb57d45ea48eb91d65b6c475880b2c5523ae8d7805887af143476042bb85d601ba136c4b307ae09b45868b2f16662ca454c8a1100b218847dc8b3b05762d043b583e1104e27b451e8e831f66161c23e88ea85773ee459d8b29165e01643108655291a0a5461a8af105762cd4bf5906116650aee5978b331532284452d8b3f2fd6558c7678957147a34945ee85890b0e06fc04582ba986b2ca45998b3b165e30d4bf59061a0c2394cb998ad2986b2cec5978b2d166a504c5958d290b8e30d459f4fb9965e2cb45998b2900b2188459f97eb1ca62b4c82a86210caa20eca4687010f1e0a9c4ed97231656307c59a426d87ae5f6413691489f530d747dc4e6d9c9239b470a426d80b21954bc7862110162e445d78ac7150a2d5c592940917a60a541368b092c7e5d845b5896512d228f423b853d127a240c4c18eed094619bc70a876d007e06047d4426d858e09b419a88ff120223f468b8c471136245c6498a271be63ea2b1fcbaf17222f4c3878d290b8e2bac6f8963f17755e3e8a4883b00b21884b1e8f8b2f1d5e4e39d87d8af1f5e3c40586ff8dfe2e42bc7c83b13b61c243fe832b10162e445848aeb03fa5e3606e905087af0f5cb96578b980228c4999932f0b0e5dae100927a9f7f0d8c7df565b9c7e2bb26a5c70b1a950f5eb2d83d70c925dacb6d577f8e1e1feabb7c36910095daeb2d83d72ed319248a4575d8b821554517804726e9403e1b1900f145d5cfe5ac8dcb15d95bc616a96f0ae471bf489c8f918fbe3e443ec5685a7d2492c99895159cca50221ebc4b32cb60f5c8d796db229246be32a91af291a20fc1fa88330f322ce2a05d55107ea54529b5d24b07ea20cc3cc8ba8a64b0fd4a0a51af8caa20fc40594091966502c419519386ca171c9924ef987ea1c024f5c00f13d51c0641d878f10650f5eb2d83d70e01204e4098bee8e031c0459f43d7acb646bc8c987010c420f5c5c88b572d0a0e6c17a8baf14822b1c5e9936b150a29641968b6b2ec23be44b089651a8624f417f85632ff95c160078011134d5a161cd82f5175e2f4c9b58bbb2d0a504ca7f8fbd16d50f5eb2d8701235e0f5c8c95515aa2a20ca1ebcbaf16ae29045638b9117a62a141eb8aeaadff0d9c7e149eb802227aa8d7d65b0e0246bc59f56ef8d3a1d44b1b51afa292596c8c987010caa20ecb7786fd13ea1ff45c891af0b8e0d9c37f56efacb61c0441d865523261884b7789db172250245dd8b6b0f1e11446e9883312c20a9c15696231a7e3a64b0056ef907619548d7cbaf16ae2baca04839b22321e3c75951938e022dfa4edc7090b8e27d2380d6ef10162cbc59c9055165a5fac5998621165234441d596ff0d3a2cec83092c315a61c0c2e382f50caa523414a913914b220a4195836715e2223416381fd0ab6290c1ef870120921cec8d7470196762bc459483ab226e029c54c8a1114b627844ed895711b623bc3b687011eaa464ab7fca9914b650b459a978913c23b3c4ab8c271cad1406280855aaddf202c5978b2d16525fac82a8b330c424b0c56983ab0caa20eca46878f10660a9c59c832d2dfe5bbc59a56ff983e2cac3848c1b0fb22bc439d8f6eade31c2c3ec56efa2722a1a4dec5c30aaa26f2b6bc859116e249c0c584e90a7a115ab45c741039a1abab40c76f3161596e02c8b3d101601645eb4ec180363b0269ec3351a79558e39e9562acaf0114b2d54f586e653d2813c341204d56663a89598a5d74bac0f6535f869e4d7aae4c2f12cad3cb603d8f2ca97f1a74a5f55b58f4e56d26afc7911da21a8495c8d5f2b9159be3c8883d10621924350864f106657266aa86e727ce0ab439c963709f651e2a2cc32301c60384ae4533da67a51628a3c343228d38b68548e2caa670cc4a994ec1a1523b0288dd1312235289e6e98a26a2af1d248ab544186b25102807c84d201d3c9e3298f26950f2ae4543565b8b7a5e32618c69d1861546e351951aa2330d0c88c4a43865a290a026c0330099566634e9598a5d7242c975518f9422463aa43d487217d595e3f196f0acab0fc4b9f55d985d25762b23c2ef30793cb600c8f2ca73f1a8c9cf554fa45e553aad9ca592b6550fe424943e9a2317fc68854bf80be52fa8b1c69d22c5217e32a885eac4f0fc4bb7561db0ea4252656c06319592fb62ba8becac370bbcb2354b38ca6)) (q (ReplayFast.packedGroup 6 0x2c648a385fd0ace1b5cb848a0916211b5e10b8a0d14ae3a0c56881890146282474188ab198239d406e88592a9a03fa06dc9bf00aa036c5638a4111fa1b5c58483412be207f407083248daf3a0c4558abf2e1240f206dc0db0fce09b44df80550dae3042b4ac73b17521a74410826924951b5e4ab85fd184e28f490281831a1e3a0c49d978b228e533423b8aa90dad53363548e750011451e23d86ce9a5f2b9c7ac883b30ae4cc236bca3d0b0e18ac2c5817712ae309c67d8e8317e61b5a06dc0db2e46036c60c805501b6255c4df8cfb1a5e28f447e91469a5f255c0c184412bbe524c4e1c6fd11d5036e3f3826d1e421f9c13689bf13863a0c02a80db2d525a545d586fd13b646c4a668d2ead2b255c6879694ad532f4c37e89db2ec95a5674189570bfa060c61384411cd22b0458295f19d0647bc47e81fd26661b5499783dd24f539a637e89f51076276cc2b87fd2be21f8c34f8a09134e04fc73455f18d8a1b0486d8a4d0ec259141779573827a0e5a06dc9bf11de015406d8adf175e480e1d58dca81b722ac55f89571cca060c57384410dfa036a4e1c9c32e46270c4df80551832255c67d8a3d11fa480c8a3cac717b657fc8a352038e0a255c0c184412bc223aca494fd99cca201c57649c380aa26fc3f3826d13863c865908f591076615c8bf49c39d06270cb8496ff107657cc36749c391de22ac55f83ab1386372c56f4abf95d602b41a1938893871c144ab8e6503062b9c22080db91d62b9202ac9bf0fce09b45bb8b4516263f6406d8917130626ec4f089ed13861db43b58b812f1e2dfc7b08b730c02180c1d58f21157e2bdc1a082c700aa264a55fd709157d3c865b98a67154a28745ad95f11c3e2b140c08df98c5e19ba55fca67154a287456c834303123ed420783df1589270e5a28b731fb2270c57b8e3d2f1e32bc5c049c396e632bc5c0978f16e6270c56c87b12e1257c24e1c18916260d0c5bf956d16f20f4c410805d13d5036e3f3826d137e3f6458988db11de23f449d8a3d157e1f9c1368b770ed62e04bc78b7f0eda1dbc7908b4515ee0b1c1a083ab16e62ddc06d8df916b6387c4dc89c32d5234144398f610cc6103a6fcc0f115ee0d045338aa5092a37e499992030449036e5a28af7058e0d041d58a67143a2b64b4a8915123234147878f6120261edc33085891eaa036c8464f218fce09b43828b770ed62e045bc88210d3a1e9c5a28f2106ce5c245ad95f108ee128c24f803b088255243628fd7834a0852790c76915b20d0c79092f9187d3c8656c90850d9a55ca55fc9bf0fce09b45bb8fdd168a3f645898b7f2f1e3c8455f4fb18c0618045624f2196e618bc31583ab1d0623bc5338aa5143a3c8456c8fb115ee0d041638e3d1d7226e43318d051ec13ec6b848fd69e433ec41d5834303123ae48098ac49d731ecc790840e9cd714ec30086691d723d8255fcb451d0639ac5b98b7f157e5dac0c386030cd626046828f612f1f1cec5bc869d104209a44f54abf9d0628f45528a1d158626dc5fe86d1157e1622bb5c3ab2ed65e2e3a18fb18a7618043d88fb11ec15dae10b8aa5143a1aa444488c91d0623bc9e78e7503a13f665bd8b7f1fb25cf67ac883b30ae27aab90c9ed1d3559760c2866a8c67260c4dd87b5057e1014319863117de5974562440593da26ec4c1866f104e10143da55ef99f6331c6b749a9935230329efc8a524321622716c189233638b28a3c58708fa451a92dd25b1d45451e23d83e1065a516282fc1892556423405593df0acd0f9606e8ecf115628f474186ad147e39247a386d10896028c1f24ec992ae22ac47791469a230afc3d94a33806200b40178ec8937f57bc3f3826d137e2c944038b27163e20846d3917e937f57bc4df8c192e422e445e28b7f16ae29045428ac72c622eec5e98bdb2bfe3444776905f08fa11ec51e8e8314664f824dfd5ef0fce09b44df8bcd2d97369c4109408937f57bc3f3826d137e2ed4ab3cda723e3150c410c82105e204fc8c04e5787ee5914b6549bfabde26fc3f3826d23e21cf472b89e1249a17f440e8f6107322d446d393e904ca27e4410523387ee4fa272bc73d1d9e255c69286ad1cae2d2c52f8a9d0bfa48ca72bcc110e7a3b3c7518e651cae559c57c8adb2d0b171c9d4c70f2751395e2fe8a3d12ae3b3c2b391ad184e481472b51f197562d4cb3483ab23e2278440e8bc90e76369cb4290750f320994410813f25455a161fb9074a3e30eac53f895711de060cb428566937f1f9c1368b4516ea2dec1d58b791b4e26fc4f0932d0bda55e441089ea937f2de439e8a3d24be26fc57b4da78caa0174270879717f217aca17904b07161cd24dfc7e704da3a7c4df88390f3227aa4dfc6212d521c3c6d389be9d3f0fdc74f505f9dda11f44c189bb13da4c7c1f1905f093647c44405721900e30645c08a8915962d645de8bd50bfa0eac39e881d13c23b3c4ab973d2466349272bc3ab0e7a4cb46928e5713ce0be4439807cad0b2b0460293ceac7f50bc82555efac7e5c8cb9080732c7e1f9c13695ef17b62f145bf8bbb2c2213843c18c652d0a17b48b88070ad0b57fc5638a8514822d5c5d78bdb17221e9cb42576989c21e0c6328070ae4358fc32e963f2e425c8e5928807164d5c86b1f87e704da57bc5c88bdb175e2f145bf8b57177657fcb088ac7150a29043d383e12d0a) (q (ReplayFast.packedGroup 6 0x9b43b486a900362c7c34e8821004219548bf4021904220e4418917f2252138435a401b8eda1dbc2fe876907560cb498b913700361b544ab88fd147a008403f807b00fa478c3384021a40a4ccc0c183ab0bfa0cb489b80a700364c5c448892b1026188441c83d3265e08048a5874528b600847b048138bfa39cc637845709e239aa36ac3ab0ede245c4c189e100fa3d843d587a90e8a1d0c2048669181a28cc8bb40798daa2a145638b25103e1da41b985d50ede1db403c88fd2666204a03cca85158e207c1b985d5130601e49558812838f0e9c8464079922e2c9454a8aeb065a2a145638a410bf617fc55f807916120b1c0fe8df317de43d47aa81c72cfe23ca03cc9e11306085c03c853d15512afe310862f0cc620e45628f2a955311dc6e9866f12ca060449e919111212a5606e940f25f24f7a52fc055137e000454a8aa9100e2c9c5ea86fd14be27844ab81830882270caf04a5f8bfa3d8439d8a5f2bbd2aa63f3826d137e0004b188bcd0d3a1d4455c929b28112a563d3876f0eda1dacada9631164e29145448acb0d3a0eac54a895711de23f48d6818308824f3c99981b917de1b14381870516da2c2c56694d6952b17f41d58acb151229144c189e125563d845f7832d0e8a1d0c98b8c0c800326fc3f3826d000228365ab880716b2232c5a84a059eb220ecc2b93e891971a740c592330daf19543cb912909c220c435acc6503e74b6c39c418b904201749f4400180023d2a06dd26d04d500063f3826d137e1ad400080db1376062c5778f211c7a2c7c39d869d104209a48bf418b8fce09b435a800101b626ec4c1891700aa07cc19686d7075617f403e9317255644dc00d8a331dde2824315899b197e350c56693cf0316471a36bcb09119e1b565e98f591076615ca0441f3937e1ad400080db00aa0cb44f089bb1306245c36a83ab0bfa3d8403e913725561cec51988cb03e63a244cd8d430dad232e57a8b030e06297a36ac6a914822c245638a8516d61c0c36a8bd31076276c3a7c3690ff91b5619689bb122e38f41638df30f6a1b543a7895b11951d3e29d83a707521d3a465c5370a760cb41638df3262e10241ee849b141a423236ac5ff0cce3afc54e908c83e739942fe83ab2f162b0c8988a3306820b1c98b91370f6a103c00d80a70cca423460688811dda453443c847b1346010442c88e103e51ad606d89ed140a26fc000805501b627844dd8983152a125423b84f717b62c2c1d585fd1ec20d040fe92ab0e761b5498b8bcf13361a747778cbf119618ac56686fd0d692a5602a80db13da27844df80d7195e17f47b08b6d0e761c0c5e78a5f8d3a232a52bc3ab21a128367aa8da310fd000602a80db1376260c3f3826d00022a5452b8a0d14be2c445548f21164a14f42fe87b10ce24aac7438743030e18ac0c54aa9962213dc5934a5f8002283452b805501b627844c18917137e1f9c1368a5f1e425c245928ad10bfa06243388cc1153a417c3a2928a953b0f7415f840c94bf000406d89ed140b32bc59348cb87561b0c66286c0800326fc02a80db13da26ec3f3826d0002232c52f8a0508ee33ec8d68a09134234e449f889b157e2aa490492051ba63994315862f031634ba52fc4f7142b3f645ed48cb88ee232cb7f883b1d2e11dc67d91ad1412266c4d089a31a8624fc44d8903155248249028dd3266618ac0c5966917a6159c1d586d6831714f40c548cb91962816be68952919746b427b8acb151211dc24a832d1412266c4d089a31a8624fc44d89032412374c999862b0d6a1e9c06b83ab0bfa44dc36bd1c7279d1ad65658a89148a2f5456286b480031f9c13689bf00aa036c4c189bb13c227b40008079195e5c245b6418b958a1ed206bcbdb2bfe3a6a03cd70916d661147b0873b16ce1a7441082692e09000610b818b140a02b41a1818900f2254c4ae8c77146222c447b9147240a0004452810101ae010c43b88590da206847464079940a06241a180ad042e1aa403c896512d2311c458914720c901e67ec8cfb042e1aa450280ad068606246ec8def0bf6110452f88cb134234e4080807900861b5c43c8c6f21ea1984bdf95fa919706241a180ad042e1aa48a386d708ae040449688a91196350c50a4a5f93862f3250ac3431cea372c74683a703a128166578aec83171aa40c5896112ca25a465f8c4711622afc7328a4f1429062e0c5895312ba31dc45888f7228e2afc1d585fd25561b446498dcb140a2a345f9832d25bd062e382818b134234e455f8e650bfa060c7b084410e763af4572418b831648143549147142a0d0c73281891bde2f4c55f8ac71f3a508445380dd124e300492a4a15a28e33ec6978aeb2f1617f40c18e75184e00220c5c7a71eb220ec69798572a29036e02a89bf0fce09b44ab88fd147a3a0c06d8b4b153a2854587818b16b218b47d98dd30b0e11b452f8af323de0cbc07181fd01c20c841f6927a94bf2d0c06e8ad50b8e48c422097d28317451c5a58b0f153a297c50a8b572fa617f42208dd9184e2b54aa68af31cd247bc5a98859116e249c0c584771ba61b5431590e48317309c8a391ad0d525334a10853b138221d40c5554dae1228245a150659bb237bc08085fb0dad3d2e3f38c1104d921fe43b88810082071c11346d7808621fc22b40db80aa26fc06d86d71d063d2a81ec47720c91b5e7418957164a) (ReplayFast.packedGroup 6 0x9b43828075250e1d5c1df813d314e0e541e98727104e17a44f685ed02ce058c4ab8a3d076e513c97740758d3a1b0c0f08a5f2a0a01949b1813d2812138403a85ea80031f9c136800101ae069c5c586b51042369caa846b59eb220ecc2b9550834f00043f3826d0d6a035e03c80018002035c3f3826d034e3d6441d985728dd0f9641d8f8a8003035c5bc83e501ae2afc3f3826d00022efc5d48bc9176a4114174877706560d7c4fd8dc68eef2ed49738bcd0eee0e6418a83170372027c6928cc70acd1dde5da8bcd0eee207404f89e106323b3c77349fb979a57bc9738a3316a22b9455e8b03075a0ebc72995cf2ac618ac317876f1d9e27ec5f74dc7a08a1ddcc0c8563179a20744f3887316a23b0c5494777a5ce159c4ab89e1103a2f321f2c0011b8e1ddc1f295169b8f035c5bc477780020d7406b8abf0fce09b482282e907ca580c18b81b903be37bcaec80612b765b940cd8fe1176a1ddc92296828eef0c5c04f87770ace25646208d2517991dde6b9984487cb035c5d4800101ae2afc0d3904507322ed49738bc9177e0d746e3870f1a52171c1f2876916a22f345728ec3103a0cdc72989e70c4221cc73e88388a8f31144d843e587ca20744f089e31d9e3a0c7878d250da250943d943e5946657bc5ab8ac715d60cdc0c48eb907ca0afc162898320be19c20d3d5e101af2afc3f3826d0002069c3d3837d01ae2084b9e883b140a33743c098571066188472b800f2812492c9f59897183e394c4d389db1a5d0df63528267211657043c1801081af00040d387e704da3afc1be82372ffe069c3f3826d00020ba455f8ebf01ae0df4a7c82370c4204fc1fd800f22e249b41c8851f0bda52fc02982e10fba1f6c7ee819b0e121fcc3fa804b0eee57dc09488072d3d08de09f8f4f1cd217aa06bc001034e1f9c136966506fa04fc06b97ff04ca17ac26f915081af1f9c136800105d22afc0d38ebf06fa04fc1ae870b10021e9ca7c83fb001e45c4c54930b072217b46dc805309ce151c31090690fb63f7411b82a52b26373c024809f092a159c06b895314624c2211bc237099a1ddc4038bc7177a307c5b64777978a55bc5dd40d781ae28e42b380310a2a254c65f8a3113025e84bd997c30eee126c4a585411ef630426eecbc516ae2f6c6ee8b0881af159c4a989e91462035c40397a0a1cb04fc1fd800f22e20e440299824a1171e1413295c081af035c5ab437daed2271403795c2834f2afc3f3826d00020ba40d388212d96559c6d390651d7e003c886924b20ea4fa44f593eb206a00cc4888029312e376c4d3837d12d6558c19a81fd1d9e255c47e86af0ace06e404f831906be4adc1925065904200421bec35d0e1e55220d3cabf0fce09b400081a70d4a306442a949f1fba04fc1be95291e963e5c2fe906521163d3c69390a9affe0fea845c13f05d20c44b045065ab264dbc04f84df0ace17ac4a9862113d228c460497a09f2f623c0f4828d13f10df67ee8c1906ba3ea43ff90650b95069e55f87e704da0004174837d0026099c42a81a7036e3e5c10982b105663eb27cbcfdd0fce09b4174835d1f2e306c6958c1920cb3f642fe88071ad13f66a7f8bba834f1f9c1368001157e0df460c8267037207540ec81a722a21cec27d8c6526763fac1cc8f4b1fb2201c40e85fd17013f664f08ecf100e1abc5de4f4ba86e2f6a1bec7e704da0004174837d1e960c5418d835f2dca0e546938faf84ca0fea7a5d36d0782137ca4f813f18b217ac03a980686fb1f9c13682e906fa07a4c47828f051a5bec1c7437d8fce09b41ae81df293e04fc62c988530460df2734c4df26d931663b3904b18b10df609f82e92a564c2c2f5837d09be51fa6e7c0b70222027255fc7e704da000455f8dcf1eb220ecc2b8e691e12003cb984f2b8eb63eba734c83b0dfa27d44e187812ba256626e7cabf0fce09b40008f1b1d7e1a7c7958b792e6239a4b98869f05d2564c18a809f016e0e641e08dcf2ca218845e696950bfa159c4a98a31211539a61af8e6900c650bc7668c450a4a1392795cebf0d3e1f9c13680011e365cc45d481e50fce09b4174813f2ca257643108313013a034c07685892e6628f44c192e721993afe3f3826d1e12000274bc0611d2d373e5d48bcd0bfa373c40e4ebd8d861b1428291e11d2f017c3b14e8d8bfa394a734c2e9027e03b4aec8311013931ae02f81e518d537be9b68065027a5762662cecd138932be3ad845d1eed2afe55f95e0958345643fe4abf80021f9c78d826c95532d6454ac80716ad29fe699832694bf1a743ab84df2f222984b9785eb027e6022506c70506ba53524dfc80715d5200e174936d26de0c5c0f280c100c91b5e381880280031f9c13689bf00021b5c35acb8b04d31a7441088132aa2195413484e10f2e20c43ac86b49027208402e95508daf000403cc933172500064df87e704da0004a258bbf00ab1a74410801b0dae4faa00dc82100ba4faa000c7e704da30443f3826d137e28343f3826d137e00043b4805514be207c03c801b1e420eac54a88130c4218ac3178c5d158229fc0104a9585360a8414f8a4290270eac2fe832d226e207c3b4881311de23f451e93cf266648142c386cd06420f4c419807f1076260456091c69027207c3b48983255619a4298807f14f629fc41d959880ff42a4334851100434d9c3bd401b8fce))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x12468595e10ca257147ee8c19042e30244f68ecf12ae3a0cad296f3080a41741ae84b308a231d40dc806f05da0c5418c964102ca027c032856d02aa4704b344d0b93e258520d3c855042e03c4b7f8c19034e5a224f8c70506ba4182202c9d7080a0f6e1ed8b4e880b34bc407876b16562cd4228853d1d36101474589f112761cfc3a088751a1612920d3c1a71a5f203c59441a7afce38dc968880f034d342e796866e834f1dac5088a5b15322cac0d38b34998f4434aa44c3596562bc478f8ad287b70f6c5718b1d22762cda03ac0752bc12f7600093912d452dee9f8943a95ef2ea476190cb0cdd299e7418a6695832d445da8ba917922d9c5728f1f16052afe196833515dd299e3678bbe94b30cb41914a338a4617aa50acf0f11fd08e69f885ea80eb000403a82e920ba2374a4f9509027e3454007933b04ca27e49b683c109be316439a407580ea3f720f7c28f03dd035e2ca93f30bc501d606b807504720dccb694633964e28545ac40d7847218cc06b4a2b8552094206bc0d7183127ee14883d0931f0a4462c463390aa3e4c00042399e9601d40008239183221545dd8b57178a2c945208bdb158e2a145e98aeb2c6202b41a1863316d61efe2d7977e8c6714f4745873f0e8218cc4ab88ef1f8908e610b80f106ce21545dd8b57178a29045ed8ac7150a2f4c7f9963116d630640d3c4510a7a3a2c39f87410c66255c49d84a5007e37542b240759fba304403a800101ae237417882ef0b6641b206bc8072ded01d60d388dc80031f9c136800100ea035c41f83f3106a1954a0540d780f201d600087e704da01d406b823905d2407c1dd87bf07e60f9443fd88f071d1efe7ee823900020d643f3826d05d20eec18b80d71092589c80f80750f7e27bc1ca96e5232621fc5da8d73131d27be7fd988e8f7f0d6417483bb203e0df43df887f0ee607a44038f1c90ff2eec6b98b6a8f7f1c2464842398002035c42487a700ea1f9c136823907e65cf477c9857106a3c849f594090c42150c92585fd183e30e4b8291931a5d08e6a258fdd0fce09b460880d700ea00043f3826d06e608e42fe877310fe27bc3168b271616072c19787bf1b9a464c57649ef8bfa307c3b9898f2326201c7dc498f900e2db23b9c8490e16342a11cc849164a2eec52095ff13de464c5b592ef08a225844838eef1a7e0b7c38587692f261ab206bc0010fce09b406b901f07760d643b9883f07e60864b1384330472550a3b9d44b00ea000406b8fdd18320d643f3826d05d20eec18b809f203e06e43b985fd0ace2564620887f1a4a524a43fc80717791dce00080d700ea3f741ac87e704da0ba41dd8317203e2eec5ed95ff2c6246543b9898f311e2c241c781fd07a63a123b9d6e515d62fdc72483d3147a28aa06bc07500021f9c136887f01ae20fc1f98835106619543cf82a913f61dcc5d449fb86e62ddc5528a6701d62c4c5ba8b7b16fe49ac57b4773907e0fcc41a8621177e20fc1f988330ed20dcc4fd8365176a5104af789ef0bfa1dca4f7cac713de2baa4fdc83f07e620cc3b48e63086610e41df81991dde171c5b3487f80ea00043f3826d01ae20fc1f988351b4e2084b6595670036188461a9065249627ac91785fd001e307c61c80332e0a4cc41b285c72c3d035e03a800118323f7406b85fd0fce09b41b98807164e2f1c5de96d1148a2a245658bd51ad21cf41b1898f15da02b41988c391bb2216c89b862b0c5e256422983b307620a5c44740d780ea3f7460c80010fce09b41b98bc5164a2eec5208bdb2bfe2b1c5428bd32c62504c5b589ef15d60d9406b887f161127be724896112d2350c458953290ff1c3c7ee8fd9100101d600080752772000403a83590fce09b417483bb062e407c0f28fe310fe20fcb9283f325f6045c560487f80021f9c1368075203e07941ac82e907760c5caf083bb05d2297cc53806527ea0fc40b395c50daf13842f4407580021f9c13680750f4e1bf442486d707e65cf477c8f210432615c41a83650c42502492593310bfa30e236bc00100ea1f9c13695e10dfa1a7455c89c30ea24a6c36b91b12326502492589eb0d3a1d4436181b90bfa201c5938b0b21e22bb236bc8490dfa0b7cbb390d70fc101d603a8b790fce09b400086d7107e0fcc41a865526d6000403a86d7107e1f9c13683f3106a18845e685fd163e2f2483e87770ee730e457246d7abc201d600087e704da01d441f83f31042015402e883522fe41944f59409001e492c3108015312e39cc61c89a70eee25ea03acfdd00ea512a1d1c13d250d01d603a87e704da00049268807164e0e8c58581fd0dae1dca3bbc36514b11dce34e877304ce1ddca8298a7072a04f494396fb00c91dde3ab8de88ee7201c5938b0b065e1a7452f9505314e0f4c19088fb11fe32fc62381831aca110438190da87471f9c136880707461b5e17782f113890e8e382869d00021f9c13683a304ce075cc258fe7250e5414a3443a38fce09b40008807249a297ca8298a707e2558410a84e1074618842f185eb027a187a1d1c3630e0a17f45ee8c3915da1b5c02283a280eb2ebc3f3826d2c622f4c5428ac72bfe2f6c5208b2501ae2c2403a81a785de0bc44ec40d7865e07f482886d11dde3bb406e80e3133626844d18c4708fa32fc43a88e113de46b498f8773093621fc161888080eb0004aff8bdb0fce) (ReplayFast.packedGroup 6 0x1844b8a876105b6303a657cd8b0d29270e000838d13863ae47648f211e4e32bc30786112e2a3b7471b4caf908e31147a78caf03ba01ba7adcc451ea309840374f4fa6da0f0c2a98f509e4f4fa4aa8970527d64cc493f8e929e433b24773c6fd108e1d3a764c6fd1d7f211c2e287fa9d73000437e88472ec601244f88a4905aa35ac75c8611027a179275cc2d50dfa1d8403296f103c24fdc1264a49a7d25024aa889eb2ac2292499849c3908e270cb4e8dbb08c6154c34785c5291d0e36000838d23693a6e1b1977c9d1742fc1b281950b8a4de4382804a9d0b5784734c69d04be4a1c39b4d738b8a39bc38a87fa871b0e343108e690002175432f8fdd1ae6201c5e38b9316da2f545de8dd3270a3baa734ce692bc139f6aed89b09cd32374691981c9cab012412945e79b4e1b0427d80648747311434e98090746179a71bc1e523c10e36000838d2bc2175432f8fdd1ae6348ca4f8c450bda201c5b68bd5177a308639e8dc8871b0e34af047a387562c9a1c6c0010d3a0e343089715250e4a4412f96fb2bb613842ef92a3261601bc3d1438d8002311434e97d50bca54acaed88dd071a1d646104da78d8a0a3c3604d73acf22f12611c2f111b91dd65c88bc516d64efc57543d986ce4062000c00100ea194c02c83d90b5e5b3c2cc846d090a490441d922f07ee20847ea930b0ed218cc17795db295641141cc8bbf0d9e266c6828bcd25ce20721ecc00100ea194c02c8f230eea20ec6cd83d90ff5253e1f988348eeb1dd400080750ca601644a78da7176a41145bc8bcd16ce376c5d4494f800201d432980592d461dd4b4d83f710423f548228769055e2efc964861f09f235cc23686cf1d0626ecc3f4775800201d432980592bb65a8ca17894f1c6e1dd472a969a8eeb000403a865300b25a8ca178e372a4609ac61197310eea395e7d389f89cab237402e83891a2938de32983f710424c2ca9197311845253e00080750ca60164aed8705034e275c024894f00e60854aa487f71da2149c2958d72929f194cb4d83f71faa20d49fb82a9129d01d603a962c9c5b018402f876680d70bc409f800f013a2f740b2806a9bab28d453d8abd111d01d603a95e09847576c3f282e903ce1b0c4a48c228c6700e401a859e80eb000403a86331b8e37542d78ddd9a462a8a6e3c5af0b2a12146918dc70e4937563288dc7aa120fc4007463380ea00046e386329b9f34945de4dc78ca2348cae283f12a12527a6b4c21504a118ce691800100ea527ca84813f07e23454b4d43e3a0422d0203ac0752c590c3e38581a680eb01d43198709000216bc40083e305d24d841af87e5061e501c2428c752bc132be17491e7027a2f7263ac2e90fca348c01c813f046e5344007809d06222f72187c35f05d216bc34e87c316262a8c328813f001e2f749b6830f195d0f8e1f195e097bb62dc1ca49f3978a2c945ab93cd16110e062cc80e707024f2483643e3800218cc2d780750e1220041f1836906561e9c4f98d2320da0bc409f80e70b360274236809f17ba2f1c5858b271caa2ef25eec373100e2dfc5e28a41164a2d5c5848ac7120e2eec0fe84531af623ec69f8d431d46443c7aa90ec8c6718ccaf0486d8fc21f5c15482e08eeb1a7c0008bdd00725c7a319c00107c618cc03a886d1a4635a43288775100e2e045d88b6d138a2ef4ab08ddb29f2099439d89f910b739a439a47759bba2764a04876904ca27e49b6875309be1cd2319c07507c618cc5ac8b0b164e2f6c1d58b6d06822e047408bbd10da2f3a319d5e100ea21b41f1859186e6201c2b6cb7f17762dac228890687c701d4000859107c62e045d8870b0b5e32f40d3863287c757842b6800100ea1c2c2c885af197a125410b81a71a46304c40387a716fe2f145208aeb164a2eec5ab8ac7150a0f847649119130627b41cc83a70752216c31083e3104e1dd4716485b8e4a54241788f4f21ca0ab44fc45918ada01d4385800110b62e045d88bdb179e2ef45b68ddb0e7631d41748cbd06ba41740d38d690b2201244e28f27054a04fc189809c98eb01d4385885b17b62ec45c08001034e5bda42dc0750e16000442d835d034e31d4af04d73ad4217aa63ac04920ba201c63a4d6985d241743f282372ed201bcb4d4c7593b2542409f8d151aaa502416a825090b715b403a8fdb00021c2c0d38c13100e1e9c5208aeb164a2eec5ab8b6b158e31d405683e108a217ec2ff9119074e43b442d4d2385de468a685c1ed054931d65208aeb164a2eec5ab8b6b158e02b4228818907c23cd4691911912b214e41d383a9188243b43564b7b92a215022b6c0750e1600040d3856d17022ec45ed96f7197a5d5c2d780488adb00042b689f32bc12c4e2ca8599090a2dea4f9c5af2e6e23722b6c00100ea1c2c0d380492eae01d4436856d1825275e2ca859927e608e2436c69d13861d44b4e8f5b1b7617a22b6cb5116f22c7c5e68e6515c9055626884cf09fa156a03ac0752d12055403a886c87d7448c59d43db86be470a0aac07500b2188400081550b5e1c3c694840513ae3b2c2b689ed13e623bc47e8e8310e62c4c1ed832b10010f6e1f583db1ace11b42cd80d3064642f4bba4b1396662dcc5a58adf16322b661cd8dca87d70fac5a28ad9162646a4596456dad2e203cbba8826880b1c3c0d3c3672385055603a9689000201d402c8621034e)) (q (ReplayFast.packedGroup 6 0x2eec5e98b57164a496c58440cb86e6032c1c680cb000201ac1c18fdd092a197c2ea82170f7658440658383000201ac2ea865f092a3f7410b87bb126615b43108c0913da28f472489be8f772e4c5228acb17aa2d645de8bdb164e2bb4660873d075649d44ad93b71c7e114c30388f311ea31047878d392d162a5c49a456d87064c2c2b683990d1b3faca4f456d900e0e8a216c5c10e1e0114bb1836726ea1a349bc43a396ae0f846cc438381960dcc0358383071b5b4c7a54383800217049d440cd94ce2782065c00100d6170438180cb0746011cbb7838300e615b49ba86870cfa311406643838746032c000806b0e060e341098a490c8e4c2c1c1438d81960e3400043a3874610b4af047a58d3e01ba3aecb151c922b42216c2650eba0bbca3a908e874701ac00080cb0e060e345248647261619dc038842d03ae3a5c1d186c520021174c0080648cef1a7c038442d9f0a01c21d1ce9713f50e3652486470719032e000806b0e06032c1d180730ada0334178813f17ba49b41cb83d100c25c54272842c819b5cc403782ef04c20e3c1cb80cd027a27ec361456d80e61a741328677056615b43aec06f0d170bc46bc456d8ada3faa33bc2650d3a3eb417887d08adb0bbc066961a8747084c38195c50c8e4c2c1c1838d89c20e8c3088e692e290e0eb98838d0ada19dc22e86bf070601c233bc6c521b6293479f456d8d862934ba3838e871b0e3436286c11d2e11aa1c6c45d2e8e01c406686c3070760043b140cd949a55cc23540cb8e0600042e080452ec60d9c9bc8681261603bcb0f406b800246d4000838d019601ac174901f07760d6418b93b9019a0124b728395311e1c2c2b640cda8da42fa035c0cb071a0004423806b07a60fc41c180cd290e285c34587dd0a9a19dc3c18eb90f821e9233bcb1f1716378457243838002211c37e8e8b009215b433b854d0c8e1e941c18c0f0eba1d84b8a81930f7519de33b89ea8f4b153432387df05ba107cb8a86948cef4cc4aa8970527d645fc74980dd015a0cc401e81fd265501ae1c6806b18a20e3433b806a885b0e142f4406b871a000403580cb085a0334a438a170f065b623adcb8716c62ecc96a8afe885b000442386fd217e01242b691b10f4a153432383831ad6303ca828ff90ec10e0e42382dd2e2a1a5421687fc80d70e3400080cb00d603341c1875b290e5b623eecb6f16ee2d6ca588b748f83153442396dd00ae5c5434a849103265af4032475b819a012cad798b328c61f8c34596db142d0e0e000806b019a211c85f875b142e15343ef87d705ba1d9426d83828eb71a2c50b854d1d721f5a345c647142d0336423870b201e5d8c024406b8002211c37e90bf009215b403585532a0a1a2c3ec80cd05ba293479f81e68d17154ca82875d0ec21f3cb8a8193027a460c0b540cd88c63dda035c7df0fae0b743ad87612e2a54140c9813d02d61a5434c8435019a52b4323806a8adb211c1b1868b145d032e1c680cb18a200041c688470ada032c33b82a7055a1f04af0837d2b5e4db44fc806e8f8340343ec936d22a227e402f8cae8e9f0ba4693838f027a04fcc4791e68cef57841328677254604fc3e84677910604f4ad687d0819719dc4e1838d0002211c3a780cb0ada0ba43ee87c107f64c2c3f0860f0c224db443f91e08fbb00041c686770ada1d3c3ee85530a9a0fec0078011315226c23eec2e9108e0fec98586830fc21f7430786112e2a32be14791e08b230fecc54456d938619dc1b9856d0b222e045b68b59177a2c9c58583ab157e3a023f0ccaf0b8a1a3a1c1c49107051d3e32395c481970fec000838d108e1d3cba682e90cee270c98586830fc23c9c2a68c0f0f0632bc9419715019632b23f0c2e9201a1f649b698a90eca4a0c14791e68e9f19dc1c68001108e1f843a74f4f968a2d3c5a38b43287a2d3275fcb9116fe2f145dd943d16d5285e9988e930a865c144f58a1722fd1f861c68ebf00011a0e170827f05120e3a33bc38d0002211c385976300921a0c32395c505aa1f841ae880504a219dc15987de8fc30e3400088470e165d8c34186472b8a0b5402489c30fc24cec3ef86770ff51f8616a86470e16211c3fd86770fbe1f849fb8f7b049a0bbc14781ec8d0700041c688470e165d8c0248f4f05aa1a0c1ae82512b7a081c985806e8d070e347a782d50002211c38597630092270c341933b2b7a5bc4806824d051e5c54a9587648d070e347a78001108e1c2cbb180490ff61a0c09e8f93110657827c9c001108e5bc4628c7852bc11a0e34185e52e2a014c628468385aa1c2c42396f10fc20abc7bd868318a60e4a7bdc073055e4fdc1cb838f049a04f42354f4f80020e344238f8b00020e34423870b2ec601241fd8a490a9a32bc308971505b6303c142828f13f609349ca838e9dcf1c2c6424ec9850a27ec1ca4eb98eaa59d26cccb9116fe2c946158aea938700041c688470dfa270c3238eb91d923c9c7738d9926760a9c1568d6b0fb21d748a84d999e9e04f4b728761195a01942a98d991ad53d3e1748d27072e4db41518d6a9e430a9c3ef4ec980023b241c64eb9871a00044e188470dfa5d8c02489f10c8e29246c595e09c6f2e045c9965b164d362e3a8869d2535270e1c686fd0002211c4e180730a9a0fec9858d8b1d9232bc30786112e2a38dc3a74d8b8a9a1bf44239763195e) (ReplayFast.packedGroup 6 0x270a52fc11f142f00043d0c7e11aaa317c370411f823e4c2c000923d0f421e24038908f2bc11e8600086f10f4227b66df80108f434c2c00086f1074700dc01c86e2823f0004985811f0746122c2ca859f0b6603a21d1c001301a000408f930b14920e8caf3930b0002308cb1f85e30e3e423c31943a3a6161bacaed8a5f0072179450b87a0823f00049858a49023e27b41d18a669813121ca5d43a380e650bc37583a31812548c36186c1034a140c135983698131e4c8479024949348f400049edabc2047c000930b142e58fc4f686f71385285e37589ed250e04f496487270bd5047e000895b149231140009755023e3114000952b077a3fac01b8039204a01bc37196cd1385047e000811f142e3024985963f16ea31444e5975498a3000450b930b16ea047c604963f2eaa308e9858a23181f00443194c09988a179452f8b758d4618ca52fc7e505de00e4b504a17942e047c0008a5f14cf5784b1f89ca94bf000450b8a49abc231143c9908f00e1285e000930b247a285a4f6d30b1446004401c89ec8f431b8c36f82b30f41285e50b80012b921f9250bd30b0002270c37b89ed0072423c3ca801093db55acbd449c3891a5ea44dfc7952b89256e0008c45247924d6370820d29cd24ce62285e32d5e00e4019941f0999216e40084b504a11f8637193f70dbd047e000869b023e576c3f287d185e218ca08fc0010dd61a6c42a930b0ffa047c03983a30eb61f44243913900e2369463181a50f263af41b447d180021bac3fe88630b96178c1af96ff1f4e4e0a08fc0010dd621543fe930b0d36047c89c87d11e120da23e8c8552616047c89c8fa926162924aed806e823f0004375869b091a047c634475b8a4e148c36f43a38dc214ac371411fa8c21b8a035c48d006e1b8a02ccf6f1d25000603580010c9201645e1883d1062317c3b48f23074617043fd87ff0e061c3c384843b0a921e5c34786970ebe184402b8197023e132a21dc3f72c8a48cc2a1800f27d6502474980150e7a573a1d1c00100d6192402c883d17860fdc1d198572be90e8e000806b0c9201641d1883d10621da45e18f2329f635cc21d87d10f2e149c2909045291e3d3c2f6860f0c225c54b41926923c206e40ef87e11d9e3a0c357875a8fc326ecc3247d187ee5c14b228e9f0a86003c9f594092aa2005439e943c88771924418876908761e5c2938521208a523c7a78ebf0bda4af47b089e112ae3b5c5bc476388120ae4b95829287470004035864900b23c8c5e1883d29f61d8c1d198570dfa10ec2e289f48ec701ac000864900b22f0c1fb8f23107a20c4a7d87c1009227c43b18f268f830d7c63943a3800201ac324805917863c8c41e883129f60e8c2e2843b0ec7149c3a7c5eb027e0e2433b87e488770fdc1e9917f1d3e48cca0495510f824cc21d1c64917863c8c41e88310ff61c141c185272bb65d2a1c1c3f707a645fcb229233001e4faca048e930fc20052065c523099101ae000806b0c8a16ac02c80cb10963e944eb8dc71625032e000806b0c8a01642d5838301960e8c6948f4b2bbe0ba43f2905d046e527a1d1c0010c8a016417494450b56035c9f9860f0c225c542f5936d027e479c0ec8038870719142d58599288a211ca6187ff13ae042c34b854d091d032e000806b0c8a01642d58599288a032c7ee97230746121421d956501d210141c1468d85de60cc1c783970512614a21dc0d31a46527ca8482f1027e039c007941d07a62f74191839911f6350c9db89bf2e7d0e8eaf0800100d6191402c944527e617ac067c13f1a46527a065c645288a16acaed80cb07022c4c611803881971914a2285ab01ae4fcc3088e852e2901ae00091b5000201ac06580cf23261c24bae8647241e50fa067c0010196212c03585c11f7e033c174901f07760d64b139543282a10ec18b988f032a5b941ca40cf8002032c425806b0b82033c1f895c50c8e1524b8387fe819f032c000806b0b82212c7df83a30d1a4114067468d81960004425806b0b823efc1d1868d0c8e5714132874f0e76033e1b987ff06ca033a3a7c68b27ae527a346c00100d6032c2e0884b26163624a82868c819f011cb698bc517a6241c22080ce87470004065884b224a01aa065c00100d61704065870919090e3699d8f2107f5032e06583a3071a5782216c28513f10e36000842d071a1d3c9b6876700be302c657474f8c1e137c766933b18ca527a1c6c2e9071a1a94a4f813f046e191cae2933b055a216c5ee442d8d3a297c1c687591f5e45421d1c3a301960004216874f26da57843078f4b09be3b343b1873b100e2f1c5ea8b591616573c3b48f668ec7137c7668de9293d10b6065842d2bc115b6174936d30de1d8a216ca5f31510e8e065800100d61704694438dac6e0fea065c00100d6032c1d1842d0ada0dcc1c643a381960f4c000865f0baa0e8c40387d08adb032c1e9856d0fba201c5e38bd516b22c9c58587e187560b1c0fe8a428fbb2f145ed89f3161258c468d88fe8adb15b4af047d197022e4c5ac8b2715da1f061d58c2a8adb1754000865f01960f4c035842d07461a742b682ad2c6e1d649439715027a179431087bb0732201c71b47bb97ba27e4305c2ef00dd15b61fd80ca87472e445208bdb158e2d5c5928aeb0746257c1d483a711f632fc30583b6885b0fec039842c87072f3c82296a5100e))) (q (q (ReplayFast.packedGroup 6 0x55b2790d3312e0a554475c8e928abb0fe441941198aba04647c196229de32e945708b35235e2e1a76ecae3174e2e248d78b369daf2d3c56a8b4716863ae457946ff8dfe2f1238ec6b700ad15763068eb50c924f0208cc11910660fdcb11411984fa0ad441a86530aba16fc38e80c301721ffc08c8d2b0ff639bc76b87e500de0bbcb948b391016500a76bc4930f4a1d7c38a80573082132c031855a8e3b1fec2be871d1df115762ae82b5055e3af43f2860b2c453afe38289f12a6a0bca560d3130725157615a82af1d7a20d4329827d15823a6c15a82af1d7a1e943af827d106a194c3f18ac100921574b118893071e0e5c2f08ebf1c5e62d49b64ebf85520ad47bd931300ae15fa560c493008e5cc43af8ac10b76055402b84cb195e15da560c6212e622b0275ec68b2c453a6e2dd977e9ccf5f3c2bf471d8ff625242be427d907e09f49a68cf9001e4434008871d007244b267cc6551ab91c7641f827d269a51ba13ec83f04fa19547918f5f106109f638e827d1d7e4e5c41f800f07ea4c9474d88351cce194c4d38c958e0632524d3cbbf12df2d9c5c58b031d722b9238ec83f0e3a19547918f208e3b1c7413e8ebf1d7a4e5c41f974907ea3a6c41a8833008e194c3b482a9092601bc34f896f0b76055479d8ef092df1c5467c8ed68e3b09f441f86a513b225bc38e883307e6573238ecebd206a1a9434e896d107e276439e8071264a3afc3b4871d134d3afe30685b70c922f0c9888480934f00e4b8d955100663af49258df7134e16ec0aa8057272e3afa13ec83f0fca09f400982ef1dba004432a8f219062149ca194edd907e09f476e87e505de06a417580131d7a4e5c1fa8bc310663a6c3b482a91e423bc43fd8ed70d861b1474b97af0ade3e3a790d18301913b7699280110caa505a13ec7e5107e09f404d8edd1e42195494b88310c2631e2790c83f04fa1f9404d8edd012a3bfc75e9397001e50ec1fa864910663a6c3b482a91de21fec76b90db0ade567a778cef112923be63af80569de315fc2be916d1de13b76992800f1a271954689427d80e21f9475e883f13624c949f59409251e00544fb8edd221a00cc4b583632046398c24090750b76492cb82853d1d8a1da441983f305e641ccafc84df23da09f276ed39726624a3c4fb80dd067607f419288fb11fe34fc6238edd1df23ae4b824ef98e0616ec2a190752e4a3a8c8bf4edda51e27dc41f8cf90ff60bcc2dd83f310665c143b48a089d370d8c41f83f51d360b4c21c816103313b5e5da904516062efc7448b1f133634fc7514ebfae4a55c275ed397107e615ca8f8ef90ee60044749800f2e0a4cc401c971b13ee3af4628c6f118a13af69f58eb988ee5c3a745c795269d3a163c98a8a9d0312343f0446398d2436c0f3806308c538fe3ca8738947303440008a3918e71bc441d8f5930ae31463c394e6947328e40688001107e0fcc791950d25725d4251cc0d1000231cc62886210ca6195451c86f90dd61bdc7268e3f05e204fc0078f9717ba0fdc410950d0fea302c18c80b7158139a65ab8b0916d6607c5d74e4d802212343ce907a9c7f034462880010caa01bc6f4d10d0072347e89689b09473034462886550ca618846398001126a347c178813f001e2f743ce83f710421a2c1558c0b0dca11b42468a6d14722de2536c35f14d928e609f82f101da027404f8b8b25ce28e242dc35d10b524d635180110f3a24d26e3c20b21b536661fb950c98a30004c068c509b1358340cd4c51800231cc628923d18e6314400080d11af201c4aab93e698a300040688d79002604fc622800f0bd6138426d8c509af30fdca384d6b96ae2c249548b6a9a3f000468dd23d074532be27f855a98e70344000966f107a19245e18d5d18c70fdca284c2380a61f6a605c1ef1f4e61624f6c69b091216bca03859b1002043c02340d18002034435095e0937f0aac345411f841e6042068c0d10002047c378898f13da000408f89bf01a1285e59293a716ad26fe378898f0f420e8c00785cf0d15263e294852d0dbd047e000980d000226fc375811f01a25784ae28a230f2a099439c85e1131e1eea06dc0db072d26fe000811f0fc21e844df95e104ca1a2c01c49bf801e0e8a2e7c2ab055e1b8208fc0d1000201ccc0885290a5a1b7c37c93a081a3047c00085cf0d421a6c35187e31816212c6868c230002285c038813f188a3e5c3088db9203e26fc025946301a25822605c0010b9e1a846058c2392b648f2605c0010b9e1a8c039807107f64c2a604cb8712be2b82533cb93164e257c5764a17891651124dfc5491811173e08f8001137e578427087930b9d270e12f87550e6526feaf08a670002047cb3a89bf188a302c0078053144526fe4df9024823f000408f86a30d4248f409f8c4512b617aca17807309b6308a4adc13f1386311223cc47910b107be0308e4c823f07bc08f95e100021bc4b6d8a1683df00040f7807312b61a8c3508071027e31142f584f918a350bc611c61f04d605a44fc495b83de256c00095e114bf138452f4a6785de57a40004a5f8f263192524c07307f5256e0f78fed00e107be00081ef0d4229244ad813f1387347c76e41efabc2000452f86eb0df2270c0008f09002260140f78a229387047cb588a5f2876000437b8a67027e270a533c0010dee1bac08f85e52c7e58dc00789c38c66) (ReplayFast.packedGroup 6 0xd7441c81a31456017429385eb1d4a50ca515ccc727ee28aa612c1a307b20f4c179832b14ef202c5978ad30d6a2c321ecc1a306ba0bceb4383f91aaa5012050c119107620f413e86530caa20b441480a105e619042df8b252812500c1b383d9275220045e68a772ff61854a72819b180e08d49bc4c0784b20b3415b42f38c8216fc92682f327524afc3818e2485e719042df906f180e1a743f28a830af602e406182f3250e5dc2603c5bf0c4229dc4058b2f166e2cec5958477180d2fae05c857c8c8316fc9bb80c506be19042df835f17d6015c4004c079ce217b4bfd40a184fa092413e8119107a20ec31086531052588c050869d150646e46038b3f17a62ebc5758b9116d6062470a853d264e19ba603c119107a5ee408c883d1076194c4ce827d0c4220a4b1180a10d3a2a0c8dc8c2481430284124cf95165102860508b3f15d639b45c840a1933a3c1c9268edd0b76202c5088a5b15322cbc59b8ad3166a0cdc0c48f27161a0eac73580a10ec617b42bd8e49013e38d2050c9e113ce28641248ecf147a21cc05480a11bfa07143568c6f180d3c9e06e85bb1a522bc40fe90509e0f2674a16873d174a2b8435d8b869dbb4934612c80b165e2cdc5958c2515a53afe4ce8f27070538962dd91b908be184c249855b099134ce59f83d507412f0e2dd8d28933b2b9c5d58b8d16761aee82993808abb2f345a883eb8d7606ea1c1cae316022e2459b9053276906ee5738bab16760fac6999380823306ec1c18f4b1d36157408c827d1042348c7128bc3106a20cc02e818b0036492c31086530ed2003c99897050312554400a853d133a260c3374e258232348c41083831e963a6c2ae827d07a6389441881f70ed21e5c79f93eb001e4cc4b82969b22fe5bac4fb4e258c42194c32a864924664fac00793312aa25c149258015184b062423b853d210a10ee76d866e8377046413e81bb2dc220d21e6d6e72ce61cf43b1424993c2279c47788731e0e38920ddc3cd07063d2c74d811904fa195432481bb10661da43cc948d28124fa49f593312aa25c149259381133a245a0ddc64904fa0e0c7a5819d03760f2474d8049023220bc1fc8249055a0a9c34e87e515061ccc39c8ebf250e178404a816a84930f4c13e864903760f341c18e9b04920e8659f8b57175e2bac59283a11721092613e8d9b023220bc13e83f9079a03b41c196871aaa0ab41538049087606ec324855d184a3b5c124873b285a58dc39a87e300de178404e809f1de21cf45738bab235e2e32124c04903760f341c1827d1dba1ff412481b903da0a3c02b857f013e3bc4357899711ee21cc7128cc106013b7602481bb04fa0f341c1832b0ff209340dc81ed00c611942bf809f1de2202c3579617121d3b5e2ee8a830ae21f8c04e806e984b1ffc53b832b0e6a1cec3a785770afa17b404f8a7f167e2d5c5d78aeb235e2e4253fcd9b0ec628664f089e711de21cc0428e2488771a94bb887e515061d3ca9a81a925a615da0ddc3cd0706157408c905d1f520d7471787ff09023f0c0d18655037620cc3b4879928124fac00795512e0a492c83a8df700290e0e2ae811904fa28641b988211a4610ec1c18bc3106a20cc02e818b0036194c3b49409001e492c749917f102600a44928015058e49ac8f88c952e0a11dc29e8c24870710ec08c8a190aba09f453f88310f2e0e0a53fc655070510ee08c8a191a4620842ae827d05d22374a94843b106601740c5801b0ed250240078e9320ea573c00a443b904210ec418864914fd10ee3b48797087529fe1e986530caa48cc998955127d6003c9258e93208e062406e8015058e07f453f840c943328642db8649254128662ae811904fa286479d81a31dba195441992bb1dad3b7613e8a191e76068c2ae972928060f3408c882f1dba3254b7e4f3b8ff61ff42df83689dbb3b742df87fb0e2a25248b185769dbb5ca4a0183690ffa1c544a491630afe027c76e8d9b90162ca250cc27d0aba0f3408c905d1dae28646cd9361214e011a1e6d0e90ca620c42d283cd28193b5e419805d0f3250249f493eb001e3a4cbd8948c9433046482e855d04fa5a1c6cd85bb0ff6068c41783f9055a2864b3b857a9433539430985db1506156c39a87e30926132c029828f1431366e13e811920ba366c34e8eff2d1d366e2ae811904fa1c543fd96e10377417413e882f07f20ab40dd886f140b47b43a7873490df620c03741bba9ca176c54185710e6a1f8c14781ba8abb046413e98572a3e366c3c08cdd106619241e9855d07ca1c2c4fa87fd1f2216fc19582d526625024aa893e9249645fc35ac18901ba3c8a2aec1190f0220cc1e98d9b2a3e615c13e804b0aba3d6435a8a052e0a4fac749847703fa2a1c8bf932f10de23fa543ce9305d223749678eb92661157608c8cdd0c92547c54387811066366cc2b827d0aba0ab415396010eaa53943a785770afe027c2df8ed70dfe3b7676e8f2790162cbc5788b2b1d722b4a3b1c80b1ec22c323a7d1ed0d6e1ce208cc27d023201cc32a9857106a20c41e985270bc617ac2f694e51e4e1d3c1c4837f071641143af87e51e763cfc3b18f4b8b7e39ba3b1cb51179a2c7c1d58cc11ec227844f388ef10e61d8a79fc35d315d3cee3af82e7052606ac3534f278232195413e985725c126664cc88ce9b37366c8744119823251ba791c3231a66)) (q (ReplayFast.packedGroup 6 0x20f449c88211a4608dc50c83ab148647c4007907512ce00e40aa870f157e016211bc119004a20f441d80a11272348c41085bb05d219045e187e5208e08dc8f893eb001e41d4925955126623a4c81a8029122203740fe82f2927316ec1b99045127219049d48bb5177e292c53d8abd160649ac58f4a4b957e2edc5908b0507563dba49cd5650ebe16ec49c957100ae200419590452ae211045da86ad132a310469c89e315ca2e2c7618b1f147e3d844b5c09f0bda15ea49cd04517862f245df9047176a16ec58181fd175228d453d8ae517160374179c32511f623f469f95630bda489a050c025023209f40508b511a46062c416896b246502860128119107620f413e80a10b7e0bcc4108d2302be24e41b3937912ce290e32a896b89c25d2a49cc119004a0284320883b05e6348c50c83ab12d616fc078871510020cac49c8bb300362c0439e83d324a524e61d58821107620f413e93ff14861cf449c8f6f15e924e623b855d12722bf2521d1f12c9a2bfc02e81fd07a6290a49cc53d08ee1cf42ae8df714a62a44749876d0ede2fec49c85ed256125ae13e8119107a16fc0128d2302be2084320883b17822e34af98bb716420cb42ae8b0506ce4de44b386550f2e13843ea85eb027e40d24b3c00f0065057e0cd815f29bd157670881cb1d4d0bce3208b1f065a0eac3af90450b7e0bcc1b3880100ae15dc2be85ed013e0fae8e48f6085e741145da8f6f160502860128119107620f413e80490142085c17988211a4608544b3896b07d62c745718ba71712006c660855c87d730444108cc107d62b5c5ae8b110312037479183d300ba5c121f5ccc1104214f41f58a8d149e2b4456d8ae108ee1cf4762876d0ede24e495885ed17f64cc249cc73d0a7a06040c3889110f600fc2518939126e24ec69f8c0113765a2c515ce1b26790fae29e882103120fac5c38b150e7a4ac4aa885ed17f50fae0c480dd14561cf48f88b1b07d60172515c0dd031214f450c83ab2562356479185ed0c0618041ee83df17f655e48f88029124a3b1442d876d1a7e2fbcb458c0c943320844c4917f027e344a4b5c82115ce2eac5c68b2103120cdc06e8f2307a60174b2f496785d23cfc1ae87e529ca55243f9871d0aed0bce1798bbe90b714f44c089b922d619bc3388e1f0c5e3ec2179c1191076411441e82f319822c7c5e48ba910272d9c5728b8b031211dc6fb80dd03761da497c8f2285e7046441e883b014200945e48ba916ce20ec8228b8b15ca3cfca72883b107a11dc6fb8769037618842a3985b10720dfca8b41bb95ee3b6c84240a1804a046441d883d208e02840dd89a705e62b8c5d38b89163a006c2aec18901ba0fae1e98f2285e704641b9883d05e629cc5588ba5163249ac57e42f385e60fac5678af915fe2bd4577818901ba1cf47918df707a640121f5c373058e0fac1ec8a6315422c449358b6287d72a345278ad124d62b821ecc1fd007a089446b88df180224fc190903d07a6204a179c8210caa3c820ddc049004a0ba43f281bb1042348c11b82f327d508de32a823700e10bceaa88a872e0906ee08c883b0142411c41e904512de2b8c5808ba717122d940c482c7007a037470f8ca901fd02865e08ae7171a2da475c8b04804b046441d827d0142068c0dd85bf0c8220041b397292806009463691cb020e4a9422f92be804b06ec05081a30b7e20041b38119107a09f441d86412e52500c95f855d004a2d3c5a98b4b168e2bcc5a184770a7a2d4434e87e51b66110424f94cf126d00960dd80a1034616fc4008367023220ec13e8641107a5ca4a0192bf0aba49341d582f3165e2cdc59d8b2b15e211dc16381fd14860f4c41c876900490bce0dd80a1034616fc4008367023209f441d86412e0506ee05081a3023220ec41e827d05e6169463695272396200406993f125fa11b4589832b0bca17b41e681bb167e2f145e98b57175e2bac1ea8189064623fc47e8c47122e1b4ca8c8deb081a07c45848b250572216a1e6c69d28f906ee6cd924d0b4a20041958c6d01a606ec5e183cd13c22864767809f0afa1104b1241bb90020cac1b497130fca1ca441c83d30376202c5088a5b166e2cd4578832311fa558a179c0a10346046441d883d04fa0bcc59f8bc517a62d5c5d78aeb17220f540c483371c2a03741d0890111fa37c469c8917177603fc69e803b16120f6451542f384fa366c179855d023220f41f5924c8abb16ec05081a3023220ec41e827d2372117c712947d0c2615f4b43869d17be31e441c43eb823220f441d80a103460bcc2dd880106563c1c1f58bc30aba018c53b83d31072259c02e84930ab60554264803b08820f545978ad3166a03740c486ad2c2e03fa4b3c55d00c649a4a1997792ae11576c2d94e51c9d0fae2dd80a10346046441d883d04fa011c2ae94c1283e178c309855b07075a1c02e42f384fa366c08c883d2f72028413e811903460124612838305e620e44b396230d3a01743cc96990fc90bceb4383f91aaa0bcc15387f7049a0784c2d94e52ce10e0e4b38119107a20ec4ce80a104fa411c1c1972907d60eac4b587990f2e3a4c525948c92d720ec13e883907a64fba4b3c119107a20ec4ce804904fa27c43e1838307d61a7477f896b24ce259a612c119107a20ec4ce8049014209f47838ebf184a20e43b4880b165e2cdc6fb8b2a9457) (q (ReplayFast.packedGroup 6 0x20a4a73806f05e204fc449959f0aed0156012827d00aa53ec32985a518da549c2459241107624e450a86a10f2230a4803971301324a3c1e98d550f425dc40af80e928ee1bac3fa85d30e76012c09585ed013e0bcc5e98b57157e062a179cd9b157e0bcca214a15a5fa1394a1d8061285524e601286532a4e122c2d2980d0702256c8364055804a09f402a86a10f220e0450a865512724f9c24697e1216e1d3c3994a158f221a848038a4b091a44b436f939f0562598249cc055004a30a43c886a10caa2a0c72693e70afe02540374381804a06ee61487910d42348c178902480ab009413e80550d361bac0dd823714963a0211bc6551d0106ee012869b0fca1bacc0680db85e20e8a02ac02504fa036c0dd80552eb208dc02a8ef901b647b4012827d0caa1fe4232959f2ff601843fb974f0f3a0e0206dc02501b6320402a975900aa3be406d8025301a47b432a848d0ff23b343fd8829006e1b923fcc61308c9036e012805523da08dc3fb87f90ade33e4766848d247a1f8202ac02504fa036c02a81bb90761bc43c3838113e9015606d8237004a09f40dd85770afa41143af85ed29ca24e4320836701720f2402a95e9036606a414982e700e6393202ac9df13b201544c44939837615dc309857d2066036c11b802504fa24e45258a15233250ea50ac309017e57a496549398376036c75a8237004a09f4310865512721be41ae87fb2ae220a400783eb891a21f20ddc0db1d6a08dc012827d0b7e1fdc3fc904512de0e043b481ba870320c441983f905620faa0ddd06f1429036e0128c73004a603411b832b04fa036c0dd85770afa41142f6809f0702190405c8bcd14c62d421c0ceb501b606ec2bb857d013e17b413e9045046e0cac0128a7706ba55c498583d307022e445758b2512be382c9c4438187022d42546c2f316312a1e0c3840a94ef0da478480bf247906ee012980d046e1fdc3fc8cf912b6346a06dc025301a08dc06d857d037629ce05c89b094c70bcc4c441bb8aee1774a72857d004a603475a827d03761be41ae87fb2ae220b449741bb86d20c2405f83c117ba06ea06dc655004a603475a827d0b7e1fdc3fc88250f3a20bc633800f0fc21f8c0dd889301b60d748f448259f02539a409c2e9293a0f041408394846f009411b88130d361bac9cc87e50ade567c04d83a3035e42e2409c237004a2674240827d23da298c2df856f104a178c32a899d0092204c310896f04d20924926880b186a2cd2412c23723da00944ce8a630ade16fc024848104fa6034b578bf910262092531cef910012096012980d23da09f42b78ecd104908de11b9622942b2d5c5d78b9116d62cfc575853d1c2a28543d84a53975e2e445848b3f15d60f54527d0532a31292e3cd84c6933b20ec8574939927225be5e9899d16a524e683782699cd22eea11bc02504fa603411b869b0dd64e643f28f091b4e1ff42df82f121b661c441d8829009255fc038820b198d08de01282690caa08dc7ac8c50846f08dc134827d004a012432a8813301a120449c8a81104924e6076865504fa24e4178813f001e02745ee83f7017a49b41e84939804a603413e882580de06ee32a86210a864cc49f4924b1d2606ecb8248138df246243fe883b1052331c10583eb8b1e1b92134c02504d20f663c38c5c84d308dc02483d91026009424083eb004a603413e9871104a017c3f98403019209a4415c5ed0afd09a66bc82691056232e03894e684d341146bc88390ed21e6c5e6826927d120960128cf9106a59144ad89b0902700946bc827d0df21ff441d9549041200dc201c2f1027e03b4622857101390f6611b802523f646241ec83eb9e122a0491e43d98afa027c2bb85ed04fa41145e68b51208e0e0658f82f387560faa11bc481004a09f42df9189009608da134d87f137234147b08b1e846f057c9bc41bb9e3e00520c5cb5716122eec59f91ff164904660c48ad2814315dc2be86130172013202ac80b1ec22cd47a68af0804b009402a80a1019b20846918a43281102865e68055804a046441d827d00aa194c2d28c6d2a4e11b40c580a11626519c1c08641104a48bc822872507ee09841778fd5071e1da41cc81ef09ca178c2f680cd1039028601280550ca631b408c883b0316169413e89d701ae190441285ed0142576c83640a1aeb24a9404f80a0831720846918a43245d02868228b51163e01661d58f61065a472202ac025023220ec41e805900aa16ec381845f28fa389432a8677027e17aca0f80ca80ab009402c95db023220ec41e827d0142208446e88cb00aa09a4521821505e20ba4925970512ce286423b8015075614f40c587052766552499887f701ba55c422091c48317576c410883d1486492c41d88dd05e2005429e826908ee09f446582e914320cb44b380ef0d3a3a4c16383d912f616fc0af937902461fd404f90db05fe11048b940a1977e046441d883d00b2028458f827d16a20094196818b27662f2411b96950e8a1d0c5c58b6715ca3b0c23b80dd03763c8c315862f07ba37547028d57202508de5d4832d1025062e08c883b00b2028458f827d16a20cb41d5804b12de16fc5c58b67160611dc0fe8e111336268c6a1890310e60bfc1928a93013e100a050c02505d219043f2973101da33aa02cc02504fa01645a88d230316290c9194059814216ec01281191076) (ReplayFast.packedGroup 6 0x1a7c27287e509f63c4a11bc57f0ca60094324857714e61742116c0970caa009c116894921f21184acf8ecd027a01944d882ef03b6004413096450d3e591c361838f0ada27ea116c0970afe194c01286490aee174405c8e7c812f588c01286490c42025c2f68bcb0fd230444e888752199025e012822d004e025c20887e3004a08dc324906b0ca65d142bf8577013e1744061875f17961fa44e48d43179a2c7c1998301126656740dc8b510732284c27a83908823195400886a6846f1954631422d888241145e5809baba61fa204bc65528de009c3f295650c15009e0138653012e401c04d822d082208dc37489ff0ade2f42208c027012e08b4350885f0ca6401c04d87912eb230bc30a88832c6e553a116c027012e026c329822d046e18345804237a00e1a845fd8c2f15de1e82116c097004e194c04d975916a6183466d85a10459026e3c886a10ca635e43ea954e812f009c11b869b012e1e1c3748fd51b061e8204bc2370d36009c329809701361044a72842d15fe369c97e856f0b3110b60138237012e1e6c04d865308221b74a5985df287510462f19779185d026e34d87e50ca6576c3e84097846e1a6c3f28027012e194c0128411013618543098a33159e1bbcabf82092aaa1b7a04dc69b0fca194c2f185e515ce30bc04d954f15de2a42208c097082108de0138653085a08dc3c38fd5174e5b8c30994e51da2210c04b80251496553c6aa855717562edc1538b750fb650ec049828f05224a9475797c50f15292e3298a4a976f184c5d586db09ca52ca5d5c6150ca65b1ca1d4ba7885a009c3298b8d8bc647b4617442d846e009c3c38ed110863f541e980250ca635e4aa7848b0b3e165406985a727e252b407485e530b6004c309842d10261bd45e59097138e30043e98b5714b22c925b2cbbb164a4e1c5844237804e025c11b44118ca60e060128f5c812f194cbad8cdb1fde025c2458c6700722854b228fd4846f588c01280270ca641147ae876931022f2a013c411004e18343248bfb16ca401a013c4110f221a8411b8381004e18548b18b01047a2e32013c411004e0e043c886a117f630bc5c6c48d15de1b7a1c0c41118521e44350865515060e0424697a915de02542bf423788221a840138237200e5d645a9885f16cb12346aa912c96a730bc580c7910d420094a729129159e4f9a11bc4110f221a8432a806b160208dc58ec7910d4212348968d5505564ae43e387329603195420886a10f2201ac012848d28461f8257fc69b0eb640743608e970bcd1e2e5e5878b2132334257ec2d9086208ac1494a33804a2b3c9d18e271e6e28ccac04af997222bde70a8b5695df1ae402b4ae78bc601cc80e8c2e959f1e74a388abf90620fd442b4a6393a221d4ad2906f2f6629045428baf17222d5c33586692556061c29c90c28f93210c9a6478b9a8641bcb298bba8e37202c5948b3515e2409c58643eb8f3a0faa208c0272c4508ce74a8b6a837720cc1198856804f06ec013406b8caa4f9a013c02500d610443c386e90dea1c6c6bc802710620f4c1f988410f165394309826f0f921a8c53185df09ca62b42858ab115422f2a558c0bf10252a863f489c71802272469f87d314822b1c5428baf17222dac5dd8b57164a2c24997967d0d624cfc99981f9089e223a531c5eb027e48f23e4c4110f0e1c6c418806b004e00946bc878b29ca1ba437a93e714c6177c29186e7041e4e8c0d687c9302e0e52531c4110e3601ac69b80268f17178c2f28c45027a0dfc1c5923d27ce409429184db0f160194a30952e8e371954726871b126b5964497c3f7125e01ba38dc6551c9a192403584112cb200947c1806f10861f1c178813f1d9a015c5ee84e52e8a07ba208c4110d36576c49a441180d6009438d841114c618342f18c45247a26c472682090f364c6a531c02508223d743cd895b1c9a26c2208c6551c9a104434d8935af461f92167c3bd059e10c2208c06b082220969578056882319547269659004a1954726864907ee54343fc806f027e399c20885768ff3539430985dd04ae473442b406b80d6036cbac806b0caa43e449a848d0fc21a6c3fc96aa80d701ac6bc88250f0e539c53185e3188a2a42531d4e729ca6034216c071027e17ac28d85230dca083c16d87db052210b2412c06b14c6183441240db8d36576c06d87e4904b178c622882515231d6c351807094c701ac0128f5d0f36256c412c935136101ae01286550c9224d41c0806b0f0e2094a73882d0ba6298a53bc5570fb5298e2bf85770ba202e40374a4f9776593cbcd4939acfa0c02499c3ab190d174ea7286130bba095c168855718460e4a1c0c69b046d08c6105957e80d708c40358655126a411401286492e8a19542bf85770ba202e40378f6d2e0a539c925917f002a14f43b4833324c901ae1f98655126a224c3f182f100d508c60128655126a192442b88250f3a596202acbcb17523a545b34025804a015411886531e9108c602a85bb004a1bdc11886a10f2230a436f86e1090e06bc01b80950af62a0c6aa9006846308c4b1142f3975e2e445848b3f149e2baa13ecd3316ad08c602a85bb004a1bdc3fd883d2a3e29c4c06838104fa35e4179879b090e53b46d2820f0fc624cc03893a9046204fc07684cf0aea0272179c95b006600e40aa427d87020094c0680550b761bdc3fd8655105a))))) (q (q (q (ReplayFast.packedGroup 6 0x25c01383810f2e4faa1c0c11d07011f463e8811d012e1e641fa88388fa3009408e80970f3258e23b0c4ef093d04760128761023a025a07ac7e913a221d44e78c47127a2a145d78b6b17222f4c50484771f42469c29e876d094619bc0b680f5233d1d863e880970c42194c01389350ec21f54c1847d18ca6188404b8027126a1d843ea87d0926b009c5e280970faa1af242fc7e9139234fc35696b88fab1954329862110425c149f58a8f2aa11f465478f748ec32dac5478b908d6f1cd413f87da823b3db408bc8212e59025e04b8027022e18342f193f31fde045c08e92e92c4504760128bcb16ce009c04b81170d6e0474b1a8bbf17162b943f489c70dbb28c477a46b78c1a178c35b85530a9a139235bc84119b61834b0786950b72622a08ec11717c22f340138bbf146a2af45c58b6717922c7c5a88d9d075627244e789c7190e350c6238c011462027c99988970b722b9450480dd29b61db491b8972822f00945e596230dba047408b94e5012e1adc1f991f3243a32b235bc11d0dba0ba408b861326da539404b8027004a1adc03b876108ca560c4eb8571293a0c5c0ef83708dbb588c36e811d012e0fcc3058fd526161da42b695db0c651b76b118025022e047430994e50bda025c01386b700ee2f3436e87619d56576c20886328dbb2f843f689c71802273c623893d13923414013802500ee025c5df8b67176a2c7c5a887d31ec24dfc16d873b0d561d840dc86dc8ec31da47ea87db07a614c499786cd093d1b7636786d108da07c42cf85952f8a044c12546b7804a215c7ae88352822317cb4985270b3e169c11c41fb85b6077c129411dac46045c30994e5004e04741f983bd03f60ba41c78281275a1b720fdc027012e045ca72811d0c160fcc98585ed03f5182e1f98237908620d20fdc3ff03f65cc44d881db2c8d07ee82287e91392273c4e389d11a0a311c5188875179a2c7c5df881d313230441d98b8b16ce2f248658ef7192611dc6ff82970ce2038c8cf411d822e184ca728615004a08dc2b78575023a0ba49b68813293a0c5cadd81df0336012c9e3411d804e207c08e87a703f5104609f895b18f217ac28d87db04fe0a244fc411d804e158420883d307ee0472208c027004a215c04b88370ed22f8483f87ec846f009408b861329ca009c20880770c164db417482370fda590c1959356846f273c6238bbf17162d9c6388477046e3e640f882db2f02077c126835b0091182e013860a83f72f843f689cf127a07ea305cbe10fda273c49e87a7103e07ee83f8bbf03f62d445f087ed139e311cc4c89c7146230045c58b1f2666324c80b80208823009408b94e504de184c013856110ae2d4420883d307ee0474174936d0c1636545f2949d013e0314181460ba08a1fa44e489cf138e0ce469f8f0f127a311c6008a3103f62f345648323177e29ec5c58b6717922ed40718c93145515b68229880823b2d445f0811d0fda00bc4e489c713a6350c600887317522f3458f94f1177e0eacab68a5928de080c17f8fb502960604045850b21f5104604b8834822f025c01385e30bca4fcc3059623004e00942088077022e025c2f285e3188a04f435b856d10860fcc38c88368d6f47b4b5798270ec21a7c0ed86c28adb025c2f185e5027a31140138025082201dcba286b70ec215fc2f386c9013e1f8c34f856c8d6f00942089745012e178c08b85e5027a311401380770e321adc1e983892e92142c26d807100ca09bc55082db03a615fc2bb87e5233206c408d824c8e331e34ba446b7812e20e2208d623004a045c04b85e3188a26c400885271eb90c0e3f689d11a724da208ec7ed138e30049978b1e822f009c04b85e327e6179430580970bc601cc80e8c2f012e178c039901d004a5d1420883f50f721794013895b027a3d6c18187a50afe15dc2f391990e32047408b82d30862314c4d894752f050c0e04b84110f72178c039901d004a5d1401387e9139e2c7c5e6893d03f63c3c4e48d431a0a41142f2813d12b60fd41ff82950afe15dc04f9199023a045c16780651362139c1168399103a3044ace83030c0628d45b38bc9176a0d240e68ff71c3d182e06b859f0b4e4fc2208c411012e178c039901d185e174e3c7842d87ee20e2208c073012e009c012885719d220c204bc0251796025c013802500ee192432a841129ca194c2e9884305ba182c2168f908ba7025c013802500ee192420894e504de17b432986212ea20a542e98a630fd1174e32486550f1e0fdc2e94411ac4600942088bca8c171e3c42182d71f21104604b86530caa009c208884307e63e0c419842da7d65544b82876922c9104621690f91d9a39f404b8027004a01dc329860b05d21f9420884650d6e1e3c27e87db05aa1b763f489cf188e08da305c65508ca07bc2e8c22d136110b604b8027004a01dc32486532e8a10b4aed857f0aee027c2e880c301721d8436086c90fc615b623589d913be26245f28932885b192432980252e8a025c01380770caa15fc2bb85d10186047408d8bcd085a0194216855717c21fb44e78c4721fe08dc27ac2db04a60a3c3ed442d80c607bc1168d0b0fa508de5df8b8b16ce4b54581422d85de00441309645071d025eb1180970bba539432a822d2c8a5cea116c655126a025e01286530c92009c5e5809708825f4204bc22d012e15fc8208655046e) (ReplayFast.packedGroup 6 0x47432a946f055f0fdc497411d804e047422f86550ca645842bf85bd055e2424c4184912082507c3fc90690ba213342f3869f0f4a259a2e8c7070fd2420c4e38c0117162efc57295cb1605124608e82af004e117cc41865509220eec2e84491823a194c01391610b7a117c248857e9523492caa8933127d22a3e19f8d48855f0474013845f22c216f41578b1f179a2ce457283a514ef0d2cace4a4b97a62c841d28b3a855f0474013845f0afe45842de91990bd2292c1fb82af05e22f741cc8b1f06665672157c45f1ea20aba525c655004e003c21584e48ff31bb457f42a98dda36d4a3581a505510abe34587f885531bb434d946b1b8e26aa08ec02517961954a378027023a20bc32a879d055e0aa422d90f914ee292c2f44a779d4a01bc17587e5035648ec539d36d04590aa6157811d105e0aa4525d623135f0ba444942a9855e194c013811d105224246d082a9105e15fc04f9623135e0e02157c11d055e20bc5398a4a925f1774a72973b125d29ceb1185dd29ca1a2cb9d806e94c71b3c5e24a4b823a0abc4178ebd004e1954525844108b601bcb11822d2a0a575c4e48d8c9497588c08e82af004e20bc3fcc5770afe16f48cc8ac0823b047432a87f90026290e0078a33925e588a3fcc6552e9204743fc96229457086c6de47f9804a0fdc3fc883281371104822809a93ff13bc2748668926b1bec105806f0d461b823e8c4c9099601143894711a052302208ec11d2c451afe3898047099910ae030845b253d047632a946f0caa0fdc08e82e908564db4116838f04ae37ba215c653004e4d0417490450ebe0fdc030845b033215fc04f87e9139e27447878d3907022fdc1dd85e1071e1424151853108620cac1aa8bc917162ed45728bcd160656843db80dd1bbd086e351806e823b1afc10d842b2aca1954a82811c8857086c21580268af302e42de85788857116c03180612aca6102212c42508564de235fc0250adf0fdc42b8832898b110404d421b87ee195401380251066215c26284e52a0a086a262c85700c64bacc02806f05e204fc3458bdd05560a8c1cc842505763aa2248c09f0703549418142bb8df6092a10dcecd023b08b4037409787ea1e6441b4027804a009cb968027012e009441087d53071009e08e80970702009c3c091de819b270c0fb402787020334013860d0436025c08e85e309be2fec66d8c2f09221e6415d4491812e18345fd96c885771a7479c92870d7e04ec15d923a8437025c08e85e309be07dcc5487591861009e013811d0436068c04b80cd0d3a0e0430685e317f6336c5ef88970b7212443cc871f281252348bf93310d863b641a581b9196a2722248c381023a18342f1821b19b62f7c44b85b9019a4d24013809717f6137c2ac849109661fa44e38a3110162cac5978ef515a5124634e8b3f17222baca0487e91e72271c9438c01098a2bda10dc11d0702025c066869d0c1a2fec01381f71042097c3ac922f27d65c148bf83330e6633c43f587691269033608e809707021834013821b17f60334b1a8b8d0fd220844e393eb2e0a554436e9330819b04741c0860d171a009401387110702086c04b811d0c1a2fec1b981f710420334abc9065143247c412f910d27d65c144b3955120ea24944888029002a1fa4199926b1c5227244e789c71d2606e469f8c471802093472f8a0905120a2c22287690eda327c1e994588703047404b8027004a0e043c080770ade12443e8869d0ea22ae4635888d0d861cccc2d8f3924551f4624883810ade025c3c0811d171a1854a72888314661d8e88a807309c201c439a9073017e48acbbb4491870215bc013802500ee025c3c0876309221f443c08bfb09c21854a7294b31106147435b47d1812e04743c08fd5004e28acb4d4491812e0e043c08027004a01dc2b784910ec71a743a88ab921ae1b0c39987db24560b5452644918fa2025c1c0856f004e27fc3f489c9139e341449e8a3317f617b424898572e86210c29895a52dce202c5868b2f165211dc9bf87630d56127a519c3810ade009c0128077012e04743c08b8d0c2a539444191152726025c3c0811d107228ae1539759185e1854309888314ed27fe3e883810ade009c35e47d19722009404b811d0702009c5e287e913a221d44e38c01139e311c49e89c91a8615bc59f8baf00ee1e043e88bbb0d3a1d4455c90d70d861ccca04953914991f465b58477150a2b1c3d3881f14121b4c0f8829f0fa250242858bfb0ef617b44d9985700d2210c9558b568fa32dac5428ac714822c943dc8b571bce06e4b3e82d5049a00ec70c917b291515be013802500ee025c08e878103ee1f5403187550aae1f6c16d985f1071157e0f29108819b033404b43818fa215bc1c0855f012e0474013940d004a5a6ca0c8bfb1a2a017442b86150ae23cdc20b841d062d262606e833f24724df24b9c69d1b4d1f563cb84e118ca290a2b7c7d1023a025c013855f0ade1e5cb4d456f8abe009c1c0811d281a169c02487d503461f4404b8fd51062108420e969b0fd22fec68a84e1139e18542b79431296624f4763801308da085412892bf2aed157e1c0855f0fa25b224a4c6d318963bda2afc097004e2fec30984910abe5d0a3eac7d10702025cb7c802510ae04744184381812e1f4401387d507021da43cb922f1c765c143f48935939e311c50495508fab)) (q (ReplayFast.packedGroup 6 0x2d54b9397888abf27244e38d0518025e24af1846795f22cfa167c05329b106be4108722809b0414017809b004e01342d1905d0e49013601381051b42026c01781151602184ca728025009a068c24889730ab65b2424981af0d7d0136309809b004a20843ea9065009a0b3c2a19839281215c400a95a103725272082c02f08ce009c08294670b4648bc2cc41058abe026c017810508ce1e7e3cb800e8abf00bc01381050abe119c3aec09b0e46009441c83d32e5a1fa44e38c010eba202c5868b2f12be2b4a3aecb9115d62c941a58c3e8e471f54007455f8b7a2faa082c09b005e0414ab880270b46157c24884672d911a3e3f489c718021a3c4058b2f15a635c46fd468f97222bac592834b1bf5157e012809b005e0454580846729ca09bc2f687d520ca4cc450c98392812492c9f595511db20d2c4888029002a249406e89c9139e271c4e88d431e1e30045188875202630fc192923922ba07f47ae8989211a1da447287b525ba0b22082c02f022a026c5808613004e16f402684910ab60412248c4e12865013604d80270faa4194026446781360e8601282cd8f322afc41c41bb86da092a082c1a3004e16f42be84c909a604142cc8492822b00bc04d802717f6178c2f284df022a4d04484988323aa15fc04f8141185e026c01298a930720fcc54841419042050208ac02f01430474013402f8136009c32a868f005e539430985db0ab604540508da103764434008800f007244b416641bb804e368404d85db022a539432a86530f324f145418053051e1a842498eaf05990456a7286150d3a458c94391090f325c02050c02f0142009432a802f0c26156c2ed85dd29ca17b434786530136009c8b696ed0f3209649e28a830e76014c3f186a10d4a124c03786bf01da027408a809f099206ec1e983f5074229fca7b8be1164504563cc8ed70d4a2a0a050c6130136009c2de857d017212443cc8a830d4a0282017c68f0ca6026c0138115005e4d0448498830afe410426f941f20d201942af82cd8caa026c01380250d7e5b240d7c06f04b21a94175971c8353018402f876729f900be3478655004e00942bb85bd005e3db4a04917f266229d453b402f81361e64347857f013e009c2bb85bd004a19543298621059a1a743f28095253e4c4c03782632ee206bc0d4873b0d8a1c1cb968147052a1fa4b0e89c9139e271c4e88d431e1e300469c8c9900da0fd415b82b9005e0fa6b1e8b0c805f56741808a4b04f21edcaf183e9006200bc8018a6a87d30fa440597b9165e423451f816f187d0fa65d78b3f172242341f48c3e859b026c3cc8653022a1a3c2bf904120d2507c26f809f004e15dc2de80250caa188435f879f017a02540cc80650fca0964391972d0fd2271c51882cd08ce0fd415b8afd07321d74199987c8ebb56743ae479f8aee16f42bf9199253e1f44037411581361a843c8811531064174812411581361a843c8879f00d501b65f08115121e01b49c447d180be3164bb8479f81361e443508027004a15dc2bf8c29055202540378935035e40aa347c6550ca6188404d8027004a20848328f6d001e55443f489c714621e7c309868f00991e7e04d88210fd2271c518875f804e15dc347c5bd1c924cc22f3c4670a8f2eb459e8b55171e46bc57444678fd2274469c89c714622f84487811508ce5e5208acb1915a22c542e88b0e8137009c04d860d0c9216d466d91fd0bc61d7c2a3901d00ae1524291868f0d2213444228157032e045444b454781361316c09802686df0bb418b42e79de22d32121c5232875026e04d962284830d84701411d853a47aa04dc11d01360904ba085e704860b3e013845f29ca184c0f283c106de527411685710099090e08e82410136009c22f85e72e82178c2f2857f0486018c1b784e484874fd427d854703ba4d72120c0251796026c08e80270482116c822824329ca15d4409949d027e06e40ec8e2b12d9090e013845b004a13142f142418136009c6d0875f059e53943098241136204fc558424185d20f043cf825b03b200441c7829326de52741f982e7048215c412193ec8f3f0fdc62742cf804a047404d85e3059e018c262d2231eb90b3e2f285e30afe00949fa84db0a8e591411683bb2a95026e08e809b0bce009c22f84c529ca0b3c2be879f06de04fc05c85eb283e148c26484cb0e0e011a3cfc11d12b60b3c04d802708be131430995db00990b3e08e809b0bce009c22f84c529ca100c1b782ce8807009c2d185bd08050dbe039802708be19dc0388da703b6096c17795ea859f009c2de811d0136117c26280250bce539430a895b1eba1e7ca089731033220d46d388570e0e0dbc16745e7804e1bb406d409b804a026c5e544c58bca311409e929e8137411426285e701364114a72826f0bda04740128f5d0ed22f343f489c9139e271c4e88d051e1e300469c881d163e3d841d9833318225a4455e8bc9176a1ecc88093871f91179e04d811d0bce24bc0128027023a16f45098f5d0a5614843e84a13804a04743cf8f5c925f026c2f686150c2641143af87e9139234145e68b1f1ec22f245da8b512b4206e450945e7804e16f430980251eba1e6c2ad85e68ff344bc59245e79af2319c00889670995026e08e85e5027a3114013809b253d0476012811d179517460c48337147d047608e962289231954008804c823b) (q (ReplayFast.packedGroup 6 0x9413e809b01420ba42bf809f004e475448493410bc60094017842b06ee152c26d8523099a01949b68403808e5e04035c32b00d50dde2bf809f004e47549a0802510720fdc157d33127d260e49258a8f2aa1028604d80a104b6588a140c8432ef240742a58dab0fae0b743b2425b805e210c3dc83f3106e1e34a374243808a4a62050d623013600bc050878f0f1a256cba440a1804e028422d8025005e026c21582430c2a53942ba825b035e119c41c83d305022f2a12dc02f004e096c1fb922f28ce56ec07782f11d92104212dd30b1faa03ba121c09b004e028422f8441004a00bc21585e30bca4074291813d0a96519cadd82432332096c1e98281175a2c8c5eb8b8f16aa2ba4a7b86b485032f8476a964284b7609cb57825b05de00bc013838f05220a24844857a848716f40d784d1013e01145e58be10fd6272469f8d432bda293a0f0c02f1086009c617861529ca184c0edc2dd1b56389a0ccc09b0459047612185ea8143588c04d802f023a182c050411d804a00bc013842b1d5604740b986c91ada5394309828103c20a340ed87e3082261441c740a18332026c0128027005e10ac0658719004a009c017842b0136028406582af03320dda065c02f004e100c065437786da539430a842b2e92152c26083772ae1130602384cd090e00e4177825b1d520e643e9838f07a644821bbc54b05b613d43ed84b513f60a3c142852f0496177cc5e8036855f026c0128027005e10ac2de82af0197256c09f80cb0bd50abe04d802f004e009421581990b7a0abc30a85bd03365d242a584d309920114236848706ee519c1b5809f01de04921bbcbcb17c21fb44e48d43149e1f4c5928bc52cfa31f458442af8bc63114065801109ca00e44b385512099032e2a580ca83330094017809b004e01cc3dc80a10c2a0664157837728762f7c0d7822d845a119e01385a3162506be0cd85bd035d0abe0cc80a10c2601cc04d84e5286508b65e59643138e3004af1906f08cd0666017809b0ba50286050809b804e00bc04d8655001e0abc3c790f9033208b422d959f1d9a5fec09d806505a2130484444bf850a1f6a0ccc1990136004c32a8a428957082c1c0c0450499066615790f9004e116c01786550136003c3c780250856567c0cc813b00ca0b441c088430fbe12e4bfd442b8de601da1d0cb23167a2ee45aa8dc5160d0e0601786550136003c01382af08b6567c09d806505a20664012845f21f21e3cbfd84b9097e42243ef873b050a20b415b8ea504160c0eb96871b16c90abe04d8653004e0abc1769883017e36842ee9608855f195404d800f055e004c51942af805e195404d800f0f1e00940cc82af0f92210c16b8077201a139482142af8caa026c0078199004a194c013809b0af215fc04f827c833300bc013813f1d9a0bc41fb839109ca154427d975303dd026e32a946f004e066422d809b0caa01bc539962283331954ba4809b033208b6b1183f7135d066604d8909004e36840cc802f0afe08b442182d707ea10e41888436845b026c2bf80271b42194c012822c84fb0e042a3422d813e0e045e5409b8caa51bc017878f0136210c9a5409b813601bcb118025005e1e3c013845f0caa0fdc116826107321a341038ea881371954ba4809b2c4506beb2b81a986d6049204dc2af01350506125890b056d026e32a8027253e10ac2bf81591c4501ae1818bca805f00bc324802719b616d40358093112d01ae04d802f0c92336c01391fd0c1a2fec03580250282110400894a282831314017406b8f3206a40a0402f8136009c017845f08b609f4035855f035e12ac1d0800f1aee1e5c3b194e48743026c03583a0895713043b3406b84fa009c017845b0136194c32a806b05da02fc0078799095653cc076809d0bc204ec032909309830a441478eae895753942ed82cf21250fa682e806e84fb09f42af809b004e00941f49467059a003a1f4c3e90136157c3cf83e904fa157c3ae809b035e009c01285bd017220e44188857083a108c007812509c24bf21f4c02504fa0b3404d427d805e1104013845f013619542af800f1042009432987d10e225cb43f484ab138e30043cc801304fa0fd4b5b862707d21ceca7285db27890fa6220845f0fd2271c600827d139234fcc4884410c4e21ac0dc83e90396217c16984c103e21a3a260c45b180e0adc126975f0981217e584873d160912ae59d8b3f12aa2cd213ec96f0956045439e827c8e2319540078799004e1a846148a83012a1c442bd47d1804a009c017845f013619542af800f0f32208422d84411f9e53cc03285dd0bb62a0c12c93c50fc61cec029828b051e4f94b9680d30fa20fd415b81f1240e189cb0247d190ae2f8c6a888328e2312a425f86de8abf026c035855f0faa1242260c4c10af51afe126824f05b20db22afc025004e00bc22f806b0882026ca5182cd002112ae3f489c9138e34fc60086ad022b1c4458d41058caa1a940088799150501ae012809b005e1104013845f00d61954b76879900de5dc439d885f2e5901ae32a882120ca47c47b6940912aa0052026c6550d421e44bd4806b204a12ac515402f8136009c012802f022a17b4a728613160204146d0804d05da02fc2be85a3035e068c4b982cf0abe1afc3cb87628d7f156c24986be8abf02fc17681df1fe23abc1cc855f0fd22eb459e8bd715d2) (ReplayFast.packedGroup 6 0x5b22026c04d004e00bc0358781004a10ac03694e50c2a220c082911500164444391819912ce00e42ba8571099d01360358025004e00bc215804d001601b404d878129ca18544418105222a4e4a082c54b09c21ada066c6a11b49026ea72802f0f0218544419115004a1f54066825f29ce1f8c88689670e6a20e42ef985f072a0b6c235824c80db002c0268025004e00bc215806b22221e045fd85e529ce60e49f5806d26823f2c04d88432a5a339441b8e9307a65c5a04dc06b00162fec0089393004e01b49a0806b009a00bc0058d7717f600449178039194e179488881f7027a0abc04f819880db01ac5fd800b009a00bc3c0940900da210c41b807b87e65b12036c06b17f6002ca0496c500d62fec012800b009a00bc3c09839281245fc9f48345075635dc008922f1b3a27246a182ff013e0bf40dc8033221a009c21594e70bca07dc09e81af10721afcc2f400b809a0094013802f085601ac888878110421ee4065809b0bda1854a72888303360414b03825905a2626c3f1869d0bbe1f6c03788390a620f4c08a806d017e027406980ed2716002caee832b2dd202243f689c9138e274469f8c0110ea1af4b7397b925c635bc33486710c5e18ac03d897480db0f24149806d03d504562d185950b32129cc23406d80da16f405c93e5121a034c1958c030fda5cb2036d72d01da590c04e89c913a2027c6a18d3900d9026e026802f00d61e044108027222217945ef809b185e15ec0ce813b07d1026e0358821009a17945ef8027022a474404d411580d62084012972c8137009c04d802f009a179403587810f72208422f844117be44440b5857b2c8606744e489c7027634fc600806f022a3a64c4d40cb80e6401c35087a0813701ac4108c2f009b0094013802f085601ac3c086210ca61954026884301363db4aa880cb0c2a5394441814185ba1f62065c02f004a009c215809b0f02032c8bf93411cc24cc2065c02f004a009c215884306661fb44e489c71a7e28c43af844108be150c35686b10e76072c9b98e92813700bc421802722221e0416b83f502821f7c30a91830afe12e42bd404d8caa194c3108025004e00bc215806b0f02013404d8f6d29ce48bc925940900224fa44b3906901964cc406285bd02bf057c09140cb8022259ca7383511cb206243f689c913a2274c69f887510e619bc29884cd26ea110422f85430d5a1cec40d90890572103a04dc06b005e032c02680272682194c035802f22221e0482e809b00de0bb405f857b033a04ecb04419d91060194168908881374174437404d80d600bc04d804d01975394050c5db2c0d026e05096ec809b00bc0138025085601ac8888781009a05047e7802f00d61e040139111004a10ac026814101420f2404d845f033a0db4065806f31361cec1818f7f05aa081c25e82508283220c03282d10fb104164418d86809b20b401780a10792009c04d845f0caa194c0358781004a04140b5819d009a2eb459e8b8f0282032c4ea989b04c65e0c39d83a08283009c017816b004a2ba45aa8781110642242bd809f235d0136013802f00d6026c0b5819d01420f24082882d08be194c012842b0f02076c065804d00de1a940a041db8ca6009c017806b013605ac05083c908be110488887811106019484482590af60a4c04f81b910d60b9a0b5d4f31f9e63140374105a2221f34168989b00ca01bc7e7819d01950286013809b08be110432a86530c420094017842b00d61e042ea894d1042419439191f11432539c92594092aa24fac9f489110052249473f8be10756271c4e88627190e44bc51888750e8e1d248ec916f038a22044a1885908f6226204dc655004a009c017842b00d61e0404d80a10c2a539408291630bb6220cb0387351eda4434a048967245609fc126874c82830db41e487e9139227446a18d3900da027c0b585e10e725e44155873b028218ea065c13b23150286050809b0ca61884012857f013e179a050c29d004d026e32a8621004a009c017842b00d6253441090650e46492c9f4896700722f843f684cd099e274429885bd10ea37b4998406b805e009c012842b013601ac3dc88430142117c22d825b0502178c30a81db29c90286017806b108602840138da10196539416e9623078a0fcc8b684368197026c017806b004e02846d084670f72009421585e51f9607840138da1005e210c1f983bb19de556441b8437008e1e343e294d280d7026c050806b0c2a539430980cb0aea0664012822d01360284035861529ca184c01380cb0aea0664012802f04fa1e1cbbc878f0f1a17ac6f2938b20de577213ec09b014201ac30a94e50c26032c2ba8199098e026c050806b0c2a53943098027019615d40cc8025005e10ac50a943b0aea184ca72861503363cdc7139299059e0b4425e87da8333009c01282e926da5274409831703be076409f819b06e200cc01a9298819700940658027014236840cc40cb804e02846d0806b0c26539404d8025005e10ac065846704fa1e34174936d04fa152c1bb949d059e0a1c3ed4377813e15c420184d284fb29cc4d8406b8136178c13e901d00e601ac1fc978480d7009405080272682026c2f1827d203a519c22d82e92d5e609c9b681d906360c5404f806a84fb02840139341005e15fc8ea809f04fa1e3c3c682af804a0aba13ec0a10afe027c01391d52682)))) (q (q (ReplayFast.packedGroup 6 0xcd416382f302ae11b42c38969120621cc1908323218210340f880d3164a05ec3708a6d06be1fcca9e4157822a1c04005800125722f4c08b883f0d421e644108655216e062c77f97a8822f1a8437c8e8a822b002c00086a10caa194c15887a101eb4ab489640f3804a208432986b303b6009441086530016045c136819907ea0ffc3cc82950c424c3c079884305ae01dc80687d90fbe0584298832b0fda271c4e88a3110ea161c2c492050cd217f40ab40f387fe0a5404d85fd1016296c0798b3681372f4c5638bc514822a1459f87e91392273c4e389d101ea32fc6238c01146221d424a85870b12324c23d8c4b01c2038c0ab927b093614ec0ce82f5022a1fa44e38a310b0e11ec4e78c4719261624035809a833b29045638b25066646b4190888106ea07043fc4117804a045c012865310421acc3f481db004a1a840cc87c900160ffc3cc8821052a195431089c9139e271c4e88cbf1a0a350c7878d17146221d467d85870b124814236912d2f0e07c415587330e721cec2f097a903c25f8c405858901a62f4c5848e4901c62bac0f5819d164907ae90291ad21a6423488d866f154e467a0f0ccfb16662cec59f97eb2b562bc4824866901c64bb49d2908c83b7009400588212fb5067605b976c8333002c32981990c420094410826d033a06bebed86b304921e9c14a81af096605ac018847d08f62fa44e489c713a232fc600887519f65ecca45416b82d62fa20d7cb3314b62a6459b8b3f2fd62fa44e489d102d632fc43a847d08ee060c955866910d227fc5bd419d852a12cc0ce87e91392271c4e8816b197e3414600887500621acc23e847b049233ecbd9948b020b33ec5998b3b167e5fac98e8183255619a44ff908d020a1d14824419d96de2cb45a28aa5143a5e7419c87f1138e300451883210646080407080e32d590666012882103325cb4012819d08da1a849a888210ca618840b5872b0fd9067635087990caa194c87b90711639066e00597da83330094350800b0ca62084310885725720ac4b1b912d0e7611b40b587e9171e2d5459e8bd70b0e0e7c7ff904880ab0ce419040258016009402a8001107e4d3202acbcb0ca601545c54161886610e4a82952d052205841e74157978a2ebc23e86690cde392407185ff233d015602a800b004a0a54310802702830ffc53d8ba9177e4b9c079c7e91392271c4e88cbf146221d42b385890b0e19ac079847d02da561208ac5ff1cee159a02ac6531716588c5e587e9004e002c012879d0f920fd431089c71462161c236907b009a015403789bf0dc9015631089c71462161c236802f0b12272465f8cfb13a221d41ff86ed00aa2f245e68b1f175217f45da8b03235a0d2450d8dd12149015683d8bf7027e01ba026cbc925ce0152012c655001600943c7804d00021c0441d86f105620a9c6a786e51f2212bc6db41058bfa4c74955849b075a2202026d6231796194c5c5800b004a041424a804d00ee1e9c310811502821fa45bc82951392271c4e88d3f197e3414518887519f6161c90297b3179a2ea45a88bb525ce4c74c46928d0c7905060ab86550f4a3cac6358a731bdd04566c6800b0c4200943d38b79020a125414a89c9138e274465f8a3110ea161c2c492052f662ea45e685fd030619a433589ff0a1a15040b68bfe820b2f2c3299155009b009432a81050dd236fc0a0804d00de0454b1141418caa194c01281050dd21a6c7404105804a04140a0842b1b7e01bc0ab962282d7271c51885870d65055e3c783f7027e1a2c69382a326da15443ed805309f63b320a0c653001618845bc814117722e1c5a68ba516c62eec5f485fd1e06271c4e88a3110ea3e1c2c3414180162de45b392e708a25312082c0250caa04142158dbf00de04543c58dbf05aa082c0a084ab06da0aea0a0c78f121607b415b828f105a1f6208ac00b027e0bc46058bdc820b194c0128655020a002c1b596d90096194c00585c90caa4de40cd815700c2058c71141058dea0faa012c00b004a01b651c9622804f002c5bc40259796194c5c5802500da1aa401382f500160a543108b790fd229ec55e8ba916a22efc4e389d1146221d42c485871ba64c7423e847b01371fa44e88875138e28c472480e301c22fbc44f89290162363c4ff845680db194c5c5800b0c42009c3f489d110ea5ecc4e38a31139e311c4e48cbf052a2de467d85870b1248145e48ba916a22efc5da931d19264284035c47b01c60384a63927b0e82070c7154027804e588a026c69b0dda56543f0402597962f2458f800b0c42194c3f489d110ea273c78789c9197e34c4012829516f22ea45c58b51177e46b41a28ba914f628d49738bcd0cd24aac36a8ac3211900965e580270f3a009400586530caa188402686ed28d61a6c0f8820b041a1f845f0836b21d601bc4e38c0114620aa43f284ad0952025404c8321024e5e5cb46404d8c421fa44e888752f662de45d48b1f0fd2274c43989c7146227246a18cbf052a28d453d8b8b16a22ed459c8211235a161c1a2839b038a07348508881181a444c6438bef014e11e2017c6fb10f9009e3ce856e804b588c32986210ade1e745e58b512cc62fa2005c027005e002c32488413111002e017806b0f02009c012842b00da1854a7288830016210c0a0400b809a009c017806b0f020094215806d29ca185444181050016) (ReplayFast.packedGroup 6 0x274465f8a3110ea00b45e68ba90bfa060ca1a88f1177e055c19c8e4b013e1fb44e48cbf19f6271c60089cf188e4ce458f811906721aa45f7889110d224a44da877b228e39d443080e114120c9422b81fd09ce2c0c0f1949c814b2d445df85d506721fb44e38a31005a2f3419c87ed139232fc67d89d310e6274443a89c7146230044e78c471a0a324c5d485fd0306392c55e8bb52672428494684511d8202949788210814b0ce43f689c9197e34142fe928d21422af472589c7146250d460089cf188e27441ee91771baa247c05282068337588c5c5800b0336009c012878710720f4c0d787e9011a27244e389d3197e30044398cfb157a2ea49738bcd16a231c42b3933925e22c7c10881e1176908466828cbf21424a3443388a3064630fc07080b083c31a6c78441af9716002c3f489d310e6274443a89c7146230044e78c47139232fc0d787a710ae2de45df808d19f62af45d492e7179a2d446388157255607841e992f128b607ac3b78dd5088e52220f5d147291107860128834835f1e9c0cdc857004a35740b5c04f28dd055e23e93da8233080c1ee8320806344c467d87b30f624bcc562402d806200b42c58a6a81eb126c42c80e11e8d0236018802d260229aa027c0250016013c0008a3928e21e741568c5d106203d404686a1019658dc39c86eb0fe658fc27d87670b32179402f942a81eb0094005804f000251c41588073011a03d4065408d801601b4027c025009e02341fa88390f322f2a046c04f17ae009404683f72dd1023641a88390f1e215a027c15702d61e64027808d0d663f54b7787e9004a02340ab816b009e1acc08c880b138e30044e48d3f0f323f5441881af03460a9c15883d30f7201cc5dd8b572bba0ce419180d3194e166424784b5095e09346f195388233274443a89c7180227246828d3f004a1e643dc8fd507a6066c41881af001612cc0d187a71422296c54c8b3f2fd62ca459a8339311a4a3499c81190e762b24715888911925174190411996660a9c039989b2d661f6c03791870a6236bc33880e7023106be35080cb0f8e58da0b5c025059a055eb11808d809e20841fb808d0f1e3f545c5408d90422f2401283f70016013c410808d17163f543b4930b16f21fa44e489cf138e32fc7878c47180244c40ab87a51e122c7c026c00b25ce00941998c27146a002c36786d108da329c3de80d3009a2d9c191851302f25f2a0abc7e9139e311c367846d02831ef42b6408d804a35e44108bbe809f002c2c181e1009e09b44108bca809f078400580250baa05040d181572fb607ac3dc84b3009e493440587b916522fa44e48cbf030611044758b38809f160c14a8ac714822a145d78b3f16ae0ce41ea87ed1392271c4e98cbf1182300451888731c2a3e34191943525e20804070927b02d618ac24d8887009e22d4440808d0209066698086cd0649055e0f080250282160c0058295103e17540ab81eb0f4e1ee40d784b303324934b738d9b0fd2272465f818308a611442fe8567138e28c4902862f0c5633ec4e888751802273c6238d0510164a3454c827710d20ce40528947040f07044ba4199958e29045428baf167e2d5c315862f004206620f5c02502820b34b11419db11a349425d82791016463a0abc19b028300941fb81410f1e20e20a0c00b004a0784410815703d62efc1038ba917922d44410800b0fd2272465f8abd138e28c49028cfb139e311c78786a9004a0a54649842d0ed2451c504819d0281081e00581e11042055c3f489c9177e271c5189205197e33ec4e78c471e1e00941fb81eb0d520a541ff8857106e1da48a38c11157a2f246498a090da21b3c0ce811483d70dcc82287e9139232fc6828cfb175207ac1ff8abd2d6a4b9c5e68bc9176a114c40e8e2b09764bb480d41eb87ee552a0f0c583004a2b3c6bc962328e20ac403986a10196367c58e41c18c5e161407086d303822fca0edc8c5039d07062258898833b18bc4348bef125a508478186612f7e43d20ccc3390fe2273c4e38c471802451ca454161a83e55f20abc00b10422de208ac47b08fa4a72082c39d081209c41bc404f910e228c3f689c91a8632fc02785fb1c96452c05881a11bcd03ce34d950e804b002c32a8025221a003c008803901e6347c00040f38caa0094008800f2496194caa8800b0c423db40799409312e00ce9f5800b13d600440078039124a24440148033020a4fa4035801500ee210c08a85430fd2274443a86690a6226c43c09276822b1fa460f8f0313a25c14220887521c61332035c7e91d2a27244e789c713a23c0c65f8c47146221d463789ff0ace16242c38e4922de19ac071847d0296467c03581ff001104169f58011001e00e44928911005200cc19c8be91c9627244e789c713a232fc6238a3110ea060c2c48dd30b0e45bc98e86692556110463789ff2e0a11f429884cd00ee0054035800908ae07fc870406b81c211f423d80e317e61fa44e78c47139232fc850806b0ede1b42079c0250caa003c0088de8804b055c00586210ca6195414a802510421e6407980010d42045438092b9107e076c4058b3314b62a6459d8b29165e5fac0b0846d0b0e258451e8cbf1a0a260c990810482c32cec85b87e1166a1bdc8648b2a82af0094079800b0002045c08a92b9107e1c0435087991042194c3108bd317222d5c59f8b0907aa)) (q (ReplayFast.packedGroup 6 0x274c439945b138e300460688b929e2066c07180dd158a0634206419ba60e35d41934157804a51ba0a0c2c703f24674206412fae163daa012cbcd004a41ba08ed1471cea2b0c3d8881d25e6181c649948907be03d2089c79d1061009601280090c920fdc41a4025804a2f2a074c0090c92179408e86850b2900960129622811b1a6caca4025804a0024422864907ee35e49858fd50ed201b42368b511e8a2efa036c0090c92329c5238594804b2f2cb118b8b001600244208845004a2de403686490ed202341fb930b0f4a3c245f087ed138e272465f8cfb1802273c6238295179a2efc55e8b51163e4ccc4998e75014e49ec5fe408d811a1fa44e48cbf19f6271c5188c01139e311c7878d051a7e41145e680e929560e6440e86070c0a2af45e48bb516a231c45df8ac3228e324c721933c81d30ba45f08abd176a2d4458f8e2b0d5a0eac6028c8680db0fdc027c0090c9220e2012c0090c9235e4b11401b866639fc4e489c71a7e32fc6a18a3129de46b48508157286a223a004c00b00120094000801b0f2220c441f8a39200e013c1fc404d8df238ba00dc00b00da002600d972d00360024027804d30721e5c2708d1518ca0dea026c01b179500864cc8e888037009409780090042267c00580e9009a34545fd869d092204ec00d4111938e30042cb40e9804a00240978021133e20c40cd88431faa002c02684e117f650bc8259484809b588c010c12f004a0084026879715723d72026c12f001203a41f98fd50f1a2f240108009025e009407483f326163f543c6800b24862de433b8f090fd227245df8b1f138e30044e78c471e1e32fc3b49131009903a6010812f2bb6070203bc69b0dd21b7a010c12f001200843cb84e11a2a31944274021825e0024012802100ee0fcc7ea930b0ed21e340a040778012009401081e1025e55943de80770ed21e342b64077801200940108595194e04bc0f0956501d2042408981111faa3d741e9807700e20bbc3f281ab0362093c18c87d3224100860f0800b025e142c0048025103e11b429585230a3a3f547ae85e30bd60f4c1f987a700ee04f41c4837f0382187c28387db05721f940d58be30fda273c4e98bbf188e21cc5a88ef331321b4c20694f1053e2ea40c0802083c30024097924309161e6c1f9939f0383013c012800b00e23114a17826b2ca2395a0cdc99f2d0e3f5209ac2e9062d04be0128009009e009e0078c0e80130024013972c813713843508c612252415c8a086e0804f00243598025004e00240f083830f2e013c418884300ba108420e819b03460ffc1e984e10016026c097869d22521ce491591412906092c79290950fda12cc36289c9138e110465f8c012f72060c641412f8016009c00481e1004a0e0c1ff819b0f2e0174418841d0842210c04d87e9139232fc097880b026904be00597b6813700940d1804f0f2e01741e984e10a16002c2ea8b7f178a5c5c584809b17761a74894873924564504125409b975e2f145e987e9138e28c4a1a8c01139e311c78789c9197e34fc4e989d1167e2a145208ac721425a0404d886917de251c0e09301065211ec366812e83370094013800903c20e0c27087970016013c80386a1139633e40cd83d322521ce4123841d082e108c915914129062a2c03286e728d655fc009961d08da172402580ef0fda04a44e789c7127a3004abb92811ee9078602780092d8a013ca044135826a2cca0d7c83925ae20d2097ce75025e1d0483b86ae826b2cfcbf581350acd06764218d7c826b2cd43f489c91a0a34fcbc48b3b02a2067202acbe9138e300402a4105835a083a019c32301c2219407a88b5026a0412004c027009e009400498390f2e1384632837b0bd50026013804f004a0024aa8879709c231942f5813f13ed0026013802500121e5c2708f5d0bd604fcbb4400980120fcc1e9800b004a013c013816b2812003c008924b27d648cc4888029124a625c5f48033139e271c3158c47180206bc7ae876903d506bea04800b1d3e0fcc9198be9139232fc0c1844106720f4c4e9887325e2271c6008e4b001e0044492802912221e9c03b900b042223ac8f8401b9866187a004c0252616009c005804f02d6006c02e8839106a27aca04801124961da43c0891100520054c4b892510ae1fa478183ff1392273c2208cbf1e1e311c2b391dd228e39d404f81e10d521a740d7947322fe62cc1dd83170eae0d5c55d9331092a028c00441af866606ba0f0c00b13d61fa44e48d0528120dcc8f890752b4212ec7e8881c82d7401c3c886a110624f9c2708a5f225207ca013cbcb004e588a016cfd727f5009e5c58025004e0fcc0168237179100b6005802702d600945bc8bcd07e64c2c1ff804f1752078401683bb05d22fdc1c7813d153e07740f2826a805b17f43f489c9139e271c4e88cbf1a0a311c6008a3110ea343c2b38bbf163e00b40ab88f1015e029c0358333286a25d42c286cf0da61dbc10091430e8a0ec440e41e18bfa1e9c82287e9298a27244e789c71a7e32fc6828a310ace2efc40e8157176a0544a1a82971a4a114c13c8dd482d72f348378025004e066c7ae879b02d503d6442888110c203d40709238835f1fb44e48cbf235a274443a912b2dae15920cdc787108620c2013c027179502963518a7c804f588c5c581af0336009c5a880a5103e0ce43f689c9138e) (q (ReplayFast.packedGroup 6 0x40ca0cdc6bb168104ae063835f0b7e5384095416b866a07f462a415792b232fc49e8981094a3cb4338414b86ce4622097c0d123120002068c363293603449378b5906ba2c9c5c0836715da2d041cd8c2b17262c9c5ac8aed170203445a0839b1b9623b4600943901a6350476540f38cbe160c5d186370be6394a04bc09f011a03ec90c821c811b2e8c06880bf301a271203dcb2714ce2bb447e89171f69017632696d4809f002439c81b320e6520c0399510806716542cd8657013200d49178799207100a63cb8791091d009e0b791aa804b1a6c37787e0802b00245e7400b970257545de4009804a202c00a80090016000451c966f16710096004801500160004b378bcc802b00243248025002a01cc3cb87d5107258844184015802a2f5cb748015004a2084c1c4015804a00243248029282e009401480330012192400a8097004e013c03d819c809f002432480972c65009e5e98cb30339005601280290066009c0048649002a50a4b3940278012192401280291e6600540d18033004e197c40f85d517a62b1c5428bc5167e2e445ab95dd06721fb44e789c70926311c6008a311c2a384c9a28aeb01c6080c64989bd15565d8200ac0090c9250a400a4033804a00a42ea800b00121924799804f004e00cc02e93252d8901760048649004e01745ab8cb31069009e0048649025e009a02ec04f07fe00243248f3300161754019404f8f4e00249748014805300940048845005201cc3ea83f900b900a600488451082009400a8029303600244208845002a09242ea800b001219244208845002a00cc02780d3011a202c00580091082211400a85d50c9200cc02783390fd6271c600833901a60c8c1e98fd50f325232046c339167e31ec3f5404f8012350465385a9091d00ce32f881f0066366c40583390fda271c5188c01139e311c32f881f1422296c54c8b2f166e324c02783210646516410180e308f62aac2c3404f966e0ce43f689cf188e2cbc4e38a311532296c649865f103e0f4c1ef83dd1556162418f90050da100ce5e28b9116ae2dfc5638a41150a2cfc3f483d5067227244e789c713a632fc4608f0f188e3004518887325e24d1419182030402038c070927b0b0e2aac5538a97228e00cc27884f319a900a601280091082211400a981b004a00a40048841108a00540278d9b009e202c00580090c922fd402797b70672401c1e986a1108a2cac5f489c9138e34fc6008321064607c4069912d1a8216b4569922107f22c34b1b808d0e76375c59a404f801219245fa900707a61a843c8884500162d5c5bf8b3f16d60ce43f489c9138e274c69f8c0110e64d140f8912d07f258dc39d8dd7177655fc0468b0921822c92014c00b0012197c012884510820054324900707a600a40278d9a81d31bbc930404f9eea0ce40048649200e0f4c35087910cbe1fb44e789c713a63c3c6008a3110e6066c1908c3f01c607c4405920529e244b4079942d15921b84236848d0b0e1bec54b814115e100a6350879117222d5c5bf8ac7150a2cfc19c87ed1392273c4e389d3197e3c3c6008a3110e638549a28e1325e207c4071912d0dc211b424685870df62c240a08aa70a1e433a00ac0090c92002c410816b20ca50244f5922f001e4fac9f48925122200a400a80390672329c25b9551139e271c4e98c47180228c44398c9301d21cf43a18673102e453408e83d307be013c5f78769125228240f5411da8b210243d5914681d3273c62389c71462324c6008f0f139232fc19c80090cbe105407483d307be013c24d87691296499450492f30a7d03a64e98873138e30044e48cbf15920c84a2d83230402038c0708bef22961814606406d8ad60c62012cbcb2c4601b401280090c9203a47b58831004e317cb498527194e16b411c40e980da002432480e9129e2d42074c06d004a51bc67c8bbf17162f3419c9857179203a43a2811c81d32efc5e4800b16f22e2c5f489d310e6271c60089cf188e27246a18cbf06720ffc28580e903c21d0c40a881702ae392c8a683df029637520abd2f10642080c0e040e9977e2f2419c9045023901b65e6802502ae41bc00488411792002c5bc80e9108a192409f802700da31c42958523090a00e43f58fd52fea2d9c4e489c707a61a1469f8c010b323bac0698bb50b2e1f0c58f4157979a41bc0048845179a00940ab81b1177e31c40058b79171600244208bc90fd2274c43989c71802273c62389c91a8621145a8850b03c241143a28743102a205c725914d029607020f5d14708ad052e04f8b5112ee443c0a58ae5163e2a4c1ad82e9296d07865c5811d80162de43f489d310e6271c5188c01139e311c78789c91a0a32fc55e8a7b146a142c20a81e10bda181c302881922e201c40e0811d033e516c0cc83df01c20c7c93d86d283c3105455e8a35103a0ebc1d681c125e6111c3db840128b1070655e8a7b146a22046ea80e324a906c60ab879b0012192441c83d30a162114420800b179a009432f8b79146a29ec55e8bc917162d446388be91392273c4e389d3197e3c3c600887325e2516c0e085ed0aca078434d89ab03622b345b341e1979241145da8453064610540718dd483832fa44e48cbf0f360024324883907a6274c43992f1138e3004682850b0cbe45c4038923d033e066c06e80e103621d0c30284471c963d8485841b197d2) (ReplayFast.packedGroup 6 0xfbc0bd803701d60bb4987825b284e1fa44e88875019a19ac0a286210c6e0fcc1dd94ab106a10bc01640eb85da007c987825b0fd2274443a80eb284e033433581450c4218dc1f983bb071e0c7441c94ab001e1e5c4f74037806a0d84008809f07de05ec01285bd0b8e16c42e18037003e4d54987825b0fd2274443a80cd01d72dfc5c88ba10bde35fa066d4270cd618dc4048cf3205d00de1b08011013e011412480250b8e01d40dc81d5006e094416f82d313b227544b6807120ea38aa03ac03506c20fbc18e842727f5004601a804506c200440bd8121016e00942de85c70b62170c03a80cd1fba5afc60c87e9289627244e789c7197e311c4f48a310ace49142fe866317b658c47e993e0819b0d8416f870d04e24fe203ac0250b7a170c2e38009261e01d45eb8b7f0fd2354c1084075a61e01d43f489c9197e084407597b680eb20245cf4011804a16c42de85c30b8e004423680cd00123f74b5f807918321fa44e489c7197e28c42b385870bfa57fa008c183002201cc01285b10b7a170c2e3804500e9060e01a83610182063c1f74075830600b40c182b905be03340048fdd2d7e30643f4944b1392273c6c78cbf1e1e11042b384cd248a17f429896310f6900b61b08045005a0942008c0250b6216f42e185c706c2011400880b7001e092410382d300ea060e00f80cc80eb003c08182511aaa4fdc15580750aa21f6c28284cc80eb03340b0930b2c46091c39a4011808a0d8400880250b6216f42e185c700ea033698782590fd2272411c8cbf0422426a03ac009293d009601a8361008a049c6d480cd0482027c06280b702f607e411b80110e4a098c0128183001201d400f826c804b098c11b8035008a0d8409380c50df60094a034183830609b69ba84cf02aa13f40fd806484c700d40228361024e02dc11b80110071060e3878182846f07e401a953b04da01141b08035024e031404f80cd1b52098c0048075003e09dc16c80650a8a134c220823684ef09b401a80451b520d8409380c5001201d400f80b704a209c6a3093fa84db033402286fb090e13442a2806504d7077c16c93fa84c701cc01a824106c20114131870f1836109421795171ad1098e01a824102f601141b08127018a027c6d4818383064c3c12c87e91392271c11c8cbf146208445b78b710b0a281a12ccb7d173e2e3c9ac82110c46365a0fcc035048205ec0228361024e031404f8da90c4207e484886fb0e1e007c9878263047327244e88cbf10ea0844335942716fd08deb5f8d8f1fb907e601a804506c2049c05b80110072011401a8da903f100460ea863f002107e62cd81038cb2002432e40cd86c203040c7890c806b08dc07380cd06c201140819713006a075431f922f090a132c2a2952d0629040e11b80e7019a0d840fc81032e26538a0fcc237126207e438391bb0e1e09ac073801f019a0d84022890d2f3e075431f922f2936195c3de4237819a08e4062857d268203bc2818236847309ac0fc870f003e03340698361008a4de40bd819503074c3c0c18b6f16fa39445b84183a61e060c5cf8b8f26b2188c61b821c8307541c3f489d110ea271c51889c9197e4c0410e846d1742509c0c18fc70ce1007e004801e842b1fa45ec42118472159a0fcc26b019a034c1b0804504da24341088249032a34a40fc922f090a424429580ef00260a9410a81b904a20b7c217841f106e09620fcc0cd042209ac1b0804505a64fec12881d503f2039c2c9863284db03341b08045018a02dcbcf81d51e4a364400880ef090a501a135c0cd06c2011437d9447021a48bc243979f0421043610582d304a10426243854509990336084810d019a07ac37d8361008a511c01a82ed062e08b61dd97e4845308a4b8640cd821a1bec0848361019a0c749fd83bb082610a495c96228453117466141f38fd22f5a066c10d0df60d8402281f30776033416982290459033637d8251041654fc066962283e704241b085b103e508b6a76922e821b0d8408485b1021a07ca0e0cbd716fe2e445d78ba10fd217bc31181c083e70dbc077410d83e600240228361049204342d885bd0b86171c0698399077609ac11682df108636ac9fc8d5513f909ae004870d045b08b4131c7e904b72e7c4048bd6845b27244e38d05146208b45c88baf043a2e82116d4272f1107ce1b081090b62170c2e380d303e60c741dd822c84931c1c8c6422d98325afc3f489c7146241549f041f381a6171c2e185b103e606e40f1825883e704341b0804505be1c349fc93fb034a078c116952d078e07cc2a880350d4e220ca7c87da83e7078c0dc85b10b7a04242e185c701a60d8402282590e1a15440f9824884b301e460c96bf0fd227244e38d3f146216249f08fb31b9e57ea124c1d503c6133422083cb0a0a140c12482df0fb60944159821484933f7460c96bf2a623c0c5308239a84e17bc5d0423785da3fc2116cd6900e60b4c1288d55086108461b08045121a1344267818f09fa081ea96958d00c907ce1b0804503e6039c24280351b2648ba0f9c361008a07cc12893fb034a07e610a8073092507ce23680d303f210bca2781f283f3034c71781f3ad7e4c0403c41eb86c2011437d9447138a0d84176831717b60eec82a41e18d361bb436041c19392271c4e88cbf146221d42b28a070cd2110448e41b18a4214b434b419d88be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2674046c80704ee130a03cc26d261e3c5c53880490de2086ca2381fb23f616944ce826d192201e431086372bfe1754a72808d10160b9c597408d8c4218b45ac8aed011a066a03cd1fb0b4a3c5c378899d014a324403c82d1100e2d647298aec85a30b4457542d797622d645ed8b9301e62bb210dc6f1133a098c10d877f2bc10b4616b8b56859f0a4c5d88b5917b62e4c5768b41208e45d210dca8104365dec1d1421b8d46086c46542bba1022f6a157cb85172217cc5c140a584da02943788cbd055e16940668a392fd60f948a442af814a1bc465e83e504da0aec2df80cd14720aba15dc6f1192209b405283e5261e0aec16882cf14720332167c35d0bda2f0c79f8049288e0bcc18182dd16ae17cc5a48c45059d0c0e2f68aeb0be62b74622897a85e717b45c885f317060b9e62289f685bb17b416b85f3100e02360468ba3304e15fa16bcefb17b50b4613680a5261e1bc41f28c9105a25f945ed8b9303362bb2168cd2f16b10aee3788c91014a0f9455480ed0de2324413680a507ca0d7498782d117b62e4c57685fd066e2e045e18049288e0aec149917516810b461f2826d0cb65f94af08a3906fa0aee32d82e919d64162052c26d04c61bc464882bb014a00244ce883b13ea1e1ca8f832b06be43a412c82d116962b7c5c282d712d2240c70a8b331eb23174aae851f02050b5e724862107b10b4600487e70c0618042f98f6314de28945cb8aad15ba2d2457d8b83007a062406e80ff115222b445388ab1a7e24f4600891722f6455c143d255110109665758b09175e2d5c5d08b6b17220624770803d01ba486a052c5ed05761bc464880a523f60d7c12c82d115d62d5c1438bdb1df62e42168c5ed0576029412c85f304da0b342bd85772ef602fc01c8aa32d5e2fb2166c80717450a1e9a38f71017e57a483642598de20962052c6f1192209b415d85bf0b4a16ec0528287059a49342dd85bf0ac2201c5ac8b0b1b622bb45b68145208e062401e80ff114e300470a8b41012e2a6a167c2e92bd2277a0fac03d031222ac47e893b01fe07d425191070906035421e90a2859b2bac5848baf16ae2f6c5c88b6b2952062419b803d01ba287c7e64287857616942dd86f104da098c2f682870d421a8c0f4806308ca15fc05f89d920b262b48164287a17238e40d28287051e3e7c95340a5857616ec2d282630de20b343fb82cf06260c2c14680a51c7242e2167c2bb04c60b343fb8a81247a1bc415d82cd0fee098c54082cf061a1f92167c3192b260bac1d142cd857616ec13682630de232443fe8311060e0b3c95782cd00c6565c50042cf90560aea166c86d09fa119215dc26d0552002406640398de243dc350905d1dfe00e2157d1492fd50aa6b1682779472526a136c6f1108e38bc6488cd70ff617041368276853f4cec1c7426d891a5504039826c84ef1bc44238e2f21ee09dc14f95e10de21e1c7ac820f0dc90a7e378884719220a7c3c388330dca0ac41fc429f8de20a7687b95e084ef1bc487b86a304ee1b7a149d26f2a165dd2140d03b170504de09b856904fb2dac2288bba84ef1e1caf042718bf22de2135c3e11691098e13580770f0e098c0ee9867220909ae135869b0de2098c0ee86c505d628346df8c910ff612a463490e92a821234136c7892ab909ae13181dd220a1d4441d95e084c71bc434d8eff0745096e9ee810084b31fec423930e849f1c2c65e4249a95a07b2123d7e51a46578211cd36d08b6560a048c5a5012215ec064d6e30af902462d282390c4231b40489571019201842324239a332169440083630656091c12488f510ea093c5ed8baf15d62c945ab818907c208e4205424f849223d443a88f318821694400832b06c6091c4038a4515122b2c5ac8bb1177a2db45768b27075606247da90dd0cde19ac1ef83dd0a66180c24d9157110109262d2880106560d8c04f8237152a1694400832b06c6027c123823728ca466402482ff07562ebc575818907c20c0420681b9057209340f88d7b120221d411c4247813e245c477823728ca027c48b88ef046e246c43a919905fe2a5411cc5a507562ebc57581890cd6526caf085ed249e46da11bcb59164e02145ed42298736445c6f54207af0201920f6c5a503d907e62be9571012207b69148c6c83d716fc5f541c18bfa2f6a0c1ca3d1de9058649b8a31141505162b085bf24e236c2090c47108ea2fc2086c8491a6904262fa965c81d71ec436785370a7a10f423f40cda84e2e845d785ef16fd01d6325953a806f257c70585d0806b1be43fe402584a2093c16c81ec802301141b0810d221a44f2007c361008a060c00886fb021a00dc032800f05be44f4886855102121e2428287da801f00942de8183006e019401a8011008a0d8437d810d0b8601d417680b7001e08a41f784870212058428280cd04a203ac1dd914102421cd4b114121808a004437d8361021a01d405b800f0f361e4cb0881ea81d70d8403a80b706dd0336213831680eb00441b080450df6511c086807113b240fc00495c6806f004437d826a8023004404f8361006a00942e385c30b7a16c40c1804504920fbc0bd803701d601d40dc80cd17762f5c5bf8baf03821fa400489d110d657fc43a85630cd50336008809f006e0bb401a80cd0012027409f9054819b01141b08011013e092401285c70b8600d42de85b10306) (ReplayFast.packedGroup 6 0x58bc4e48d0510122e8c09e875301361bd416a87cf095a12bc1d58b27071a62a2257c0bb103912b65ed949709571384099447f8efe1bd404d87d905aa1f5c35087310a3604ca04dcbdb0dea1dfc3509351091a08244048ba3026611fcb6d809a895312a425586f50d424d442598755095a1a849a884af026512ce3bf87db0a9a04ca257d7d5293512ae3e682d50266272ca4d44a98dea1dfc5ec84a905720b7c16d82d516b20ce4255806502660fec2a68bdb10162d0425687ed13a621cc25786950c8e526a257cb5902f60644aa9988b081e349c3d144adae2a526a255c7530aa61f5a254c6f50efe1f7c2a681330d424d42253c1950b8609021bac70b0b7e01241ba8250894b2e042fc8ba28927345427086510bc605743c986a11396295411e904a892313ac4c9448d8d4248b2241c80f10222e4c0048b8288ff01ccc08898f0dea083a1c0cb9d10122f4a171c845269906ee1c081ba84ff09fc17140e5a3da178c08180e50a0a3a1223ec5b522c111e63d887b30a6a3eecad4931517dd11c6a72934088cf450439c44638012118c39987312906018ca3c446380121d5c3ac947929061ce2223c009055a58dc39c875728f110e632b8132886f1c1410c442f8e0e35b2216c83d084f4c94212c1330c9e505a211cd17127a396c47c84a0883f1c0c52e845f192a4d8426986872371105e65c86ac882720445af4411ad0e20cc296883488070ba40a18bdd07f6349a1fcc56716e10fbe2d284890dee3d240aad09102a90fae2f790c887d320fc992941902650f862dc857680ff1dbc03f43cf9a8e3bda1d1c6ef0d361b8a1d0c5ef1b990e0e31a847712910de63118e5286ef00241544133ab8a00240998aae86131c2c66c429d8b760432134c8fd122e10320fac3d3265d04ce404940880ff274443a86690cd62724482807f17de14ec459891f0266135c2ec41c79be62a740e3840e80f30e0c3ff403785522ebc168829d00f207d437891fb006e0c242bd41f58d962c242c18b5715d60cdc5ed83e1175e2a145208bd310aa54648938863122e2dac134853d0c6207d214ec29d06ba093cb25429d86f22ebc1688b5717b60f84592962b25b2215437e880106d20ddc14e88fd14b2034c5e686fd079a07b214ecb2515d60f8448b8fb5101a0e645d0829d17990de61bc8bc523121be41b387fb06ee21521cec47728f6359a1bcc37907130d9c737838390021c2c42a437996ae2ebc5ed8aeb05a20624b15837903e2526c5e68d2317761b2c5928b57065a0f8414e839903de537420589171d9e23bc47e82ff14b2027c069857d2b72166c0f69891095a0194144824c853b0a741bd8d23281209944fc906c86f714a424289d686f32d5c5928baf05a258ac5758bdb07c2285c47e89171f6a20341cc8ba1179a348c4ec89f91f5e542214ec5950b3619449f8922f1b862f7203ccbc5175e0b442d28aeb16ae2f6c58481fd00f22c941b489f30fba200447f87090dfa345c5b58bbb007a56c203ccbc5161207f45d782d10b4a2d5c5758189066e01e2123c57d0a063dc203ccbdb07c25784bf2824706420ba447e88dd122e2764205839900f100de5d782d10b4a20041bb803706d215f4131850308ca122414e43778de20ddc2d2803713ea15ec1b8962a86ef1dcc1958aeb17220ddc2db87f7175e0b440048ba11dc225a448192c71a110dde3788376806f1bc401b85a513ea58ac2d29738806f0c241ae8b250ee6027c351869b2f3e00dc2d28cd7192e27d40484037806e0dde4fa8d4f05a2211c5d7403797222d5c57585b70fee2ebc1688fa3006d0c261958aeb013e2c2418480bf164a0da442490e90ff62e442dd80dd16d600f499580fd03e222a485c8d430d3624e45dd430986562bac1bb83090012547c4fa8787174216942db86df0dc22e4412c8baf08da07c41ac862320062c921bbc6a313b10c2604f837706121f921bbcb0906562bac1b4884921d21fec5c885bb0b6e03745b595ff007a03f499588a703e228c4371846d21090dd67eb825286e3526caf094e50d421dfc4e142d185a22e421b7cc4b0da507060e08b8086d709f42b242dd9f220b74aae43298b261f82189d03117410c3601c8ba086171a6c85b94a50dc50c1e72e87e88607212c2e08fbe85e721242df83651f4a464c78b8805145e2e4c5b68bc70dfa2c2c23b855d17790b9e5568009159505860b0903c85c30b1c29e803d031219c44c1898511b624ec7878e5b09461b348df427795de3ad2136c5bf02561904ac193770a06186a0d2c73d2cd902968cb869b0dd645140d2822b08c5025e2db8896807309b4926880700720d7c1ae832b04da098c3788c91014a18841ec8b5915da09dc0c480dd0b0618dc16782e9012e3c24af486a1138a3e5cb28806329390b762ab806305c109de13b80a50c42201c01c835d06561bc464882a916b22c2c5c981890b4a3d242ca8c6d16da11b4069803d01fe22b449e880b09422d045e784410d4249742be40a5900e02944058b411b022f3a052c0a5001220ec4048b831abe2e6a052c0a504ef00e41af880715da00244048adc814b201c3788c91014a2d6400488091691029640380a50de206243358983147a4214770846d21ee2f3c0048b9a80f30ba400980bf00f215f42bd90ad0a06086e02f861a80f33e5c7574039807201e45e6419b968228e45d1407980f2)) (q (ReplayFast.packedGroup 6 0xabc5ae8adb168e14f495a472b8c460ab451e89830f421cac5b547a18c4614f4972866f0be61d323cfc6c5009e1e4e1b1843729351e3e28796888a371c1428d478b83264842027c6c5009e526a3a3d20d17b5058e0458324809f141436281630e461d643a8869d0e8e20fc3af83e9009d1e2658c8adf169602b4546478585e21f923bfcf610eeb202458b47678aca179c110476584ca0ada3b1cbc517422ebc5c88f0116d51d7e41f93251062151e3cb8132809f4c9409985470a4a013c3f2475d8a8e15ba3a6cbaf16ae062457547499ba62d7a3a3d7292062500a395cb6116be2b5c5a185f306f11c9e2a388328e4b2c245c88aeb1d722daa380c5ed0b010ab6be185891ba6037456b4163884a1c44216883d0d8a4a1c3ab87510d3a104438085c52272058c2a9882f055a40da380c723084a1c441e9842d107a1b1496c85ab0b821c02391c07111b91c6e5788b0929ea2bea38cd04715aa0cec5794425907a1c441fb84248e2320f441a88330f32154a380d4b520621dd2377c6910fee1a52372c2e90d3a099c0ee8feb2c9212e2371d5b716ed07060e08bb08dab17f46ec44c79d16131a27bc76b175e2e4427b8b6a827704ec03746c58a0a1afe004962c8d7b1b5c2a281328d6f0bc41c846b5a012557c632413f827e01ba178c2ef05e1131e09987931b4901d62d4807487271a8452a839288c355a4ac843ed87da405c41342ed90963e920f5c0c30c2a15ea077c0c506be012c09584c703d609b407792cf05da118494296f5063109b61368ea083d7131c0f5958301dd1ace8f692af0e611ac619790e68d4f07f4197920a84730ba411c92848d470d047aa8da3058115e65e9857929211a661f984348af32f4c00488091739039e37b91350af2039caa2426d86be16cc9bb826d0d123aea34bd739247a1b6c073859a8aeb1bdc6ad8e070ae90f1e1e384308d1f53942bb857b2b3e116c9fa468d818a4b12345c70b06c628bc42482df0b760dd40398f908d0b1694127467f83a6094a33bc60d0b6e19140d38cbd236d19ce2d290e90cbb20042a1c36310a900962a1802485a30b445d7414b8b7e052a2bcc5791ab5196e2e0805a845f1b8411787de8cb32d645d88b0b216a2db232ac64b00125782089cd5d022604ca329c9630cdd192e8338bcc8c7f0b1c0fe832d0c7d1926b428d728c7f072c62b82210ed2235c4198c0107a630ea109c2b1042518f61e988348c77193441845e18e0a1782319cbb117022e8c1d08aec895f12bc5ed4521832e06c42909718832f532c0b181968c63195ca2a462d97a62d5c5758baf1e522daa305c7970f3204ca2f3cccd11bd178634f958e8bbb3304a0e8b0e897b1c140d389f106ba12f22edc209191d174e31085c999ba16422cec8ff188e345c47d8d3f03fa38440e595b109321ac22c9c8111731027604e806e8b233e2459c45798b5e1bdc24491bd0a5a0ca22bac5af224e122442a88292a7e16722b7c83f2631058ea65806102c65122214c7db08521f5a2b6c1950b861a622aec8711e510a2e78892e481d31a6c1ae81e301d2094c145855c8ad716ac703455f91ba2f322aec1e321e505560aa85948aaf1c1471741e78d3e079a2a9c64f0265151e29681028a8b1eec5ee81b305e1150e35190b88a5f16dc642451b8b760f32289c6371d0d143e5de85059a462374178c2f100dd13f640087ff0e12215227dc7830f0a04ca27ac76d0cfe1ec2278c5af0b31124e42e84491819100e174839486f7124c1bd82e900e609945ee838f056a4fc4201831b062e348c27881e9051e169403190931472138a279c7330e7213ec27144f180e6348c2cd81e9051e31d403184e32125100e1748bdd04ca0e3c9f883f701260564b7284030b4a31b43228ddc89270ba42788315062e623c1ca8493026513c61bd82e909e6623c133831b00de5e7c0498391026613c41fd44f3872a12e49f8813309e3195ca0c87f70b31124e04981592dca050c2d28651295d0dee174901f07760d64c478317071e0e541f8813301260564b7293f1028616942cd849306f5139e7c1813289cb34946b08df489b7161c2c5862320750c469b683110af6140c2be44d7818605a42bd44c78b7e0d7c0628126898b122c4c79526829b05348cf44c1907a526a25ecfc1009112e61fd838e896f32bc9ba44b597622d647948bd4817b02f403744b3988a01ba257c001292d12b613398bc89530fd409941f5836e0e3c0f881f488ff165432583298b360ca42ca4467818e18642bd41b58d360af477f81b4823f047c099428f851e07a20dacdc303690e4e350879108ce44b204dc6a109f651e404d438d9dfe01ba175c83f29350b565b8880916fd082e1568132840f018402f83c70182569c3b341b585d659ea05dc355210e54b4103407185da0bac037c07100de04ca04dc71f0dbd00465ed905508fe026c2548bd904161fa437a877f05be1f7c29887532a0a2f6c4418bb10d42271c4e88c0110ea20245d1813d017636b4393944d002257041c9915307a6299a05dcbdb10122e8c05d8bdb10122e8c0da85ea841711fc4418bdb0e7612a4350877f17b22d6419c962f139234144048ba3027a350c3a9809b0dea0b543ef838d0e4e513425695c104161eec5938fe503750e365ed8809174604f45ac873904ca12bc1d58591164d0b5623f888317b61cec5ec8b590672) (q (ReplayFast.packedGroup 6 0x2b1460684090e9628a4075c0eb161103e62fb844d1e0503ae1cc89c718022d5c3628ba10eb21d5c34e80331fda01bc17881d7095a099c9fa81f506362c92019c811167d00a60358b570ea21cac5eb803117a61b1439d80290b4e16842d18aeb0e9a2ebc42b8b6b06a214f43f889cf13a23c3c43a8e212402526a014c0310d8a4a1c3ab869d2066117ca4d87e5006614142478029031d01ae01886c5250e1d5c3a8806b01d618642d0847d03221e2a075c03100d615843a8872b17a62f143628ba1158e2a145209287028e1cec34e86a9175e05bc3b496310ede1db407587e50bda17c40c985a70b462bac0f98b6b1392273c4e8853d1a863c3c49e88750f6e0ae409186210cae19bc254817b02fe2fbc4948c0d08b20b0c139827501f22c2417e81291649048e3a896310ed240147ae81232c31064e34e87e50d8a1d5c8b080330a0a123c0c7c1230cae551a0b7cbaf17ae05bc819845f16d63eac710416f975e168c0f98b6b130e273a075c75117a64a1c34e87692c621f940758621200a3d7409185950b3e169c6e141238d8a1d5c34e947908c606cc39c40eb975e2f5c075903308be08ca075cbaf0b4607cc5b593cb13a101ae3a8872b17ae00c41ff858317a62f143628ba1158e2a1494381470eae1cec5bf806b175e1fa406689c9139e274465f8f0f188e21d4a4d818f07a603ac80286210cd605bc1b040eb9e060ffc5638a8514821ec43d98537053203ac335816f233e423409182c3161103ae3d982990f6214dc3148891191603aa0c7cbd70fd2274443a89c71802273c78789c9197e2dfc36280cd250e1d5c0c9818f03322baa0c9c6c517422f5c5d78751250e1d5c0c9819982462c24b8b8bd683270ffc5e98a85028e1cec575819316d63a1c29e8e210a2e18a4b9a8670832716c40c98b250b2e034cb8b82411611064e1039717161101ae01886c500d60646422949a82530d541e341239ba2159c592809f2e1903062fb84e91e0501aea4d923f283232ca018c07f17221cac5eb806b15d61b145d0875117a62f14943873b03e627244e789c7197e3c3c600880d17b628c431a833f1c9203741e786210c72162c5b5803116ae211409480c1024504a63b4883707a6287a091c193139e3c3c4e48cbf0e761ec484e853116121a542f6805302ce569c1db403195d60374542814701820c945bf86cd0061030630c847c80ff1b143c4872b172201ac5758e4503e501ae5c8875117a61cac5eb8bc50d8a2e8494380c1175e1e2403f83ff031e01ac3f48b91178a2b1c52089c71462281c31a821d2ec211ec0698c4b024501ae5d78ac7150a29045bf80cd00d5048e4e88875139e345c06185bd08be090c94c81250b022c2401d832b0bda427411287ad0cd101fe3958bd701821b143c48baf0ea22e845c88bd3178a2b1c5428a41250e051c39d8b5706721fc44e38c01146220345038635043a5d84a1a847b291601fc2de819c80ff2ebc5d089c71462281c23d8635139e3c3c4e48cbf158e2a145bf80cd00fe00c2060cb910d8a2e845e2872b17ae1d443ac92870eae1cec0918199018216e42e18b7f0fd22e445e28b6b158e29044e489cf138e32fc6238a3107065d8422185d70ac9030606983ff03222f4c5638a850252129c58480c1024a0cac3f789c701c607f484e8c0106420d864088ff48183034c2538b0917a6030459283490fde273c7878167101a2f6c422856d0a6215243db84a90572460a094c191025254dc0b3878b108a53a2094cb6b08ee2c240258129065632c20cccb9117ae0d842e1819886c34a1c0c88b9117ae1b145d0858506c21fa44e38a31101a16245ed8621108a515c349854900a612a421a436186560d843f78b09138e07f4982458597222f5c0ccd86d16d5048e0c881470e76048c06191f682472d5c5e98b91178a1fa44e38a310c6a274c4398c01139e311c78789c9197e2dfc32f80f1158e2a1452083390ec600c43b78891093621ec45b818d02460664518863501c216141b780070da60c7c2eb840b081a09d48a5412386722f143f489c71462273c68b8b7f01e22e445638a410b12374cbb0858701a601042e1846d022a396c58480452462048c220980e8ec718e4984472b8d8a526c1c0c73b0ea24a1c0a386c50e46013c157856b07021c143ab8e07107a10b438884250b8217141e996870ab240c45928b7f172237845754381819a1e4c1c082d50ec6289458b8ba117322e545a48b830e561dfcb8489e113c627945af89571e1e21d43cf8e728ec730544048b250ec62d5c3c487748f3f23c431786230c5629bc5af8acd158a387a3c4cba1175e188c5c84775ae1255d22b5c2af009e1c1439186c5250e051c3a881a70ad61dd40668a4117a62a145638b2517422dfc5d78aeb218a257465f88b110e62604a4d83e916ae1d341a188a5258619c40bb86250a762b140e347758d8a0abc2b580cd009e1c140d387230e76526c1f487a30eea17743cf87888f471b1415782d48f3f2024395cb491cca2b722b5c04f0e0a1b142b5949a855f013c382869d0a360abc0d381ed1b861f92157c04f2766013c38286c5055e16dc703949a855f013c28d87230d8a4a1c0a387510e761e7c2ee8381182e0abc3958a25155a2c5c5d08b9914de2d7c1408b4915ba14f41d5818903064ac47918917130618041ef840f22d62b12157cb91162a) (ReplayFast.packedGroup 6 0xd8c38a854d0b59120e2ac883d0226381c23e85910b521c2c32485b90c42193412c8f95090600244088e6d15b916e641b9687032d16a62ac883d0226381c23e859100121c542c9864d0b91164e81886fe8ab316840898e070e1220f42c882590ab200242c985792c7a1c6c216883d0b22096400485a9206237145ab45a980121cf42ab8ba08b2716840898e070e1220f43ff832b0b2209642ac904516062c7c0e586af132e23dc63f8bcc8b2320cc41883f70aa515361fa81330aa6044c2a697071cc515660048b970aaf1954408842504b1044e089847dacde1952209c787273504e66e085588227044c12c85ab0906044c12c80090b2604e408982590b5a0f4c2d585b70b82171441e80090b220e0434e847d085a58dc56b8b430826154c19b88fd19ba245c5b485a90aae16e45b545a995ea4ed45b545918b522b944b480dd12060c8c209833b20462c0a23ec477022609642d585c5001211f42c58811050111f62d681390b56044c2e2842d04b20f4c2e0883d001225a4481841310222b72209ce1512be52d42ab8b0e8273044c12c85c10b8a002409c8b6317662b8423b8dff12d216444818e15085a2d3209cc5c50b82044c209800908fa164466e86210271104e08982590012164c00485c50b8216dc0898259290220f432f847d027218842098d3f1ade40c44088831155a2d7c5b887692779104e0898259001220f42e285c108fa04e4310899b082638c4504447d92d2240c08982590b8a00242c88811085a2b7470a8b488227109408985ab0b82171423e89a111362e2c2d48bbe88fb16ac2128b8b022616b41fb883d0aa620c4212876908fa17042128b668b732d7c5888b5b248e2b5a2d6c7110ca916a65b38ef515c9044e41e81131b32154a2d0c5c10e1e381a2c2c78d026515b642385b710090c3e41d8f590c6204ca048c70b0d0a0c3c048455b8b4a3d4a280c84d05be14022aac01f0fad14062aa945289ef21047c185531061129eaef80090c95120629485230bc511f65048bbe88f3194409944638c2e3dc20b7ccbf02dd11662a98836889b210c3c39318888f19a433584ed1c0110d63b687a913523cba211c5af224e12244258155008e0d8c8c443cf8b6e016a1b8cf2906e226121e3c5b71a010ee61a68e5a874f417403743938b7642aa1c1c0710fc90dc61a6803d0d36345c21190c71451049e2b3809f024d0d862f78f00824f0d7cad9812702f6034c994867085c31c0c6b642c38dfa32120f3c45f0a02156c6b686c900c6079a156c5f30c4630dc5054275907a35ca12dc5bf1001096659f8241ac5a08ce0049030845329947724225946250d2108c5170536126a103c4510e820b149c689b91c3d07d64c992572a3907ce2d78d29008e449c74886f70912055433e9444836740c459f41ad8c0e4b320cec1ad0e65066635786ad038a124a0c9c4810b4a040a0c8c25b0acd04765d7853d17a501f603e811c82830cd40a0418fb132531a0bfc71904b105f627b8bda82df15841084143801225f209cc583055904be0048cc48253002478e40f3900e03ca091c32d045103e62fe830681d71e441c940c186e258b205fc009025d02e63c88e7a80df02fc03740b7827201ba05ac0b500dd026605c806e812b02dc0374093812a01ba044c09900dd01ae049806e80a3022403740138026050a019c34d1be900c61a682e080531cac5eb806b16ae2f14018802901d61b145d08b7f0ea22f4c39d87e9139e27447878875006617dc06080f91e06264c3d88b6b08822c243b496310e0e0144091883110ae04a434e8133088e1652094c549090a1322091c6210c9a27fc5d74051ac621da409140338ea22f4c3958bd7178a00a45bf806b0fd2273c787803101d61b1439d949b00a21ecc3b4803307a6048e80288330c9a215a019c75117a61cac5eb8bc5139e3c3c39d806b0f661db43b789d310e6271c600928716ae0ce45638a851482051c206840900662c941d38a7914b100ce3628ba10d3a3c2401940518ea24a1c0a386c517ae2d5c5e987e9139e271ca4d8c01127a2e845638a8514820b1c162888510f601443b687ad158a04a43108629200a048c5d741298ea22f4c3d68b57058e1fa44e88875138e30044e7893d0d8a2e840948baf0c9a4014091c3d310222cfc1fb813306720c8c19080d301b21b3403a803f09462daa028ca41158e4a1c0a38b570ea22f4c162805112a21cec3628bd70fd2273c787949b13a221d45d08a850f62048c5628ef308da05bc0948baf0c9a16520b7c6290bae14fc24b8f02825317bc8c241238fd2273c78787b10a1a3bca075c6c529361d445e98bd70fd2274443a89cf1e1e2d5c3628ba1158e2a145209287028e1cec07585a90b622ebc066885715d61d3472c86710c4218a4312853b10622b147db40eb8ea22f4c5eb8b7f0fd2274443a86c516d6182c07586210c9a2ebc0668e8681d72f5c3628ba10ea22f4c5b580f90fd2274c43989d11a72273c7878b57158e2a145209287028e1cec418883910ae0f4c2d68aeb06a203ac93287b30a6a0b14562817d0816048c59280ad1da65eea091ca41158e30344e38c01139e3c3c542873b05ea11e41dc40eb96ae2f5c57583510ea20f4c4e9887317a6048c0be840d08160b1c07541238ea22f4c3b6876f15d60f4c4e98873139e345c5ab8ac7150a2904943814717de)))) (q (q (ReplayFast.packedGroup 6 0xcec027855b00722f1c1f1936d06f62f3a027cb0b009e2db40cd8bd505520f3c5e383e701de2bb406b81e087cf013c5b68b0b03362f5415483cf178e2f6c4238b270a5e1bf45de81cb08462e4c23b83e720c62d644cd8d4327a1108e5858b2703362f54154852f0dfa2ef40e583cf178e16dc423804f16da1ffc195842315da07e401e844103fa3da2211c2a903362f541e78bc70a5e1bf45de8b0b0396013c5b685b717b6211c0a48b5907561ac4c5c88d913361a9c24c9062883f07845e3419b979e066c3c743e796da052475c8aec83c33ae45c9419b97b6013c3d3873d0335076622086a916da099450287690f2a3d945e3419b8d522f3c5b69055293628e430697d51d6a042c2208b930d5a26340998c7704ca28143b4879514122f1a027c5c10336013c0f0884b108e149c5e78b272c5a0ba4a4d8001012e119c75a845b00ca62a4037825f04261a940ec81b6878f0cd420741e183c22c9c1e385c11a890f1e5078709009e0784593819b0b822f6c5858bc703fa2ef45ea8b59066a13940dc873d2b9e1da436c8bcf0ffe0b0c174830b071a099c8478213036d0c2e17486a5062201bc18d42e1871a099c14fcc1d09590786507870917aa013c5de819b16162f6c38b8520809f1c0c507870303362f1c585884b108e2f6c5ac8bd5179e0b1c34e804f0d820b84361844100022e040dc8ba30bf20cd40fe8766833717040f0819b10c507865858bbd03ba072c17a865b0dee2f6c32f8acb1512143c197852704b20f1c85f8423074a31fc5c08aed17261f2c71b8c2b11da03742fc817907ce28c47a38aaa83bb2f3c3508b272d763c2412c419b90962d645e786a10b821bdc5ed854d164e107c0cd8757101609649b682e90dca0a7c39085cf2645066e5c0973315da1bdc0f086c308820774185846d09122e4c06e858b12c225a465f89030aca38542fc819a8a9b2f6c120850f8cb62f3c51b884b0a4e1aa4287452796b22f545ed8b0b27fa2ef2290cbdb05ea2f3cb68804f0d3a1c0c6b682c285631ccc39b852709c50a7e1c7829f09720ac4370415f992a057c3bb885489832f547108bb0896b0d7480c415f992a297442a835906c6011c0af448b8732434223fc073020635e2231cba1175e259451e8f0f1306264c9728b0902960332138cbaf16d61e24575874d04e10a1e06e8337050d10b65c986370ca510961b2825a88374b045c940c98b4a03247b8441186b20862095c35f0b7e04ac3464383ac622f121c0c6eb21650df625a8b6c857b1a841c1427397ba17942f485250265079613981e51a3201c418b427380e20c620f3c7b10f6e09cc14d8ff682bf117c38185bb09a6133c28e81e6820f62a41be84df0c26039e09f85e8814b0bc415e40938d3e01ba02dc0e700b616cc43193990d36166421c88291e320af4052820d0126057a02dc5b300b6041a176c83110660fdc21c42718a7a194a085c10b0b56044c17683810cea185c30c8c6d244a09c21c0c113021616ac02e935b2512119403093bb2f3e3504a4d42ed821616ac176859b052652b423142eda1d20bb42d5921485db16ac874811302160174176844104921be436d973904b2203c5858bdb177a2c9c65d8bd485db16ac8748113021607e481986db2776024c3f242938b5609de2cd94ad04e311942be411381ae01c41388113251109c62d580710c2e11942be8113abd201ba085c5ab021634ac1af83db02264ddcac180c50d1219d430b95b32426549a0d2c2711735044e0898a39021616ac2608d2a8217042c17681a50df2035a0d2c1070af2017413b8259052658ac4078b59177a2c9c0d28b0a84ef16ac083810b0d2e1c52085c5ab00ba340c0d3962d04ee2f6ca1b810b179909de02e85ab020e15e40d3962d100e0dccafe8139979e042e3509738820f16ac02e82771002035c34d847f091604e4a4d85ab0c8a350408581070dde225cb8a8dbb1b4d035e2d5805d2936191406b860d000109de02e838104ee526a1c0c05d0dd60b0e000949a84670174a4d4113ac5a017632a8233107a017408987ff06ca218c212871107021a7420881b1ac6e04ca0cbc2f1071d017602e8197085a20f408982330ffe218c1618831106a504420d81b0832f044c119805d085a20f470387050e06218c326864f177e2d9c5818ae51d72502a02ec2330226381c381883d10c60b0c02e84250e220e0434e96872c6e154c0cb405d80ba20f408982331c0e1c143818863134d09d63b7911c846708cc13a879d09071e6c0994275846620f42a68835056a161441e81130ffe381c241823304ea1c541b185208a9b153411944838466120c2a6c5530f321952241c233022620f4241875f0ffe28ec85588352e0e1524a0844838906109432a4483907a044c2d090ab04661da40048259206211f65ab8bc52bca2c22119c83d0c76120c3e0883d0b22044c11992b31c0e1ffc1ae80090a9a11f42ab45599cda2baa2abc25900121c545c48b4f15c6174c736454d8d96164a119c483107a044c3ff835d0656381c3e092b30b22096437b854d046620c431085570e222d5c58483d50ab1155e241883d0b22044c9598e070ffe1bdc3e0854d065608cc41883d30c42155c986890111362e447248aea8aaf20f408987ff06ba00242ab8afa8ab34c34480889b2f81153641e85912991120e2ac883d02261ffc703847d0906) (ReplayFast.packedGroup 6 0x34e44e38c011a7e0ffc5448b932b421ab422097450bda3a5440e867103ea2a5c317814c82872f6c5ea8277000a08544e489d11a72271c6008d3f17b2050c0d1873d2b421ab42208da115da07d60dc8b9320aa0eec1748d2d06360cac1aa809f1616106c06e8e1683472f6c2d195a103724154aef8d2d06165ce20a1c00504ee08544e888751a72271c5188c01139e27245d88bdb17aa1cf46828b27039a311c69f8bd91c56072c5858bcf0286068c5c941cd8766180c40e41a3948a2b2c39e8561092a38ac0e6821710162d044048ba31e1e0ffc54486ad05ae207417d82f7034613a488089ff03ea18bc108829b2b0d068e0dc8217092a158478783ff15962914544888503ce21ec495804308aa31bc310862f0cca07dc846810105b20a5c57681a327f50b5e300888503ce24ac330882282872f6c5ea873d17b22f3c7158bdb10162d044048ba30372050c42886a50bb62f1a167c3f12f22137cc5942c3997e46b20fac7e919561eda0b9cbbd02bf1b14af0400584ee2f540fa8b6d02e62f6c5ac8bd917622fa44e489cf13a2274c65f8d051e1e34e443a8873101620245a08ba3058600147158f61103a577c0dc8b2707320ebc174815f17025fc42b3415f85d211045658a451512368418a8aed06360cac0c48e59013e19c43108a9701f613a40fb817700c62b149a9400588822d645f489d310e6274443a8d39138e28c44e78f0f139234fc5b68bdb17622b2c5228a890bda07042fe86030c020b3c59397dd0756057cb458885126621ec450892b013e010c22a8581000a168c0598b9303123ed47ce840f22f22b12167c6010c0617f42f6844116da2b2c5228da115da47542bf835103122e4c04f91570202221443d892b008611544c9866118dd0b0e5ac8bd918862fa20b9c1f517aa2f3c5ed873d177a1a7439d8b6d17b205cc5c081c129360b0c78286c085871bb400f417397b61cf45de873b02e635b400f949a83eb09dc5ec8bb117aa1fa44e88875138e28c44e7893d1e1e27246a18d05092a2f6c5ac86a910121cf44058ba31c3e130432c926316820b144aa84410016111422795a103ea0b1439e92630a7a2b2c5228a89068a0eac7b08933038a17b4301809f110222142c0885910f648d40458aed007e169c2518b930a2a16243178ac483eb06e424a8b5917622b2c5228b2705d24ec4576818906fa108c2f686030c42556c0cf84b283471bec5e3415f8e7a409a09cc0990af904364038ba081831a7436186c1149a1174158404f8e0633da01cc04f00720304086815f08c904365ed80c100720234381845f11d61952060c03901822c9c0d184650b7604345ac81390e122f6c1d58bbd178e2c2c0e593d1317223cc2208d17188e1a9c831803b08da133a09cc10d16b200e423285bb177a068c5e38b0b01822c9c5ea82c7027104365ed8039018211942dd810d17aa068c40595fc83472f6c4058259065e2f3a060c2bd00e203045ac8bc70072013c5858335034607d416183e317b50b0e161804f007203040d181f50b5e13f45e7831106f507d62d7835f09f9068e01c81a303ea526a12bc0c5250a15f422d936c83eb0d7c0008471018a28b494241a3972603045ac8b0b066a2f1c0fe8bbd0072013c5d88a451512011c576818901ba0b5c00085bb17b60b3c0d18bd503ea14c42a8854b26da095c1e98327120234e443a85d112d619c212bd8a7071e1a3c12b813283eb1c2400085bb24fa4dd4268845b00e62924240852b26da1a0c25c84bf29c9068e06e833503fa0b1c39e930509ca573c4db891303921dbc0fa40c181822f6c5e7949b20ba050c82a40c181822f6c82a91f30119030601c804f16162f1c576833b03fa03042dd8b9306b220045e78bdb292e417420f8621034607dc1dd8128883f07f40f0c0dd06764142060cb9301ba000431b905080732c2c5b6803901822bb40f08b27057a107a0f0cbcf03c22db458580c115da00e45c9804f177a119c20f8b0b03960304576834716da00f401c86f1091a07c411188d71802106a233cbdb17622f54405825908ce24fc81e832f178d119e39e81cb132a1aba060c039161611942df80ef164e119c5ed8277039612645ac83ab27a223cc62398b9088215dc0608bc703fa359224cc5bf06ca21243ff4467979e11940778bdb2d120dcc12396d1065f1a843c242f3825e4a44a7241e5818a079201cc03917b504e60fe832f03961ac489f4039ad120bcc01c85b302710bce025803908ce2e041368b2716160cbc2d98b6d178e45241238bbd2bfa15e40e586b105e623644cd8b590d4e418c1d584993171119e2b08465811a2f6a15ec2bd179d00e601c82a888472ec46518bd484ef1e3c5e740398072091e5e781e18a0a5a2201cc5a5007207842cd94ad048d078601c8b0b15da0cec5b6803d009e078413b935b0c26526a1f3c5a51eae156c0fc427788da16945d88b6d15da110428184a11ee2250449e809f049222c44c280fd0202034c0c4859916b218847ab917c83c316942f6935b1ee247b41248bcf0d425ce482082ba8073035c01c85ed1e61035e2d2827680732c2c576833b0b4a2db401e804f176211b401c8bd50a7a128c4a0893d11622614232857d013e03f406994b90b3100e62368b0b177a169401c8b2701ae0da47ab906303371ac44cd40d78b4a47ec67f921303f100e65ed8b0b15da)) (q (ReplayFast.packedGroup 6 0x27c5c98bb115da17445ac8363100102ee387836703d6011404c867f00c902460128015000200e433987050e1e526c01688250aed01ee01c80bf29350096012800100720344400402580721be4257401585522f3ca4d8039000228bc5ac8bb1005a15ec04f801516825fec26f802515da06240918b27018e01941ae821503a50096517864103d602641e4888300ca0b6c12e4015800200e4517801507122bb200ac02d000215ec01c8001145e2d6419b80f1013e00b45ed8bb1049e348c593919909660eac2f482371a861e1448a861d1e8100065d882a90b7e2bb400a8b59000215846d88bcf0d422f6c35d87851681005600081dd002a0ae4000803906c61be45ed82a9029a2f542dd8b6d0b7e012457685611b6216945d882f5048e2ef4012873d1c3e07c44dd88fd01ba0cc4192401580020aa40a68bcf0d4200e41b186f917b62f542dd8b6d0b7e012457685611b6216941298251037207c406e8015164e0cc419288fb1202350c405887506022d040fb809f005a15fc06d80e4802b0af4000c2a90b7616fc0248039002a0d8c00082df06121a2c1598374800300541ff82a90ac236c42dd8b6d178e11dc2df804915da2ec401c8217148a2b2c5ea8bcf0a7a2f6c0008b2713e22ef439e9499005a01ec31092791ce225844b286010c0634fc78781e71a4901ee2f1807109be02ea00ac2a90b7e00540008b26802b2ec415485bf15da2d640c48bc70b762db42b08db100722f6c1568ba3005a00545e786bb03062d044c18f3f2a561884211401597b600e438582a90b7616fc024835d03f62ec42b08db116da2bb45ac8189178e0ab45d1802d0b4a005435d8b412a5642a40834001978e2bb42b085a50b7605146d88b6d0dba25fc48988ed114e24dc03d800116b24f445ed407b88ee2bb41988bb105ea00e410b8a4515122b2c0dc809116b206242e88e051bfa45ac17d807b081e0f741ef806917de23a460682cb0a721d84794409188ee2bb41988bb105ea00e40488bd5179e03dc29e849f17b6110417f8399074a2d040fb802d0afe466435e41f797622e8c15d92e4800300042b085bb1b6207dc5b6400195da0cc4000863283ef160c5e38aed066200e41b1849508ee172c36e88ed126e0c0417e839901ee212416f868b03ee10ca07bc09f17622f5429e849f0946110407b842d005a15fa0fbc2b506e9068e4228426814320cc41883f50aa50246517870b06c60b7c2df85bb1ca901e63f489c9197e309c78191ad25290166004802d000a002410b8bd52e2a18345ed800902be2ef439e8b8104de00b45ec85ed148a2a242ea82e70fd256844e490552bbe34fc65f8d05271a097cc468567103a30141cc8151164e100caad819f027d00b60af8009012219541bb80590b7e2f545de8bdb0e7a00b476786ad088204e4691962c805b00240af8bbd01222f5401c837700b2052c3208b270b7e2f6c39e860d1762539413786550bda17541738983137627847b084c316b2097c16c802d172610146918b6d1c421da45028138805b2d645e38bb117aa00e410b85ed1512160c0168b6d0a7a07da016c70f008a00b403984b680b300240488bd502be2ef41bb8bdb0e7a18345d894e504de184c01c82170bda2a242ea82e715da02845e3805907fe0d8c03c8b9303462db42dd8fbc83ef19a43d887b70c5e1dbc1089586834714f476284770ede1db4738862f093623941648e1f137628f46ff4079801200e42ea82e70bda057c048837729ca184c30680a100b20d8c2d28fc113ae035c328848e80b32ef45ea8aed17622f6c2b0803916b2215402c8db1172619cc3df80d700f2484c1ae81f880b3062419b873d04de00e454480dd0d762d0479f8b271ec201649588f2313c2278c05485370a760f7c76788fd1e1e4cf2050c00915da02445ea815f177a0ddc5ed873d0c1a2ec401c85ed0df202845ac8855031238bc1c98b2716da14f495840a1801200e432a86a106ee1f9437c8bdb29ca0d8c16c8a710092094ca9a81a281230ddc004860d17622f6c01c80910b7628bc5ac821506560d9c1ae8aed164e06240fb8b932c5a0024a7282f1043e0f4c1fd8f2301a619540508c6c843f5394449926d27e231b20fbc0910b76002401c94e50c1a08541b3835d145e2d645ed8b2707562ec457685830d7607dc03d4215801200e42dd870b1001074e3858641009207ea048c0090c1a00e40af809117262ec4a728bdb0ee62d640e9832b06ce0d745768b270d7603740c48f2303ef2d041e98bcf1a460bc40fb41d3801200e43b98b5905b62f6c385825b15da012435d82531682074c14681292bc107de09f926c83470a3409484c282bf00240af414d8ee600e20a1c6e9003d035637a801e800b00141ff8bd917aa2ec45658a4517b609dc39e8215139234fc65f80d51702070407c8e2b101608a413c856709763dca06acbd5000a09dc10a89cf1e1e27246828d3f17b61cf45ec83ff17622b2c522814316da14f406a8b27039a56849c38e1b03cd03565ed8bd504ee1cf40028215139e3c3c5ec814316da2ec470f89c913a234e469f814d17aa2f6c39e95a10d5a386c22084452b062bb426181b915962a241dd82e91a5a0c6c1958355013e2c2c10f8d3b020203540c28cc8829b2f6c5ea82770e7a001410a89cf1e1e2f640a18b6d09822ec470f829b0a7a272468289d110ea) (q (ReplayFast.packedGroup 6 0x3fd20a6c0111895051638684c882871ce429284f2826b1bec35084c6825304a409a83bb01f904d61ab813500e20c5209ac357026a01c40d941358356416a092c0952a420492094c1290d7e05140a184790269050e17483bb0285051617483bb090a04cc0a1c3f117ba3fa4130813e826b16c42ca41298252050c0a28009001e0d5c0a6813501fa210c004835707760ba467983f3115e004c0d9c095062d04d63f689d110ea002406681c1026a06cc1dd82e907e60e3c0e9843102f619ac60b41d3854609fa09ac0090f12540400480cd03a6392c04f813504b1074e5b8862316e507061b980fc829b00241ab8195108a03f41dd8698826b0eec09a41458b7a03140a2952d08b615f20a1d49b028611c41e281448287050c094800f06ae03c40e0822d1fb6048c008849507fe1fb44e88875138e28c460089e9139232fc69f82f503a65c4467d880718265f94aff8b0927c217ec2ff822507da03840ec80b10ad231bc0a6849b233e249c4a588810cde115c0e48e0d0a8105362858f9d026605ec0a641d98246004444e88a1093622ec8ad41d3afca392c17493d28383002c5ed41739c962dfa0a1d49b2c5a06540b985c30382003c0949635028654b409985490d2217b41ab880303a6027c7258fdc83a70ba418e8125311e56ec1ca41c182e60d5c0ca85c3028654b40a6962c82e7191c0998173179a2f6c4078b3f07760fc41328fe882e7201c005414d87e23fa41518430828b01c4b094129867a04a20a1c54f0c1e1a42094c00f1612003c0948009100e2c2a094c80915f5048e542812302522a2209ec781283212a4419413b87760ba44a79655087104be60e8267050504a6004880914dd048e4038a84822f1a7c09c41078276027207ec259206220445d040f790121b3c5cc40bf865e1be435087910dc2082408b80be81cb15e45c88b570f122dac08e84630b0d036e311900281a32ebc5d08b5715d60de45c840bf8d421e4437086df00121f94839809b28f21ccc0319140817710e4ac5407b8c0a427a03cc01100324794021402b80220064015888e80bf0cb47914059908213dc7c18584807302dc032402d818a4ec40ef91f6804b07c42464015900e0002008cac71012201c173400ba0aa577ca4d800b004a00e4178802d26e20054008971480734154aef800b004a526c01c800117b21b145de888300f23fac1f8956109c25f5452f8c65178e01643b4805e80f3099c352873b00a63074bea93f71e7a586a01cd49b2bbe1b1482a800b004a220c01c83bd027e316201cd49b2bbe1b1482a800b004a220c01c405fa6062c2a01cc2f1027e0e541428c58804b526c308803880230ef4094400b80222e048a4949b2bbe41541ff800117b22a245658bb1000a07043d3802500be01ec5de87e91e0627240058cbf0856159c05d82e900f22c9a05dc001000a526c0169371002a187c2a884fb0fb61f5c2148421027e0e42016c4df005a541403282cf19c604a203dcab91b16558202fc3ff2bbe526c8a4801117022ec40008005038200945ec8f030882017c34e81430d81017e00881c1170200045ec8bb10fd2272465f8567013e3c0caef9055293601841df805f07fe452400280250f4e2a245658bbd001601e459382e922a262a410584fb0a965b7a03cc7e9139234fc8e386af102e44ba012c00117b229145448acb0e761b144418bbd028e38ac78180f908a609e41da81c500f10046a4d95df20aa00040128011000a220c30a8039827a0efc35e401180022f643f490552936577c30697d502660fc413282950cbe00e4585801116da00045ec80250d8a2ef439d856107fe29145448acb1392273c4e88d3f1a0a350c7878d390d5e1ab470d81b9088201ec59380bf15da02ec5ea8ab5110604f48e640bf8c1a0f8205dc8090696404c50d8971181a079c40e8535093a0bec5f7809181fa05b4080407b86aa34b201cc00117b2526caef9055004a1b145de873b270e2c9c8f983bb05d22bb41a987f11c5627244e389d1037234fc6008d3906361ab40fa80c70882220c924800480234154aef949b004a1cec0008bd900222c2c3628bbd270e2c9c8f98aed06a61fac4e48d3f0d5a1104c09890911060012012c0250d4a04fc016801529425394a828128805b1a9409f87e30e5e137ca828394804b0bc416784ab26e20bca008d49b2bbe00443628bbc8023526caef905500022f6401280050e1a0b7c88880112a0a00b41f884fb0266152c27087e90fb61f7c63289c90e761074b338d3f1fbe1aba016d11105e2629a012d49b00022f64012802d0fd6272469f86ad0882604a016c0011c3a2f62012c73b0e7a14045ea4001800200942e0807b007200945ed802d17aa2f3c28d8bbd0e7a00041818b5901220cb417a85c12936225c75a809f0882105c11b40918072009400085c11a522c9a012c2a900020094119402d800216dc7738038804b05cc0008eb50c1a16dc354865523da5f54bfd97f502662e4c0ec873b002b4dc409740018072000400a80250df246242a187fa804b009400a8bcf17aa2ec401c8bc701222e4c0168bbd0e0a0abc34e851b0d822db42208f0d127a26140af81f6805b526c00a8bd517b61cf45e38091172600940008bb1007200b42bb857b08821ab44ca8d39127e3c345b6845b017e07ac60d80bb00ca0b6442a40bf80720094000870f0af6) (ReplayFast.packedGroup 6 0x3494356836f038a11040898b5f1ec6079c9d4832b15ba021491a8fb501520b6c1ef84f50411044e5ce82a5172e201c000805d172a1cf45128e211e52044c5cd876915ba45a45c1935b01e6086c82584f90e6204e6352813883cf1f9c5af8f631f79044e39e82b31c3628240c08187038209d2079c5a526b60126819861a806b01345b882a5172e0d745e18b5f006a0124342811319fe2e845ce8b95100e000441f8b4901e63ca456e812b2b060314bb9823f0a06186c0b4831c81e7260c4c08ecf1a0a3494996903103720e64adf4049806a01345b8835d1706012438581e7109220ec5d0825b172a2d240798adc809308645c18ba1006a01245a4883f002901265ce8049173200d4129c3ff086e2152024c04d16e22f0c5af8b950a7a00d41ae82a5172e289423b839d000220fc5d08b490e7a39c4762862f17361da413a80491002094c56e812b018a08fc9d7831d2b260ba426b828284a71cf40c4855d05660b1469f8d051c364cb41d781c080930a945cb8035009a2dc45e18b5f073a00045d0873d107e2d241ae8a250b7e1fcc56e80490312157415982b91a7e50041294035809a2dc45e18b5f06ba33f401a87ff1f162e0c5cc85b701572e841528b97172a2e741ce800108ee1cf47388e331bed01361528b9701562b7410c8b95086a306c5af8431162e01347c58ea1173210b45ce443188622d240868001054a2e5c0558add086a306c5af8451174211745c1856512a628c440582591736113c4a7445d88622d24086800107d21952218c0ab15ba10d460d8b5f17420a945cb845d0b66352c218445d97420eac0868001054a2e5c0558add086a306c5af8451170615944a9895714622784996880b173a2e6c211844f817e18841934447973a20ec00a4435886a2e74221c83b084d10d65d08219172a02ac56e82a5172e1cf46ed968516bd10b675b8b828433017421340ab974210b458b835d054a2e5c21a8b5f0e1e34a42e085af172a2e0c00a821907ca2d245ce843b17323a3439e8189144a18bc055898313762784338836f265a4a341d78214815718ac317873d01e228947678957147a3a0c35686af311a159c22580a30156063c26d81c32d0208da21dc015086f02fc5cd4435885a2c5c21a8b9d07ca526a21ac2a518422e5a218cc21173910b605682a5172e10c45af8f35086a2d245d0895713c20a945cb842d07561c2c9968b9c886b0a945cb80ad08622d7c79a895918821dcc5ce8eeb174110c65d0870f015a159c216c95d12ae23dc4f0842b0ee6480c5a4442b854a2e5c5ce873d100e3d840008b4906c60862175c2eb169110a67dd82ac83c71c8c5cd40e98bc2078c25a80e90092046c03893ae854b195428280fc81d3078c382835d01d20a92213c10d0001108e12c8f590b0a20c2011c3372a32008c48944219dbe2e0a20fcf6316e110761668ba085773ae45c1420b8876374a08acafb293603f43258b490f4e04cc08a87e70672215c3f5865f0672526c32587970a162e8457d89c9138e32fc60083230642034c0f8957f17320aec678807505aa2d7c566820b08da167a105c9c718020c845cc820113a621cca2d8323139e311c51280f7083a07040d982751286037c26c820b0886225220ec9d310e62b243d592f485770ce41908203064652545128b83055e038c23d82ba88374f4458b41158f2e1a7451282ed10622e0c31085250a521cc4230872b17322e7c19c87eb138e30045188321022a161a15dc2bb1e29105e19c8be91392273c4e389d31a7e311c600887306460c8413080e101c6080c8a3820903ea23144da877b0e7a38a4a2d8ac903325172183d0310d6e0e64183441385d24bfa202c07302050fd6292852901d50fb61b1843687c7140c90980d687c33dc404f89a503d90b7641d8c5d05ba147caae43c983fa30ec6bd83d3194a00020f2c5bf06be07921dfc65728cd086e031821a86b70d6cac6426d80de15ea0dac26d0b4a06d21dec0731d010ed606e904f1dc108ee22f850709fe08ec8b343898ff6211c4fa8036845f02fc5e640778d36267441d8787082601dc28e822e86fb2dac5c89855141232848d043778a1201921bac25f23990dbe3b78d1086af42549b28b0686ab39d411b86ce86972e540798b48865b1ac447d43278e922e62188c3a9150d0c2610581b285e707dc0d941e78e160d742b640118022079a091c011024610d2173c1230022111a143c01102460a1a13ac123002209d20ccc0110246066216dc0110246124a16cc0110246457a090c1230022048216bc01102463d0a0e3c123038d0b3e008836e8597048c0089294857b0044aad41158022045207ac123002203d215dc12300222aaa0a0c0110246050200dc1230022006a159c0110246216a157c01128b1063e008818e855b00447fb42a382460044562429b8246558a142c0110246301213fc12300223cba13bc0110769098609180112911097609180111919094600881232679093e0918011238d091e0918011199108de008927a8467048c008926a845b00444b842258246467a10fc1230022452a10ac12321190846091885c8417048c42c4209824600445f741fb8246004444841f78022048c24d41f58246004443441df8246004444340698246004403441dd8022219a0ecc0111111074e00888848383004460641b3802222020d5c1230022))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4398877153a07da065c69d0dd61e4406590b71e322234a3c87312a36083a057c6d115865172053c0a7015e0c22089c1c104fd02361a481cb199d017e00a87e9173d00d62c8949a802b2e84a4d808d002a2c5c02f80fc802b03f45cd949b011a00d45ce801515f60a945cb83730ade1e441198b9881d71d7c20883592e4a017c2dd871507ea064a063c52501d50236a4d8b9b006a01745ce8b95002a2bec1528b49058e03f40638add011a295c52891f5162e0e641e982e907220e3c7f5988f063601bcb72408d81fa00d45ce82a5172e1cf4a4d805d002a2bec48b89151d9e255c92f8d050d5e2c5c0dc82e9011a2dc4066881d2fe6159a046c035173a005457d8b49058e526c02e8b95054a2e5c39e89191e1e387c5af89930a6238f43b489171d9e1ab4220925f162e24546828a3d018e011c07e8b9b0fce3d8c04684cb103a11b42f686610b0e4d6c5c140c7818e245c00a8afb169200d45ce82a5172e1cf4a4d805d018e26ec4c98b95058e387c5af81130cce20641e340c7818e03f401a8b9d054a2e5c39e801515f63b3c92f86af162e06e4174835f17cd031e01a8b9d002a2bec5a482c7054a2e5ca4d805d172a2dc4066812f018e2d7a097c73d1c3e11449c689b8818f526c02e80cd0226255c0634113969200d45ce82a5172e1cf4a4d805d172a005457d8a2513c23d8458b8a6d05362e62063d49b00ba033407e8035173a0a945cb873d002a2bec767925f0d5e2c5c0dc82e906be0c6404f83f881531a94097408d85d20e6435781b9062a0c6c18580c700de004c170405f86b220fc02e894f02761d7201acb9b002a2bec01a8b17009a2d241a082a5172e072c5d0949b10761e0466e880b04b23e0c273851f2aba4f4437888ed173230041e4404d9742526c5cd937b048100d65d0949b107601741528b97061a2e6401a84110e122d7c0268add272e3a845b880cd1706307c25386210ebd0136a4d803508221c245af830d1732005457d82bb293600d441d813d173500d65a4805f04b201343848b5f061a2e645d0949b107601745ca801515f600d42348add08ee3a845c1405f809a1c245af830d1732526c41d801515f60dcc7c184230c4210e4210404d861a2e645d0949b107601745ca801515f61f9c69087fb15ba00d412c8423061e18845c184211d1a107a01ad4bd2701005601a8015019a01740468ba0806b00d4213804d15ba4eac3858b9d054a2e5c0a58b9906ce079c00a85ed17421cf402f8df71c422e0c4dd899126b5017e0268add27561c2c5ce82a5172e3d2c5d0873d002a180c300883f16920d9c0f3853d02962e64b4285ed042e28943b486550ede1db402f80ab170611dc054862f03ee0a8c43b8e1f007e33d2055d35b1ee207b4bd286b2815314f423b866f1566128c0c0803f010b21ec0fd405f854a2e5c39e8a25130626147678a3d1e1e1ab470f844105464d6c5c1862f1ba5013601a804d1d362d7c0548b9900be0d747c58cfd173a2e0c29e8085000202ac08987691d622e844188621030a2d240c4820a830b0fcc12041139bee2e72055c2a5172e1cf45d0405f854a2c5c5cb804d1d362d7c0548b99006a03c400a85ed042e289402f8b9d0a7a060c5c186dd015626344db88ed114e24dc5328f0d0882475c1988a3f0602061435580108157062429e833101e240ec36e898d12fe244c453968b14ca45ac3378a9d1c0a03fc317802a80bf02a45cc8331054a2e5c0268e9b16be00d407880150e161dcc5d090e9169218043018b830502062436e805f131a25fc48988a707ba0f7c8ab916b005603fa054c04d006a1be468690e9169202ac5c1404d809a2c5c5e180f1002a17b405481131706060e1248f7082270a945cb804d162e0d740f380a9173200d400a8a251742180430182cd107e0f945a48b9d0312060c29e873d130626ec8b58e1f1bf20a8a054c43b174101360548b99009a2e0c01a82eb01573bec21b8000815300d40268b83002a0a945cb8443173a0214000883f17422d24300860307560d0c0c48b8301e22894140805f07ba0f7c05489171376103c16282a3042a1db490b40a99d9e22ac51e968b01fe49cc0154085806a0e740f383631df62d22026c0150bda4d6c7b88ba10882027c22382a5172e1cf440386ad0002265c41f88f716920d0c042403584322e5200ac2a5009a2dc401a8b17002a3a6c7a58b5f15ba02a45ce81130df22e640558b9500ba16dc08580010ffe2e0c3b58363141209ac62440ab82261be45cc804d16e2005474d8b5f0152197c0fc8b4906c633f40558b8283f301345b880151e962b7474d8b5f02261be45cc80a9173a00d458b82a506863ca40c48983115607e411f8b8283f31be47a58e9b0b4a07e41f183e0847f197c0554113809a2dc400a8e9b16be02a45ce8f4b15ba00d458b90e90ff61ff45c185b706c62e545a48efb1e5200044c188fd0306257c5cc83d325722e6a054c04d16e200547a58add0e161dcc5d090e90ff62d245c185b706962e5435d84230c42394a00ac443174202a45ca805d002902a60268b71006a2c5c0548b990df210ac4f28875173a197c0898b4906c620fc0f38cff0a25044e32f80a904a62e62054cb9d054a2e5c39e8035162e01345b887e7144a201c000805d107e2e545a483ab1ec227844f189e513ce341476788ef1d063c3c43a88732d16) (ReplayFast.packedGroup 6 0x582a031c22f00b7012c010883b00b6018c1ec8d09133a32cc20c8c2c80c70124010883b178a1ff41b2872480b7012c02e804900121e24010805b178a5d844b28c4700922c24c2a8e1080b701743c383d9080a0b72025c05d16d601245c880090f12008438586f116123b7c5e240498042506c010883b00120bb407e403180120fdc05f4021804200c45dd80490d962f4c5b5805d175e2bac08e8009002a192c07e804b16ae1d3402d80630ed20bb403b83eb0cde0b544c180ab11fa086c82580bb087220b405fc26525921cd427c861a8177401463683d301a60cdc191407780c6002402e8b6b023a008457580490062012c3a6805b16ae005431085d7200a18b41e98983066e255c47e836b064643bc16a4063801201745b5811d175e00840248bd300622eec025874d00b62d5c00a80770c42175c316806313060b547418d4d2a4d01de00480fd0c9600541f5866f05aa260c2d28e830d9e11b4a93859b08724fc46e1918080b72ebc3c4820b1721012e00480fd0c96017441f83e907e61e245c88eb11ddd01265e2804916d60084018804b179a01dc2f68bc5009200840188bbb17a6017400486a1017e1e4473486b326b61e22025caeb00ba2ebc0048015107e2f343c8804b12ca016a03bcbc500ee2f3202dd34d106210e402d4077809200840188aeb16d601745d78009002a012c4b289850c5a0fa402dcee11721012e05f8b09007a2f4c5dd805d023a345c49e84a308da44b40f8804b01d60ee45ab404b96122c94b3e8347044501265b5802100620174575811d001203345bf836b04fa256449e9107019500865e98b6b00ba2ebc004802116ae20fc9cb8365019a2dfc0248bc5156e2eec1b58959127a3c2c5e6846d0ebe1e4495c856f018e32ca024c009002a00845ab939716fe2dac02e8baf107e2f4c7d28361172100865e98b6b00ba2ebc0048a4100922f1402d80cd16fe00840258bbb06d637241038cbf0e7e2604091404b80421da45e68049178a2dac02e8baf17a6002400a805b16fe0d845c885b3019a047403b869d0ad62c2402587330e620b1c19a81fd2d3a1b1c0dc8a4d0442179c093402180922f145b5805d175e2f4c004805b16fe033408e802100c72dac5dd836b04fa372410389590e7e3c3c467815680432dac02e8021175d016e02d8bcc804301dc0108b0880b7016c05d806301921a9404c406380c6182c359406380ba0024079935b00c613e482587312f22151a05dc04907fe01dc0f2869d164a1f94178940280b716fc5b58bd300922f1402e8baf001200545c88a0b12ca28f449e89831e1a4b9422085ed0aed012602e8bd307fe2dac08e80090176052c02d85bf1612012c5dd812b164a59f45e686a10f221acc07289930e7602e42bb805d001213e402440e597a62f3435083411376236c4778a3d1bea29a40f88b3f0dce11b4b9c87890b0e2e4205dc0bb019708bc58440bb96d601745d78b7f001203345e9811d042e02ec334862101960dac13e89591e1e24f44c988cf093e2f3439d876908da1a848969007033a3df2065cb6b00ba04745d78bd3001203345bf80bb0cd2188410b80cb179902ee4c1898512ae3c3c2b2836b1326110439d838080632f4c03b8b0916d601745d7800915d602ec5ab874d00621bac02d80cd06e100c61a6805d175e2dac5e9811d001200545e2803102c217b40668b9107c24d6c45684412fd102ee5758bd300ee2c245b5805d175e002400a80bb164a03a407240bb80ba2ebc5b58aeb00ee2c245e98009002a02ec072cbc502c22e441f48bcc817701dc584834700ba2ebc00480150d361bac02d813d16fd016e03b8b0916d6017408e80e90dd61a6c5d78009002a016c5c890b921b2110405d8aeb220e3ba449b40bb8dd61a6c02d807701d242e41de81f100ba2ebc5b58b91001200543c48b0917a604745928a41272e096c5ab832b273a0b1c361873b1c3e039423189bb138211bc10e88db10ea038411091a721be0b6202dc0e9164a1bac34d80770096017487485a5098a20fc1948b5708da5ce412c839b1ad6016c05d9521041a1e7478c40e98dd601dc025805d0012104407481e5036a05fa074c26317a61bac2088b5700ee2c245b5805d175e002400a80cd06e22bac1af83db10022e4414587690caa42dc2c780ca80ef0fb403b813b025e2c9413180e8825f1c1409781a715d60fb45ab813b066e1a6c004801500ee2dfc02e8baf027b0e840dc8c6882771c1409781a715d601dc5bf805d001203341f68b57175e005425e8b25218a257465f88f7130218b41878ad904b104be004807716d601745d780cd0f1208bcbb08961147a32fc4c18e8717a60f9441d96ff076d01de0048077172201743c4870527560fb45ab8559011101de02e8baf16d61c149d583ed0e9a33fc87485a506ba20ec08e812f0cde18b431085ed18da15ec0c192250d3602fc74b8076825f01743828cff06ba2c941f693ab0e9a2d5c4c588731bd6022659f8505179901de38293ab24c21b0c0eb80770b4a04bc0f680890fc901de02e8b6b07da00243c48b9100ee5d844b48a3d1206260c09d960b07a61c9c31e413b80ba2ebc004801510761e845e9407780122e441f6870500ba01dc1388bd2825f1a6c382880104563c6463383a2815b0d0c10b849500ba2ebc0048015019a2dfc96180ad218a1894314819112ba)) (q (ReplayFast.packedGroup 6 0x2f4c8a48b3f101a2e840f5980d179a12344418a23041d00960128bcc809300bc01087470f4e062c5e6832f0fb9011e0be8bd280770084a75403385e20084b15402f80422f6c407808880470aa4010c00900ba2ebc010803b008e1e245c8804900465c241f68aeb1ca62d5a011c00900ba0084017803b008e01245e28023161200cc41f80d12e662f3403f80c0809317b48dc80cc808f00ec011802100ba00240278e8f0b5e20fc023845f28fa4584079857d022e08ec0498368808f00ec010804f107e2d5c41d8bd30b5e00bc02e8047275212f4575874d015a2c92023c03b004200bc0118009008e5ccc5e6856b0181011e01d8021009e20fc5ab883b17a62c24163802f178a07f402e80231d1e0cac3a68369015600ec174855e8077008402e8009007620ec4ed951f1ef2011c575403b80420174004806d15d600ec2d785bb008f1e240248b90807701b45758bd300762f3401180210012005402e87fb100220fc1958b570e9a011c65e8b25015a018c02d80fc80c71d345ab8aeb175e29043c48b9101a23b842fa865312d21eb443981c680b7017400483bf05e2348c09983f704ca018c8c04047805e008c3fd883f16ae20040368aeb178a2eec5e98bcd004201745d78009002a2c24023805b06d207f40aa80bf08da0dec36983990106268a036c02f0046008402e806c807700bc011802100ba00ec575806d8b8e5a143fd8801107e0d7c03b4063871e01ac05b81ef0c363dc201dcbd300e203c402e8bcd07d21d340178021175e2eec0318b5700463a3c1ae8b25015a085c1958009002a290401d846d14c6266c4d089a31d0634fc69c887510e626ecb458a9d00da440431086250c5213c410480d31c0a0702036c05d175e002400a8a41021219bc10a80d9233601b201dc5af01e201742ca8c8902aa10e406993f11b8600ec8c080ff04b2229c6008e1280e32eec0178bc500ba2ebc00480150f122e4477080dd12c225944b48a3d1a7e3c3c62388b113064404744810900da0126066804916fd01b658480f11776008424a805d1d362f0c41f8b250bba1d34b45807901fd00be010802f00465a145e6804b80121a843c886e10dbe121c27982ab020900be025883f16ae20ec5e98023004201745d78009002a2bac3a6802f03e61e245c8806d178616ec5388b09008e01c41958a531dc2194c4b48531116221cc2698a3f2a32434422d845f013e0f4c1cc887f293901b602e8021009620ec01781f3107e002406680d0805f012c41f805d0e9a2bac5ab883b17a6008c0108b2500da16bc01780ad13da15d2017c48910760174a93957b07de20a4017804680db2bac5c88bcd0d421e44592802300ba2ebc00480150dc21b7c0f8846d01b5012e010805d00120e4c89380cd16fe1e245c8804b00922baa025d11f00410126011805d175e002400a837918722d5c2088b2480670024011802100ba07f43fd87fd0b5e171c195878917225e345754023979a00843878b090dee2f140fe870917a61c0c5dd805d175e002400a8a4100922d5c19a80330f122e440258009002a00cc5c8805d0f12008c010870f161201245ab83350e122f4c16386f7178a07f43818bbb175e290403b80bf05d201b43b6876f010a1b4c23d80bb122e244c46d8a3d1bea289c0dc81bf10ee21e418c821103ee027c06f8131111502ee01086f7178a1c245e9805d175e1c0c5dd870f161201245ab800900661e245c8807700da1dbc3b6860b017e0ba40788023066a0b1c0fe84951a7a37cc1e981f7211e21dc53e8041013e031472d8b7f02de2362042c3351342268c44d88e110e6289c6f9808480db0cd41638e891342268c741889b11c221cc4dd8a271a7a37cc3da887707ba14dc0fb4033804600843878b090e122f4c0248b57058e1bdc5e28703177601745d780090b5e00cc03b80bf05d208e405d80cd16fe1da474495cf02d6266c35581b9197e01b205fcb57066a07f412c97c7268902ee00482e91b1204943528267211e31942798733042613747169629036d01de5848b57066a2f4c1638bc503fa2eec5d78a41164a59f4a01816b1bea0dcc351876d11b2235c68b89071a7e350c63b8c0112323a8c9e783010da60c946f9873f075210f4045818e806700842d780230e1e2c240248b57066a1c245e982c70dee2f140fe8703177601745d78009002a2bac3a680630ed202ac03b8b252cfa00cc1d088d90d622dfa055cb5704b24d141ea826880ef0dec17483990786103c054891714fa3a0ca568ccb0da5018e5758b0916ae0b1c5e28bbb1d1211f40b589a3167e59f4439848b06f5008e010870f161201245ab83350e122f4c16386f7178a07f43818bbb00ba2ebc3fa806300ee54a4575874d01561e6401184390c7902ae5ab883305da0f4c134934480ef2c245e98b57058e2f14592967d280605ac3b482ec80c71fd4010870f161201245ab87090dee2f143818bbb17a6002400a805d00b60d7c31f8b2480b72e443c48b0916ae0cd40fe8baf1482012e575874d01a23b8432985f509d625944b485371a2e240c1608286809300843878b090dee2f140fe805d175e002400a883f07d21e245c880491cc633841b283b515d50126010870f16121bdc5e281fd0b8e0784575402180ba01245c880090f12008441d804b00b60f940318bc52ec261543fe89691dda0d9c48187691d66) (q (ReplayFast.packedGroup 6 0x341469f8b3106720ffc3d386af0d5a023c58b83ab12663d84142815314ca08b4017865f07a6215c95c408f8d420bd417481cf11862334102832107a6022e41c8fad25720994044c55310ad01e600a8b9f17d2273c787873d1c7a264c2888027802a2e7c4038026807744cc190402797d2274c43989c71802273c78789c91a7e0ce439e84150efa0b5c4da802707be23542068321058e44cc102402d837200544058b3105d20ffc1cc803b16e200b44a2402b802a2e7c71581b900f20eac58b839f16620eb41d78b95002a2e7c1cc8a250fd227244e789d11a7e32fc7878c47052e34e443a84f500562dc40668eeb08a600ec225856703822b74051887904120d44123867a80570ba4512831506360cac04f80c515ba062408080fb01b208540158a650ce101e64038ba3002a2e7c1cc8079162e1fa4ad089c9037209e465f8083205e02165a482e919e64cd418d4083944a2dc406684531016159c0a8827680f300545cf8e2b100e2e8c5a483a516620fcc00a8b9f172a12ec5b8938715f60ec41d98399144a0bdc17d87eb1392273c4e889d31e1e311c14b8d3910ea13d40418b9b1fd602143db8e1f09d208545af807910320c1cbf780b700d6595c0488adc810b34fc9c382c9055a1eb447288e714ca07dc0cc8307025a023c0b681770cd9020e3d991dd055901fe39e809f05f60be43f589c91a7e3414356881d08821c0203dc707079900ce019903080e300543f68b9e8083005419c8b9e807703c417a8279002a2e7c512873d0fd227244e78cbf12463c3c68b8b5f00f604a40388b49075e06cc0e089ad10f2010403f8e3d1326396c403851123f200ea03fc07b04f2077445182bd000602c440c856680ef00545cf8077162e0bec40c8e4a80ef2d2413c8015173e1fac4e4892316be32fc51282f502522b740d6807b101609da038cd3f002a2e7c199833f06722c5c56e8b490252375c5af405b802a2e7c5c187e9139232fc03d873d0ac2289419e805b0032181c5a48e29002a2e7c19e87e913a234e44e38a311802272469f8a25037e07240e58b171bae1ab45af844b0ac604a407a8ead15b9016e19e87e9139232fc03d89c714623004682873d0aca159c715881d089605440df81c900b603d202ec015173e017c4e48cbf1a0a01fc39e8d3f00f6271c60089cf1e1e158419c80770106201c94683ad2d162e8c0388b17007a0172041c33900b6094203fc60725da4cb203bc9c71462273c7878aa7152e3e6c93240718e7a00246eb8b9b026a2d7a036c80b1741018e0d18b9a80bb2f1c0048b9880b7038c1918179243d015e17784b0809f2f5c7238aea809318c4273404795f60024585403d902a00545cf87eb1392202c59889cf1e1e0dbc6238d3f16e2181c3028a252022419c01a803703822b0c162876d0f6e07dc4a5853f1dd63c6c5cb40378d9609d410487b10a1a03da01ac9d310e6271c60083df004e102a019d49b20ce21043c08034803300dc1a782c70fd6274c439801d139e3c3c00c88151c7900761d7814e80330d3c3f589cf1e1e00741638d1700320f7c019401d8e86124200cc019003a089a019c2a107a60d3c3f589d310e6273c68b8f0f058e4044404803d03be07d40fb88bd12a206cc3a283ad1326201c207853f05ae06340fe8032807b033428b876d0ee2145437184a51e2a0694803864d170500ee0fe877c806f0d3c3f589d310e60b1c40c840880670d4c885402f867227246a182ff13a621cc4e38c0111a2165c7da81d3011646ca012c06911d1008e061888331360262010c023004200ec01985bb053a1c241c44021804a00ec019802f16d600f42d28183006e0e24385802f16d600f4019803b004a060c01b8021161100de2d2884907ce0f8c3fd4021804a2f140fe803315d60cec5b5803d03061694017802117b62d5c01b8d7b0c2e23fc1498c4718b500f60128bc500662bac5c8803d1d722c2201ec03b006600843b9870b071216dc1684025807a0094584403d80761dcc01e402580761bc401e8c91004a2c9201ec03b079e1bc40198021071216941684025805e2eec0e5803315d60cec01d86f110920a748748b6b172200f406e802519d900ee0108bdb009e0084a4d802117b600ecc1a85bb008e012474d870f0cb901260108bdb005e00ecc1a85bb17762f141c18b0900922c940cd8e8880932c24023802117b600bc01d98350b762f141c1803315d62f3482e8037067607f474489a312064f5459f82e900de0b92023cbcd00420e0c5ed802f007660d40238eb50882025c1d3880f120d011e04b803300422f6c5e183030e1e46645ab87470cee336cb05862111fa5c8201dc02f17762f14010838300662bac24a803b1832042c75a985508820df45848a211d6a16dc39d904500ae32f4928403b804212545e2865f008e16940198bd30a7a00bc5ed81830bda184c06b846d1ace268443a86690c42275a019c5bf00925a149d58033007619543f2871d0271012658485bf005e2eec0108bdb00b62f140fe8049029221245e98d631336526c32086b11649012602d804900422f6c02e80ef0e1250da02ecb5716122f140fe802117b600bc5dd8b250fba4e9c384859d16d5016e0108bdb009f2f34197963a8093096c1af8b25005e16fc1958021084a1d1c5848bbb00922f141968c3a8093096c1af85bf00422f6c212832b0092) (ReplayFast.packedGroup 6 0xf400187eb139234144e88875008a085c026805b0ac2271c51889cf1e1e350c69f83ff172a289464382fd013e017c40e85ed0c02004429e866116be4f645cb968b0d5a01fc0e985a31256208c5c1405f8eda00545cf803d00061fac4e88875172a28943a18745102a044a02dc015000600f45cf8b95039a180c1d987a900ed01360228217173600545cf8033162e00f400187eb13a221d44e38c01139e3c3c4e48d431a0a0ffc5ca804d00ba017c02d81cd0c060ecc3d78077a02a321a02fc3b11dc5017629d91ce80b700f45128428809b000c5ca87b3237e1cec39e8b5f172e1a74217404586e62bec00a8b9f007a1fac4e38c0107fe07f4190832502ea06ac9814033809a2e7401980fc805700ac3564033974200545cf803d0fda272469f8b9b07fe0eec78d8b97100e34940198ba3037202145b84033807a00545cf8003172a1cf4692807701f100c62018735016e220a013d58915b90066176882d0872099401892c9196d004ea4d801300322e6400a8b9f174200f43f689c7180227246a18ba1007a00545cf83d30d4a03f41f98b492e2e0c8457d81f100ae06e40ea841a80270c4c7f5900902b6004a00cd49b06261e443528003002a423c632826707e659140a187331aba1d6c3e388568007107400c8b9b0006182c41c4003804e2c5c02f8b49002a2e7c1a280330fd600640368b31083a2e840018b970756274c43983d307ee435408a402780be2d240198ba103c6009a01dc567060a15a4277910f036500ce0198b9c804f000c5cb40198066006200ec2650d3a3eb200cc015173e017c5a48b9d01222e0c3108a25067200645af87f1139e271c623803b003a2e5c0138ba0807728c48ed847717fa16343b682ce803b017c5a486210122006400a8b9f06722d7c5c187f1138e28c46008587002a2e7c02f8b49067202445c1808b08da11dc5cc869b0dce07c47c680a51661006602f8b49173a2e840018b97021a2e8c045808f003216d48b086751065000e00a8b9f0006007401d8b16803304345d08015173e2e7402f8b4906722e8c045806710162cc44e38a31139232fc0488b830c422dc47248f15243e2b7423680d30b86164433e8681008a2bec00c805b0ace2e5c5cd809f0d3a3c240d440458b86017c5a4805d008a2e5c38384d08123193420e408f811e10741fb80fc811f017c2a983fa811752545d185530f322e6a041d887056101e615a80718a5a04ca019c033174100e6132825f0266137401c4067807a01c2031c3f10265017e031949a808321141718483014100f600a8b9f011600f403c805f16e201045a48015173e0cfc56e80c523ee0f141ad405f81fa00f400a8b9f011e019c5cb8fe300bd019e00a8b9f00ce00f403c808f002a2e7c19c808316922d7c0ca83bb30861fa45018b9c811f00540458b9e80f300545cf807901170cf457d4079802a00f45cf8079172e0ce45a48fe32061020e00a8b9f06720cfc5a4800f15b901e600a8b9f06722e5400a807916e22e7c3f489c9197e033401e82f51692022c07c8e2b271a09e4041408b807a0cac39e8b9d05be40c4a4d83bb07e6210c2194079802a00f45cf8339067e2d2456e91f301f9019e19f8adc80bf0ce45a4403d802a2e7c1998b16805b038411b4003802a2e7c19c8a250e7a019c013801d0fd631047878c47000e08044e489c70d5a1abc73a86d31a0a30040e1832107be09d4494802d265a00f453280030ac2125c22a402d875e10040e084e90f6d000e39e8015173e019c787899315f61edc0168c410d5e070c899803b162e001c00181b9188e13d44038ba3144a017c4e38c0110162cc41748339064a0c8406981750802063c01e860327622e54678828080cf00546c28b9e805b00545cf803b162e00b42f68a650c0a18046208b71172a273c73c97f715b900ee39e8345038a38a2016c015173e00b4683932c805b1cf401687b7137634c402f402d8e7a00545cf840708021fac4e489c71a7e300401d401d802a2e7c39e8be9139234fc01386af139e3c3c62384f50d5a0a5c4e38c011a0a0ce4512801d13261edc162806714ca4cb47b0802b08022c5c0e7802d0646230c56e80d903ed019e39e8be9139234fc35789cf052e311c7878d05067201e440c8035006e019c0ed40798e7a4cb47b083af0579007600a8b9f0e7a2fa44e48d3f004e1abc4e78f0f188e13d43568297138e30046828339144a13a400e932d251a3d841d782bd038230ec1ef8208803b1cf400a8b9f17d2272469f80270d5a13a435789cf052e274c4398c471e1e0ce440c8035006e23144908067162e02bc01e87ad0ac2103c00e86670c11019e5f489cf1e1e1cf462384f5138e30044e48d3f06725a2c499815304a1009e00a8b9f17d2273c78789c91a0a34fc51283390e7a009c56187b3242e0afc35786ad00ce13a458b83ab12663d8401a828502a6085411640678f4e00545cf873d10162cc45cc8be9139e3c3c01387b300ce0afc5618079138e30044e48d3f06720ffc357906729361e440474067802a2e7c5f489c71802272469f833907fe44cc01d86af1af60f4c0e28ba3162e2e6c17486a10f22022a013cb99002a2e7c5f489c91a7e1cf45cd86a1004e067c35781c5071a2c5a013c015173e2fa44e78f0f0e7a009c28887b7058a2894405877117462e6c033876900f22e644e38c011392)))) (q (q (ReplayFast.packedGroup 6 0x545cf8003172a001c5a48a2500262e7442b87eb05da20cc41889c713a2274c5c183d30c42300443a8873255619ac334945b030e046410a4013a062003458b949b20ce001c5a48003172a00545cf801d16e2004c55783f7107218840818e590032009a009d031001a2c5c833801300de3c2478d949b00e600ac31084391706001c5a48003172a00545cf8e5915ba005c03389d110ea271c51890670026003458b903105d219ac0bd83270b7a4d049c58257043607a4185402f8382383a015c50b002a2e7c0038b49002e2e640068b1720ce40c478d8b9700ce271c60082e92936201c01e8a252a8e0f4c191841701a62e0c2cf809d0a460dfc1c58030803b00740158132803b001c5a48003172a00f400a8b9f0fda274443a89c91a0a32fc7259031001a2c5c174949b20ce28941fb801d1072423c5cb8621251a428402891d91cb2021c0e9402b801a2c5c833850b00562e0c82e80071692000c5ca803d002a2e7c3f689d110ea4aac4e38c01139e311c3d380171732201c08c806913661dec00b8b99144a01441aa402b807a00545cf87ed138e30044e48cbf001a2c5ca4d90672062195caa383d30646034c78d859f172e121461e8b5e802f419c350800d162e3c24818400da936419c818803d002a2e7c0018b95000e2d2451283ab0fda337c4e481b91a860bfc04f80170bda03342fe86030c020034285802b006600bc1e981af2572215c3508133020609945118e410afe440c3a74033801a000c00b80cd0bda001c5a483ab007a00545cf8b950fda27246a182ff013e274443a89c71462273c6238b99192600cc5c185110a2e19bc0c491d315b900ce5cc800d0006005c06685ed000e2d241d5803d002a2e7c3f689c91a860bfc04f89c71462273c6238c9301ee2e0c23a91d116bd00ae0068017102a00545cf803d00062e543f689cf1e1e526c83387690f02517c5ce400d802a2e7c01e800716921fb44e98873075600ac019800d081e55b414c803503ed00365128003172a005c3008603005600fc0e988a1006617f40038b49075600f400a8b9f0fda27246a182ff13a621cc4e38c01030206240fb80b3001a058a01fc003002e03342f6800716920eac01e8015173e2e543f689c91a860bfc04f89d310e6271c5188cdf2062286c6fe8b9703124f6456e91d317060294193403380062e5400b86010c0617f406685ed000e2d241d5803d002a2e7c3f689c91a860bfc04f89d310e6271c5188cdf144a22740d98dfd03122b7405991d322de2e0a015c003172a005c3008603002a2e7c01e800716921fb44e98873138e30041d58cdf144a198c207956d1bfa3eec1ef82f2802f00545cf803d00062e540038b490fda274443a89c71802273c62389c91a0a0eac66f82f52936419c4038a251ec21cec13d803f0066005c5af8043155e00ac3108035008a2e6480380b907a6148c99781f12259011608c81df00d225e44d9864314121dec3a18122805700fc17a8007169200545cf8003172a00f43f689c91a0a3d8439d8033002e2d7c02183ab19be09ec6a182ff13a221d44e38c01100e289486e91d905ce3a5412781190055010e2858132807f526c3059066802f001c5a483ab007a00545cf8003172a337c3f689c91a0a3d8413d873b1a860bfc4e98873138e300465f82f5144a00cc01f83d32ada0c442048fb5155e06047dd932f229e142c00b821f03ee42ea01fc2f5000e2d2400a8b9f000600f43f689c91a0a3d8439d80332936419c01f8b83087206ba01fd067000e2d2400a8b9f00062e5401e87ed139234147b084950756337c13d8d4305fe274443a89c71462526c0d788330c42215c33485870f4e13b41eb4033a936419c8188007006500de352938e806701cc13283f7193e1cd40f784e2805700545cf8003172a001c5a483450fda27246a1873b1a622e6c1d5806d16622e8c5128b990f2202e451184d527a200bc01a827b07a60f740ec81c1035e20cc10489b30c4210e442b853317061e9c23987790a3100961f99006800f2e84405800717322cc41978b9a800f2e84817949b000e2e749bd864a800f0054001803d173e00cc58b83ff172a1fac4e489cf13a232fc7878875004a2dc406682c3000e14ec02e86690ce21db43b781710daa0892003c015173e000c5ca8033162e00945b88037007a1fac4e48cbf019a0b0c4e78c471a2e271c1b98a25000e076457d88e30056159c2b282fb1dfa09540de8081014d00ae5128015173e000c5ca8037007a1fac4e482c3038232fc61389d110ea273c6238d430d964f8c07c82fd00560b6421e80f6806f0ec43a280f8800f00545cf8033162e00f400187eb13922e540128b71173612ec5cb869d29360fcc0668cbf0aca159c36a82170586274443a89cf188e24f47878d430d960ffc51281d310f6231c01f8007014e074421e82fd05e203dc1cc8391071e1da47f58039016e4a1c398400783a624ac0e0800703fe115c15694a7237e09fc70f402b8eda09fa012c033162e00545cf803d00061fac4e48d0513a221d402282171736013402d876f0eda34e44e78c471e1e0ffc5ca805f0762205c40c802b172e00dc29d87b70ce219a41648171004900de10b8003007a2e5451281d303820ab443d80371c3e010c5af95a300f616f456e402b807a00545cf80030fd6272469f802a80bf00cc58b8015173e) (ReplayFast.packedGroup 6 0x300435684150646034c0078b9101c6002c03482d711a64d7c102400f8002000c40480fd29360bb442b8cf100ea003613e82d4801700045eb971716120ce45f489c718020c8c0698e2913a621cc3a589cf1e1e10544e48d3f0d5a01545208c3f04c2038c0058aeb089611240fb8b6b16fe0944461809928ba090c1d4951280171fbc4e489c71a7e30043568445055d002600087550ea600140018809000e2f5c07e949b0012016422686a118222d5c19c800b161243f49a1935121ee11b464d81f1000a000c404949b180228c41908a0707a62e44a819006801700040028003101203f4a4d844d16ae1d4c5dd873b17ae085c7048b65051e2724174936d128a34fc16a86ad04fa1bcc0254009800a000c4048bbb178a002c0008005000620245eb87a701fa526ca4a933716ae0ce45f483dd07be271c51880091f32347428a877b03ea26d2004c00501fa526c1e980591822000c40481f1063e002410e8b9080170004002800310122f5c5e288830e76001c07e949b266e2d5c19c8be900aa27244e389d3040234fc60088730d5e1ab4191874b01a6051c52082f100a202dc04e82cb017a2dfa004c04910721f343b28438800f00040028003101203f4a4d8bd7211e0fcc5ab833918ca099c35284f30a460f4c01b800700522734896400780020014a4d80fd07e6000c4048bd716ae0ce41e9873b17762fa44e489c71a7e30043578321037207c40064005801258b406780092c5a0bc400c801304e6003c403800b00020024b1682f100260e5412f82732e2a3044a7285ed0a8a201c003815f000a2e045ac8bbd0f4e1fa478189c913a211442298cbf1a0a21d42b3928d0266142c27083fd1d81004e0008019001258b400a8807005e004c1e0936d0786137c05480e700a65c5427f8c3310a6001435085548027002400a8807005e001c1cc8b2700264f0c0154013801258b400c8015100e00bc0f780270026000436b8009100e2c9c5ac82f1003e01940b2809d01a604cc132839707a6296448189d32d4d007e00086d70012201c5938b59000e0bc42ea825f24da0a2414682910e660f4c6aa86a1003e2f1cb8b80471266092c126809f06da043c04e4013801200544038b272c5a00bc013800707320bc4009802124da027c1e9809d0fd6034c088402f8012002a013c009002a201c003802700165f72013c009002a201c003962d07760ce45ac401580022f5c00a8b570672002400a80192c5a009c9b683c309be02a400780e6802b0064004962d2a0a137c6328014804f00045ab8b2517ae0e6400487470046009cc34802b801258b480486a52c920fea013c00117ae0024b1682f1013a034c6738a58804700045928bd70732566a00cc0092c5a0bc400c84e10e521cb438f81b1072d008600496c1000d00662f580092c5a0bc400c852d0d6a039cb8a8079072e099423c8102803349b415a80710bd5003e004962d001e04fc2ef8c64801f0024b1682f1001e01840b4816717ba629c256810700422924099400f801258b400782670d4a0a7a007c001001258b417885ed17ae00545ab800f09c234542f58b910c42191c5d78e5915d6006404e80d3193a162200cc099004d003e000801516ae0144004800f2c5a0bc45eb8a4102660a54132854500320e5c1cc8053183a4db46aa82a70672288c34e8b2508d61f743f68cdf178a0e0c00f8bbb038a06ec01a8f4502422daa007c001001258b4178802320f2220c09f8015001e04cc1328a232546007c15387d90fb61a1c4294023ac5a05a40ae8bdd095a003c0994015801258b400a80210dae17a403184df05e262ca010c00101a60024b168bd70bda008403184e11a2a003c07685eb17222f4c3108647243e2ebc1998e95164a04a45b5402180020024b1682f101a62f5c5fb839731662c9413284f90bd6188423c8b910666487a00ac0092c5a008c00a802b00410056a7280150c260dd2015c5ed004d008600480212c59009e0008b7f17ae027c2b38cbf1392392c0138095009d009e000987317ad008e00080092c5a2f5c2f484df05e20274139809f073254149b68b57189a2c92010c2f10139003e000949b2c5a2f6cb0887a717ae290428587831572138401586d7001e2eec2f58b910bda2c243108647175e1fa44e489c713a234fc65f8a3110ea162433480d3004208f4c128a83028e1cec5bf8e2b1bae08a40e4802e804300045eb87e3013a027c2b3808d16fe01bc592400f80022f5c5ed96112c5a526c01584e10bd6191c28f862117222ae436b800f0fc61a845e280270fd2271c51885891c92034c575809d004636e4010400f80022f6cb08949b17ae58b4039802b09c217ac3238baf0c422e4455c8bbb0dae08f4c128c33150605a439d8b7f05e2629c01883fb01a603b47d9921f12c20ccc69f8b251bae003c5b54031a9362f6cb0886d7047a059c04e402b827e3452013c00117ae2e44aff8e9d0b0d008600080d508da61540a284cd013a046c2e6401d8d420994511809b1c7d006628384f90e69005e271929309f215fa000c00100062024010401580c61b5c270861329ca17aca82825f00f20e543f191288003002400088070041004e0b483d0801b1a9402b400780022f62001cba12936419c30580072062003458b9067000617b4066881500ce272478d8d3f074e27745cb4007802e2e64a4d9031007a)) (q (ReplayFast.packedGroup 5 0x80c1fb81330a161f8c00480071482027404f8013164a008c1ca825f0e5e00545c8960b01c602640fb803b05a9005604f88090b3e1664242851d026e2dfc05e85710ae60dda009c001013e00140018809293603f441c83d317ae0fcc5ab8339001a2fa44e38c010646034c4e48cbf07ee04cc0038095074e2bac16a80dd24b204dc5c880751829004600280111072526a005c00310122904a4d83210646080410180e301c200b41aa8a07182a2104422857916ae1db403e800a8023000400280090e6203f43998265293604cc26e8083000620245eb83f316ae0ce4291838707a6001c01c800f172200444e38c01064630fc0698aeb016a0272008c001000620243f68bd6801f46942cf400d800a002434e80fd0e665b0c002949b1072001407e80090d3a1ccc13287312936154c29284390205002600080052936000c4048009005203f400680250c421d440208c1107e615e43ab9287000e2f5c0078265046211fc00e92c9082647348cb86b906ae05645b5857f019a334a007c4392b2214a4081400d80020014a4d8003101200240148751000e03f400682ed10ae19346bc95552b2100360008005000620245c880fd00121d44014928717ae2d5c19c81470d3a001c006807304ca13ca006c001000620245eb87eb13a621cc4e38a3118022d5ca4d8579002656441e9846d00aa0c8c61f8133140e07c4071850b2afe05045844009801a04cc00080050006202439d8009001a00445c8800f17ae38b45dd8007148203f4a4d8265106620e43108405108a19d433c8b5706722fa471489c9138e06e469f8a310d5a39245758197183a0a441e887e30d4209b404a8bc505aa4bdc9d7844b1e2a097458440118002003c2bc8005000620245eb881101fa526c176883902661934132885708260ffc1978b2516ca2f1419982d30fd60adc4e381f118023474192832102ea06aa006c73b00120014007949b00e6003421c8838801b000439d8005000620245eb8bbb0c4e000439d8005000620245eb8bbb01fa00443578c41139e1fac19c8333067e2d5c5928aeb23e604a4006401180e61cec0048005001e526c00a8011108a1162008c00107fe00140018809172201cc5eb85791776001c52080fd293630443c487e9139e271c4e88f0f188e28c443a8ee1140e50d410e89ff15d611b400c8bc50d42009436f811f042e1bec5b5811d234e004200cc00117222f5c520968130aa00b409481c51649005600280730e760024007949b0027000441980891071003e0008005000620245eb85791776001c07e949b292a0f4c1fb83f302662d5c285833917d238a402a89c9139e271c0d08d3f1e1e) (q (ReplayFast.packedGroup 4 0x154c21c87e9138e28c4000800310122e445eb80fd05e2162472480d315d6027404f8099012a0334592833302e50026000800b0c42001400188090012001c5eb80fd293604b4035800d0cae10e432682650e6a135400b80cd0fd222fc2ec400d80020014001880917ae002c5c8800d0c423ff2006c001001618840068009000e0014001880917ae03f4a4d806b001e040c09980590b2219e41fb8265144619f433a857b0e6a41a43f483cb138e28c4bb084cb09921c4c1228235056d003e000800700d6001407e80b705e2000c4048b91001618840068bbb00122f5ca4d850b0a4a193c05c8735178a0e143f489c714625d84007832b06660c5c592400f800203f4608800310122f5c4e38a31140e11ec5058c0101a6290472482af04ba05345758b091a3a59acb2b82a1164a006c16a400b800200140018809001a2eec004800717ae290407e949b00221f8c3508839106201445e283d307ee0fccb8b813316ae2c24285833900aa2fa410082031392273c4e389d3188e300451888730646004c05b837f071601ac39a84d50a4613740078065172209bc1308c3f0016038c016843f15d60824b3582db07522c92009c001000a000c404949b01fa004441c83d317ae0fcc5ab8339001a2eec3508bc517d2271c600832301a627246a18cbf00aa) (ReplayFast.packedGroup 1 0xcaa0014a4d860b000200240058621000a000c404800717ae03f4a4d82f12302))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1846902 : (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) p1846902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h64 h79 h91 h97 h105 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3102 u122 122) u123 123),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u27 Z913 27),Z3901,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1589,Z2343⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1769,Z2471⟩,⟨⟨(R Z553 u44 44),Z3578,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1293 u25 25) u58 58),Z4042,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨Z749,Z3759,Z749,Z749⟩,⟨Z1459,Z4122,Z1459,Z1459⟩,(R Z2169 u122 122),Z2834⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 Z3225 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z973 u52 52),Z3919,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1622,Z2382⟩,⟨⟨Z424,Z3415,Z424,Z424⟩,⟨(R u7 Z1130 7),Z3991,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1823 u44 44) u52 52),(R u121 Z2525 121)⟩,⟨⟨Z574,Z3621,Z574,Z574⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z4059,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩,(R u71 Z1994 71),Z2730⟩,⟨⟨(R u1 Z795 1),Z3791,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1486,(R Z4138 u126 126),Z1486,Z1486⟩,Z2250,Z2856⟩⟩,⟨⟨⟨Z163,Z3298,Z163,Z163⟩,⟨Z994,(R Z3935 u126 126),Z994,Z994⟩,Z1693,Z2406⟩,⟨⟨Z459,Z3486,Z459,Z459⟩,⟨Z1174,Z4007,Z1174,Z1174⟩,Z1840,(R Z2588 u122 122)⟩,⟨⟨(R (R Z627 u69 69) u79 79),Z3660,(R (R Z627 u69 69) u79 79),(R (R Z627 u69 69) u79 79)⟩,⟨Z1386,Z4089,Z1386,Z1386⟩,Z2034,Z2766⟩,⟨⟨Z850,Z3831,Z850,Z850⟩,⟨Z1512,Z4154,Z1512,Z1512⟩,Z2266,Z2891⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3321,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z3954,Z1041,Z1041⟩,Z1736,Z2437⟩,⟨⟨(R u27 Z490 27),Z3515,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1210,Z4025,Z1210,Z1210⟩,Z1892,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3718,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,Z4105,Z1418,Z1418⟩,Z2117,(R Z2801 u126 126)⟩,⟨⟨Z884,Z3876,Z884,Z884⟩,(R u27 Z1541 27),Z2317,Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u61 (R u57 Z3111 57) 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3905,Z928,Z928⟩,(R Z1609 u64 64),Z2351⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1780,Z2477⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨Z1298,(R Z4046 u126 126),Z1298,Z1298⟩,Z1952,Z2690⟩,⟨⟨Z758,Z3763,Z758,Z758⟩,⟨Z1466,Z4126,Z1466,Z1466⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2838⟩⟩,⟨⟨⟨Z88,Z3245,Z88,Z88⟩,⟨Z978,Z3923,Z978,Z978⟩,Z1628,Z2386⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u71 Z1146 71),Z3995,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1827,Z2541⟩,⟨⟨Z578,Z3633,Z578,Z578⟩,⟨(R (R u27 (R Z1348 u25 25) 27) u59 59),Z4077,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R (R u27 (R Z1348 u25 25) 27) u59 59)⟩,(R u71 Z2002 71),Z2738⟩,⟨⟨(R u65 Z826 65),Z3816,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1493,(R Z4142 u53 53),Z1493,Z1493⟩,Z2254,Z2862⟩⟩,⟨⟨⟨Z189,Z3308,Z189,Z189⟩,⟨Z998,Z3940,Z998,Z998⟩,Z1699,Z2411⟩,⟨⟨Z468,Z3495,Z468,Z468⟩,⟨Z1184,(R Z4012 u126 126),Z1184,Z1184⟩,Z1846,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3683,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4093,Z1390,Z1390⟩,Z2042,Z2771⟩,⟨⟨Z858,Z3859,Z858,Z858⟩,⟨(R Z1529 u126 126),(R Z4158 u53 53),(R Z1529 u126 126),(R Z1529 u126 126)⟩,Z2270,Z2897⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3328,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z3958,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1744 u97 97),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R (R Z521 u79 79) u91 91),Z3550,(R (R Z521 u79 79) u91 91),(R (R Z521 u79 79) u91 91)⟩,⟨(R u121 Z1249 121),Z4029,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),Z2674⟩,⟨⟨(R u70 Z679 70),Z3724,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u91 91),Z4109,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2806⟩,⟨⟨Z894,Z3880,Z894,Z894⟩,(R u27 Z1546 27),(R (R Z2327 u105 105) u125 125),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u61 (R u57 Z3124 57) 61),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z948 u91 91),Z3911,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1614,Z2359⟩,⟨⟨(R u65 Z396 65),Z3385,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1103 70),Z3981,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1796 u97 97),Z2483⟩,⟨⟨Z562,Z3613,Z562,Z562⟩,⟨Z1307,Z4051,Z1307,Z1307⟩,(R u7 Z1968 7),Z2694⟩,⟨⟨Z778,Z3778,Z778,Z778⟩,⟨(R Z1477 u125 125),(R Z4130 u126 126),(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2203,Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3258 u123 123) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z3927,Z985,Z985⟩,Z1634,Z2390⟩,⟨⟨Z442,Z3439,Z442,Z442⟩,⟨(R u71 Z1153 71),Z3999,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨Z593,Z3644,Z593,Z593⟩,⟨(R u27 Z1378 27),Z4081,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z2011,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3823,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1499,Z4146,Z1499,Z1499⟩,Z2258,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3312 u126 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1002,Z3944,Z1002,Z1002⟩,Z1707,Z2419⟩,⟨⟨Z473,Z3501,Z473,Z473⟩,⟨Z1193,Z4016,Z1193,Z1193⟩,Z1850,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3696,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1394,(R Z4097 u53 53),Z1394,Z1394⟩,Z2049,Z2780⟩,⟨⟨Z868,Z3863,Z868,Z868⟩,⟨(R Z1533 u126 126),Z4162,(R Z1533 u126 126),(R Z1533 u126 126)⟩,Z2274,Z2902⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1060 6),Z3962,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z527,Z3566,Z527,Z527⟩,⟨(R u121 Z1261 121),Z4034,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1924 6),Z2678⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1426 u91 91),Z4114,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2156,Z2814⟩,⟨⟨Z898,Z3885,Z898,Z898⟩,Z1562,Z2331,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 Z3168 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z3915,Z952,Z952⟩,Z1618,Z2368⟩,⟨⟨(R u65 Z408 65),Z3401,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z3987,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1803,Z2487⟩,⟨⟨Z567,Z3617,Z567,Z567⟩,⟨(R Z1319 u122 122),Z4055,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1979,Z2698⟩,⟨⟨(R Z787 u79 79),Z3784,(R Z787 u79 79),(R Z787 u79 79)⟩,⟨Z1481,Z4134,Z1481,Z1481⟩,(R (R Z2219 u105 105) u123 123),Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z990,Z3931,Z990,Z990⟩,Z1638,Z2395⟩,⟨⟨Z451,Z3470,Z451,Z451⟩,⟨Z1163,Z4003,Z1163,Z1163⟩,Z1836,Z2579⟩,⟨⟨Z612,Z3653,Z612,Z612⟩,⟨(R u27 Z1382 27),(R Z4085 u53 53),(R u27 Z1382 27),(R u27 Z1382 27)⟩,Z2022,(R Z2752 u125 125)⟩,⟨⟨Z845,Z3827,Z845,Z845⟩,⟨Z1506,Z4150,Z1506,Z1506⟩,Z2262,Z2886⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3317,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,Z1718,(R Z2430 u79 79)⟩,⟨⟨(R u27 Z480 27),Z3509,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1200,Z4021,Z1200,Z1200⟩,(R (R Z1876 u5 5) u53 53),Z2621⟩,⟨⟨(R u70 Z664 70),Z3712,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1414,Z4101,Z1414,Z1414⟩,Z2060,Z2786⟩,⟨⟨Z876,Z3868,Z876,Z876⟩,⟨Z1537,Z4166,Z1537,Z1537⟩,(R Z2298 u41 41),Z2907⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z3968,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1757,Z2467⟩,⟨⟨Z544,Z3572,Z544,Z544⟩,⟨Z1283,Z4038,Z1283,Z1283⟩,(R u70 Z1940 70),Z2682⟩,⟨⟨(R u7 Z706 7),Z3754,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1449 u25 25),(R Z4118 u53 53),(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R Z2165 u105 105),(R Z2828 u53 53)⟩,⟨⟨(R u27 Z903 27),Z3897,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R Z1581 u79 79) u91 91),Z2335,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3103 u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z916 27),Z3902,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1590,Z2345⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1772,Z2472⟩,⟨⟨Z554,Z3579,Z554,Z554⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4043 u53 53),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1949 70),Z2687⟩,⟨⟨Z751,Z3760,Z751,Z751⟩,⟨Z1460,Z4123,Z1460,Z1460⟩,Z2170,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 Z3226 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z975 u52 52),Z3920,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1623,Z2383⟩,⟨⟨Z425,Z3417,Z425,Z425⟩,⟨(R u71 Z1139 71),Z3992,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2529 121)⟩,⟨⟨Z575,Z3623,Z575,Z575⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z4060,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩,(R u71 Z1997 71),Z2732⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3792,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1487,Z4139,Z1487,Z1487⟩,Z2251,Z2857⟩⟩,⟨⟨⟨Z164,Z3299,Z164,Z164⟩,⟨Z995,(R Z3936 u126 126),Z995,Z995⟩,Z1695,Z2408⟩,⟨⟨Z460,Z3488,Z460,Z460⟩,⟨Z1176,Z4008,Z1176,Z1176⟩,Z1841,(R Z2589 u122 122)⟩,⟨⟨(R (R Z628 u69 69) u79 79),Z3661,(R (R Z628 u69 69) u79 79),(R (R Z628 u69 69) u79 79)⟩,⟨Z1387,Z4090,Z1387,Z1387⟩,Z2035,Z2767⟩,⟨⟨Z852,Z3832,Z852,Z852⟩,⟨Z1513,Z4155,Z1513,Z1513⟩,Z2267,Z2892⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3322,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z3955,Z1043,Z1043⟩,(R Z1741 u97 97),Z2439⟩,⟨⟨(R u27 Z493 27),Z3524,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1212,Z4026,Z1212,Z1212⟩,(R (R Z1900 u69 69) u97 97),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3719,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1419,Z4106,Z1419,Z1419⟩,Z2135,(R Z2803 u126 126)⟩,⟨⟨Z886,Z3877,Z886,Z886⟩,Z1543,(R (R Z2323 u105 105) u125 125),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u61 (R u57 Z3112 57) 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z931,Z3906,Z931,Z931⟩,(R Z1610 u64 64),Z2353⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1789,Z2479⟩,⟨⟨Z559,Z3608,Z559,Z559⟩,⟨Z1300,Z4047,Z1300,Z1300⟩,Z1958,Z2691⟩,⟨⟨Z760,Z3764,Z760,Z760⟩,⟨Z1468,(R Z4127 u53 53),Z1468,Z1468⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3246,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z979,Z3924,Z979,Z979⟩,Z1629,Z2387⟩,⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u71 Z1148 71),Z3996,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1828,Z2560⟩,⟨⟨Z579,Z3635,Z579,Z579⟩,⟨Z1375,Z4078,Z1375,Z1375⟩,(R u71 Z2003 71),Z2739⟩,⟨⟨(R u65 Z828 65),Z3817,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1494,Z4143,Z1494,Z1494⟩,Z2255,Z2863⟩⟩,⟨⟨⟨Z190,Z3309,Z190,Z190⟩,⟨Z999,Z3941,Z999,Z999⟩,Z1701,Z2413⟩,⟨⟨Z469,Z3496,Z469,Z469⟩,⟨Z1186,Z4013,Z1186,Z1186⟩,Z1847,Z2594⟩,⟨⟨(R u6 Z644 6),Z3689,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,Z4094,Z1391,Z1391⟩,Z2043,(R Z2776 u53 53)⟩,⟨⟨Z860,Z3860,Z860,Z860⟩,⟨(R Z1530 u126 126),(R Z4159 u53 53),(R Z1530 u126 126),(R Z1530 u126 126)⟩,Z2271,Z2898⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3331,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3959,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1745,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z524 u91 91),Z3551,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u121 Z1251 121),(R Z4030 u126 126),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),Z2675⟩,⟨⟨Z682,Z3733,Z682,Z682⟩,⟨(R Z1423 u91 91),(R Z4111 u126 126),(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R (R Z2142 u41 41) u58 58),Z2811⟩,⟨⟨Z895,Z3881,Z895,Z895⟩,(R u27 Z1547 27),(R (R Z2328 u105 105) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u61 (R Z3129 u53 53) 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z949 u91 91),Z3912,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1615,Z2360⟩,⟨⟨(R u65 Z399 65),Z3386,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1105,Z3982,Z1105,Z1105⟩,(R Z1798 u97 97),Z2484⟩,⟨⟨Z563,Z3614,Z563,Z563⟩,⟨Z1312,Z4052,Z1312,Z1312⟩,(R u7 Z1976 7),Z2695⟩,⟨⟨Z781,Z3780,Z781,Z781⟩,⟨(R Z1478 u125 125),Z4131,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2214,Z2844⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3259 u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z3928,Z986,Z986⟩,Z1635,Z2392⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨(R u71 Z1155 71),Z4000,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z601 u5 5),Z3645,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1379 27),Z4082,(R u27 Z1379 27),(R u27 Z1379 27)⟩,Z2016,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3824,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1500,Z4147,Z1500,Z1500⟩,Z2259,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3313 u126 126),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1003,Z3945,Z1003,Z1003⟩,Z1710,Z2420⟩,⟨⟨Z474,Z3505,Z474,Z474⟩,⟨Z1194,Z4018,Z1194,Z1194⟩,Z1851,(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4098,Z1395,Z1395⟩,Z2051,Z2782⟩,⟨⟨Z872,Z3864,Z872,Z872⟩,⟨Z1534,(R Z4163 u126 126),Z1534,Z1534⟩,Z2275,Z2903⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3339,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),Z3963,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1751,Z2462⟩,⟨⟨Z528,Z3568,Z528,Z528⟩,⟨(R Z1263 u91 91),Z4035,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1925 6),Z2679⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,Z4115,Z1428,Z1428⟩,Z2158,Z2815⟩,⟨⟨Z899,Z3886,Z899,Z899⟩,Z1564,Z2332,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3178,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z3916,Z954,Z954⟩,Z1619,(R Z2379 u126 126)⟩,⟨⟨(R u65 Z411 65),Z3410,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z3988,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1806,(R u121 Z2516 121)⟩,⟨⟨Z568,Z3618,Z568,Z568⟩,⟨(R Z1320 u122 122),Z4056,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z1988 71),Z2699⟩,⟨⟨(R Z789 u79 79),Z3786,(R Z789 u79 79),(R Z789 u79 79)⟩,⟨Z1482,(R Z4135 u53 53),Z1482,Z1482⟩,(R (R Z2220 u105 105) u123 123),Z2849⟩⟩,⟨⟨⟨Z141,Z3295,Z141,Z141⟩,⟨Z991,Z3932,Z991,Z991⟩,Z1639,Z2399⟩,⟨⟨Z453,Z3471,Z453,Z453⟩,⟨Z1168,Z4004,Z1168,Z1168⟩,Z1837,Z2580⟩,⟨⟨Z613,Z3654,Z613,Z613⟩,⟨(R u27 Z1383 27),Z4086,(R u27 Z1383 27),(R u27 Z1383 27)⟩,Z2025,Z2753⟩,⟨⟨Z846,Z3828,Z846,Z846⟩,⟨Z1508,(R Z4151 u126 126),Z1508,Z1508⟩,Z2263,Z2887⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3318,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1035,Z3951,Z1035,Z1035⟩,Z1730,(R Z2431 u79 79)⟩,⟨⟨Z481,Z3510,Z481,Z481⟩,⟨Z1202,Z4022,Z1202,Z1202⟩,Z1880,Z2623⟩,⟨⟨(R u70 Z667 70),Z3713,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,Z4102,Z1415,Z1415⟩,Z2061,Z2791⟩,⟨⟨Z878,Z3873,Z878,Z878⟩,⟨Z1538,(R Z4167 u126 126),Z1538,Z1538⟩,Z2304,Z2908⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),(R Z3969 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1760,Z2468⟩,⟨⟨(R Z550 u44 44),Z3574,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1286,Z4039,Z1286,Z1286⟩,(R u70 Z1941 70),Z2683⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,⟨Z1455,Z4119,Z1455,Z1455⟩,(R (R Z2166 u105 105) u122 122),(R Z2830 u53 53)⟩,⟨⟨Z905,Z3898,Z905,Z905⟩,(R (R Z1585 u79 79) u91 91),Z2340,(R (R Z3099 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3104 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z3903,Z921,Z921⟩,Z1595,Z2346⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),(R Z3975 u126 126),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1777,Z2473⟩,⟨⟨Z555,Z3591,Z555,Z555⟩,⟨(R Z1295 u58 58),Z4044,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨Z752,Z3761,Z752,Z752⟩,⟨Z1462,Z4124,Z1462,Z1462⟩,Z2188,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 Z3227 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z976 u52 52),Z3921,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1626,Z2384⟩,⟨⟨Z428,Z3424,Z428,Z428⟩,⟨(R u71 Z1142 71),Z3993,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2532 121)⟩,⟨⟨Z576,Z3629,Z576,Z576⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),(R Z4061 u126 126),(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩,(R u71 Z1999 71),Z2733⟩,⟨⟨(R u65 Z821 65),Z3810,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1488,Z4140,Z1488,Z1488⟩,Z2252,Z2858⟩⟩,⟨⟨⟨Z187,Z3300,Z187,Z187⟩,⟨Z996,Z3937,Z996,Z996⟩,Z1696,Z2409⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,⟨Z1178,Z4010,Z1178,Z1178⟩,Z1842,(R Z2591 u122 122)⟩,⟨⟨(R (R Z630 u69 69) u79 79),Z3663,(R (R Z630 u69 69) u79 79),(R (R Z630 u69 69) u79 79)⟩,⟨Z1388,Z4091,Z1388,Z1388⟩,Z2038,Z2768⟩,⟨⟨Z854,Z3854,Z854,Z854⟩,⟨Z1518,(R Z4156 u126 126),Z1518,Z1518⟩,Z2268,Z2895⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3323,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1045,Z3956,Z1045,Z1045⟩,(R Z1742 u97 97),Z2444⟩,⟨⟨Z496,Z3545,Z496,Z496⟩,⟨Z1213,(R Z4027 u53 53),Z1213,Z1213⟩,(R (R Z1901 u69 69) u97 97),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3721,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1420,Z4107,Z1420,Z1420⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2804 u126 126)⟩,⟨⟨Z889,Z3878,Z889,Z889⟩,Z1544,(R (R Z2325 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u61 (R u57 Z3117 57) 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3907,Z937,Z937⟩,(R Z1612 u64 64),Z2356⟩,⟨⟨(R u1 Z379 1),Z3382,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1794 u97 97),Z2481⟩,⟨⟨Z560,Z3610,Z560,Z560⟩,⟨Z1301,Z4049,Z1301,Z1301⟩,(R u7 Z1965 7),Z2692⟩,⟨⟨Z761,Z3775,Z761,Z761⟩,⟨Z1471,Z4128,Z1471,Z1471⟩,(R (R Z2195 u44 44) u59 59),Z2840⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z981,Z3925,Z981,Z981⟩,Z1630,Z2388⟩,⟨⟨Z437,Z3436,Z437,Z437⟩,⟨(R u71 Z1150 71),Z3997,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1829,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨(R u27 Z1376 27),Z4079,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u71 Z2004 71),Z2742⟩,⟨⟨(R u65 Z830 65),Z3818,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1496,Z4144,Z1496,Z1496⟩,Z2256,Z2869⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3310,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z3942,Z1000,Z1000⟩,Z1704,Z2414⟩,⟨⟨Z471,Z3498,Z471,Z471⟩,⟨Z1190,Z4014,Z1190,Z1190⟩,Z1848,Z2613⟩,⟨⟨(R u6 Z647 6),Z3690,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1392,Z4095,Z1392,Z1392⟩,Z2045,(R Z2777 u53 53)⟩,⟨⟨Z863,Z3861,Z863,Z863⟩,⟨(R Z1531 u126 126),(R (R Z4160 u53 53) u126 126),(R Z1531 u126 126),(R Z1531 u126 126)⟩,Z2272,Z2900⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3333,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z3960,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,(R Z2459 u64 64)⟩,⟨⟨(R (R Z525 u79 79) u91 91),Z3563,(R (R Z525 u79 79) u91 91),(R (R Z525 u79 79) u91 91)⟩,⟨(R u121 Z1252 121),Z4031,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1921 6),Z2676⟩,⟨⟨(R u7 Z691 7),Z3735,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1424 u91 91),Z4112,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R (R Z2143 u44 44) u58 58),Z2812⟩,⟨⟨Z896,Z3883,Z896,Z896⟩,(R u27 Z1552 27),Z2329,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u61 Z3166 61),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z950 u91 91),Z3913,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1616,Z2362⟩,⟨⟨(R u65 Z402 65),Z3388,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,Z1799,Z2485⟩,⟨⟨Z564,Z3615,Z564,Z564⟩,⟨(R Z1317 u122 122),Z4053,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1977 7),Z2696⟩,⟨⟨Z784,Z3782,Z784,Z784⟩,⟨(R Z1479 u125 125),Z4132,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2217 u105 105) u123 123),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3260 u123 123) u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,(R Z3929 u53 53),Z987,Z987⟩,Z1636,Z2393⟩,⟨⟨Z448,Z3446,Z448,Z448⟩,⟨(R u71 Z1156 71),Z4001,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,Z2570⟩,⟨⟨(R Z602 u5 5),Z3651,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1380 27),Z4083,(R u27 Z1380 27),(R u27 Z1380 27)⟩,Z2017,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z837 65),Z3825,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1502,(R Z4148 u53 53),Z1502,Z1502⟩,Z2260,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3314 u126 126),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3946,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1715,Z2422⟩,⟨⟨(R u27 Z477 27),Z3506,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1196,Z4019,Z1196,Z1196⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1412,Z4099,Z1412,Z1412⟩,Z2054,Z2783⟩,⟨⟨Z873,Z3866,Z873,Z873⟩,⟨(R u27 Z1535 27),Z4164,(R u27 Z1535 27),(R u27 Z1535 27)⟩,Z2276,Z2904⟩⟩,⟨⟨⟨(R (R u71 (R Z314 u69 69) 71) u79 79),Z3341,(R (R u71 (R Z314 u69 69) 71) u79 79),(R (R u71 (R Z314 u69 69) 71) u79 79)⟩,⟨(R u6 Z1071 6),Z3964,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1752,Z2464⟩,⟨⟨Z532,Z3569,Z532,Z532⟩,⟨Z1269,Z4036,Z1269,Z1269⟩,(R u70 Z1935 70),Z2680⟩,⟨⟨(R u7 Z703 7),Z3750,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u61 Z1432 61),Z4116,(R u61 Z1432 61),(R u61 Z1432 61)⟩,Z2161,Z2823⟩,⟨⟨(R u27 Z900 27),Z3895,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1569,Z2333,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z957,Z3917,Z957,Z957⟩,Z1620,(R Z2380 u126 126)⟩,⟨⟨(R Z417 u105 105),Z3412,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1127 7),Z3989,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1812,(R u121 Z2519 121)⟩,⟨⟨Z569,Z3619,Z569,Z569⟩,⟨(R Z1321 u122 122),Z4057,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1991 71),Z2727⟩,⟨⟨(R Z790 u79 79),Z3787,(R Z790 u79 79),(R Z790 u79 79)⟩,⟨Z1483,Z4136,Z1483,Z1483⟩,(R Z2221 u123 123),Z2850⟩⟩,⟨⟨⟨Z161,Z3296,Z161,Z161⟩,⟨Z992,Z3933,Z992,Z992⟩,(R u1 Z1644 1),Z2401⟩,⟨⟨Z454,Z3472,Z454,Z454⟩,⟨Z1170,(R Z4005 u53 53),Z1170,Z1170⟩,Z1838,Z2583⟩,⟨⟨Z616,Z3656,Z616,Z616⟩,⟨(R u27 Z1384 27),Z4087,(R u27 Z1384 27),(R u27 Z1384 27)⟩,Z2028,Z2764⟩,⟨⟨Z847,Z3829,Z847,Z847⟩,⟨Z1509,Z4152,Z1509,Z1509⟩,Z2264,Z2888⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3319,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1037,Z3952,Z1037,Z1037⟩,Z1731,(R Z2433 u79 79)⟩,⟨⟨(R u27 Z484 27),Z3512,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1204,Z4023,Z1204,Z1204⟩,Z1881,Z2626⟩,⟨⟨(R u70 Z668 70),Z3715,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1416,Z4103,Z1416,Z1416⟩,Z2062,Z2792⟩,⟨⟨Z880,Z3874,Z880,Z880⟩,(R u27 Z1539 27),Z2306,Z2909⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3355,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),(R Z3970 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1763,Z2469⟩,⟨⟨(R Z551 u44 44),Z3575,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R (R Z1291 u25 25) u58 58),Z4040,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨Z745,Z3757,Z745,Z745⟩,⟨Z1456,Z4120,Z1456,Z1456⟩,(R (R Z2167 u105 105) u122 122),(R Z2832 u53 53)⟩,⟨⟨(R u27 Z907 27),Z3899,(R u27 Z907 27),(R u27 Z907 27)⟩,(R (R Z1586 u79 79) u91 91),Z2341,(R (R Z3100 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u61 (R u57 Z3106 57) 61),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3904,Z925,Z925⟩,Z1598,Z2348⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),(R Z3976 u126 126),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1778,Z2475⟩,⟨⟨Z556,Z3598,Z556,Z556⟩,⟨Z1296,Z4045,Z1296,Z1296⟩,(R u70 Z1951 70),Z2689⟩,⟨⟨Z755,Z3762,Z755,Z755⟩,⟨Z1465,Z4125,Z1465,Z1465⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z977 u52 52),Z3922,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1627,Z2385⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u71 Z1144 71),Z3994,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1826,(R Z2537 u97 97)⟩,⟨⟨Z577,Z3632,Z577,Z577⟩,⟨(R (R u27 Z1347 27) u59 59),Z4062,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u65 Z824 65),Z3811,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1492,Z4141,Z1492,Z1492⟩,Z2253,Z2859⟩⟩,⟨⟨⟨Z188,Z3307,Z188,Z188⟩,⟨Z997,Z3938,Z997,Z997⟩,Z1698,Z2410⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,⟨Z1181,(R Z4011 u126 126),Z1181,Z1181⟩,Z1845,(R Z2592 u122 122)⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨Z1389,Z4092,Z1389,Z1389⟩,Z2040,Z2770⟩,⟨⟨Z856,Z3858,Z856,Z856⟩,⟨Z1519,Z4157,Z1519,Z1519⟩,Z2269,Z2896⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3327,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z3957,Z1048,Z1048⟩,(R Z1743 u97 97),Z2450⟩,⟨⟨Z504,Z3546,Z504,Z504⟩,⟨Z1214,Z4028,Z1214,Z1214⟩,Z1905,(R Z2646 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3722,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1421,(R Z4108 u53 53),Z1421,Z1421⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2805 u126 126)⟩,⟨⟨Z892,Z3879,Z892,Z892⟩,(R u27 Z1545 27),(R Z2326 u125 125),Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u61 (R u57 Z3118 57) 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z945 u91 91),Z3908,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1613 u64 64),Z2357⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3384,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1795 u97 97),Z2482⟩,⟨⟨Z561,Z3611,Z561,Z561⟩,⟨Z1306,Z4050,Z1306,Z1306⟩,(R u7 Z1967 7),Z2693⟩,⟨⟨Z777,Z3776,Z777,Z777⟩,⟨(R Z1476 u125 125),Z4129,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2201,Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3257,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z982,Z3926,Z982,Z982⟩,Z1633,Z2389⟩,⟨⟨Z440,Z3437,Z440,Z440⟩,⟨(R u71 Z1152 71),Z3998,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨Z586,Z3642,Z586,Z586⟩,⟨(R u27 Z1377 27),Z4080,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2005,Z2745⟩,⟨⟨(R u65 Z832 65),Z3820,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1497,(R Z4145 u126 126),Z1497,Z1497⟩,Z2257,Z2875⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3311 u126 126),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z3943,Z1001,Z1001⟩,Z1705,Z2416⟩,⟨⟨Z472,Z3500,Z472,Z472⟩,⟨Z1191,Z4015,Z1191,Z1191⟩,Z1849,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3691,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,Z4096,Z1393,Z1393⟩,Z2048,(R Z2778 u53 53)⟩,⟨⟨Z866,Z3862,Z866,Z866⟩,⟨(R Z1532 u126 126),(R Z4161 u53 53),(R Z1532 u126 126),(R Z1532 u126 126)⟩,Z2273,Z2901⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,Z1748,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R (R Z526 u79 79) u91 91),Z3564,(R (R Z526 u79 79) u91 91),(R (R Z526 u79 79) u91 91)⟩,⟨(R u121 Z1260 121),Z4032,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1425 u91 91),Z4113,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2154,Z2813⟩,⟨⟨Z897,Z3884,Z897,Z897⟩,Z1558,Z2330,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u61 Z3167 61),Z35,Z35⟩,⟨Z951,Z3914,Z951,Z951⟩,Z1617,Z2366⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z3984,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1800,Z2486⟩,⟨⟨Z566,Z3616,Z566,Z566⟩,⟨(R Z1318 u122 122),Z4054,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1978 7),Z2697⟩,⟨⟨(R Z786 u79 79),Z3783,(R Z786 u79 79),(R Z786 u79 79)⟩,⟨(R Z1480 u125 125),Z4133,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2218 u105 105),Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z989,(R Z3930 u53 53),Z989,Z989⟩,Z1637,Z2394⟩,⟨⟨Z450,Z3469,Z450,Z450⟩,⟨Z1158,Z4002,Z1158,Z1158⟩,Z1835,Z2573⟩,⟨⟨(R Z604 u5 5),Z3652,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u27 Z1381 27),Z4084,(R u27 Z1381 27),(R u27 Z1381 27)⟩,Z2019,(R Z2751 u125 125)⟩,⟨⟨Z840,Z3826,Z840,Z840⟩,⟨Z1505,Z4149,Z1505,Z1505⟩,Z2261,(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3316 u126 126),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,Z1716,Z2425⟩,⟨⟨Z478,Z3508,Z478,Z478⟩,⟨Z1198,Z4020,Z1198,Z1198⟩,(R (R Z1875 u5 5) u53 53),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3710,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,(R Z4100 u126 126),Z1413,Z1413⟩,Z2059,Z2785⟩,⟨⟨Z875,Z3867,Z875,Z875⟩,⟨Z1536,(R Z4165 u126 126),Z1536,Z1536⟩,(R u61 Z2279 61),Z2906⟩⟩,⟨⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u6 Z1073 6),Z3966,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1754,Z2466⟩,⟨⟨Z538,Z3570,Z538,Z538⟩,⟨Z1280,Z4037,Z1280,Z1280⟩,(R u70 Z1938 70),Z2681⟩,⟨⟨(R u7 Z704 7),Z3752,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u61 Z1443 61),Z4117,(R u61 Z1443 61),(R u61 Z1443 61)⟩,(R (R Z2164 u105 105) u122 122),Z2824⟩,⟨⟨Z902,Z3896,Z902,Z902⟩,Z1575,Z2334,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3211,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z963,Z3918,Z963,Z963⟩,Z1621,(R Z2381 u126 126)⟩,⟨⟨Z421,Z3413,Z421,Z421⟩,⟨(R u7 Z1129 7),Z3990,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1820 u44 44) u52 52),(R u121 Z2523 121)⟩,⟨⟨Z570,Z3620,Z570,Z570⟩,⟨(R u27 Z1339 27),(R Z4058 u53 53),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u71 Z1993 71),Z2729⟩,⟨⟨Z792,Z3789,Z792,Z792⟩,⟨Z1485,Z4137,Z1485,Z1485⟩,(R (R Z2222 u105 105) u123 123),Z2855⟩⟩,⟨⟨⟨Z162,Z3297,Z162,Z162⟩,⟨Z993,Z3934,Z993,Z993⟩,(R (R Z1661 u41 41) u49 49),Z2404⟩,⟨⟨Z457,Z3477,Z457,Z457⟩,⟨Z1172,(R Z4006 u53 53),Z1172,Z1172⟩,Z1839,Z2586⟩,⟨⟨Z625,Z3658,Z625,Z625⟩,⟨(R u27 Z1385 27),(R Z4088 u126 126),(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2033,Z2765⟩,⟨⟨Z849,Z3830,Z849,Z849⟩,⟨Z1510,(R Z4153 u53 53),Z1510,Z1510⟩,Z2265,Z2890⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3320,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1039,Z3953,Z1039,Z1039⟩,Z1733,Z2435⟩,⟨⟨(R u27 Z486 27),Z3514,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1207,Z4024,Z1207,Z1207⟩,Z1886,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3716,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4104,Z1417,Z1417⟩,Z2063,(R Z2800 u126 126)⟩,⟨⟨Z882,Z3875,Z882,Z882⟩,(R u27 Z1540 27),Z2311,Z2910⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3359,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1768,Z2470⟩,⟨⟨(R Z552 u44 44),Z3577,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4041,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1946 70),Z2685⟩,⟨⟨Z746,Z3758,Z746,Z746⟩,⟨Z1457,(R Z4121 u126 126),Z1457,Z1457⟩,(R (R Z2168 u105 105) u122 122),Z2833⟩,⟨⟨Z911,Z3900,Z911,Z911⟩,Z1587,Z2342,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1846902 ok1846902)

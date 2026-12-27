import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227925) (lf 286739) (lf 286739)) (lf 1053944578930204834) (lf 113813212455107) (lf 9076870068535266394278)) (node (node (lf 118208171532435) (lf 3490133) (lf 118208171532435) (lf 118208171532435)) (lf 864788446912544936) (lf 131956429430990) (lf 62129722712141)) (node (node (lf 2214846487) (lf 3473789) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 14698496154) (lf 1974385)) (node (node (lf 11611218085) (lf 119860995244116) (lf 11611218085) (lf 11611218085)) (lf 9445602264933595480224) (lf 1153045214564909216) (lf 2072701))) (node (node (node (lf 1417373) (lf 3227943) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 6241755211) (lf 66528037642341)) (node (node (lf 101715631349909) (lf 3440993) (lf 101715631349909) (lf 101715631349909)) (lf 12685041813) (lf 1531274456545656852) (lf 132507057873125)) (node (node (lf 14966841503) (lf 138548666662936) (lf 14966841503) (lf 14966841503)) (lf 139100906021021) (lf 105180088500219139439820828) (lf 141303419347177)) (node (node (lf 126455515512999) (lf 123159932829786) (lf 126455515512999) (lf 126455515512999)) (lf 5704818755) (lf 15369789603) (lf 7382745150))) (node (node (node (lf 3422773267) (lf 3277117) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 5436465223) (lf 136905372803301)) (node (node (lf 120407194837147) (lf 3441003) (lf 120407194837147) (lf 120407194837147)) (lf 1405158271937216536) (lf 135804653068487) (lf 9298240007368016167116)) (node (node (lf 123708011454621) (lf 1736788) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405487) (lf 105784551419033653416149022) (lf 811059)) (node (node (lf 128105521160359) (lf 136354743648356) (lf 128105521160359) (lf 128105521160359)) (lf 125358554316997) (lf 130307497681093) (lf 1157561459784024256))) (node (node (node (lf 10537312403) (lf 3424585) (lf 10537312403) (lf 10537312403)) (lf 62125695672361) (lf 16040714439) (lf 13355929156955920744490)) (node (node (lf 6241361947) (lf 3424627) (lf 6241361947) (lf 6241361947)) (lf 34638576115739) (lf 136903762026649) (lf 7449960495)) (node (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (lf 11806208974138999439392) (lf 53332555735073) (lf 206716307046456)) (node (lf 58827831861283) (lf 126458200121538) (lf 13208337187768711561254) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3375385) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 129206375243971) (lf 9076870067985174806694)) (node (node (lf 117658348609682) (lf 3473751) (lf 117658348609682) (lf 117658348609682)) (lf 1466419) (lf 5704933443) (lf 59930565189677)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 51133398294605) (lf 62129856716849)) (node (node (lf 1026915284316102818) (lf 128657088397396) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5033730115) (lf 1859683) (lf 208915598639164))) (node (node (node (lf 647199) (lf 3506473) (lf 647199) (lf 647199)) (lf 15906218149) (lf 7315529805) (lf 66527500738601)) (node (node (lf 119309428072601) (lf 3375461) (lf 119309428072601) (lf 119309428072601)) (lf 12416491669) (lf 118761551593620) (lf 139104127639781)) (node (node (lf 53330676293663) (lf 116559507521576) (lf 53330676293663) (lf 53330676293663)) (lf 139101174472877) (lf 6510338139) (lf 141303419347121)) (node (node (lf 31339370061863) (lf 131956025983066) (lf 31339370061863) (lf 31339370061863)) (lf 6778626117) (lf 15772442819) (lf 141304224751809))) (node (node (node (lf 12013707411) (lf 3440961) (lf 12013707411) (lf 12013707411)) (lf 11745452199) (lf 7449731147) (lf 1117024664621465828)) (node (node (lf 102815008776339) (lf 3309933) (lf 102815008776339) (lf 102815008776339)) (lf 12416524441) (lf 999917878962077846) (lf 9298226494919463764140)) (node (node (lf 1008911880453079192) (lf 1867876) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 105565935485086) (lf 123710025162959) (lf 2023603)) (node (node (lf 128105521160357) (lf 136354877866086) (lf 128105521160357) (lf 128105521160357)) (lf 5839118407) (lf 130307766132901) (lf 3219847))) (node (node (node (lf 117108525703317) (lf 3162443) (lf 117108525703317) (lf 117108525703317)) (lf 11216124826914795126824) (lf 6510223439) (lf 130307900334251)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 1117012018962530456) (lf 132507192090855)) (node (node (lf 8338730055520019054755) (lf 138550948364346) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691323553) (lf 1585320401323032608) (lf 136905775456473)) (node (lf 102816082665643) (lf 5436383241) (lf 135805726957799) (lf 3260685)))) (node (node (node (node (lf 2751668233) (lf 3195163) (lf 2751668233) (lf 2751668233)) (lf 7315267629) (lf 129207314800843) (lf 7047274597)) (node (node (lf 10330320810210796666888) (lf 3490139) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1466531) (lf 5839151123) (lf 62129722662989)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 12953559227) (lf 68725718605853) (lf 13577312604388730732592)) (node (node (lf 1324083581899038754) (lf 119861129461846) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 97322144410151951708749891) (lf 6778806307) (lf 17181941948))) (node (node (node (lf 1695919) (lf 3178801) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 14027432139) (lf 7584161833)) (node (node (lf 7969822190145161576584) (lf 3506533) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167016476820) (lf 1540282755446358086) (lf 139104127639725)) (node (node (lf 10625612834976808796184) (lf 125355600674856) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298023808194401632412) (lf 6510338127) (lf 132506789224625)) (node (node (lf 89464347826477860678582280) (lf 126458870415456) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747289283) (lf 59930430971973) (lf 141303956250849))) (node (node (node (lf 801725406134829203) (lf 3457347) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040452263) (lf 14027448523) (lf 1117024664621449384)) (node (node (lf 837756402579759250) (lf 3375473) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 123709622509781) (lf 7584211051)) (node (node (lf 3422855203) (lf 2031736) (lf 3422855203) (lf 3422855203)) (lf 35738356260897) (lf 1008928926708973774) (lf 16712130775)) (node (node (lf 8560118009301034123428) (lf 138554169589866) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687948871) (lf 1062977070778040484) (lf 3416479))) (node (node (node (lf 1237015) (lf 3211601) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 62128917192781) (lf 1071986469458690250)) (node (node (lf 10537361557) (lf 3506553) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 52233044189259) (lf 132507192058031)) (node (node (lf 1315075283132653602) (lf 123158187999296) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 141300197728441) (lf 141302345490641) (lf 141303956185273)) (node (lf 129205167038635) (lf 1477237857751433224) (lf 135805324288167) (lf 3211535)))) (node (node (node (node (lf 368669) (lf 3178789) (lf 368669) (lf 368669)) (lf 11879686315) (lf 1053962173398221003) (lf 62129454243881)) (node (node (lf 88520954929301) (lf 3318163) (lf 88520954929301) (lf 88520954929301)) (lf 12685090995) (lf 51132995510293) (lf 68726792429645)) (node (node (lf 12819095707) (lf 125354526933016) (lf 12819095707) (lf 12819095707)) (lf 12685107373) (lf 68725987057741) (lf 132507192074449)) (node (node (lf 127005338443943) (lf 128657222615126) (lf 127005338443943) (lf 127005338443943)) (lf 13624729795) (lf 7181459523) (lf 901214))) (node (node (node (lf 1812111379) (lf 3309881) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 15906513101) (lf 128108608659625)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 12617996332616565440534) (lf 139104396091597)) (node (node (lf 106113677910169) (lf 136350717116456) (lf 106113677910169) (lf 106113677910169)) (lf 4362592287) (lf 6376087631) (lf 9445818464107209818288)) (node (node (lf 92919941079177) (lf 138553498501216) (lf 92919941079177) (lf 92919941079177)) (lf 116561924366530) (lf 13134550210374361710628) (lf 1157563659344281824))) (node (node (node (lf 1243008891927830546) (lf 3211591) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 35737416622121) (lf 13893198023) (lf 59930565173323)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 123709622509721) (lf 7584210991)) (node (node (lf 11476967587) (lf 117660227125306) (lf 11476967587) (lf 11476967587)) (lf 11806208975238779568176) (lf 1004422578034032798) (lf 25233924200)) (node (lf 8560118009301034107016) (lf 127008023044291) (lf 1892455) (lf 3547567))) (node (node (node (lf 1252047977422446610) (lf 3375445) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 106114751766697) (lf 132506252353743) (lf 1071985919098699946)) (node (node (lf 12684861589) (lf 3375485) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 122610245001371) (lf 1080995317913796782)) (node (node (lf 125905424130211) (lf 131954281152576) (lf 125905424130211) (lf 125905424130211)) (lf 141300197630113) (lf 123709622460577) (lf 1153058410315186360)) (node (lf 129205167022243) (lf 58829979607107) (lf 135805726941383) (lf 3326223))))) (node (node (node (node (node (lf 548883) (lf 3277077) (lf 548883) (lf 548883)) (lf 1053944579064422562) (lf 120410416455883) (lf 8781695141208057757862)) (node (node (lf 86871620378770) (lf 3359063) (lf 86871620378770) (lf 86871620378770)) (lf 1080961229026328744) (lf 131956429430988) (lf 62129722712109)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (lf 35738222026797) (lf 122060489179290) (lf 62129856946281)) (node (node (lf 125905692598437) (lf 123159530176596) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933327044768) (lf 1153045214564843680) (lf 68726792364093))) (node (node (node (lf 1679517) (lf 3309863) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 7315497035) (lf 7584161893)) (node (node (lf 119307817394325) (lf 3473761) (lf 119307817394325) (lf 119307817394325)) (lf 12013838485) (lf 119311307415701) (lf 139104396091627)) (node (node (lf 8191210140627843104918) (lf 1376296) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953559213) (lf 105181121531399715726917660) (lf 132507057856721)) (node (node (lf 126455515504802) (lf 125358956118106) (lf 126455515504802) (lf 126455515504802)) (lf 6778560579) (lf 15772475619) (lf 7382745150))) (node (node (node (lf 82814444134824463330082835) (lf 3277119) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 6376005711) (lf 132506789388457)) (node (node (lf 102814874558611) (lf 3457387) (lf 102814874558611) (lf 102814874558611)) (lf 12953526441) (lf 122609976533143) (lf 9298240007368016167084)) (node (node (lf 123708011454617) (lf 1753174) (lf 123708011454617) (lf 123708011454617)) (lf 106115691405471) (lf 123710025195735) (lf 679987)) (node (node (lf 128104447402121) (lf 138553766936676) (lf 128104447402121) (lf 128104447402121)) (lf 1630279) (lf 130307497681061) (lf 3162371))) (node (node (node (lf 117108525670547) (lf 3457353) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446957) (lf 16040845519) (lf 13355938164155175485482)) (node (node (lf 2214830101) (lf 3473779) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 136904298930329) (lf 7449927759)) (node (node (lf 15235080355) (lf 128655343566906) (lf 15235080355) (lf 15235080355)) (lf 141300197744829) (lf 1585320401457348688) (lf 141303956300009)) (node (lf 10994520702001000833058) (lf 126458200178887) (lf 13208364209916567142438) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3408153) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 129207314784459) (lf 1908841)) (node (node (lf 1253401) (lf 3359067) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 5704933395) (lf 68726792478797)) (node (node (lf 4228112407) (lf 1245208) (lf 4228112407) (lf 4228112407)) (lf 68723839311917) (lf 68725718605909) (lf 13577312605488510992464)) (node (node (lf 1368103) (lf 131955623329876) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 6913040483) (lf 1711436585126035516))) (node (node (node (lf 148439304618014) (lf 3162411) (lf 148439304618014) (lf 148439304618014)) (lf 15906349229) (lf 6241755205) (lf 7047258153)) (node (node (lf 6789122479188201341064) (lf 3391845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12684927125) (lf 14295793812) (lf 130307900350669)) (node (node (lf 35736342732825) (lf 117659019165736) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 53332690001999) (lf 132507057660081)) (node (node (lf 26940786647049) (lf 136354072559706) (lf 26940786647049) (lf 26940786647049)) (lf 6778691653) (lf 15772442787) (lf 141304224686305))) (node (node (node (lf 10403111059) (lf 3473729) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 6375989319) (lf 1080992019110461608)) (node (node (lf 120407194820755) (lf 3342701) (lf 120407194820755) (lf 120407194820755)) (lf 16711622825) (lf 1108007568621101206) (lf 9298240007367613317292)) (node (node (lf 1335331) (lf 1884262) (lf 1335331) (lf 1335331)) (lf 105015844126878) (lf 123710025162911) (lf 1859763)) (node (node (lf 128104447385737) (lf 138553901154406) (lf 128104447385737) (lf 128104447385737)) (lf 6912860231) (lf 128108474179749) (lf 3227907))) (node (node (node (lf 14295441557) (lf 3195211) (lf 14295441557) (lf 14295441557)) (lf 11216124835161333678124) (lf 62128917192783) (lf 130307900137643)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 11584834533905444192282) (lf 1117015867454570648) (lf 132507192090831)) (node (node (lf 1351717) (lf 116561118134336) (lf 1351717) (lf 1351717)) (lf 141300197744817) (lf 123710025179345) (lf 136905775456441)) (node (lf 129204361732267) (lf 1477237857751449668) (lf 131407277777095) (lf 3293453)))) (node (node (node (node (lf 145138219417609) (lf 3277083) (lf 145138219417609) (lf 145138219417609)) (lf 4094009381) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 10330428896601853558792) (lf 3178845) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1466515) (lf 102157552558725185994768402) (lf 62129722662957)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 106115557187757) (lf 53332555767885) (lf 141303419363565)) (node (node (lf 1324114368627269666) (lf 123159664394326) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 13356277955) (lf 7181492323) (lf 16980476092))) (node (node (node (lf 13825851550) (lf 3211569) (lf 13825851550) (lf 13825851550)) (lf 4228259887) (lf 13758980293) (lf 8121032745)) (node (node (lf 7969822190145161560200) (lf 3359079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366039732372) (lf 1540282755446358038) (lf 139104396091621)) (node (node (lf 10625756950164884652056) (lf 126455112319016) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 1564735) (lf 6510338079) (lf 9445818464107210014928)) (node (node (lf 89464347826477860678565896) (lf 128657893703776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907840311491) (lf 59930162274341) (lf 141303956250817))) (node (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 14027448519) (lf 1925227)) (node (node (lf 981871590655615122) (lf 3408241) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184537) (lf 136903762043093) (lf 7584211047)) (node (node (lf 2886000675) (lf 2064508) (lf 2886000675) (lf 2886000675)) (lf 35738356228129) (lf 1008928926708973726) (lf 16577781975)) (node (node (lf 8560081976655523119240) (lf 136355548954736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12027736550504854511682) (lf 1044961022799544484) (lf 3449251))) (node (node (node (lf 47830433718291) (lf 3342673) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 7584096337) (lf 1071986469458690218)) (node (node (lf 12684861595) (lf 3539321) (lf 12684861595) (lf 12684861595)) (lf 105015911211163) (lf 12765570287955625001034) (lf 131407411994831)) (node (node (lf 1315106069726666786) (lf 125357211287616) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 141300197728433) (lf 123710025113761) (lf 141303956054201)) (node (lf 102816082649251) (lf 1663051) (lf 128108608413863) (lf 3244303)))) (node (node (node (node (lf 630813) (lf 3195173) (lf 630813) (lf 630813)) (lf 11611234469) (lf 1679437) (lf 8121032807)) (node (node (lf 119307280507029) (lf 3342687) (lf 119307280507029) (lf 119307280507029)) (lf 12416606373) (lf 1531274456545771588) (lf 68726792429613)) (node (node (lf 14966579355) (lf 126454038577176) (lf 14966579355) (lf 14966579355)) (lf 12685107357) (lf 68725987057693) (lf 132507192074417)) (node (node (lf 127005338427555) (lf 131955757547606) (lf 127005338427555) (lf 127005338427555)) (lf 15235342531) (lf 15504023779) (lf 901182))) (node (node (node (lf 3422724115) (lf 3359035) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 15906480325) (lf 136905372803303)) (node (node (lf 10404368998033204142098) (lf 3506535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 122610110881991) (lf 139104396091565)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 4228341807) (lf 6376087583) (lf 9445818464106941382832)) (node (node (lf 128104447402149) (lf 126459138850916) (lf 128104447402149) (lf 128104447402149)) (lf 125358017388738) (lf 13134568224772871192612) (lf 1157563659344281792))) (node (node (node (lf 1243039678521843730) (lf 3227975) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 62125695688745) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 2214830107) (lf 3506545) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 136903762043033) (lf 7449960551)) (node (node (lf 12013838499) (lf 119859250413626) (lf 12013838499) (lf 12013838499)) (lf 11806208975238779568160) (lf 1843297) (lf 206716307046456)) (node (lf 1400875) (lf 127008023109831) (lf 61029808365639) (lf 3383707))) (node (node (node (lf 87421443301523) (lf 3391829) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 132506252353741) (lf 1941613)) (node (node (lf 846764701413228692) (lf 3391869) (lf 846764701413228692) (lf 846764701413228692)) (lf 855787295844155546) (lf 14899962058) (lf 1080995317913600174)) (node (node (lf 11611185315) (lf 136352327729216) (lf 11611185315) (lf 11611185315)) (lf 7121298999747529801888) (lf 141302345441441) (lf 1153058410315055288)) (node (lf 837765199746654370) (lf 12175256455500821782594) (lf 131407143297191) (lf 3391763))))) (node (node (node (node (node (lf 548899) (lf 3211543) (lf 548899) (lf 548899)) (lf 1417261) (lf 129206509478091) (lf 9076843046387410583718)) (node (node (lf 117657945956498) (lf 3408215) (lf 117657945956498) (lf 117657945956498)) (lf 1080969475564880044) (lf 5839167571) (lf 68726792478821)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 53332555817045) (lf 62129856946257)) (node (node (lf 15369314469) (lf 125358553464916) (lf 15369314469) (lf 15369314469)) (lf 9445602263833815416992) (lf 9445746397715736690848) (lf 208915598770268))) (node (node (node (lf 1679533) (lf 3424553) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 5436448837) (lf 62129454227497)) (node (node (lf 119307280490633) (lf 3490145) (lf 119307280490633) (lf 119307280490633)) (lf 12685090981) (lf 14497259716) (lf 132507057873101)) (node (node (lf 1318945) (lf 102265856147496) (lf 1318945) (lf 1318945)) (lf 12953559197) (lf 1826911) (lf 132507057856689)) (node (node (lf 1384489) (lf 126458467762266) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 15504007363) (lf 141304224751857))) (node (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 7449747535) (lf 136904835899561)) (node (node (lf 120407060603027) (lf 3178861) (lf 120407060603027) (lf 120407060603027)) (lf 12953526425) (lf 135804653068439) (lf 8855504637150434525356)) (node (node (lf 864779649745649816) (lf 1785946) (lf 864779649745649816) (lf 864779649745649816)) (lf 105565935583406) (lf 123710025195727) (lf 203416228479026)) (node (node (lf 97318121808009) (lf 128658296356966) (lf 97318121808009) (lf 97318121808009)) (lf 5839052867) (lf 125909316706469) (lf 3187075))) (node (node (node (lf 14295408787) (lf 3490121) (lf 14295408787) (lf 14295408787)) (lf 62126769446953) (lf 8781650092566125297862) (lf 131407546245323)) (node (node (lf 4093911069) (lf 3252619) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 1117015867454570708) (lf 7449927727)) (node (node (lf 12013887651) (lf 131953878499386) (lf 12013887651) (lf 12013887651)) (lf 106115691389105) (lf 1585320401457348640) (lf 141303956299993)) (node (lf 10994736874783114616866) (lf 5436399685) (lf 13208364209366475784230) (lf 3195149)))) (node (node (node (node (lf 1597603) (lf 3473689) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 120410416439491) (lf 62129454243941)) (node (node (lf 18143619768341) (lf 3391835) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 6107619411) (lf 68726792478765)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 68723839311901) (lf 51133398294557) (lf 13577312605488510992432)) (node (node (lf 56627600613411) (lf 136353669906516) (lf 56627600613411) (lf 56627600613411)) (lf 6644342851) (lf 7181475939) (lf 141304224653501))) (node (node (node (lf 1433759) (lf 3195179) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 7315497029) (lf 8121098345)) (node (node (lf 7969822190145161576596) (lf 3424613) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366442500260) (lf 118761551593620) (lf 130307900350637)) (node (node (lf 53330676293661) (lf 119858042454056) (lf 53330676293661) (lf 53330676293661)) (lf 16980091053) (lf 6510338135) (lf 141303419314385)) (node (node (lf 31338833158153) (lf 138553095848026) (lf 31338833158153) (lf 31338833158153)) (lf 55531042086981) (lf 8634112179769926238370) (lf 141304224686273))) (node (node (node (lf 12013723795) (lf 3506497) (lf 12013723795) (lf 12013723795)) (lf 16040452267) (lf 7449731143) (lf 1117020816129425576)) (node (node (lf 120409073901723) (lf 3285391) (lf 120409073901723) (lf 120409073901723)) (lf 16711622809) (lf 1108004270018969750) (lf 1957999)) (node (node (lf 2617548835) (lf 1917034) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 122610245099727) (lf 16510632114)) (node (node (lf 128105521225897) (lf 131957099724906) (lf 128105521225897) (lf 128105521225897)) (lf 6912925767) (lf 130307497435301) (lf 3260675))) (node (node (node (lf 14295474325) (lf 3342667) (lf 14295474325) (lf 14295474325)) (lf 11216124835161333661736) (lf 6510223437) (lf 131407411765419)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 105016045559963) (lf 1117015867454554264) (lf 132507192090799)) (node (node (lf 55528088969251) (lf 117660629778496) (lf 55528088969251) (lf 55528088969251)) (lf 141300197744801) (lf 141302345490649) (lf 136905775325369)) (node (lf 102815948431523) (lf 1477237857080344584) (lf 131407277777063) (lf 3326221)))) (node (node (node (node (lf 1245321) (lf 3211553) (lf 1245321) (lf 1245321)) (lf 7315234853) (lf 981897982156300482) (lf 66528037642343)) (node (node (lf 10330428900450345598984) (lf 3195229) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12550824099) (lf 1744981) (lf 68727060930637)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 106115557187741) (lf 68725987057749) (lf 132507192107217)) (node (node (lf 96218610196643) (lf 125358687682646) (lf 96218610196643) (lf 96218610196643)) (lf 13624713411) (lf 6913024067) (lf 140754468831420))) (node (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 15906480331) (lf 132506789404901)) (node (node (lf 1269787) (lf 3408231) (lf 1269787) (lf 1269787)) (lf 103366442385556) (lf 1540278906820018198) (lf 132507057823949)) (node (node (lf 10625756967207516225564) (lf 128654135607336) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 4362592315) (lf 6376087639) (lf 9445818464107210014896)) (node (node (lf 97318121824421) (lf 131956428636256) (lf 97318121824421) (lf 97318121824421)) (lf 125908377182403) (lf 13134568226422340206660) (lf 141303956119745))) (node (node (node (lf 46730922074131) (lf 3342661) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 14966989007) (lf 61030211084363)) (node (node (lf 981886983952629915) (lf 3441009) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614182553) (lf 119311441764505) (lf 62129856897071)) (node (node (lf 3422871587) (lf 105565599039546) (lf 3422871587) (lf 3422871587)) (lf 35738356162593) (lf 1008928926708908190) (lf 136356019618006)) (node (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393151171) (lf 1062975421309026468) (lf 3482023))) (node (node (node (lf 47830836387863) (lf 3162451) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 12396716473473078771788) (lf 1071986469458493610)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 102816351084699) (lf 12765570287955625000986) (lf 131407411994799)) (node (node (lf 95119098552483) (lf 126456722931776) (lf 95119098552483) (lf 95119098552483)) (lf 141300197728417) (lf 141302345490593) (lf 136904835801273)) (node (lf 129204361715875) (lf 58829979623499) (lf 131407143526567) (lf 3260687)))) (node (node (node (node (lf 630829) (lf 3227941) (lf 630829) (lf 630829)) (lf 12684992683) (lf 5436448843) (lf 66527500754985)) (node (node (lf 119309428007063) (lf 3375457) (lf 119309428007063) (lf 119309428007063)) (lf 12416606357) (lf 1531274456545771540) (lf 110016382146554406048989228)) (node (node (lf 12819095703) (lf 128653061865496) (lf 12819095703) (lf 12819095703)) (lf 16980091067) (lf 68725718556749) (lf 141303419363505)) (node (node (lf 95668787273890) (lf 136353804124246) (lf 95668787273890) (lf 95668787273890)) (lf 1017924579749298371) (lf 15772459235) (lf 770110))) (node (node (node (lf 5570207763) (lf 3391803) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 1062963875027697860) (lf 132506789404841)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 66524816023577) (lf 135804653084887) (lf 139104127590605)) (node (node (lf 106113677893785) (lf 1523770) (lf 106113677893785) (lf 106113677893785)) (lf 4228341791) (lf 6376054863) (lf 9445818463007429755056)) (node (node (lf 101716705222823) (lf 128658162139236) (lf 101716705222823) (lf 101716705222823)) (lf 125358554259650) (lf 13134568226422339960868) (lf 1157563659344150720))) (node (node (node (lf 10268876947) (lf 3375433) (lf 10268876947) (lf 10268876947)) (lf 62126769446959) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 1946378261) (lf 3359091) (lf 1946378261) (lf 1946378261)) (lf 34638710399003) (lf 136904298930389) (lf 61030076833839)) (node (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (lf 11806208975238779502624) (lf 53332690051153) (lf 25233924152)) (node (lf 58827831877675) (lf 117661570228418) (lf 13208364209916567371846) (lf 3178761))) (node (node (node (lf 118207768879251) (lf 3424597) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607917) (lf 123159329751244) (lf 62129722712165)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 14899962010) (lf 1080995317645164718)) (node (node (lf 125905692565667) (lf 138551351017536) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545776) (lf 1153045214564909264) (lf 1121531562716496056)) (node (lf 1053937981860438178) (lf 12175328513094859710530) (lf 135805189808295) (lf 3178773))))) (node (node (node (node (node (lf 141841429446674) (lf 3227927) (lf 141841429446674) (lf 141841429446674)) (lf 3288703019) (lf 120410282221763) (lf 9076870068535266164902)) (node (node (lf 117658348617879) (lf 3424599) (lf 117658348617879) (lf 117658348617879)) (lf 1080969475564863656) (lf 6107603027) (lf 59930565189709)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 68725987057755) (lf 62129856946225)) (node (node (lf 15369347237) (lf 126458065109076) (lf 15369347237) (lf 15369347237)) (lf 4765294659) (lf 1153045214162190496) (lf 208915598770236))) (node (node (node (lf 13691617436) (lf 3457321) (lf 13691617436) (lf 13691617436)) (lf 12684992677) (lf 6241787981) (lf 8121032805)) (node (node (lf 119309428007061) (lf 3514795) (lf 119309428007061) (lf 119309428007061)) (lf 12685090965) (lf 14497259668) (lf 132507057873069)) (node (node (lf 53328528793625) (lf 105564391079976) (lf 53328528793625) (lf 53328528793625)) (lf 16980123837) (lf 53332690034775) (lf 141303419347153)) (node (node (lf 26940786663461) (lf 128657491050586) (lf 26940786663461) (lf 26940786663461)) (lf 5704884293) (lf 15504007331) (lf 141304224751841))) (node (node (node (lf 10403094675) (lf 3408193) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 6375989323) (lf 136905372803241)) (node (node (lf 120409073885339) (lf 3195245) (lf 120409073885339) (lf 120409073885339)) (lf 16711688377) (lf 1108007568621101254) (lf 9298240007368015970476)) (node (node (lf 1008894837821505688) (lf 1835104) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 105565935583390) (lf 123710025195679) (lf 2023651)) (node (node (lf 128104984289445) (lf 131956831289446) (lf 128104984289445) (lf 128104984289445)) (lf 6912794691) (lf 130307766132933) (lf 3195139))) (node (node (node (lf 10537345173) (lf 3539273) (lf 10537345173) (lf 10537345173)) (lf 11215908654132681343016) (lf 1712209) (lf 131407546245291)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 11584834534455803985946) (lf 1008925627905638552) (lf 110620845065368920025317422)) (node (node (lf 15235113123) (lf 136351925076026) (lf 15235113123) (lf 15235113123)) (lf 141300197744825) (lf 1585320401457250336) (lf 141303956299961)) (node (lf 96218878664867) (lf 7047094343) (lf 128108608643271) (lf 3244301)))) (node (node (node (node (lf 13020446866) (lf 3490073) (lf 13020446866) (lf 13020446866)) (lf 4094042157) (lf 129206509461699) (lf 66527500755045)) (node (node (lf 18143619768329) (lf 3440987) (lf 18143619768329) (lf 18143619768329)) (lf 1532083) (lf 5839151171) (lf 68727060930661)) (node (node (lf 10805829787) (lf 105563317338136) (lf 10805829787) (lf 10805829787)) (lf 11658630518499585654812) (lf 68725718605901) (lf 13577312605488242360368)) (node (node (lf 56628003282983) (lf 138552693194836) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 6778806339) (lf 17181941996))) (node (node (node (lf 1695903) (lf 3309867) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 7315628109) (lf 66528037642281)) (node (node (lf 7969822186296669536392) (lf 3457381) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442500244) (lf 1761367) (lf 139104127639757)) (node (node (lf 53330676293657) (lf 123156577386536) (lf 53330676293657) (lf 53330676293657)) (lf 16980091037) (lf 53332690001951) (lf 141303419314353)) (node (node (lf 89464347826474012186542088) (lf 125359358771296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11953940565911115702338) (lf 1876069) (lf 141304224555201))) (node (node (node (lf 12013756563) (lf 3522881) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 7449862223) (lf 1117024664621465768)) (node (node (lf 120409073868947) (lf 3309935) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 1108007568553853078) (lf 62129856929895)) (node (node (lf 2885984291) (lf 1966192) (lf 2885984291) (lf 2885984291)) (lf 35738356260921) (lf 122610245099679) (lf 16712130791)) (node (node (lf 6789194545579406164104) (lf 136355146301546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883331) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 954848893111279762) (lf 3178833) (lf 954848893111279762) (lf 954848893111279762)) (lf 97318524526761) (lf 7583965261) (lf 129207851638955)) (node (node (lf 10805813403) (lf 3473785) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 1794139) (lf 132507192058063)) (node (node (lf 55528357437477) (lf 119859653066816) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171361) (lf 123710025179297) (lf 141303956185305)) (node (lf 129204227498147) (lf 1477237857751449608) (lf 135805324288199) (lf 3162383)))) (node (node (node (node (lf 1376393) (lf 3277089) (lf 1376393) (lf 1376393)) (lf 7315365933) (lf 1053955576194228418) (lf 7584161895)) (node (node (lf 10330428900450345582600) (lf 3277149) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12550824083) (lf 51132995625029) (lf 68727060930605)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 139101174472891) (lf 53332555767837) (lf 141303419363561)) (node (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 15235326147) (lf 6913024035) (lf 7449862207))) (node (node (node (lf 1543675923) (lf 3178809) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 14027432133) (lf 136904835916005)) (node (node (lf 50031738740763) (lf 3424615) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 1540282755446259734) (lf 132507057823917)) (node (node (lf 106113677910173) (lf 131952670539816) (lf 106113677910173) (lf 106113677910173)) (lf 4362592303) (lf 52232909938719) (lf 8892402629997261095088)) (node (node (lf 101716168335525) (lf 136354475212896) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 13134568226422340206628) (lf 141303419248833))) (node (node (node (lf 46731190542357) (lf 3162439) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 16040730831) (lf 61030211084331)) (node (node (lf 981886983952621714) (lf 3457393) (lf 981886983952621714) (lf 981886983952621714)) (lf 1116998273120665752) (lf 136904298930391) (lf 7584211023)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 35738221944865) (lf 1008928926440472734) (lf 2039929)) (node (node (lf 8560118009301034123400) (lf 138555109113976) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486173379) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 1252017190694215698) (lf 3277139) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 132504104607919) (lf 132505178595533) (lf 1062978719843958954)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 855787295844221098) (lf 12765561280206010400794) (lf 1080995317913796814)) (node (node (lf 11342749859) (lf 128655746220096) (lf 11342749859) (lf 11342749859)) (lf 141300197695649) (lf 141302345441489) (lf 1153058410315186392)) (node (lf 129205167055019) (lf 58829979639883) (lf 127008828350631) (lf 3293455)))) (node (node (node (node (lf 147339658756124) (lf 3211559) (lf 147339658756124) (lf 147339658756124)) (lf 15906218155) (lf 5167996997) (lf 7047274537)) (node (node (lf 88520954912905) (lf 3408225) (lf 88520954912905) (lf 88520954912905)) (lf 12685041829) (lf 1531270608053633044) (lf 110016824881924623630434348)) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 68725718556701) (lf 132507191877809)) (node (node (lf 126455112851618) (lf 138552827412566) (lf 126455112851618) (lf 126455112851618)) (lf 1613893) (lf 15369789635) (lf 7382745150))) (node (node (node (lf 5570224147) (lf 3178813) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 1695823) (lf 136904835915945)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 66524279021593) (lf 119311441649815) (lf 139104127590573)) (node (node (lf 123705863938201) (lf 1572928) (lf 123705863938201) (lf 123705863938201)) (lf 11732417495893935505438) (lf 6376054815) (lf 811091)) (node (node (lf 128104984289447) (lf 131956697071716) (lf 128104984289447) (lf 128104984289447)) (lf 1026937276964839618) (lf 128108474425541) (lf 1157563658807279808))) (node (node (node (lf 117108257235091) (lf 3408201) (lf 117108257235091) (lf 117108257235091)) (lf 35737416605737) (lf 14966972615) (lf 13355938164705535279146)) (node (node (lf 4093878299) (lf 3391859) (lf 4093878299) (lf 4093878299)) (lf 34638576115755) (lf 123709622493337) (lf 7449960527)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (lf 11806208975238511067168) (lf 53332690051105) (lf 206716307046456)) (node (lf 58827831894059) (lf 126457663250626) (lf 13208364209916567371814) (lf 3211529))) (node (node (node (lf 118208171548823) (lf 3473749) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607913) (lf 131955422773452) (lf 68727060930667)) (node (node (lf 2214846491) (lf 3441021) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 122060489179290) (lf 1076488969238724782)) (node (node (lf 15369281699) (lf 117661971955796) (lf 15369281699) (lf 15369281699)) (lf 9445602264933595545760) (lf 1013431976446263456) (lf 1153058409375531192)) (node (lf 1053944579064430763) (lf 12175328519692063703115) (lf 9076870068535266394310) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f3614782f8979701ac0594bc993ea1d6a5e3c5650f122f16543889e97871b3c5e0c5930bb92efe03282b2977b0d442b24bbb80d60b5a5d5cbab0e992ee658d8670976f19ec2da4ac98c5a2ecc5648758976b04bc2b24bb388e6158a45bc8ed116d2ec6554838094ef29dc24e4baf8b4619c25d6c3350f392eae004800b0b592ea624283cd14270eac2588a1309352b2656488ea974f0c043c44b0996122e5a5d2c26503612e8e58388e6974309943864b9f8756126a5cec48509352e6e3138b19148d2e661658778972f121424e4b95963216da3f1c01f07f621a43f14b938da22e4619a879a971f1b443cc4b8d882e13ea427c33514fd1f663ec884e97171b445c34b898d9a2e1e2968798970b16d45c1cb6713e727cc4564b8188e61c2a5bfc4730e212df6307875896f7182c3ac4b79875216d25bbc3a3078a0fb25bac48f0f852dce29284fa96e314543c24b6f8f561e525b6c39f09552dae33d87928d0f163434383ad0b692da631d87a50ef12d9e342878696cb0c041564b638b1a19f431085b48f8f23dc3e34b6188e61b443854b5f825a2826504802a96bb198c32e842307f51f6e45987db11ce1d625adc6db0bbd2d663f1801e96af0ccc3cd4b55968a1e224fac9f511d52d4e3138b51875616d25a7c3ab163216d25a6c23b03c51f1653685b48f871f143e14b4b879a12c25a4c9f510f92d1e4818a7109392d1647f87d38fa623ac3ae4b438f0a1f463e888fa96830eac59fc5b513ea22b2467c3ab0b6a22bc24d46e780561b9c3fb8899119d21a647a8868877f0e5421983be96571eb45954b3d809a020a539c32b14e52cee21c84370b9d2ce6378819b0c012cde35e878e966b05042c04b1187b62c42599c5ff16631814378819c964b2c94318862312612cbe378873a964b2c944df4b298f1e1af435f8b28965b166c2e94b2b8f1e1aec35c8b29804e0cac3c84b278022025a592c62b126d2c8e308862b12652c8619382ae963f15242be4b1d8a4a2c6a517c6f1145d2c6e36687989633287c3ac4b1784f207623e8c7d111d21d6258acab30eb12c4e46c886296231bbc2ff488194d223a23ebc8810eb61f5c4784b0f859a1dea586c2cd0ef1220e3ed888309612c2e19a8aaa910f23b44434b09942612c2583c90711052c1613281b2960729244544b0180560cfc3fa88cd10852bfe0c286430ba12bf62c9861515f70f342ee4af98b3a1d3257bc1850c86167435085d09587110c5614af585862a9253dc2c314f52bce14783110559226e161827f06f51fe644d87cf80561f3c3fc4af188e6159a577c52d159d2bb6459890710b92b2e56584a090f721ec47e889e95d70e4c1ef4ae9819e0bfa573c6b5004d2b96193879095c71b8c3cc482591da2092570ca6d148d2b7e29887a095731ae455c4add93e621f256dc6d315b3162c2ee4ad78b16178256ac58b0da618342ef4ad38dca1e6a568c529159f1b4c3cc4acd849e00ca565c87d0ad22b263e988a0958f18ec3bb4ac58a62159c561c4450f312b06163877a957f186c3af4abd8a86132a55dc85f115723f44554ab98d76009a55bc8f1101f229c4074ab58ea228ea2f2c6db0bc92ace3e988ea956323ac4768848955f04841a44aad8f3a113c3cd47f1805602ec3f8881191ee2042555c52d0f392aa6199879c954f1b5c3cc4aa584fe0e0a551c31d05f12a8629a879c953f1b643cd4a9d876e009a413c3050f111f563ea882695371534208850295330ec42524a978d7e009a54ac63f15270b443bc4a918dc62a3e2988798951b14943cc4a8b8f122a264748a8791fa23ea542c7d111f61e22541c4d30ef92a0616387788e071c0c3c24a7f8a521e7253ec5250f3929ee13f838494f3135c5254a7790f61f4453ac8e90eb929ce194802694e31f5c4404a6f8f521dea536c49f115f22bc46c887e94d7217c534c8fd10f5299e165877c94cb164c36d85dc94c71b4c3cd4a618bba297e52488e694bb287c3af4a5b91d623b446a4a598796177252bc86311b223ba410c8e5104120ee3ed883a94ab12c42268798905321944144a538c6e1dda432c7d710c92946366879a949f0b1c3d9877890b7239442d4a4d8b261d12525c7b10eed292648388b2948f0eac2dc4a458b1616da521c3b7094629061598a3f864a28f619180269477134c2654a398ba6174421d86b7004d28de2e985d108760ee251ac1f90cf128ce2c6867d0cb928c60cb863f0c0928be3778032945b1ba433c4a2b8e9e1d32514c58d0d0a196a45ec9071179289e2c68662944b10d410f8026944710d42804a21886a1e3a50fc8ab11fa23a245cc8d9117127e64fc8006943b0be450dc12109f9286606784fc942f1f544574a139426220a50ac5a30e99284e3ed887894230a54507c297001d283633986790456282e21a802694131fc43f2c01f0f931f243f24a0783320952502c6cf0bbd1f0e3e18006940716a420986769403001c00f87c311ea1f8a4ffc6b10d5e009a4fec28f06220be24fdc40d073927e601587c711ee1fc24fbc7f1005527d63c289f38fa623fa4f8c397072a19c24f7c6150eb527b6310875a93d705dc15849e9929e252c4f3c6150eb127960c285d293bb27740c289e3927e278615d892293bf261c30a898a93bb0adc15649db93b627044e4860d13a5276e4ed89bb0c2a26fa4edc60f0c42271a4ecc0f1004d) (ReplayFast.packedGroup 6 0x64e0d981b1029a064a44cc265113134764a28d1b8a52251a68cc4731399345e43d849a9107220c4734d15914a158a689c39f02d62cb244ec89d176534464ea8acf1395343e169877e9a1b11841ee4d0b8ca632fa684c59b0c6e1d3c2ff4d07876a0e72682c48d1289340e2cd85ce9a03114c23e4cff867a0cec5044cfd866633ee673879c99d733ac05c4cf98f1e1e4467bc32b13fd33d621d878e99e704c43e6881699e314142438a69173d33be2898ced875a126a675c81113ed33a64fb87ff00b1339e67289a10a6a264a672c5290a5a2642671c1eb0ce93386007839b0999337e182835899bb07e4573446b88e211ac5044cdb80da0c941574cd992460afc4854cd7929a1a144a44cd5857e00440d94cd3822a051a668c6c3004e0edc2ea4ccf849a09440b44ccd83f232243394ccb991219c2664c03108b6331e33c88a703f5331622f845b0739330e08f808696b7164c5ad4cc1927a312c3ce4cbf929e2e3c4a64cbd8d9e196a65dc11b01a132e661586850b6932de2c685b491db23b44e68685137d32d623186fd196700b42ab4cb18b56154e148874c8aa3154c017855099531c5c3908670986716a43a64a318b4a17fa483c6250c5e270247ec2910e9a057415648f7855e0ad4148818891eb248c15c890a91db19fc34789bc91cb0a0c11288e3843219ca470c3950762237246cc0090526236246ec671114e1b2a46cc065119b0ac415782270311231e209839c914f19c410f8678913304bc15c8360912b05bc52248918e9e28c2422c2411951007e422801e8057226401547e9919a1fa23e6c8cd0f99001e46680068f9723943e5481d91ca2072403c8e5100d200647288008fc323943f0488d91ee231a445c8f7112921ae47b886a905b23dc416481b91ee206a3ffc8f70ffd1fb647a87ec905723d4415474591da1d1243bc8fd1865010e47e804290eb23f4446483d91fa20f23fbc9070fed2146483888a8ff7229c448439191b20e423a2c8e10e891fde46e87448feb238c3a2449390ee124a3f6c87509250e46428839080871fec021402b8fee00aa3f4c7f50055007e3f6801e8fcf1f9c00f47cd8fd2007a003c7cd000d1f2e3e58006946b16ac51a4adb8c1a2b6a581c58b1605233e30888ce9757013c5d54c8f8b3a323a57ec6cf15f917962c985e4952719145494aa3851e2a8a59cc5a7167128b62d18a2c9463169c51843478ea20d1a657c2c715e531861618c60984f10cc6134cad8c8a1df2655c177030207f2654c2190509329e368879a994b104427d4ca3802a075c0ec8157034529362c1857d028613a246fc8fd11be2932650c3170f21327e23184550e75327639a84570e79326e3138b14993310442d186f30ce1230e46c88c291f723ec3ae4c9783160f0c3024b118ea62c4264ac66b0a01324e3a9874c917f23f445f4c9181de0dfa54ac74f1529323e35586710866173a47dc8fb11d1323608d82f8991712344bf4c898d4a1a9c0134c8783e20bda3f7c7ef0055321620286709783087c0fe43af879a2f021c3c3ef07e20e1c1d74c838a661e72640c15905ed1fae00f88990fd531fe29a848d096131f639f85b498f719fc3c34c798a0e260263bc73508721cea63ac75109b61dea639c5190f0931c62c589848f8f1f1c0034c6f8a4a133a636c2670f93007c3e4883290a723dc4294c6b8cfa2622634cb1b0c01319e283878491f723f447d878698cb07e417b4c638ea21df2630c18515e5317e188837e98bb043c077814698b7191c3bc4c5986021e1a5e8c68f18a522ce5e888b298af103c1ce4c55891a2602629c70d0f0e2a1c4694c518c36261a573c2ff05ee03cc50646c38d6e2b9a360c6c1004a1b0a627c26700561fbc418485791ea215a626c79b18970cd449f4c49804600843624c478f22311627e84fb045628ee0798a21004d0d1e08e812114750d161a3802d0689310e30d83cd0eb22e8c25b4c1191fe228428d8c110f11310629f879c987f0f7422984610e6d30f623986cf0c2e19fc3854c3b85620ab407c806e9873258c1828976986f10e423e48cf8b16233a61ac647173130ce46f87449863121c5cf4c2f89a6129a616c11d099d30ae2c5858d138930a607985008fdf23d43f74c27872a105a581c5dd160616d2612c49b115e16e2535c60d07560fac535849a98471b6c5c34c218d0a1e1260fc2650e21306e3478c1a983b2b7424d487d91da21f217ac2f50e99306e1d58c199692126a456c8ed1159305e3d98ac0982b19bc2814adb8d1e2b6c5e9878490c323b44304c13968a1e12608c0e50ac9303e03282ae981b0ccc1c04c0b8cde0bfa604c04f01a1301e3a9800b07b2020c2674c0587561282601c2cf06f52fce47e8bf298032d5c1bd4bff825e15a25fec3cd111312c42ee88b911112b1e3a78ac691d71a3c3c288ff11da23ac5fdc6210eb12fe60cb860090c7236443183ec97ef0a3c57c4bf58c6e18025f9c8fb0f09235e46c88d697e314d45c74bef879a2fb623983ea97d71d645f4c88109352f9e149874c97cb166c0c286390ba52f8e31c85ce8fe71fcc0154a6194c21d625f0c62d0fa22f5a5efc6350b9d2f761f3856297b71b3439c4bd98db61e62452c8a711492f5e33f878493bb0adc1bd89dc9407104c50182f50a052276583889c97ab27b434789f497a7292447c4bd1920e23425e7c6fd0ce1)) (q (ReplayFast.packedGroup 6 0x3ac636f87ee9d5f10ac3c24ead807202e225acba309693aae2ce85d49d5314a43ce84f5066602d417c4ea78a3a1e12717c4e31c5d3a961c483fa9d471f34420830e9d431fdc4734e9f860223ea74ec31105ed320e19e8c8295bf1b5c56f4e9b884a109c5ce4e999d2e0d6c07380e3172d3a5e07680e9172d3a564fb8e938dae2a3a553c53d154d3a460cc827304a93a3e2938bb29d1b1ebc3c84e8b8fa21e1a744c1f70ce53a1e2928cc09d0b09fc0ec4e8389ae2b063da8ac0903334c440c81709d03163c2c887c2850b07540ec8243050939fe3698c529cfb1cfc24f4e7b91ae2dfa73cc5830ede15fa73bc3cd178539d6242889d169539ce1ee86089ce31784737c0751a4539b608c85029cd71fdc47c4e69851e3302733c593111139963798cc69cc7116c2804e618a5a33023c5c69b06161e2a72fc4d1094d397635686ab004d396e03582ae9cb3008c01086c895db2bb41f74e57879e0f444fc4e55865a0cbc0134e53818e1402728c6cd0e69393e17c821d05fd08de3858a5b0eb5078e11b815303c539365e682fd04962f02725c1850ba1392645588d29c8f0c3409583609c8b04540a24e019c0216d269cc18515b71ab435582ad056203e40134ac38b4634e2459c69b0f0d0f96347858b0c1a1b4c3cd8799021a22cc1f285dd16062b6c45a88b7085622ac54388d5148a1e1c38580ed04262d6456187ee87cb1b4c3cc83e50da618342c5868f11aa234c4568a87148a16d43c287870f36084c1d480ed1166390e3f28e369c83134425243e58da618342c5868f0e161c3423783e50b6a285c480879b0f0a1e1c4598e3701da083c3f248b38da61834347823d04662b54459870c9c7f0b145794e3d822e020a71dc5a51c73169c0074e37889638d608689f6947b336c51e4a058b262812719c5c90b9610f2663c74b198d38c6314875a9c5f050c0594e2d8a722b8a715c6e90c0138a623c8b1e9c4f133422f8aea9c4b0edc5ef4e238a721e62710c5351329387e23d85869c3b121c27a4e1b88f6009a104c27d0e7107960a7820903c9386631089309c2f12142598ba30eb93856347870a9c27143c2888cfe9c2323e442884f29c1f114423f4e0d866a298a3fcc393077515063fc854094a71d3c5294e0b8db61e6a704c39908b20f726fcc8b7110e37e2703c799171e1b4c4e24e058a9615240194e0385b61e6a700ca170fe937fe1d589489bfb0cec54f4a978d7a2a5a6fdc14309be1602118c0f50b0d06be0d981af046209aa6fcc3cd1bef177439f84b09beb1d3c31d877c9be737a46f78b591be3146434a87849bdf146c6f6c3090f11049e2398bb308da159c28d81269bd72284608846d16b137a618386970f0d2f165e28784836306c40d7820d04d5379e34687869bcb0ae4097835e9bc71a4c3864de18b2e06342ef4ddf894a37761ca8ddb88660eea6a9c7471aa5372e6e583ea9bb30e7c6e7c48709350f161e28dce9baf014c2554dd589aa129a6d4cda90265374e1dc85d49ba314544a04dcf891e12c26e6c2610d2e1c326e5cb0710b937263a7894a9b8f240c4528bb298c7134c31b8c629b8b136c6314dc3890a12c26e0c0111a8e0fbc1d083d29b7f14a46604127824e28226dec03905d536ee29284fc9b73116420b4dab9b5613ea6dbc6a10b9d36d62428b4a9b6711bc340870a9b6316ac3a64daf80220fb26d6c62d0eb136ae08d8500826304c46d4c7e9102d369e2b384270ac9364e31980111b2536961f986709b4727fc3c94da180060f4a6cfc3a70935367635487929b37144c4fb4d998d5217526cbc4ed0995365619e833b13ed0f2623483c907dd364e561844d07dd364634d88949b1f0cd46c54d8d8f3a0cec19e87890f0a158c6b083070852282205dc2e305ce0a3405d4cd58c6633526c5c305025e0d6a63cc51518f1362608581030129361e29087cd112d361648188a50ac901de25b84b1007e01da6c1c9f30f0d360601b8491096535f63f28d7d13ed35fe0f7802688db14642364d7d8a623584561851919e733cc2b342e982a60ba26bdc43108f935e61da84a49aef204c05d4493800200142494a558a7a29526bac53d15c535862988d609a7f1e3c3c88d3f188935ce02b80969ae3327423e4d6f90d627da6b6c5910b1e1f1a6b5c9b10db626ca6b4c48909161f1a6b3c59d0ba135960af81fa9ac70eac315849b0e7e291a1c6c38d10ed358656185629abf0eac2de4d5d8da625d26adc977171e25e26acc9bf0da226f26abc9770da225e263ac2d318e9096e386870b04b611aa6aac5ab1aa707bc3394d51890a12ca6a7c1150701353600881b09a97197421186629a87166c3508d429a93167435685d49a8f00441f84d458b36350e31a85d088e31a44238870a9a7f0cac5398a210876140469f84aa8fe3037411d87f0988b1e44622878e9a7b2eb44b54c478f221e3c1158c471a7a1aa435e802701e603e428084ab1a83116c6134d3d8f221e3c1158c471a7a03e40138a210a0234fe0238cba9a7b08ac255843b0776009c1ca8c289a7714246764d398dd217fa69bc6e10f3534d64d886d31369144e28b85130fc934ce3698c4c9a63122424587c29a5f144c2364b9f890e14145cf4d2d8d3e007c4654d2b867a1e72694c4d30ea21dda693c4d3094934961f285629a47063c0c689f888db11b42b14d21967611f268fc26506b1) (q (ReplayFast.packedGroup 6 0x13cc11f84490dcd40be1e6902d8c222c0a815c5270ac540a62428e6b9cd61e12813c9650d1e257a812c04b01a12fb631183ab17d931e663c89830a162682811c3bf09f5372e242860d079a0eac2398dcb1695408659f89c69f0309440194b418c222d027b9c6111f0133861a68e60997316a47b946f98ca632e2303c74719c1180e30386028def1bdc01886f89683162c5a04e498c46392259fc623167d3dce2008f728fb7186c3ed48e1872e23827b2c58d1ec9389635a8e249993118c6644d918c2636427e5c6171ced3d3e2c68f4e9e7b1bc479e4f618b563d82683c59f1a0d35961248d649efb11647e545c18b823df278ac1591e2938f60258e3c95172a2c3b0501f801205fc61d501d80a6128280dc2950e992d7e0948b5ea0331ea43c750179bde33fa80ac7890aca085c7688f38a02714a428385629b3729a45ce46d58daa366a808c00b01a1403e3208a4e96c318c45b0500d8fca38d2805c515182540261da84aaa00f1494554500580d6400e16482b0a00301ac2754fff830a3ff616182ac9ff705840ce4ff98c6e1d3c3be4f818b163e027fbc15903113fd618e87929fe712847f8c05305693fbe0fc867298fb01ac159436194d222ac63e423386b60d84119826898fb31f424d4fed90ea13ca59fc3ab0a2a2cfa7f5c591029a16da7cfc6210b1a3e7a7f4c6e50f3608f47ea48b3860e22ca7f3c8ab0b693f963158011057204bc13284730ace2284451882510c2235c0d98d470b662dfa5e2cbc50ac93f8e2708df497e714b4242851517e612c27f0c3ad17d53f7e108821706c13f7621784290ad13f6e10782689fb314cc7ebc3390f393f562c585de9fa71a142c68b670b6e3f46180816b05593f3e0ab81889c630aec7184fcd8d262d627e5c39907bd3f26351878e9f8f039c1ad4fc589be2f2a7e1c5110a1e1f92470c3b511c1316633d8c589f831e747dfc10b09652fce5f988848e0729a443e88e911fe1e6438187589f7b12145f54f21861a147c3c44d9f8a3a367a12ec25d1e413eee34b82630e193ee631b87789f6f0f34247885c9f6b0ccc5284fb386161a5c47d4fb18d2e1e1c107870c9f5f2c1c52a4fad82fe0aca569c33715a52c16318801105722c1256ecadd1d893e3e7c788e89f570c143c34fa980de0aca7d3c30b06b13e96221844f0e153e8e20984fa9f4318bc5d04f9f8cfa2e521cdc39b07bd3e76108835895fb1d6450f85b88fb71f6c57e4f9b819e0bf27ccc6850b6d3e5e34c87849f2b143c3c24f938346073a4fac51513e93e4627986550f312cfe3478b3e983319fc60c4f8f950e3e3628587849f1712145fe4f89908e0d6a2aac55509953d3e3118f4e9f0f033c2804f85987a14547c1c8d3150e2f5a724c47307561c2c72485b49f0314545a04f7f872e0eea7bec3971e3d30961d5850b18493dee33d87368c0f1d1c3034f79816202cc02280889eef01ac2534f758056208e41181909ee71aac1d9867108c20e727b8c28f1edf24fc7b6c30512793dae13f87349e5718e47954f69863a3d9e14782f69ecb19f432d4ddb93e2376a7b1c00b00dd3d860fc86769eb30ac415680f91eb13d7e14782ad1ebb0c6418d80269eb70a442d082b1055a17442e980f908763d6611580269eaf18b44e34f5583ee0bdc1298672953f08cc54f4f538c7e299a738c7850f121a541848b58891f29245838df7096212dc371873f091e12447384df794922c1c6fb4f5184a60d2c01786fa9e9f19f45a84f4d8b4217527a4c59d0b463d244a44f4b8a9e032c27e4f4987ca252a7a3c28f1cb51f2e43a84f31c3a1e7422481070072037411f87e90fe627dc40987cb1ada02e414588769e8b1e443c7832115713d0e4ff832f0f213d0625585cd05653cfe1e183cd128613442634f3d8c7a3cee0cc860096f31a645bc4f3988da158c2b2846901ca2822741c7511d053cde2cf85a1001d3cd65a287891d73157c75c4f3385223cc6149800e9e5f1e6c5568ed1046a27da796c2930b461d24148800f051e331c21a8395073217fc304819d17ca3cae31e86ca9e53007c465869c9e4f019403680d29cc7398c27e4f25825a3c8e28b85649e43098c5044f1f88760eea78ec3bb09553a8675087589e371ea467c4f198866105278bc0f301a13c5610d81fa9e27185458a4f1187562faa787c5350f3138d62218e349e1b0abc15982cb031139ee73d884a9e171d4c3044f09828a160a781c5a30dd2180a44aca45112a3c0a783c0750a7e12ca782c7af19f13c0e0b68a009103220424f4f018c8e1dfa77fc64714953bf62d186f51d113bee0088d471d9a0fb277cc69b1def0c2c3c347158e2a160a77ac3cd091a149c2584ef38a9e132a778c48d0a6a2d2a777c0750a6e3542776c613079a0eac6d74edf80223b7a775c5110f113ba629d879c9dcf339c3cc4ee58a162faa771c37f06f61cbc3dc4ee188f21cca76fc3c707d93b7619c8a089db7123429384b29db314545ce4ed78f521de276ac4fb1da7118c3384ed1820604143ce4847950e211a767c13b0afd36662ce8d989d9b110423a4e9f9d3e0aca765c3a1140139f61d58e7d16a53b2618e82b29d8f142c3c44ac78f4a2b1a762c4870a161272761c7b1158d3b0613284730e1d3afe10683589d7b13542544ebb84a60d2275cc75d15620d6a75bc0b30222022275ac63f0ef93ace3ce8aad0a81) (ReplayFast.packedGroup 6 0x45ce018834a910322043ac45df8b26177a8b8c485128545be4c58485133545b64c48593130d45ae5398792a2d325642428956a28b034401183b8a2731d644e75135a272261288fc031052a447c73182f3226a16842e586430c6a45128b3d00709f545964de89951376458e1e68a64a26b401c89a516186ce0d9439c515f858a396a8aec9bd0db626ea4e4c759139145664e78bd91391453614087bd0e71447e14a8031223e398c1799151229a16842e586452289453614a911f22a2398c1768793073e44d4292854d08b615147b0860b22b245328adc2cb216145368a689d4a2b3381c819514985960ab2819c8ed138e27344df899b229240ca89ac00d226a13ea8abc99f0a5a26e289ed13d132945564d8852d132d454e4cd852d136945462d38a2aa29f26c44cb8b8b138945364cf89b915de272a8a5c99b1ccf271c4e691490db6399a8a4c3cd138d451e4de8bd9137530ae61589bd0b2626ea8a2c1a102d144fe4e8913197b2272a88fc295005e44c42d085cb227e398c1db82f305da031c3a68169004e17c488f822d04f2193a89fd007227d30664e989cf131a30644db513f801a13ec20183b8a2630034898913588060eea898ce6305da1e4c179829506660e7c7b084fb0a9a151430586490ca2169c0cb816902d644d4898913f13ad44c689a914511da44c42de89bd171626ba8a2ca1711de1d6465389cea2871e4c3c783170f8145061f289b0a27f27447cf89c2a27b14b44d7513b8eaa1d3289cc515135d44de15682b3059201ba89ac9cd137e274c899c58d15f944c64ce899513362d8c4cc4c198a2a306261ec94f129a252c61e8946a25f14544b8512d886e0ee2895c753099944a62138d86a24f2a3427d51258a9e00ca891c0270816332a890c28f0ce61a94644904f9eba413a88fc24f0691447608b804b0111446e4e5850b1349412e3db904aa2330a5c17f5117830a0b0c15a46dd831e1b742ef4e1f8f6e387a88ac27f0c7a075a764c28f1d91444e7318c270a0144463c8878f0d522a5c07980f91cc6140461384aaa21f1ce439982410432190c140510d8e8e332c6448ddaa2172e7424d848713212ef60138a3f177940de0bb9036a213190c83c5107851a1fda882c4c71285440e799874ca2031d2c15850e38b36065c87150ff8b3617fc30486390339020604084cea1fb166c31c90fb82f228da87cc293052243927a5c3db07b200cc7a58e3b0aa6003a87bc4d51eed43d60c082b4a1e71824301859b0ca143c603e84cea1db43b485a50ef8b3618e43004d1f8576347a876c39f0756250475ec06b1d7943ae127819ca1d343942ff4c1d87563072873c273039d2f060b38bc0a1cb0f6400750e38c721812870c3d90c11437e12287389ae704ac6b950dd8dea1bcc01950db8e761ccc1128280a1b320743f350d78826378a86ac26518a5434e1ed803280f300dc03c50d18c5e24ca766c3ed1d9a0fc2867c027076e129255bc2bf00221d8455b8092a19b3c7c25550cb84420a0a864c45307b9431e26f84a6a18b05fc15850c385620abc4668e33147d43060c38f590ba9416e2a3905aa17f140427d811b0aad3ac63708eb0896b121425a8758977b019c157434f8a5a145485f8789069e1d7447888a5177a2aaa1a7c34f155542fe28a852d11fe240c55988a50eba2aac1a9856489ef142c27b50bd89fa13ec063840b004d42ee3258b0ca1731d4426984c6a16f0c7c64350b5921640ae15e893e9c8b161c722857c9a2f14141d58d17205507fe10e81fe94030bac173828b051a0c241838a00a1672f644cc4de584ca3792858c17705593f0e3c8878f0d723952709c8e9150e37f47e18e13215f1b5c7114e13867a37a470987ef1ce13f0e6fe88e9150e37a43ce8aad0a761fbc4fb8fc31ce142b60fa8032a1572a5c3c950a98dc22822853c72d0b01429617e811901a5428e0a2857ea1430c541898026a13f205c099509d8f26426e190831f004d42663c8878f06422a5a84bc2ad17760aca84ac7ab1e8934363008d0d0c09424e49582bb12d93e7610b8f9c9d7f084c75f509185e6417a847c6eb211b1bb4019508ba11624c430e89baa117183c3148932a11326dc28289aaa10f085c7515085954226b2841c58b0c1e16d27ccc58d1f31420600a81cea0ff1694007507d84520aca83dc43b095541e60c28e4b0ba610ec7ac50778986330a83ac22b04520ad2839cd8f108e3eaa838c067058a23da837c515184141b64ff86728e2b1c4c38a506b929625444f3894ea0d3132c833c045010532360908c8c88d30f2c23483eea0cb1d243a586051462418e128819c9bc719dc338824d03f5098e1318de2a0c319c433a85ab20bf092c0fd4f439e861e3a75ac74f1d693c0616887b31e014176006840f03f9416e2058027018213f2812c11720491c9e2c087270afd41662c58b52a0af03d40a250518242414282ac6350c01414e31383ab07d5225e2c68b670d0a308437085b716f203b410987cd0fca225c4fb85330a761482828c11909f9413e06382fca09b1edc7b5504b82861612756c4f709e6042475650498242160a823c081001d41162288d7aa087121460d504180f6003a81fc13b006540f609d8580a077086414050398ae605046448738a06f065c0ea503589ae131a816c3ab205912e629f879d021612e2819c6db160540c6428879d0f32)))) (q (q (ReplayFast.packedGroup 6 0xbc9298e949dab104476a427183d609c41164ed388223b4a944d15522a645ec3699239066a4a1e4ae852d12b135766ae8978a50b494c8c95283a4c613e407d826f804e07ac137822ca48f1eec27e858301de491a2aecafd0b7e15749428c99250649be8de8dab24dd4a162ae8afd0b7e0344941c3b7147d4956292925e81a346f41dc90610ce219dc93180230012034401786fc9e2f03cc604455d95fa16fc8c2855d1e661d342f48673043a009c0798e959d0e13f24f4d0c705ad15768c28afd0b9616fc2d7860b0c9e0ee47999283034a461418086530e9a1d549408f1700ca0ac425382b7097a13f465280f3045e0cc4102821d0ce61b342ae8c4d12cd15764f488e911de2a1c46b9255128e1e1c3c4842f0a361fac3f2883511921a74660855d0e1e099c79a810d1d293c5e78b8e6324f54a0e8c2927d24fe3ccc3a6927b0eaa019472f5281805e494c2a784fca4ff49f42a3925309f949f6208854509f549ee93d90ad001d49ee3398f8123ad49e638782110e1549de4a7894b129a1f6c4a14c9181e6324293acb4b129549ce062800ea4e3264c28a897ea4df46f4935d2630065436686c8170a49b22040758beaa31346244984afd95fa1924926926aa4db0b5c466526ba39a149457e8cbea4d314544d8526785860ac2068c0d1215a118c27f5225930a48944c75265a4c6102c91e867303d648da931c671049a19da930c5a30dea48f433981eb246e129a92fc79924bb252c369894ea4b719d401881faa4b306540b4525782ea05a292acc4d12d1494e01686fd245d494601686fca49f032c007524d9932168c6ee91cd0ce2140437a811b0065492e0c082aca493084c6c352478f76160c0878144a48b252491dc3e5129d489e1f28978a447488c3ac522593160f944c35141935e45044da51f788ba309a1b8c21d05650dbe15882b3230a0dc41b7858695fb489457e8ddd1b5546760368065147e009c8c8800e95fb4674913839f0c1648ec8fb827f0046009421983bd239a14049198cbb094e002484791a31bc619d42c48d6503f600c42ab84d5002a2bf40b582c3039d2bf657e8950a4871334022c045001d49062539233082248f491b923f83d600ca91ec5ab215a19ca8ced227247647dc011802508660ef48e68501246636ac65d8009211e19d40fd84a7006209d48d1919ca45f0304065922f004d48ee9189226a47325b45c38970a46f009c91ac063001d48ce27d92290a0148c66ee864d0dd22eba917cd55001d48b65d68974a45726644d99213155548a608d9192a44f487c912d1cd0a4a2cac660522391d222ac90d52219636095290dd21b1291487e1cf921d8c1625443ac88e9115625244a9921b929a335c65b521989fe15fc08791a4a42f257c19a897299c326e44be8ce1133d48564b4833512f9484e4b1833512ed484651f915f18ba0e0289cc8ad15661be489c520fa3a21e246108c38a41b1e6c904d2090da61b444e2520b938e266c1d789cca413271c36d89cca40f0b1c15744658a8a1192902c6410775480e12582450459459e1cb83950cee45e44f882f30a0604848b352018bd21d328ffc753098d47f649a8d47123947ee2328032a3f323bc46b8c3ca3ef190c1dd51f5933214b44d951f38ea647c6508874ca1531a2c85451ef9c7a13228e5c28f239547b68bc81f10ce619dc20886fca3d7047401951e9929a19fc4a751e788c61bf28f2c95d170e25628f1c82712d547863a68cb11e612ca63d48b28a3bf263c242899ea2e700bc8b951dd8522003a8edca3f222d47666048502a3af05a400747d78fae2e728eac051001d47464af882712e5472651f82aea1bf094c86f511f8f5231d26edc333223e376c8e491d1076a29f48e9ca19001d474680391cfa37a13ea8e5cf5d0565472680391cca2cf118c0194ddb9bb641448b385bf200e45e46524ab19562347a652cca5006541868de91cb0771376e8e4916720a24734830800b0066118c6ed5061a23e459c8288ddd0a02034401180211efe378a6edcddb20c20eea8e6cddd09f547268b382531bb6472257ecafd129141860129060a39700946f151c984a6338c8305167a23e459c1998a7d238f28648d584faa38b00cc22d8f86a387464c88951c1947e2efe1498bbea36b24d44e28999236a24728dcd16f090a46e28dfc7890a2a262463d898aa363133c26384db1c79459e8d8834b0062459a8dec433072a0ee28ddc22d004d34f669e8956a37319fc4cc51b780c201428dac3cd1b5d46ce4b1867f12c946c60178c271cd946be4bb8e0b12e9013e3a684fd09f6013c8d551ad8f7a1ce432451ab872a003a55dcabb1a8d46a645688b70b6a45928d2d1a509fd469e1e68b02a34b464c25351a38ad615b439c51a187260f728cfc9d10db6272a8ced1990e721dbc3de519b85920aba8ccc43708f9465e3b1874ca32b3c5c3c95193808e45d260cc98d13ae26742428c18a31b012c71e9175016523b64768786a30b008c0128330a23f447c8288033230a46328c8c17b0459463e39c84370775463688f9167984e459a8c5c4bb07b946261328972a30f1efc3bd517f91da45fc4e151858b5645e28c1c295049e46060f98168a2ff274433e89d4a2fb42d43ad4e31925638c44b6517b8f3a1e6c8a986d322a945e6129824b0ce545de3db87389cdb0484736517581e2034288fc02f223e) (q (ReplayFast.packedGroup 6 0x1dd415a4bcfa4c63b545e7404f81a216fc2e586410c6e4a6c1db8f7d250a309c017845b08a2013c85c92a309461dd415852a3894e3ddc03681450afe4a869048c98a53f16fc889874d23261da42535285882211fc8f087490ed21d443b1876b094e3ddc156806d250a0cc472284fd043a32d4339529b81a2172c2df8dd3004646f42e5929b237a47f42e582c724660ac294ec4e31581452e703914aa537008c8c291fd24660aca94cd269130d4a5e938899ea52b275428a89b4a4d349a44e5529385660ab4166806ea3fb14046d58c0897df149494447d18fa21e2257ec9cb133e27545f789b884df1e243c28c390cfe2594413897881a32bf4137878f0f26034431a91fd064e1f028fecafd04de1e3c3c987af252646f48fe52918da2353a8fece8709f503460688afd04de1e4c94991fc865348248934165897a1d32068c0d115fa18d4137878f0f2616fc94887c122d60ca42198de30ce219dc0b29200a5231e4c3c787af25224a4e1db8e54a52346f4338928f8d9a353e626893c81a32bf413785bf1a9e190c06883b71e7f39543c9482395f6178c01585971045353e3c787930b7e193c65484331ca90dbe69185e084df2bf42e585bf0c1609bc6a7836f0c6a4a3c4a8894b1e7e253436d83b721ee1d643cc88ef0a4a22e4027893d14ca31345218a410786419c2644f3f9e7e49ee4a5927b12993cfe4a88755129625343ac88ef1172299436d87990a4a3cfa947cafd06de18d413791fda37a2dcc91f51c397b225328a2ca651299297e36d8a5f15f5423626f8f76939f42344e48759139e26344ce86db0b263e2a846c8e914d21e6483486db1396265c4c38ed9136141a64e8899913663b644c44ee38a4a37563cc879d24261b6c8df436f9a9e09bc57e8ddb06de42348a287b920d20edc51f91c31dc6375488951c3a0d2172c2df864f0ea60edc8e090f7010632fc292804f1486132a52bc75914ae351a8a2d1c31cbd41a62e585bf0c161eec8348639228a2e344a890f722f9451672f806b251d41a6327875321ee0b5c6608525009e0ac42519068a187150c27d508d951a473a707c67f0e192e3647788d7187a254a1b7c36f237647f42e585bf151a0edc8e08b8d1486013e3a48291009d2e3651f91a51c1e2e3422891ab0afe0a441bb82ac8e37109c6a3436fa11a0ee401191bd0b96182c4a8836f0eb223a45438cbf0a4a13fc8c98c090e360aca1b7ca8d0b960ee421b8023237a47f427f9193228a3024004836f21860b14274524780a60aca8fec5cb0c1647f4846c6392119383e2be8e0f234947f694883b725261574743839f248e119c23f8451234a137c8fe8758a52346f41dc8023086e4a442ae529392ce273c4e98c4b194d4a463dd8e870afa160c27f84e9014602a460482b0a51f397c2a184d1251b415c2c05289a4121e62941c91f0cfe247293fc04b001d47f647788d7162647f493f86d10f361c2c33f9214a4ff24dc6a3891ea4f71b6c937c94724cb43cc3cc5261989624f2920c525247f1e6491cc94b246f1b6c4a6522b92d2257428a8956a37f258419a89749a9f09bc6a75061823e41828ddccbf2317251c879c52d1285423693b8950a0c3045c27f4d4f805e309c6d54a8d8a4a32fa38dc30112a646fc4a3455d9982454c91586d1193109be57e85cb0b7e376c137855d076e3b5438d8a8d211a19cc91e906109fa353c76a8557211a19cc92084bd238249ea6a7c7b723152a3638d8afd0b7e157476a826f0b9643cc8cc92368e372bf42df855d1daa0edc13786350b961c5c8cc8d4f0e3648bc27e854f0eaa478238dcdab0d9a1c6c8dd8a8d09f946ee51f91ba9a9f190c31a802d03421c5c6d587bd1a9e1b34336923909fa153c64c52398196003c1488168a46f42343de8d4ea317462c104821d04fa15cc1c0518b83f648dc13b91a3094d43ce76a908d0ce648f483084fd21e6129c9328032a1e715b42b58d4ea0c349cc91f8cd09a9f443c3394c99a4722e448f247178a8e13f4917810f0e2e1c642c1455d95fa09bc2df91bd20c219c433b86eb1b5642b2137cafd0b9616fc2ae826f0c72326493783b724fe353c879874d24c21d4c2f48557247a4a0c27e50f38c72326493f8749251219cc91e803304924a0c93290f309fa462c25352898dea00ca930cc9924fe1d342f4923d250613f4019926104e249942b780fb004d4a0e939802704e200ca940d1c1001d353e57e85bf0b96157413786391932376c93783b724fe4a0c3dc9281005a48bc4728d4f09f94a0e2a384fd245e4a062f491e0a4ff3ccc84b51bba45e030433691baa4a72e4449e4e958a8e13fc087858284df157457e85cb0b7e376c32780d1076e3b541378e9524a61ee4771927f0e9a4a0492a84fca50303bc604527f8eaa375427e84bd094e03d40138cd304f20b3c1be4dd5a326375462e4ee39dc607341c052539daa09bc74a925309fa150c3aa874d2506150c3aa927b9962003a929d19323b53a5676a802d24fe4a0492986fd0f721d5427e86730e9a04540b281fb04f20e02137ce95251a09bc2ab8f330e9a49ec25e8033094e498c0319265004e19b4123822c84df0f7c74a928d09fa464c253928909aa38f4267874924f600cc062826ea5134a24660528da4fa11fc92385430eaa440a941c0490066129c2b79282a51701a486352478f76491c26f857c9d2b) (ReplayFast.packedGroup 6 0x2eee08f805096e724cc36d8934949b3e1c007431f863e1e4a4e7c54700651cbe22f84630c111bde14a85a7139e066c019464ba29e271a143c9cd15de26ca0e6c7b71499059694a898a82c722fc32e40d18db62ff2054c1f905fd013e054804f051e03440b2816309461dd43b48ddd05621d347c3815d001d058e02780a901a20a3c2538065039a02a425380651eee013c06881651bba4734280828702c6003a143c7510a9a0f7c71e84cc82c703441cf804f01523fd40b281631eee376c25391cd0a4a37747b092890c8e01b466983bb004a36ac147860b0aae00c4231828702ce0bdc180894912860ca45c191308653271448e89351f6e46d2143c647051e1d348cb876b231e317c1404163809e02a4068828f09ba129c0328163039b454400741638152034426e84a700ca01b46ed908d009e05941cf8ddd077647346d590c3086e151400780151fea0a3c3058f61006607cc17b830106220aac1538e450f62465c325895322fe058c0e7903304ae48246294165851e16fc2e583b70e9a1dac7af40d1809e3fd405480d109460a1c6ee83bb239a3e1c0128437065207340078dab1fea0a3c2d381650e9a13ac2f485570062119437b817720051bde8a6865088cb0a3c188915e839b0a3c32681cd07c305dc00741cd8c9a14941589267039a2c6c8d643298152034402784a3050e47341dd8437004a37746d58f871fea0a3c1cf860b211a151419483e10c7a48c42328189119a0acc18882d688cb169c37b816b12a2488c4e1913313a10f8623286508653376c054804f01a2128c143828f09a237747c391cd0a8a14946d586490c9a1d543a6800f0066058c0b3827524410a1e2e581ed876e472a068c04f1fea02a46ed839f094e0ca406881ed050e18f4918921c850f02a425383291bb6013c7fa80d103da01948e685251bba003c7b08cbe83db01b414785cb076e18d431c8f5f1eba009c5dd87b905ee2f3410c921081a302a42538065001e013c0548ddb1fea3ddc253806d00ca0ca406881ed086613ec2808c5d002a19346d58437050e0a3c0bb83e11ec21534231872f11360ab40e691ac8e5f182c52f830106220ef64a890b519ae23ea0f6c28f03d90346143828f0b7e172c1db8cd11eba0342143c2870c910ca605484a700ca01b47bb804f1bb60ca41de8b731bba0eec8e68dab086e003c2a28e9500661cbc13b8e4496e7376c02780a9077a129c19480651bba19448e68dab0a8a1196007828f0b4e05dc0cb89ce877b129c19480651eee0ef46ee864d002a47346d58545001e0f861478177006607cc0ca827505ee0a9c0e743bd8c920ca6032806d050f0a3c1db81ed9eba009c068c2f703da003a054cddb009e03441478ff51f0e0ca489683bd077216fc2e58023004a3ea40b283e10c6e18d431c84e509d20a1c50287bb001e0a3c05485830a8a3a52054c0a3015243121f0c04f051e376c0688329077a16fc0b283e109ca1da43a6416582ca13ea1f0c329077a172c0278ddb01a23e1c14783e10eea138c61d43e19bb6013c0688f8706520ef42e585bf225a182c1f08b73001e0a3c86184e91ba6281437b84649ba70acc05382ac94bf275c4e5899f13a21d642c98a5e8def15142b68dd288cb0a3c27f82f102d2062c4a8875911de22e492d894c87c3430c1f08f87051e193c80c800f140a1bdc2328033032a273a194c329077941a628a89889d2b0a3c2d38033033607cc900825497072e0c37c4dd38066273c66782430e7130667f48a08940b03342a384fe8653013c6ed80d11f0e0a3c2df85cb0652190431b8dd3004628149494bd3a4122e1c4a34b739f0e4062502c3011f0e3fd414790190a020bc48eb860b129a252c4a78953140a2f4c63d43298b9616fc0278ddb01a23e1c7fa828f065235141dc8023086e3ea45b98e95073e03442df860b09f614948f98c189a171b444a74c1998321d644748a691a1641a274ac6710bd22be25b9c5cb1a8a1eec2df804f1f0e15f474a85450e9a17c400789cfa30200ca194c5cb0b7e013c6ed80d11f0e3fd4147839f0c160ca432183b90046009421b8fa92276449c4e784fb0a9a2dcc37f8ccf001d2dce3de910f229a1ce4902800e939f2dcc4e75127a2461b34893513b809e0a3c6ed80d10b7e430c89d51d78316475a92dcb5b12953ea614783111c7e3ea2902c24302d10ca60278ddb01a23e1c19490199ec2003a5d5c67124c61bf2068c28f08660efc7ae85cb05ee2f348e580cf13b207b48d5404f81a2013c3c7876f0f263954219929b2031013e02780d120322eac6ee83bb004647f431f929b09461dd48a888cc9757034480c804f240a2eaa659c031196548166ee9205004647f4323925b058e4a6c2518769056223340ae874ca4b700946ee91852536128c3ba88f697574a140689019009e37741dd8023004a4a6c269876909f614046d58cb51976155c004925b17554a6e91984a6a50b034480c84dd094e013c888cddd246540661de804f81a216fc027928522221e4c1db919720321dbc25391c101f20124013800f251e3552942c04f01a2172c2df8dd3237a008c3c791fd232d477649e9209189947069199113184e3c5e0179192809f4a6c1db80d10b96013c16391c1147e4774156404fa536034431b86410b7e013c5e78f16a34b11fc017845523493c5e2e591131b5648cc94f8f17094e))) (q (ReplayFast.packedGroup 6 0x312c95350d58a3e14745ac5007860a435201ec03d12a134e60c2859d1a72175256dc5c915b5348e03382b4971b3e9422588d5116e299201ed007007a4af4305864f171a24f40c28d490b3a17543558d22a09735746264d23a4ba1e6462685251a46476a5c6cb8d23d2254a5c6c95324ee24f43ac920911d22e3454388bf0a861e1c90682db129a412c4a752c3841e390a262c3cb14c900f695e803d0d4216742ea8187200e05fc6f18413098a1d54960cbe7001d13166f1840b0826131295fc06d095521ce06284fc898b009c0078293018a01843a68051098a13f2212c7cf10e60fb41f7842508e904ae0958a08807b401c32192bd0c1600f26a5c30706120b6c6a58cfe9a47276427e48df90d6365201ec9510eb223a447788b9127a248c4a5894d0db629945ad8e0b075e0f2c1e3833d1286348c14688df091600f401f8941156e3af448552bd8b8e013a95dc3011d154ade199917aa38b0a3c7ae8c9505f9401e09491c50d5a401c95b52b9868200ca95bd25f0a4a42f295ac6d3129547168038129238a1b1c21a92b3951a13ea8e2c28f0632087c8e244bd897a12928fac8bf0cb5471617b83332419401e09486a1200e1b0a731ce630065401e92080c709f92d2e5a58f9b890a2502755d1c51431317e1998c5e82533fd40944c5f8f3a455470591f4941f0a5c7cd49c9a4721e6a0becf5d05f104a64e4859d025205f48038ed31756104c27c840b0152283c62f417d809e04a44e48eab0b3a2864959817d21794ace027800f2153104c1ce867108c22eaa4e4c12913922fbc50c8f36939304a45f789c898cb13f427d80c7080e009a4e4cc65215227240bc92a594324a8e27e80c7004e003c20384faa153319402781830ba9412e33f865f1d130fcc27d4c658252193a4e4c04f0ba904a64e481290b3a013c2ea81870a4a167453e833318ca031c18d8bcc977b0b145de49c9825216743fe836f139135ce3668d54939300cc421c0cd09f91ff63768e888a431364825436f88221bac3384129a54a1494321804f0c1642a40949158867f0d0464841298a4a04a41b789cb1266265c80085250eb21e64366879d11e2203c24a84ef0ab615142a3908d094a12ac019891b2346014c15f801104ee3624290809682530a3c29282d9025215142a3836f139624cc4e28987132e2724019848511d223bc47388f1045e3ebc5348a870faa2c1c4078d9f0f321e746a8833302163ac43fe833f0116210c28f8a090d1a1e1c180830b12ea1edc1628cba90872e5c3c480e9006e016219fc9971aa2042c3f488430fe6208448d82bf00220cfc0c98d7304be28221b7c75911de239c45c8b070f321e7457186db133224d41e283cd18860dbc5a550a9a54a013c14790a9094a12ac25e8065254542a630592a50a4a150c16c915902531d6447488f115662a1c45287990f3a405411f86df0db6272c4c389b1182249a45b88d2f0f1215943468a090252421a80ac79d0f3208fc4e889891366145480a8b70a003129480084aa86df042c39f849106dd224e37287ee8e37061c8e5426b8fde20c4135452180220afc4e2875911de2c4c3ea88e9150e25d409590a925663ac4449852108561c6a959c79b0f320cdc1aa853d0fe620840c950a98f121e1410b83510f362ab485452b18dca1772957c3c71a45451647788b922894ab65e682fd049607f2955c39d001d4aa626c8143214d4a9650c804f254a0a3c95152a79c162532952ca190e8e175494fc4fb09fa031c94f52a39e6e1d3294fc18702fe009c203800ea53711e40195285947e08b2935c033019a140a933c9871f7a265a92dc52d12fd48c62398982a447251c910c52d197d487e7ae828f252548763a89034a423104c0075205a3960a3c10d9126a403162c57d51d7819e003a8dac637078146a632083c0a32b09341248f0aa31f027c1bd421993322e3c4cd404f809e0e5410c84faa30313847bb514f89ba429a892cc2b235141a616382aca06715348924fb788c61bea4e7c545139d3b8e6e889469d2b41a44d94ddb851e0c441638cba8433013c1ca83971daa08645464cbb85ee09041be4c9184ee0e0210cd0331bb6013c0058395072e3b5410c8c910c763b8a648c6410f6632441e0802319761402648d29b0eea14046488cba843340cc027839704321da47d44219a066190410c83c1004a013c1ca8dab0a020e5c74a8393229e3edc3a884cd1c7a0a3c8cb8b0e9f6f191c2ab80311f6e0a3c8cb514fa066190402782190c8e00341e08025031232ba10cc04f072a140406383b1004e0e5c8198dab1d2a376c10c914d8ea23ea6147874c8433155c1478f5d232e0bdc10c8fa89d2b013c2a38545006640cc1ca839724c63a52806ca9f041e4032819d033009e0e5427d4b858b1a2e12898c9311a8e2462853d0a70afd40ce0278395001644c481985011b56465289dc277006544ce33e858d0da23922898cff52067013c1ca83971daa14948198cbea24f3d7417b5033809e0e541cb8ed5248218d490f50198f0612827dbc03305023ea622a84630e713b566d58ed524d50a1e4e28287133116fe2df874c9d2b149431d923e85eb0bd433b4c0b8e9613e46054c659636448a5ddc29518c9283e61d84f90152283c17f81f103ee009c07c800f1776471262fcbab09f2283c17c4c5394220be261dc50105e219da054c2950151) (q (ReplayFast.packedGroup 6 0x29947058b9b07561a1c34489f4838323a44558f93075a2a1c53482d903822074837851516e227143c4922f075619b480c481d93624b2c4d941c18ab623a416c84ef0382147c47488ab075a149450c8b9b16a608543f3881d02e2052c95141c1950e1e241808b9b02d60702134cc2b040a09a45d389cb13a2263c4b48b9b07561d6447488ef115622e43438b5b14ca382c40cc23d029a112c72188191b292e9e2778fd50eb223bc45c88e9150e08140c087171d9a2e9c6f78d2c9fab156c10284ef03021d64766cc2b034a23a45d38ecd1f27261c96589889d9b23a44558b530a3e23a445583ad11de22e441e86850f0627144b18b590fce4b447f48a47105620740f2817105160b8a5d3ca8714d230845d3920f13120b0c1d58ff293eb08f40a68e431c6e20666b4924c8fbf1f943ef887100263b32134c0210a4a0a3c18c8181143244da0e0ca69150e30843c28789138a262434c83ab0942014c07482b5210e0adc13440cb8a4a00f430580cb0cf61c843918c8910323e4c4e1898503821d644fa89ae9f7b2a1c5b8481981961a9464486a70e461c8433d92f90a4a00f497781a50c1620647c9c4fd09f635de0788ddd0955206606c8525078207043ac88e9115623bc45c8a8710321c5c3c38785060e34b44d89059130534b629885330a2a146460c89868383160c07784fc81974be40658f930a4a13f427d840b004e030406281c1001d20664c789cb0b162e6c3ac88e911564c0410a88ef117220f453483ab12d2194c38084ef1f7a26e42988533103233bc9268d2c90331d0c2458819029a053c7ea87970dca0bac17187e901be35da7dec98f1396162c5cd82150ca61c04277855b1f4e3ef4013842f01b234b28cec13f004d435e2c5894a838316ac1b781c08e2f23a4543895712ba48ac4b08f730e2e1e227f8c16b1fe13e4e00685a921ad1c5e34c88e914d2255c4ae8961075648bc250866d81d2421a0e0c0330dda48f20bac7b714f5032e02792f90a4a00f4977860b04f619b44e181c1135e44f4298875911d22a1c065895f004a081475e801502ea14648ba901714a105d60c08ba723a205d413882c31f25032e01e80cb138507064af8fa3261207044b9466d807a149497c92570e2e013c977860b09f63e8c13d802522ea060480086cd0cda12ac75e8759045a0a9c00a88ef233a073c45c93068e2f009427e8fa30e2e464c78e5257a5f2149492b89530c161d644748a87019545c68b88940a35b0c046b9cee30f11032e7d192ef04f6009401e81811ae613f427d80cb0822423c652847d03d64a148d64d739ae648ac0078d5502ea1b341918c4c9ae72e9c98541c183822e446b9800ea4af4be492b92eea617003c0bac17503de08b292bc5250c164c2492b8758a61306040128a3f260609c4652525791de22e42928fa30c16070400785ab03de0a446aa92570d9a4c1e0c5879b1faa46fa0e0c18104f613f493e8047019600cc84781eb0ce644040e0834504a93ef64e5898f12d2162c1d58b9b0eb23ef45f588e911de1d0c41e88b9103205340a78fd50f2e113c37282eb02121502982c961104e25d2981c7b7027629ea8f1d1e312ad4be629292f90d4e42f2980c9cb20b2263a97dc40b1ec14be629292fb143213f427d800f019a104497c52ff86660bfa97ed04f081619da97dc5a908260dbc3fe926aa09f0a3c8278026a5f316ac3fe80329f4f11ec7d352f7863209ec0f892f5830208b254dc0cf052e286454d82ff0a9e07dc0194cdd8b560a5466e52f39ec22eec20590a09dbb0cdc76e43d18dc60f442ee52f19b2227cc77c52ef807a19328c8c1ef23214bb61478f5d25c148be47488ef150e3abc45c8ef91fd24b6a8bac4fd1f4641ac255922f22e94bae7ae828f06664b82974c30919fd4b9e4ae92e599fe37b628f8deca5c7090433a52e185f20bdc06392d6a5bf2a1c7578edca5bb1a940278fa684d31d6c47788b91fd223cc3ec88e91d5e2a1c7908ef925a21fac3f28aad106a27dc134810506bd231e2d488c6a5b714c429989f70fca146c1868788831f063c3728fd4a5b310bc2da52d783e2009a7d3c6a51f4d3f1e47987d911d22a1c1868fc70f113abe54388ab0d323abc84152d18b1623a445583ad11de22e47f48a8714d21e5c08685dd08964b442a04fc98f563f227d3c40b0879097e12f8fa6a5ab10b43c24f978a323e5a5dbc60b073e2edc0274ff784363fda969cb710a2a30446c690870f113b767908edca5a314fc4fb87e5259f147c74b8788875b0eb434c85b490831f344208b590f321e7436f8eb119fe0ce418752cd888e3a92965c8e911de22ac54388b91f321be46108b6714ca3fa47058213085603b47214fd391562a1c7e94663821e03bc0a241e383c6198a744c8bf1d1228a2860c0252181242615d82bd121149de4b086db12c541ae03284aa825349dc6ce403da57a00f409486a90b3a17540c2906aa4ef089c354859d02fe39542058de2a0d749dc3274129a4ee04a401e92cb0cf641aa963c2b71a463362835d209197e14944a5894d0b2641ac47488bf258e13ea965d2090f260c9c6a752c9929e248c68f893e9b77151c27e4129807a04a454b80c724ee1aa46dd52c787e6196a6ddcdbb251149de01e92bd0d6604a493b859d0baa061c0bf8de31b3a102c72a52c58a5a25b293bc03d0d6604a4595893d1296) (ReplayFast.packedGroup 6 0x441e16191c8a0b309e41bd5015a39a405281cc9651f5625e280cc59d06dd043e0879192a02f13f425581192325405627e91930955210678a85d4891332241b743ad8b1614543c488ff115a0eb447c883b10fa0eac5238f730936128434d874309120b9417180dd029e21027f9c97f132641bc4cf4fd59d2a27427d3c9731f56257a7c9d20f245644d474a86851f5625ac83789709dab16a42098ed4982b033c60a8a0e9e4719cc3a582fe9d9b1d241574e41859239040574e538e92019c8cd4e4183960ad26bec5651a7d35ee4cf929712da209c4ac4d4b80fa003a69fc971104e257269ecca11a7d34c691984aa9a5f07c45074d2d8492057c0d14c95823e155a60cc327055a0ad414883270f261abc4ff86b1176e01849089232976f031c64a904e974f1e4c8cd806713fd023e0fc8168807b023c01e864896f727544be8e0d12d12d9e07a80f7055d2d3e486890f104e248258cc98b07ca263a562c99b07ca267a54dc7391af619d252fc7ad0f2a0e1409e8ab8919305040ba484196b2207669891070f85206635292fa8e5b06240ae815925f91c5e14a82fc897b090439c446d84960be21e4c2770dda40e2179d025099d09a685083410701078e004806e81970b0c0c081ce811f25444a5808f0c1600f49778c2b034a032c27787590db6078c5ec40cb929a023e04786a3009e032c205843d0e5a1e3a065c6a31e7d023e065808f22b2182c01e80cb011e09a452f914718560f244e2875911d222ac5438b7905e630845b380ed10810f2685983cd228a1d62119c0e7046509a604780cb25de00f43058269228e182c01e84bd227e30ac8e189c513621d644748ab311562a1c6088b7905e621045b342f38d362e54109878684d3451c89f8c2b04d227144c38685169d09a661587990f3a2b8c36686db0dca0ccc4c483ab0eb244e447488a111fe22ac80a8b53218619ec34d92df12ee09fc44b843122ed023e4a8803d12920bcc13480cb0c161e643ce823f0e2e20643ac88e911de239c4788a8716262c1c452881d139625844cb89b1175a320c6f788b308da28246be844d07922b1404784b6903b23a4455858b176e400240cc71705e6032c13492ef0c161d644a58cc111d222ac3ce83330f321b342c58bb721ee12ac03692331912102c8ba8a3f19a6226a38bc2f3019609a4977860b0eb2252c47488ab105a1e64366858b176e1294255806d1912009c8ba827b234512f68618ddd1c810bce40e826925de00f4147871705e61a94205881920023d847c384bd111b30cc007481d84d24bbc41682f29033013c6ee8e5319110bce22592ed209e009c17992bf238a013a134c26912a11a7e5bc873f1b3d09a632980cb007a4bbc380860b103220744e589c3131e09a44b4858b15c62e6c3ac821511e222943ce8333242a3654464888d137234bc34f481d9032032c01e92ef0c162a6c40e898712c21d6447488f1150e229445987990f3a0ccc11f91bf067a232493489b11e721e2254dc60b130a257c3ac88e911e22acc54388a50f3a2eb41999217119226bc69792d2919320b444b481d9032032c3058ae3103a1d6447488ef11e22acc5438eaf117222947f4879d1192260c4ab89f59166405a464c79d1d5e2a1c455858b16a61a6c96f92d325cd207640c80cb25de182c416881d004e036457187990f3a1b9419988971a7a162c3ac88e911563abc5a9869b19fe232240ec20515c61e643ce86e5066620744648bad12d61d644748a871d5e4b92464c95712aa1d6496f88e8903b09ec40e489784fe0b0c3db8893947e0df2416c47b25b9207616183230f6e0df240cc60b007a20644c7875911e222944e182691396162c5cd82150ca6032c3808ae30f32207437289b91a5e1a7c46288c90fde1fac7688f2290334bbc22580cb007a182c4168819130e0eac3cc879d0d9a0ccc66e92ed00461a94891804f0b523e9c00792691536499a416c60b130a1d6447488f115662a1c45287990f3a1b341998cdd25da008c20d86a52246013c2d48fa7001e26bc54d92d3069e265240cc0cb25de20644a0481d8c161d6447488ab176e1e747d392ea9033182c2c58ae3051e2e6c3ac816b11d223bc4788ab311562a1c75788b9114a2edc5a98fe90f3a1a6c19992df25da4b4c7d3897106223ff238bc44b2179032e065895088971a9c97b41c18a6214cc6f7901716b2224c3cd40cb807a4bbc0d2860b09de032c61581c11376457422589bc8383032c01e8c2b25de069430584ef0382272c4e8919f08971d640f1c8e911de22fc45c8b5b14ca382c11e844b1c6e0f1c08687f310d620845ae8153032107060e080cb03c62dea336c31903020a3c15641e391d2182c4a68a87115612542928e890dbe225a0e0c0cb007a30ac30584ef038226ec8ae89bd138626143ac88e911de2a1c45f88b916b629941d78e0b047a112c1e3810d1c6e1504416886b0a2a2dc43c4868d0d16352c1fd81e284d32c6498041c1807a032c61592ef0c1613bc13481c10eb223a4477866d115622e44e589d1131e25a49808b5b14ca382c5cd83ab0d0e1a2440c466d985623a44558f93075a23bc45c8a870cda1c5c40e85310a6637bc8378b71138a1a6c60c466d8ab623a44558f9318562e6c5a9816b042a3b320e0c0cb007a30ac97781a50e02182c5bd88e911de070445588b9139627444c7930116b6))))) (q (q (q (ReplayFast.packedGroup 6 0x43c25c875109ae1dda860c111028912e649e894b129233844a18941059a121416589230c2212e2670cce11296252408783ad0f621dfc26b8611246e14bc8d850a984fe075c0ec815703460944127873b0af20e0a670c3ad021e1ec43bf84e30ef21d245a5cb4b09f914ae4e589d50c1a136c29543ad875a3384837d1411371338667083ad1396261c4dd9299138e2cfe59f873f183533864a983ad24891dae8ab876b0f310eb64a58947205a0eb25a5d035055e0ac48c291a2875b407c670901f075a2d2a80fc7b3021e293c16387510efe13f427d84e7203e28fc20584350862100c399873d048e1bfa81ac04701e201ba80fcecd0146464c08c837ea02f0b943a28109090a15021d6d1250c220eb25a5cb4b12bd40564a191a712913f2e366926e9a67187c498410f821e00f47f88fcb20de252c7c28d329f9700f47e5810e9fe31e9c6224d339a662564577895c9f9739d44a74f9b8a5a372a7c2c7a915c90126114907500920ab2776cca7136539d63d28fc29787469490c4049809201ba58cc8ad1e9d2bf667f879a821f043c4a548bd849e068a3b5c6d313a91da636989be8dab00bc9284287a45e250a087c03d050e1b5495e8841257e043c45e876b0ed20b1c95047698daa4af4143803d0ed2043c36a8287257a4afc01e88bd0ed62104904855320d6129425584fd202e1dbc2708c5d001e167c3a682a106fe32622a9c5a10aa51dae95e8e5d0ed62bf23b4c7690949210626e84a4850f254c1438841007a1b54322810f0c161d449048b191d0640d41e1894f129a19fc5e188b711aa31348e64b19929e25344a08f85128d2bb651f8b6706fd177657685dc850f254c420810f0c1613bc1438b1912791d8e3b1876909f615f4701c451086211fa58cd209129e156c8f48e751c062532143cb1924120a1c33f91e5128e380c7c2897e9ceb26643cc879b1bfa2e34733c33d0a81380e2c98fcb116a2a1c45f8c7b1c06197258cc99b22de454c7334841807a1b54420859d0ea22c6256dc291203d210636a810f1cea1dae01e859d0c8a005c95e87490ed61da47d190c115b617540bf8de30822102c4208027005a003c5b38061018a3de404380509ceb167458ccfa323c12bf62ce85d5215205fc96048418dfa210236ac6d512a529ae02288cc8447088411182b28dab2524087923a8a5f102c27d452b9372267c242858b13aa0eac1e684731b962bf4535852b0a5e217c42e88ab1492291c2da9201042a1b521e3c3c7137e26144d79135227a39d44ca43c7958a2c641f2929522a62ea20e0c9bf137a26bc5c58994821f252c4a9803d0382043c45e83c7147b24f44a1893f1616251a45ec75109a64a121e3c03d0f660f1c0e0810f0c8e1904163918111b23e8c27e901509f6003c62e811908160a4451e837e838300f40e088bc9607119c2be41c1927a00f432383c703824aac934860b1286312c3d889411f361e6c3668ff1124612e61e68c4b0b16242c776885f10ba219c49f88ab14d2292458387d911ea4bc45bc8e9909722c0a7f8c2cd09c63fc45878747066204fc2c05297858e28fc5705269807a4aac416860b23630b1c51f8ff11285453e0a184e301623de408e837e9fe33e6c2c5894115c30eac57082890fee22a443c8a471fe2127a570c3ab055e0ab4029816b15c144964b9913d17590eb68928305066a2aac1d6897ea24b25ac4b689f38a2a469a0e0c03d13e641bc0e08b4b92b2255c4ae922b234d07064a381c11696191c4a3860b224a22148a751258c8e162c4a38def1166182c4558b79224907062c589470c1622d445d88ab150e22945bc8ee303812d2e47f88871696250a8a7d14f252e2d2e2968b4aa29f37bc45987850d32449664189231607162c0c78b0307962822837c03d205b49a4744c751236213f2581c5dd0dc628220e0cdef116607046c649f3807a22f632089488df304bc04b43c79296254c305803d0c82191c8a783c712921be445e8963133226cc2968ae32302266429683cd126a2474194848f075223e44fa8aaa917b182c01e8641078e252437c86db1d1222d490089428df342e41e1894d0d0a1b6c581841d873e349a1e3d14f007a190430583c7137626c44e2898713961a141d5906f13e632da1e3c953007a19044a4860b007a1904323914f224a25046158701129a0eac3a886850db61be481688a91162285c1e183cb078e292445e88651202131c5ad8a290cba2dc426d8153125e257420e8916a24b4b4c6159125132a457489e8f8aa24b0eac892899913663f548d3c52d1751449634286db224a469c47f92970f094b4e4c1897f24ae2e1a968d257172148de91b8942883b351c40e841d10de11d2965c00b0105453e01e86410c164aac0878943246e252a087c4fd09ba453c08784a6a46f30ac91b895315f622d4455921b1bfe2502955c7512547135c942c4c724d33df427d52678db6266292bc6db131148be45b8afaa42b11ec51f48d1917a2342814c515205148460c385d4a39b25844b289630d9e25944928ba112a9472622e8416a38b26cc097891ca347089c0798026a2eb10ac96c515988c2117495547db92c225944ac87db12c521062ce88410ce534e61618d38997b164c65e51478822229a8a2c41111b90cc6506821d066144fe089811d016144e68e887850f12409c347830512f1448e16181770569) (ReplayFast.packedGroup 6 0x3a506c6ed03ee44821e3c41302f61d5c5a38dab00660d24244802325d905ee0f98757168e0a3c0bd85890e8e16a42d5872d0f7e003c06783c7217614ac5068a23182a2f346598c8d0691288e067828f1eba0a9c20580511986140a506cf5f08164954281452b9fee06241138a0e878f489483782cb0ef6139c29583c7204226ea396c31d149a34bc007417b83e61d5c5a3828f144607e40bd81690e5a0684127825115cd1cb63ab8b47051e452418c831b141a32d485e452b8a56270a0bdc757168e07cc5118bb720de07e40bb817b0e5a413c21a8b8914692ede0fc8009051e0c747b4901905fa031c4ff929323da1cb2511c757168e0a3c5db8f8b14460ab415982cd206a0bf45e681f720a20d22511cf5d0632102c736800f019e288c2818ed317553e2e3ab8b47051e3e2c0c48ff70452089c8f682f69f171d5c5a3828f030239b400780cf144642f476985571756323479bc40b1eb9288e51186ca9cdb104c73686cb08763e8c6d58cc50aad39b62098bce976f0a3c18e8f43176e0ab43b3874c976f0a3c5db8189045247b485b4bb7830229367fa86af176d1d1601180210d8d1ade2ce828f02fe023a0f9c757168e0a3c8e992230c821d147c581f30b423cdc0678a4d1c9e1adc0c3831920a2480c7554a4d851e28640678cc3231a0a9c02841f3a5422934006817f1472008c18d80c7209e2f340f98349005e105c7364a4da542293490c52a18042061c51c52199eba009c063918c9f171d148e992230c821d5c5a38f5b1f1629343a392189f170a3c7ae8f5f055e061c81a918c949b1ad452647459282488c3ab8b47252a1ad432082cd1eb6474c1478a4d0b121d1c3be8745128e14b44a6894b12461b6c30f8f8a8e8b19040c28745014a400a526c5cf08662932911d1d324454a5e9048b86a3a71d5c5a3828f0b3a4a5c32085670d421ff42e8817f25424bb47ae9167069232348e952a1881629361d98a4ca52f1d5c5a39285256e4bb294ac2cd24b94a162ce86ab08162f3a934c645059641e292ec28f1eba3d7c157818700ce009a928c5d5009e174291bce4f03f9159e3208c9e86ab235445085670f420d5438742638fde098c5ac4f458f4a3d128d1c79d0f320ccc3668cdc95db043c2a38545058e1ed4320877f234615bc2b58aed04ee0e0c129873a95db1bfc1a58aec87930f244a58f8521652b165628994a16749144a943c9929625040878545058e1ed42a38525246e00cc85982770dda0f241c28a3f105a31da91bc10f0a8a3e142a38525246d48ee51f8384a46f48dc2c58948a46f12144a98949006609dc6da83ab0c22221494b8f8b1156008c23d86cd243648be6449176a44f19147255015a44e25ca5a3cb4712a139460c28f5b1b6f07640ea82430345327e2ce8db6968f47744a58943021e2d1c2928e50968f3e145a3895295db19043d982c7149e1ccc3a486b515da1b0a5a3cb47021e155c23184550f660b1c80a8641201e1dfc64f87330e9209f435a8bbd09cd40564a089470a2a40525a3c9410f663e14163810f0242047c08a837f07060c044a1895304fe043c2928485245e251c00b851501561e240298b46a45f251c28a878911fe240c43e8887114a2e5c6a88565011a242a902c64123454776743810ea37304bc6c2512f9f5644bc3c24e519ca246c656789b4986f1cec61b87348f97121c3e548958c262252738cde91ce141c6192907089ef121c27b4fc38f563f0a59bc7af1d1a2cdc5394f4b8ea63d2a5dbcbb7004d345e2428d16a1db43b44a14cbb868232ea8c6c28f2559456e08b918c956f18cc55b5071804241c276fc60f1fd1393630f8ede8aeb0a3c72643c98aea0f226edc3411bb5063e309818ea1fb009490250c5892a46e2832c00d21f91b762c986dca0bb003483240cb84f2032a80cc29122b53fc61b68ae4999b16ac666441f883e4b327cdc29121893c66018905c9d4b107c7524e258b3638926c7c3951e31359e3548d66850f1a8480c410f850e3fc4816828723ba3c6c6c792371b1e0a1c8ee8f1b245e043c8b78f9b1b1e0a1c8ee8f1b23613e6e4ab895d12b23e6c4af5237a37e45ea8b7c59d0d5245ba094c59d0d5204a42e8522f936a25944cd8b0b12f14866273877ca40310d436251dd850e48043d48d8f23b9480662282869c9319f472451b1989645ea6b8cd710e79363e14387a51889211e41388471b1d0a1e8168286a0970dcc0ec501f8c3e185c49b43ad9eb606140ec81d504e6068a143c3ad021e0a1c163901f0f6a12e454087470e92412c51f84fb237a10d42e7504b855e40d427e501f9286407c8254b7589222dd27adc17f1eb5407e80f8286a34f261c4c18aef1315412e4a38e51a4ba2e1a143c28712a5383627191a6850f24f41d68a3d050e412c1d68a3d1c1a0a1e08787b12346479449e893f002a1d144a191b1090a0a1c4a54745830a0b2c7ad81d903aa09d40d1428791ea39443a2894d0e82248c36d861f050d394619a8305109223fc1ac8fab0f36095c33d8e50a3cb138c166877ea39f24f48258e0d929638344a751cda4122e428d8d2d1130d469e16a877ea34b1b0c8e785cea3471674350916f8b9e17448de818702fe378a3a2c7450b2625328a0c17f146d44968de8d0fa4c63c5433b4ce181f6044c0a443ad92a60eb44a544b98f6a138c68743ada48a338416383ad0f62)) (q (ReplayFast.packedGroup 6 0xb1c15782d30652005481a82fd1fee191c176432989724054323801685a71ec4163832906860c4465782d302fe061c81a918d0a0246f42b34329862227f41bf814320690bb63d882d121523c020cac10f00f61ec449d828f032a1bb4126825305ee3d7423d92411111065603d810f0f6217740ca893b045e42541948333048a092c221860b105a0bb423d87231eba413c102920302d6254c61589491282291c4588a1714e224043ce8943235e2ab4242853f1e42367c50442ed821e01ec84a893b0bba06543d8832904960914221882d21be490414782ed08da15f42c184e30cc50bb67ae82ed086a13fa416ca0d078e20b42d48f5d141e003a221cc770e6a3d748278a0f00422ca2194c03107c601ec2218f5d08f62a6c2928db100f6110c7ae847b051e1ec48f2832888870a3c5e682f7018e033c7fb9292865300c41f1802d00f61ec4380855b15361cec39985250482383417b8301088625041948b23964634cc4dd432992920eac4a18b8306513c263a4874703ee2b9a6d8d23f03ee20b470691a91e46033c6d84e0d8d4a32241e080c7223236c666e88c7001d2ca6114921e9277043c49d807b253601ec4e78a9b8f62222644484e30af90656087807b0f62191c7068015032a15142a3803304ea0b2c3bf81d70ad6094439d419580f6043c3d886471c1a005454d82750596075c0ec819503024a9254dc07b021e1ec43238e0d127600cc23c888892772a6c03d4763848a1cea2eec10f00f617742a3854500664904350859d0ff91776087807b0f621d8c23c85dd1113160c33184fc8ec701ec08788430bba00cc3d88a190ec64a7c6d847639eba0c6c23d8f088bbb19043d884e30eee1d1c27e80c72349110e4cf898f139627448cf80331276248424283cd0b2608bc30f801114ca177444488bb088614fc4328424821f01ec3b191dd021e0f2210cc95f12c225941f28968821f01ec8ee82c70f6a043c2a385450a4a0b4c00a8adb168e2ca44a0901b043212148a5501b8b3a406c80f9021048a45e41c281411cb940862ce837f06fa050412382411cba19ca80fc34b0dfa23941be501b8b3a28fc191840b0d56378a169c4b905a6050c2718f790c8a005a80ac7b505a6453a3b1d2550ec53bb600a81d8941736ec50585ce958b2b144cb4c659236247c1f28918940b0d0c95c476380f628145268a1900f63bb4632800d0e8e05fc3b18a3698cb01ec776800f0e8e471c63287631b753ef635690bc9ddb01ec5028eed14993e2e6ae879a9ee7294433c4f37a02a25d2776cd2f1432003c2cf8fa89b973b441ad4dbb8ba608a42e74a9b819a36ea526d0b31295288e16a8cac940b1e9c3c8878f19420c8484d84391442160c2be8a0509c6051217ad035056501ee5118dcb00f60bd4087854f0a9a1d447768a4d0f66316c63a82c71962293c60b84bb00662a6c3a58293001e104c4639263087646a254dcc33119a1bb413b800f00c232246698a9b04960e0a776c2f5240a2932769c02300421b2a755c2510cf139b692b89869bb722d45324d7d9816003a62dc2d10f66316a5a7c515169e04bc6be4dcb85ea47726d8c28f2526031c23641f3851e1d34605800f019e07cc2a7907700660144153846c9a5f168480d446d88da0bf2542c30115090bd617a8a2298771cf4399824705010bd603d8751051e29347a282f5181630cc61d854d0a9e254c4a0894b128e252400780331ee6423c0fb867b141e3cdc33a4cb580ba003a511d241144532ae3c487871faa1a1489a4c3b851e30cc658874d03e6003a60ac27503ad302e14a8db085eb1d442ce85670d4246f43fe82f52066140a5e9c2cd1b892ede16a8dc4968f19141658e509653407c4e386311265293692a8a23a05a01ea501c949129a19f44a749f3873213ea2edc24703ad14ae21d83c080f701ec4a1428799563fda03dc94b1282251c295828700f62cac4a989f3129114ae14385db0a5601ec3ab8b470f5232822edc28700f63c6c2ed888da48a252a2edc287244a41bc4e589c322ae372c4ea428780f61d5c5a38caf062205fc0c385db0c82403c3d987471bb60a1c8c69219019e1ad42e783b3001d0a1e0c3817f050e159c350888d001e2934019476b9a421cf22edcbd3234e01ec3ab8b47250a4284594859d0bb626c44e389cb253245548d1917b06664b8414b800f14062ecc33d8fbd113d176e3ab8b4700f64a1485092b725c20a5c5dd859d176e01ec3ab8b4722f60ccc2ed92f3144602a22edc07b0b3a1dac8bd83330eae2d1c94290a125c20a2414b85db0cf6280c00745db8a5a40a45f985db0f312ede8d8800f0a4a104c50185031447031c72e476b80f62ca43b54a038826280c65a867080f701ec4a1488d8766459c976407b80f6252c4a3881998462532295d29720dd05ee77689b480f71d5c5a3817b00f60f1e14785ab03f2283489086eb0066033417e88191eb901ee3ab8b47051e01ec3a3888d03e632cc3ab8b47051e01ec3a3888d1d5607cc0908c0b1f0d07ce0678c151e6e140a03dc17b03e61d5c5a3828f141a2edc1e380cf1d5614ac03d8c3b144641445e64c3b9ebe102c7c34b09890a2c225dbc757168e05ec506828f0596112c1e38eab149a45247af86a5081630ea526c0cf051e01ec52682ab191a42f2526c0cf00a2330c50c407b80ba01ec02843c78eae2d1c0bd8a0d078e) (q (ReplayFast.packedGroup 6 0x4bde6948a36a52b128c86dd1cb1a9d2226444859b0c7605240bf829124d21d3c59c800d149e28dc69490c907ba2cc637790da911305240bf863b1eb6166c51c800d0ee622244f9c06d094d22262cd8a3682934c2c59883d926162cc41c98be50e9e4c4c2cd863b0b9e1c4c739819d005a1b0c59687a507864c543d88a4f13e637d415b82cd054a0aa46598149252a222497b92fb12a54bde97b9312a5f7250428a9306a52b03ec05a93109663166c31d874f21aa4bec59849f3a6261ec43a7863b26164c54273859b149e2f942e78b310d6a1c4c94a8e73033a32cc4f98ce7198131569728c54a62b4c2c2cd863b254238941da92bf004d2ed64898993176a25b2989c59b26161d3c31d8b9916621de41c98b2d053628aa988c943128a14d424684b1110a21d427a89410a16254a987c97d0a1625aa598c59b16624352986c03105014c2e2cd9309965e003a983c947127e254c485884712794c06016819ca36f0a4c05e91b6a5fb152c26b84caa5f730d43898e4aa5f31d3c3bb92f78f62251a979c64714cd4066165901925df0abc925c065001d3fae08f84c6948b1334263811f1489389e71384d30ea2299a629d09b18a52bae2698aeb0949389e87b8d270c7e2bae5758e269f9b492c0134e2789a61d447138ab495d7134c522802f023e2bac85c4a45a0ce129a106c6911f99069e522870d1fd608340d390d8a11326144d18505135d31e663c89ad137214144c74eab8bba105a095c35906b609640954d859aca3aaa4dbc74b0739149e4db89d3131a26ac4eb89c1133a1a3c84485271b0a319a975c2cf00ce026497052e78196009a972c487090a26424dbc9b7136a26e44d78c7911d544de0bb8291064e44da970ca3f20b2009a96fc19904e6075a96ec1b50c094b66018802d04e6075c566837aa1eb28fc87a80268113002c04452d3823a0d2a2dcc16b1a1e16242dc4c9d858e336a123c76b0062091c69087328ed732743b552d1899601fc0194b698e9e2da2966c28f055e3d7c0368229004d4ae66d58032a56f166c64950078a9a1d4c25d8a529a7b1ebc69e4b199f56401c47f8935163224c2471c6a711c61cd2956c1870ba13a6e74d8237085a10bc3eb4da98c72392a06dc0ff01b636a2955c927057e243a753c6951d4d04ce099835ea54b166c88152a38c7e2e62902c39907b923464c4898b130a481431188d11ec94a7e4c7898b11d6261286ac59b0c6a17fa738cde921aa39c294dc15f03394a662d388cca52f06142eb5285843607f2922c18505920ab2920c70d0e163a6c12e46838d0609843864e198b4e065c230493987562202483c9071c3224e291bd14f13a648c631389bea29f18b48a7505593060eac4d74e738b3641520b8c81b02e121ce2d1887320d92e5e2cd8e728883168c31f8a9a811b145447488e711e22acc5348b07114a30445cb8dc31aa2158c2b284410119488e7d58956811b04040468130a43f0c2c50452198c36189c4dd5205a462262a7abc61b1ead39de4bf898b1cee261a901c27d0e6947b6845875aa3bb05ac8e54f4d82fe3d3283ecf3f1caa41f28e9c9d10b1a270a37cc94712161be449f43719e2a0dc26a4c1871a910c7e358831ea38f1fbc6f951b584f606040ec51b1802e02aa8d4ca97004e1e4c11385d0a34f01ac15a51a596fa287c841519f859241e2468c8d10e1545e62cd85dd184e173c3a28a0aa2cf42d43ae514f8c4627028a5c9d50c42270a7d3d17f150e22fc8a588ed187228a47d3514b93aa27447b289c2a29316944fd8032980704e4601512188fa1cda877c19921dd44664e08ac9135d437e27d841709fa008c81250bd8332180a85dc399146142a62d2874c8bb700cc7c085daa09f377433a90159bba170433c4f3b8b82013a597c29314552a6e37a8f3a92770f7439143c98bba0e643914269821e413c02741958dea19e2067c10f111224ec2d285a70b46033c0668121052d033e08790150c761d3c5278195202a043c31d893b0b46169c3a588890e9e38ec06790bb00621bc4659846d04d2180c56690a884d3130c25d8051054e1df20cac10f202a18ec44487b1032a09a44e74195821e1d3c44490150c7615c43d8854507922a6c019819504822cba54dca9b021d20b648b882d12394056087893b0b46405285dc349203d42a61248194852f00b40078297203d15ce59c803284d31bc413b8b2f18ee15cc1345095928645c4258507788be118c2ff504f887646d2816c55721ca1c8a814c00f2043104c6d5501fa46e0bfa80dc247048618022b8c56b0ae21dda126c249049a180280aca8d11113c8e1ed921c9c9342f4706c1f10d4e19ca6d8c3dd0bfd34ce515810e98cb0f5c1ce4bf380622fb60178348974313f40678fa3001d2e0e1cc800e965326cc4e68bed137927ee1eb89fa95db1ea454a4ae9931226cc4cc8bf313a12a6e71d893a94e33bf40194a538c0a17fc12886fa941f1d3c31f81990c09222649d8889021d28364c586d1131124ee08788b18e9e3ea2444ca191c7520b63688e488ec726144ca913d1b851c8e3028f810bfd18663bc8a53059a139a2eec45d08b217fa230c60108c21812087c07b021e1d442a192a28887319449043c99d761d8c1a443298b261972176c61917410b4e203843c832b0a5c574410f80f6043c0ca91dd15da0f220cac07b021e06541478caf0622) (ReplayFast.packedGroup 6 0x1744cc8e3b1705248631d874f149e052411088d907ce24844ca89d1019e22224e8c96d175a2562490c63b0e9e293c0a4829b04422da446c83e70f162f4c49089d1051e033c1d589731232268c0978ec50aca014c44f8a85055d27461d58973123246e48e849218936121c66080cf12891e2e4dc897d133e2f4c4909295025e1594450887d09362eb42438969019e26b21f3c14916d2236431d874f04420a6c52784af0f1626e44be898f1386477c94a8b9d10f221fc5348b0710a2285c44f8bad1b86158c4b483c307ce033c56189ad23a627443cc84f30caa16d23c5c63b0e9e293c0a4829b044223643c58a1311fe240c43e8887114a25046e18d251db1284e31d874f149e052411088d91b62483c56183c3142647445d6896b1b860eac6cdcd9b1109284e257895f12ae45a45094db18c761d3c110814911b21e241808db1051e0abc029806700ba38ec5c18df50f292e0e56186e9199a2e0c6654df58e9e3dc4584478b895e25c44d789830de241545d68b9d12ba21e443e80cf10a23ebc47f89a10f3a13cc3c2878b08463b726d8c4af1b4b23646fa829b09cd236614d89471bea134c8798b6912a618ec3a78a4f04423f8c46c8da50aca36c449f4da58442052431d874f149e227c5438cc112920a3c6108789129a0c04619901891b337d42698fe30c761d3c110829b0292293c46c8da51e893f3e1998bcc9e8b251c4a2894319ce123449f8f45110e12c47b8c3c30f321b3471d85fe9e8b22842b28db1825e242a6d2cdf50c761d3c14d8149149e36946d886cd1e8a1694515828f1a9d3d1646c8dfe9b6323646d88dffa616003a6d8c4d30e9e00342d28a310c020e4c1eb92bf2602155c515828f23b136960a488d91bea134c31d874f1b4a42ec71c85dd1b6136960a48df50c761d3c14d8a4f0d9a089c2698c988ef342144cf4221853618ec3a782210596299c5b4877909a63092599cac307b239823bcc2210e9e0b2c5b4829b029218ec5278947127e250c4a9852d1dc6141c4a28227175a24f2113c28f145638ec8358ddd1f0d08865c282210c761d3c25384a52616019400785a51e89088631d874f149e0a6c5c282270442251c5df84d30ef225b42968cc1051e28ac8a8907e8ef32efc26989431c7614b45d688b1127908865c284d30c761d3c0a48221001a16945998393053312ac151874c844308842d38189004a0eec92584aa844334347e78157044208a461f8b32844f2e1426981490c761d3c14c87730ef20aac14f8227119a4a647e7800d1a191de65c2814905321dcc46c8e3b0c761d3c5c282990ee6052446c877905421d323bcc2b122020a442558b330726003a14cc29b029218ec3a78a4f0ef20a9c14c8dff1b4a3c7c2e0800d1e8b0e4c5994da59b4a00941118d709bff12ac5c24da5987610dc6b88f7f20360a025c2ce7505492cc643e87c59bfe126a152c2a516622e144a9863b0e9e293c49f863b17a6242c14d8c79029204bc4a08d1d128a121c2b2889f150e21d43c284f30cf61f149884b858c761d3c527829b054a2f4c0678b851b4939863a785a319624c226d2c93f11ea4c1a5c2cb85166130967718952970b37444a94b318536251a563c8ff10fa211e4c1905509351f162d186e91b490a9614d8947128618ec3a78a4f02920a94067829b19ce3d1449f89411292254c4a28aab170e0eac68b823f0672111476c87ef10fa37ac47f8ef88f2b26146108988854b45c415246f1932612144c142a58536052431d874f149e0a941668b690ae239844a34571933e2654938897f183a35ea152c29b0c761d3c52784e7158e4be46fa82b71cc2267c938891312da211c4ac429b9f861d3c31d87b117322cc400685a516660e6414d86e90c02067412686788537052431d874f0f621ddc26e8b99149e0a6c06782a48537052486d829a854b33945c2429b82921ec431d874f14f22e643bb84dd18aa254c14d8a4f128225244919311170a18ac1d587c506023dc4923429b96621d3c31d87b1173200342d28b3307ae0e6453c87790eee13740a48a4f02d60a9414d82a90312088c11487350e7a1b3437886e90ae21e546a7926b21b6254c62a89411292248c4a2862b1849436e4a48f6d8b1a2532672c93f1eda254a598c74f0c7605243d88b99149e29e45988ce521b61b343bc829b054a3fdc893879a9d770bf417b81191d75449e19982f724c1436e2ff86030b4e06747e7824304521cd2598c3dd219200c45984ce58c761d3c3d8877709ba2e6453c91e5149e2b0c9858b330e96339406791270d9a1bbc37890db16ae407a86dd0350cc6436c38a811b0ab1449e301819d0486093c1248c77224d33967e1874f0c761ec45cc930b16661d2c2c48ac30eee137453c8149149e4b9418082b300a6339449f830512a533964af8957124a25a44b191690d0a3392972c1490e9e18ec3d88b990eee13745618b8498ab3154972897e970b25044a4894d1246254c988862b07562e12988ccd712a54c2e1489150a5f7268c4d68685134d4bde762849f252b0eac4e150db8566472c18c90d588f630ea672c3ab0c561f12444c3ab2215052631d874f0b360524006817f1a8a222486a87130eee339426e8a3699cb1d3c44490d50c7605247ad859b001a05fc6a2871325ee1ddc35086cd0d6a3aac16685d3149e251c94a90db206a1e6429284ff19c9)))) (q (q (ReplayFast.packedGroup 6 0x1fc4004828f063a3c342aac02520f90d1e6bd87f10ea21cb45a787a90f4e0a3c18e8bbf09a6389c1a38ff706920bf4018804b0aa91d9e3968b4f0f4e1d9c4cb8d8b19fa35ea6d2cca71331362e3f88a198b362cba3b3c845063a0a3c303872d0ece0abc81a8a1917991d9e5a787f11b16002c3b392a51295362e3968d7b14330ccc674472d8fe2002c00480cf14323e1c835872d1a8135ee3f88009051e0c74551804721fa3c323f8cb4f0f4a1ea4303828f063a3fd442285c30fe20abc037903518920bf42368bcd0cd20ccc0678349191a04746bd87650e9935ee56d8d3f928633a6550894495b71d4426547f1969e170c42280cf1fea1e943d4828f063a0b2c3b38adb2526008c01087f10e992b6e147831d04523fdc0c48f6905fa3aec5da800d02ba04640118c49069219e401884148b87170c7fa86bf0d520c744228b4f0c0e40d48c6800d0b422b6c0bf8771146d170e18e828f1fea2d3c1578ec90ece170c3a64bc599ce32fa422cff5169e0c744228a970d7a01b49668ec90ee62ee62e684ac908b2ee47fa8bc5108a2d3c7fa87a519d21b14692c43b094933a64f989fe98d701b44ff4845969e1e943d488450c0e0a3c18e87730ede0ab4966801502b23fdc35781fd0492075a5e2cb4f17723fd43d487a7051e0c747b482fd02322f1415792cd1e4e10d421d84fb1a4e32cc1a44bc5851e0bf43b98bc1894a129c21d89d897733fd45a7828f063a009435f92cd0ee61d9c2528f7f0e99181e18e8791051e0c7416682af00ba0ab47a380cf00ce2ed40ac800f0436009c3d387a90c0e339c5e0802d03fa27fc20485a917712f0614780d308da0d245e64607851e0b34157805d00ce3d1c067875109b6003c147874d0c0e16a403f80d323192ed6147831d214a3da25c1c8511d512da62828bb310f630c25a7c31d0f212cce4a68adf9e9e2522568ca970b92348a563c68f18cd2aee63589848d9f14743458784884b004421242ed8d9e0bb2542cd610262159250bc63d1e05284e0128c3a93a300840f8906c93730b2c11d49ad85964bcc8c349a7886e160a4d0cab900da397a2b9c07f00fa15cc007496f8ea617fc8788e3a89871d4c261811f0e45256e02b849c8f971f2c3cc492186023b1a315c3ab0c5611cc55d8f4e922b0a4459e90e51fd5219e23986251fca351c43388610fb223546f287971d81236619a862315be320c6fe825d0fde2d6418186931cf60d72465c74f0b363424423d0630c091fc63a58f5d2396276417e846d0cd22f02336c7490e8e0b0c83c46598e9201b47a0417d8e9205f2314c6290ebe287c7cc44f7858619b201dca8714d2121c76387850936085c074842d0f9a007c40188cb14d2121c24d842d10ea0eac34e8059007600e443b865909ed000e001803909ee38743cfc44707f91e562ec89470f172b444a54655928a16ee29a8ace8ae34af442043e789ba129a152c79d0f3233044a683330d9a0a3c2d18cdd044f30cc96042218536251c31d874f149e0524110823b05961e0415283e7044e0b3414d88b1121624fc68e8cd7025e2f121f3c23b059a0adc14d863b0e9e293c4a3857107ce24f22b8c221029218ec3a78a4f0f0a483c33d8ac30b461ba473083990ce10f9e48287d9121649846c5893e8477088414d81490c761d3c5278b6911b20f9c32a87950476339c3c58bd30a5224544b7857112b508ee5b489530caa08ec423863b0e9e293c11088d902922f4c00a8941241e23fc456887d0f3e25cc4bb83ab180a16343428cb700a616ec3158d4f02d6249c3669101056240dc3f8479f8caa1e7c49e48478c761d3c59947f1852643a23cfcb690caa18ec3a78a4f02920a6c11088d907ce1e54298853304762f4c4a084ef104e0cd418288ff11f221f441d857112320eac24d84a117221d0c24582e385ca1fc4171457182922da446c863b0e9e088441389050fb2240c45288ff10fa22b41828335149e195414d83e70f2a2f4c00a8941025e15a41ae846704ae2e144a481d9075605ac24d8b910e7e1b347bd85ba847718ec3a78a4f02920a6c1108b6911b20f9c32a879524b619545b4829b07ce455c31d874f149e052411088d90f2a3694045913d0a6614c4296896d1af625642b883ab11fe23e419a83050e86122c43e883b17220b9417184a101ba08ec674479592e226e469f895d11fe23e4182887d10761e54277887d066a260c423873f0e862e4455682e30476405a3cac9831342121c423465587ce23645b482210536052414780cf116219544dc879f1305195632a878b0f0a23fc456887d0a5226044d189a7180a0eac2c680530b7605ac158478b8a5226b232ac52925f50f9e0a48b6911b218ec3a782210536293c1f38655130625ac4c7897f17a624440978565113e2a1c41387951162255a32ac3e702922da446c863b0e9e088414d8a4f0f1619544b8879f175a25723cfc29b029226bc46c8221019e22c44d089b3090e2b1c61046558c761d3c5278149053608845b488d907ce1e2c4908a6910fa227c47f8c110aca158c3c287890852085c32a8d7b17a62d3c6c68ea28cab18ec3a78a4f02920a6c1108b6911b20f9c3c5887d11fe1e2410b830110f2214414780cf055e27445e988b125f6284c24384f307ee308432a89731dba1e7a458c5a31161284e8e2897693a321f447f8a69113e26545da8ff300ce) (q (ReplayFast.packedGroup 6 0xefe6598a8d0b461d343978293205200ca065caed008a005431c87af0f5a0c9c03282c30e9217c476685ef055a032c029903502ee30b428084fd086a0efc9008cb308b6330c01388c718d101163d787ad15da0c9c03282c3008a1d243a98ecd0cda0ab40299035045205dc616850109fa10d49008cb308b6330c013841318d300cc8db800e985b254462a813711d229a44a0849d05e725142828946826f25245fd894e808b1eb419382c305e604dc47e80450e960a4c79990e514a600bc83b8c06808b0c9c16188fd0f5e1eb4576806516421d342d28045151a365a09bc5a30e9a27fc09b80610b461aa435780650522003c87285ff0cca0f041ce45fd824230b209bc5a3153627fc19382c3056a0abc891828f0526003c8728c650c0a04dc0da8f7a85e71ebc19382c305e6168c4ff8a9b0bfa0ad41579123051e0a4c0078c65026e03ec08c80c106f6339c0da8c688bfb0bcc2d18a9b13fe1ebc16180f100c203d42fe8291051e0a8c0078085183215446738c651552048a632c5a300660f2473245fd942a0bce17987af0f5a0c9c03282c30bfa3194635c59b20f131965f2874b18ca46845294c658e96177483b84fb178917f662480490d890bce21d84350bfa0bcc3a58c651e650bce01285fd00621abc70c81fd0d7a10d43d7806515da1eb4161867b05e517f635784350f5e1eb4161801525be00cc6d58bc485e70c9c59082ad206a05ac17e874d246616246738951162e2e544df90892231019616182f3083210ec21a843920d6019419382ad1cb605dc00785a5073a129400a83d721ca17f496f803318d640043a78ce98f522a02635c7af027641241bf45fd85860c9c72d863f1d1a13aa2f6c63d04fe0742032c06506020bcc20c843b17ca0b0c7c8806b055600542fe85ed0c7a3a122f6c67b0bd917f6161874f0c7e412c54045ed92a22c5c3ac88e9150e1e1c4a9406585e6106421d843505860abc156806502ee003c2d2839d0bda17bc3a645ed85e6169451582f3083210ec5f282c31cb610d42d284a5055e01941568177073a439400a92df07ae00cc2f683c30cf61d342fe8dab03ae095c4a88b170eb223bc47388d7160e34fc4a18c6b0e1a3c3c4d44c6b8f2e34142584b17a29e48c22f6c2c304764c0c27544198586336c51f8fcc85e70b0c148829305e6003c7b884190bda0ed421d8e5921ea01ac1518fce8bdb10641798f7105862f94360827f095601ac1518eec88330bcc7b8874905260a4400782c316563b5c2f68be51892106436290f5045201ac58b4419886a106258bcb170d8917b616183b50876312436290f5045201ac7e742f3851e1d24161863d0c720bcc21d87f90bda31ac62490f5238201ac2518ae5148a1ebc5e24c6b98d633da2f6c63908760eec31e86c11e56238467b85ed00d6005406542f38c7e0a4c14882f3004a10d4255806b0546005420c85f3136e003a2f9c6390c7a1b0416185f30bd6073c1398f2c88330a4c148874b001e2b941ce87af21ca4002179c6390c7e18f4149828f05221d241618a3f19d21b0462486c5001e43d413c806b002a032c2f989b71f0e106469e8a8d20020bcc27e4f87805e45cc1bd837d0f5e051a674ca3f0c7e18f4305829305220b0c67b806d00d627fc013801504f2032c0cc85f3001e231c4db840f00663e1c2528ce909a21ee27c3c3850226224a674c28f200204ec1bd833312a21d646748991933e25644cd8e1313211de64748a870f0a1de27b8ccf705460a4403689ff00d60194161800f1f9e3dc47c34fcf88763e1e0138b17802a2c5a7b8c7490b462a6c01284351e5a0e742fd801503a933de2d18f711f221d2454d8cf720f63e1a7c8d07b220d3e1e161907523b6441c36586e91e5933de7b882c30b461aa44ff8cf70d5e2c8415a8ecd22464b34149800f1e2a12ac1c990150c0a1bcc0da8f81026e3dee07d811906f53dc61618f7b1ee23e1c4ff8cf70d5e0ad407d92cd038e0dec08c834a9ef718e431e82c320ea1bd40cc8f7b0b4633dc3578ecd0c121fe42554f719ee20b0c01986f31f0e27fc67b8ff1164203bc8918bcd0526003c2078cc69f0f18e431e82c320ea3dee83d86ca9ee30b0c09b907b21e93d160118e551ca53d0637485a30d4a1cdc79cc4310ce13c9e06085009e071a9423d87329db342841a183809947191c2708ca29357263428589aa9d5313a42c04e7b8822153427d4e61884e307a715c5a31c550e5e1cb800d004a10ec6f14df5851e48ca6d8c06d004d362e47488751f2135ee3f88f38846308c4722415782ae067267ec62712e5325e6b28678954b189c3ac491b89f636ac2b6902c908b1d243bd47f18f3208fc3ce47a5859e2a923c5c10f128a1e2c4a3894b0b761e8674189428ecf3c3c4a146078c621f545898ba5192e0fb22e1c2c70f6a1dfa152c53517e20a921a3c2c714dd020618e828f169e1fc4004800b0b86020403282af1e1a1dcc01283bb095102062e18d7b06662d3c1a385d90e5a1fc43d487a70c0e0a3c18e8cfd206a11b43b3874d19f60d240178c8d073602023b3c75119f50d1e3968b4f0f4a1ea43d38607051e0c743b387510e9a0d1c422859b15f225d448d898713622694904812f0a0a14a42b2889f10ea38743d080b51f9d0d1e3b3828f0fe20024303831d068e33f481a806105fa362c8c689ff1fe9362e10f8ff499fb) (ReplayFast.packedGroup 6 0x25125dac00d0b4245025b3c3b3004d2c5e3668d0895cb343c2ee8d8e8ed7166c0c28da9152e1e3469142478ed6091c1404add8b362f7a558c2810e6d2a76558876094bf01840074a1f8c623b024ebc2cd09c63fe24e1c4630aad27063da8a8093570a3c14991ab1bc5264607a828386fe0e141228282930318fc5db405b812a025c01b805a922b38443c2460d9542266a2edc28f05f907ce14781f30bb6168c51541f38ea20a3c01881f708da0bdc1298e3d0c1a0acc1578c0b0e9a07cc0c481d50b52134c0128ce3019e10520f9c031051e302c3a684cd031207542d481f3004a1054671460d851e11b43a88047186635f22edc5db0ea20a3c3ed8ff703f20acc3a685a9001e011c17c8bed00660e6c2fe45db851e32bc18882c71fee0abc17b81cf05fa0d04019804701e239ec06942a7854e129a25dc54d0a9e12ec2ed90bd0065069e3068693034d21ce61889be8fb70bf417b811906911ebe2398bfe8f5b137486784a71af248d23bcc31705ed1cbe29991c68e472b747c6414796ce051a38bc4871d8a126c6cf805700aa3b2a304c1f90e2d0cee372833b0f3517ee3ed896684ab00cc0cd90ad0dea09522f9c54b1d9d17ae2d3819b199e1802261c5a507b212d68ff854907c344ac26191fe850f17442e78187153909ce368891c83ab08a40c441c3a0ee1c8a0dfc63918d5045e47788d70e1a253a02ec2c3022e01740df800f052242c20dfc1bf022e014c03280450396397429585a30cf60f641cc81d5054609cc50a874f0cf2070c6d5923303ee45220e1c16b050e31540e1894084e7168c2fc874c83ab06fc1eb839907b2045c02281cb1cba0b0c13986cd0dea17ac2fd803303aa074409c80a504f21b2c21c8dab0f3214942bf8ce684e70b0c30281bf022e168c1f08601055a0e641eb800d0b460114161828f0cf2229c66385ef0be609cc8c743e1837e0e6400681991ffa0a3c66341c38f5e2c5c3ac888111d229a47628872837f045c02e8065008a072c72e852b0b460b0c0df86f3096a18143048197001e103c4db82ac837f045c02e805300ca01140e58e5d0a56168c161867b07c212d430285ff0c12182c31f8199032e06fc0e1800f0f5a00cc89f88c706660d0c09c83850f72136462a872f0ef2262c4c6898112ae384c3ac477998aa1cbc3d7875911021de428588738756268a397c9d7131e4a5444046058e920ab225ac22902ee1b2c007843507390f8608b805d00ca01140e58e5d0a56168c16186cd0cca1bd401984b50e920e741f082ac896b168c16184b5055a26dc8f04527832e05a225ac1390b460b0c60081c7838e4b720e7c34305ed045e2d182c3056a3b3408b8139039e43740dd41cf822e04e40a18125058601140e590f5086a0ad40b58e5d20ea448c032867b039e00c437983db08be3cb46528f0d0a4e31e41438b171685073e89182c31d9a00cc397827308821ee41be4117858601140e590f5086a0ad40b58e5d20ea3b3403285a30cf6073c13981c7036a0714300860508c202ac05986cd0cce0f0c019807120c212fc08e811705f612d47178ee6896b315414389410f5e2c5c3ac84b5132106ee2ff81bb0c111ebe4e989c11356306a397c5a30bde065401941cf85860dec89181cf055d17be82f824b068600ca143c9d71386263c8a58759143e357a0e7c3330b460a3c82f8f728397008c010832500ce445c365404585860c9c022872f039e072c35789ff0d6204f47a28067177a0ad4891828f0526003c07d828706f6424408c834b01ae104c0ca428784e6071c0e28c65022e02aa0e7c327058609fc52f41cb858601143978aed064e019457287af039e41d415a9117055e3b348919201189214ac1498f33136e17bc87281cb09ca3adc72041cf95ca1ebc16180450e5e0c9c032806700ba44dc0e78a970a560efc2f78749055a08a490088730aea4acc5da80d3005a0a1a439d233178917be1df800f0e9a0a3c1b6839923fa2f121dfc75321ca0db62ff915914a5073e032804500ce2a5c295805d226e003c57287af05861cbc576832706da073c3a990e5073a10d497092eb014613320e7c065008a019c54b852b00ba44dc00782c30e5e0c9c0e782ad0e9a08a42f792010739073e0228ae50f5e01940338a970a56017489b800f039e00bc01891491789073e1518065064e2bb402282c30e5e2b943d7806700ba44dc1b687ad077e00cc139837b013e073a1dfc327008a019457682c30e5e2b943d78067152e017489b836d0f5a1d2409c9059077e2f123d6c199037e300c019436d80ba003c03382c306660db43d68af3055a3d448b9874910e6139448a8609038644fc5664915873247f467d4873a1ca3c2c2fe8acc8f5b0b0c0e582a30f5a02c464984e48f5b0b0c04d811d19263de2397c74b0b4a169c65a8b208197180423086fa808b2b94576806505861ebc02284ed01961d4c397800900160a4c590874d0bce490a397c32705861cbc3d682ad02ee439489547ad8ea60a4487284cc8e5f1d4c19382c301060474088837b038e245415640cb95da019402286390f5e1eb419382c301961cbc4398ce70c720ad415781bb0e96254409b88e7160e1e64366860907864252439c05318591cbe06580450f5e1eb4193806505861cbc15a903509fa3064546472f8c7208a40bb81bb077f0efc27d9201082619ac3328873001d))) (q (ReplayFast.packedGroup 6 0x7d40ca40518d5a2d2c72e859d00c24a2c93e88c7001e0314031850109fa12ac72f905b257a24ec661874900a1231e20983b51a6101865cc86ad169639742ce8061001e3e8c20989cf0a4a150c2808d850dea03cc07789dd118e4af430149dd96961ab42ce8413032a417c1e1895104822efc126874913b92efe3058bbf0eb127764ee875d177f239c583909480c31ab472e8b4b0d56167406284fd0a8e150c2928be70e9201840288087177a3302441c48511061d725ccc6ad1cba16745cc80090016031427e927d0f5a150c2a3810f0e9e18dc49d4b998d5a16745cc800f1f46104c4e787ad021e1d3c31b824d03292e6672e8b99021e01b41f34b99852216745154b4b9f7a397406385010a4a2aa6209866b14222aa417f4b2f8d52254a594c4851f5d2aee2428be90eb927ee3198936892f1cfc3c284970b69260687190fe91fb0914865408d8fe20232468c59b0c720114725484980ca36a2416c7b518e91e366ee88e11e3e19c225dc74f1f7101f603e8e3a87c30f641f044b9801a0f644654481864a0dea065c75109b6288c08784b9019639ec220803286e7032c323806f09ba1ec4165877e85ab191c1688f010f6609fc6518031186d0a4e3a884d325e507065ec81c114c9032e02480cb1499070629283c32171032e03780490e9e18fc16a89eb09a6137400a89b917320b2c81b917f0d821efc96f80cb03b205ac1498301055612ac1cf895309760704169cd830b790a4e1698293181d0b4e2708181001e20b416984ab072613ec7db81ba85a701b4251802713f6120416940cb86e6138406581b5055a2efc15a8f33105a37d2270c74b181e38ea25dc94f0c46070222eca2f0c050efe8d084a485ab138416a8eb480df033c087806f077e11744c08a3c88bb0b5422e44b989b601fc779445d89c63ad21dfc06f077e043c31f84b909750efe087874f18b50d564b58957141a2e42037c10f0c7e26e44f5878d1c762124037900709cd01be3c6806f077e140a037c10f137218fc3a78355105a008c037845c877f043c3c6903508ba00344248e3b13d626e431f9023077e139a22ecf3308ba003a424c2cb021e27ac3a7863f173226e42b68015206e003c27d882d880e0d523c6c2cb021e27ac3a7863f1732033c02482930f1a15b43da8b4a8f1b043c4dc84ba82c31d2c025c29119ed01260b0810f0e9e012402587a70e5b138c587404b82c2033c024804b223e39d42fbc94d0abb4a444a744bb929a25244a0894f2266251a025cf851cea0584067855c809339d40b0810f0e5a27ac165863f00963e1406780490f1a1e9c47e874f00163ccc5978589002a139c49f84bb09f613f426783f3008e0f0c2fb8c6903ae0c0412b894f24c239d44168abb141a2342416c949105a2ca4424835d025e251a594c861194e2ca2396c161021e01247c2878d0f4e23f45978161019e162473a894f0e5a49844a08c2912e635645c84c29905a30a449a9133125d30a61d58ca712ee219c4d9404b9cea01240258a8d09f92866599894e93d71d3c7a948fd8092058450c810e8f1b05847c280cf1d0e3112396c96312ae24344ae896512be18ac492404982c2043c71d80490e9e033c3968771a3fa1d32396c161021e01243968771001a38ec31b874f0e9a056c51b47718c6e38ec3a7800f0a0236ac27d80f3038641dc3c883d90f4e155a396ce7500921cb46248c290f251dbe0118c491e7d1cb60248161021e1d3c06791fd0e5a42a4007472d8092058408780cf23fa4542325c5a70e99117616589ea809339d40b0810f0e9e01241aa84071bfd0126024878f0ee2058408786370c7e1e4c3a78f3f065e101c0378f3325321d32024ce7502c2043c3a7843506aa18dc3628c4904561e443b8804886ab0d5485d8e391d550f261ec8a3086ab117437d91c9005a38ec1e4416182c212ac325879306aa0db60368a9686ab39d40b084a50e5a311c3b7864b0f2612ac91984350d8a08a43b987651a4e34343d387a920d63d6447e836d24c2251c4a78ca706a9192e0b0872d095648cc6238d271a1a1e9c73a878d20d63cfc1508407001e4544325817b1a47253c617caef12850586686872d188e39d48e084a7185e1dbc3b28d23222605848e6893c9a47377427d85251cea32fa686c72d188e1e9c3d48e7512f225dc4b88d3d238230bc6914161876a0edc2cd8d0d23521d340b092729a7b1cb462387a91cea1e9c4b8897712f2349c691cb8b12d90d564e68999138a3464904852d0c2e37e41aa436d801e1694255836d073237d2684d051203d341612781a099f71e9c5264c078276152c2c0497d9e6e25f25dbc697061639fa5a3c3df08a615f2529c0bf05fd01360268890941f19142d090fa912319145db8015168d0136040859b0ea219145db8e271cea33ec6848a0f112245bc7db84cf14a6003c026874c94a7301c0178a5299f7389c322859b07b2061451b4cf7852643944234ce395d6250a652cd05128531e62d283c898d724d48b1892a98d30b2c15749a5932e14d44d249a39c42268a121c25104861cd2632c1430f6e0e12616c73706e61cca60cc3b50ba9302e52891769803165c43b81550bc12ffe1d5891082f7257419a817a908f211c2ff4bed865e36724d5c29113552f7e1648d22962f0f0c58b42858b360b2c0c28da903b208940c28284978b0f6495247958f2a) (q (ReplayFast.packedGroup 6 0x22d40e0441d915610742da44699296156c49f87011286382c19b8e9a84770b2c7678949129a460466b84690c8e08ec4a5877f128e202c26988191285202e3be87510a6d1dfe3d884dd0efd11a649f890b11ea248c11d894b129a004449f884512861d44269877b0f62251c839812f127a0a3c7e9880b10be22d404a809708d22d6c5328fd9006e4aba422c94b129a0f3440c89470f6213744228fd31bb5206640c894a9d9f3b3c4a486110476252a767c94905963b2e49186130442252a29bcc23128512ce246853700ea12ca01dc50b0075372e19c8dca9d873e243c44ec180463ade23d8e44809f013c4204e9b879a299470588bb06723a164328d75084939fe3a884d3182d390e3468bd91c16390c5324e118ea6384273dc0cd13f939be2438e6587563b9222fc45f08b213ea720ca7d099d38ee3db8a2f1dc228bc01982770e69070e0bb85ec80fb1d4c89584c700fe01f40e1457387b20f6c3a985729c7314fc7e04e2f8f6e28fc1bf837d0282388613e80269c2313441ed84c69bff3b4409a4a598dc629626fcc63d04fe3dac39b87b72089360e29d8fd68f4b050c3db87a49afb042c3ce4d3f89ba3b0a69ec7af0c0e228a5dcc4dd05522ee23d6c5d1030e05fc3d64d319962492a693c4dd1582349c4f98e45086e114a689c63722dd181e15c80110b361f543038d131609292e3208a4a8963167c925403f910e22dc25884b715ae00fc7374d0d91fe3be42968deb17ce1fba67bcd0f24a1328e23f802f08aa4a3264bd1751fc1113e22782350fdd31d679982b298d3188c349816f1abd00a624384f509e6000c05c802907f9311e28f8c4580ae29da620c05323a92aee3ae88e9150e147496a8aba98533c843678b591dba303e758879a98033abc76f8a0897d328245f3c33918812efe36c8b99866e1e6a5cbc5331da215925c2c0e9094100ee534803b1d89179e2f3839a96f739741434b2f8276160a57ec0651c952afe05e91d480bf137c2538d7900bd114e23f84530a92131a095c2b90255069e00e81a6918f1e044634a6b8f023e4a507cf3314d50a5e0068a0e82d3032414b40d7852205a2069c9b91709030e78d8048801f030c00740bd817a003a064c0c9001d017e02f800e808f011c0074035806a003a005c00b01ad021600580848013002406940838012020a284c4870a120e9c5f54481858612024f7c6d313bf1d9c4a249dd8e4625124e7ca1115f103de07b80ef0c1126a60298ec4927723d449f416982fe05a20fac59d03ea0144350914d128a246e92f88fd8a6a250a3b9c57f0ee6160a3b6ca63129507d672e86ab0eda01b40fa82c7147e0ad43c5c5cd095507d63b680511cba1aa4350926103ea1efc8bd84d31a52171c25241f5a4c201b472f81f48edb1a848e786a10f16253a30cd11b130d178e1c288fd06fd07d62f181f512c2269491645e38c1a26a20fac6d31a9d014672e8b4b00a2273c0fa807b257e01b42f185cd094e1d243b682b083eb273c5a586ad0b3a1d3c31b8be703ea18641638a811ff23d6c0078413123518665a589cf0e9e178c31b893b0d521a8402887bf0c31231e463922a93ab0ccc1bf48c79f5644bc4b545e38b3a231c2f149cf965e25445a5893d0d4201444a789471b5a23a454389ce93a7253c4a389cf9d2637f44c7cc83238d24ee2ce893b08263e8c1ec903312d346540ca493b8b3a1d4c2f1c74d0aa63cc20fac4110de6325c23040c593ce2b3c47480638a622a1c6fe872e80a32d2c06288c700c62e64028859d03ea003c3aa855283eb1d545f340c58d4203144a741178c361d62062cb9912a2031403180510d521a845a58e5d01b2045c4b089871396265c6d688e911ce2a1c594893a822f185415b867b0da607d408b875911de235c386879b16f6095c1998141090107d678988fe822f1b4c30a80d90cf61e1c08b89570eb23a9c4778acf11ae1c2c386900d0f35045e33d87850da618546f48117084e1c2c78988d4822f1b4c30a80d90cf61f944f388ef11ae1c2c6fe87991c6a1e6a062c0631732014435486a10ab62d2c2778e5d01b219ec0fa8117018a267c4ce899712b227bc30a86d311d223bc3cc8a8711ae3e947538de915f9045e4c68957131e045c4c340c58cf61a843548e5d01b22d2c5cc805100c603140fa89510eba23a44738a87090a3ebc2f18961139624ee6fe8ea71bd2282467f8c408bc71d7447384851f5e23a453488ef1172235c30a86d314c62b3c74d870d021a08f43f787f316b2208413083cd18020642062c0631732014435486a11696397406c867b018a07d64ea898b13a6271c4b28b450f0e1e14183851d16b22afc473833b13362ca40bcccff18821fba031ce5d2186150c03184fd082649ca062c0c500a2252a062c0510d521a845cc855b169613bc72e80d90cf603144c68957131e045e4ef89ef0da623a411b8a870f0a37a489440c5973219ec35086a91696397406c80c512a6254436989ef0c2a23a447781170f322a1c45c8a9f1d4e37a42f18e430f3503164b3896913de185436988e911de1e6408b8a8711722a7c3c38ea70bc64b0c3cd40639732014401e86ad0d56150c27e89d91cbe2ed2030c17924b101462ce805100c21044335866500c603143a98552818b00cc0cd800d172e1d240b485c907ba180a031c0610d5a416a030c0510b3a018493e92b880c3) (ReplayFast.packedGroup 6 0x39ac47c885115561fc427a82e10082041c675440f809e251c4a285070ea23294584821f129e170c06886eb087e25248c589430e921d1c1f9840f080a13cc48a87fb0d32240c5558789066627d4180893d1c1a3d9477245c38ea2013c8c58947043e253c4a18dc90e9e1d1c2e1894d03ea1d941b786eb128a32943388ef10a0e0fcc7f688848ecb1d3c2e1894d03ea087c4a78b090c82013c3a487471a4249a45d48e8100da327461d8765094d170e02789470ea2250c6118dc8809f087c4a78b0909ba1d444a18dc90e8e27cc5d4894901a2162c64485c30c16013c4a28ca50a6a2ff4366910d1081170e10f894f161213744f98747175203444a487b1211a242c2ad8751128637243bf85c3059624fc75b8ecb1246009c56983cd11c61b348478ad901fa3a1445d4ba98c822db63618286843f2c243c08751128637243a3870121662bbc4a384dd13e6433c0c385bb128a0f9c420857124a235e45bd85c30456087c92591c10e921d1c3ed91831ecd2c263a889430e9e043c4a285351282142c62a8dc9079a2ea46da8b0916da22141d38a8710ea13d406e85350b761e243c28bd91eb12c261e68b089f6f0c440e748c7918e1e127c9c6270c6624c27c8ccd7182536c66d88f1c9d83043c846884109ba3b041dd496792ce256444189569f1316942d390469f0f1a3c4a44f858c3a271a7c1cf331f0505760ae8cb50b3e06227c1ccb5055d3dee1938da31b3a41c2542c7f118222a127bcc00d1bc53dce120837a9ee33a5c8434b65870a089414140bda46a02f407d4b0d8c5a2e024ebcb651d8d052616686370e9e2c344eb81490ed61efa7b2c6eb19b93d6610b8f289ea7174c2eb874b0b42167c3618a5f056507460c282c304fe190c7ad81d903a23cc488b88bd002a027c44d4f318586190c0c2827f03b23d6c1928a390b3e440465a80149b1f1ec42ce81f50ace1ccc23c8d8f0ce10b7627a82dd0f393cae93991d48c33272c30c9304817f07e40f880c9017e10240134f27805a1f6a789c5a30bfe451490288dc9837306c4a94f01a31642524efc9df019e353a779c5d3072628da60dcc1b12913bb634789ae99db14746764c7589560edc1da8e5518e93b9e25884aa9dcb0be4770c00f004d3b6626f90c700d2433a767c333147e11ec53e858297b72f6c3cd4e9b87b2288a6b3c32720d10e36350838c95cb121c5f541298e9e168c35485cf1ace02040948ae484cf2a7c13345b989560e7c2dc4e818b3a4ab273fcf33083139de1628c649cc70b0c57948f5818e23d250fc98b0d1e26122b5c58b13290efe2b583be936f26dc8929250871b168c50f438b87160e32721c5111515388e619924a9bb70c145454d978ea6365a6e3c75914b61c426e1c59105170a2c3fb4d9b81f23c9c20991d481cb039407480969a8f1a2c7214abfa08e2afa153c2a703e5344e067810f1a26012204ac12f05720252667c13b1db11bf666786fc8ab300c40168558995b0b2c6564d3780ea01cc4fc4d2790ca236a685c49b073e26da681c03123412db66cd8dc290cb0ae40088631025e11cc4078865012e351c414c05316d9062e31885ff0c020f0c0c5882899f7166c7254bd38e96169c2d2924b253120a61f7882917492f462d285a7249521ce31882610d2e2dfa169c50510e50706169853f02de28220bcc3ab2086121428e851f02f223fc45681c118d22d620bcce711bd205e25d0c9011206235c4528b7f04c2049a587cd0b12992ad628387850a52371a422c4dd15810f1e42283c7066629f45d04a2389ae1d4490e84cd0a964b2a25cc637097126de31b8d0284d31d442d1874d1e66012c20983d904d226da50fc6e90ce5287652f91d491eb23d42368e6291eb033450e48b58da23d92458c3371a6d22be6c187ef1d62388a44ac3b51e65217e41682b0908b4bb41e3840b0d4a140476a91d6905b402479944b18b4212c240cc74b18323cca405c923143e24fa0c1c18303a50d7606d875106ba349a38bc3d922050d7626b80db0ea20d7490e84cd0a96419c72f435d8f4e0d7452645e79eba07ca1aec4d706ba130c7998e5f22a2492a1aec4d7094a036c3fc8393086e3ccc1ae85490bce465a1aec4d713e61d445608ab5218239e206dc4d71eee20b44a780db13ae0d7495a8d4e86bb275c3a884d714462c3c3d3894f021e1a141ae89528d0b0a3c3a88af886bb0b944a282ed8a162502172c93f1246252c4a691e91f060bb206dc4d70ea22c3c3d3895305ca036c4a789491282033c1ae850b12890d76347878511fe22b44588b3281b7036c172c4d70ea233ec58740db97a6135c3a88b0f105a24fc930863f0f4e24f4305894f0116156c4a4892319ca254c4a0826509221a3c1d58bd111fe23e448286d70db222b441d87d90b6a0d743a080db05c9185e12991ea8a6f4b2c1ef44918d1e3eaa234cb3b08fd10764c389890c2e39da16ac50b0e2d08ee1d58685221622bc65b41c1915a21f42da849f00aa3a02068ccd7129225340e080d1047639fc4a1423b9a7e252c36d902f073e2102068c7b301a21d3c31d8a8081a3252c30889470f660344491864705aa34a43669264838325244a6918119ae3b3c11d892308d20884068c94b128e034445a81c10a6d03464a3858d11562a1c20e85b516f21e144a1918b0746146c44a849101a111a64918d3f129616344858469083a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43c06780d322711e8e4fe8311051e40d490340cb819609a2028c0cf00a226da33ec81d10dd12a67058f2887f3462c5d643f79bc2373416a43f59ec600844c841dd92a607741fa83f6846308c421b8ca287ef1e9c7a18e75161e494a1fac08112a507764a9808112a624fc0ee8b371291077e443927483bb030c4a28f051cea01042d7884513823a0c163860b18aa07741448d6716422504501816b00a612a20eec60b1cea2c3c49e89a3129a253c2c6867d0fea077c461894103ba2ffa0efc5af140638020eec65b0cba0fdc1fc83f503be07840ee8b090fee21e43d187e50a1a256a3d1cd950f452c2614682df0f8e1e8e3d1853b13ed268e3d380410e5922164de89a3171d1f2e4428a69173a12741d287ca95b3032417c4acb9b061fc44fb4a0f898e44ac08f8a0e9553192c9254aa39e1e251254ecb0f0f352a16450888718fe2c5c7874a6d84924a6a507c0832596283a50dc9e30eb90a461488fac80f7010403d863722f2166c0678cfb24d21d148fe49ef8082316a254c3ab14da357a20bcfa31e650de614786370c7e033c5158f3b17a22f4c3ba84a8838b2cac78d8cf91e0a0c9c4f78a1b0d5227fc35786b100da0de47bd8bdf058a43dc09e84171cfe447425580ab072a07142409173023242fc005437980da192400a8a85095617041dd8393072a00340ea84a7058610642758ecd153a0de40eb8d8503452a7607d92d91c7a331c8f384ce950b01b452082b50956129c3a48f3306ee0e4c27580fb24be38f46374a53858a469a50dc3270f2527be7828f1b1656450c1478cf90d5227fc3578cdb00da10641b38ec91fee3da24e7c6e51411263e1ea8c56808b0c9c0228792900f201c3f948d986163f7c47d4179954e37f40bc48d3a2ee11e423d8ccf0065219e4698a87131d0a5e36b89f6850b0eac43341f5825e0eac31184730f5e2b2c44f805706c21a4446c41498732273a052c0410c8a0a5c1658185195a0a1400a80a50292400c88082b51e66489c2e9822b076607d43634285830a191416582851b6d09161228c36939f0f545d549a1851e3a722bbc5770af2178a227cd39076e106204bc44f16b102564d08b6e80f304bc15c809500f2025a496c52509fe339a1fecd6f07f924562ce805119ed241e2ce8b7a8c970a4432548f5a496129a460c8c1128d1186018874d1ff61182460c949127e253c485892323163f9245dc3271d19210e1ec8d068ff701ac164818510bd1dfe61d8d71261a11f2375c3b70dd51d9602084dd1495060e11281828eaf06144f582cb17ca128c42f475180da12c49088026882f01a407d4239823e2cf20d4c7571262241c54e41639e66290a0a9c61502a61b4c5c6879882a718545c78153162a23020a9c61502c6298c08687f3104227dc3698cbd065208e447f8901116e2acc46b8b5b0eb61c340a981a9032108e63c3878501da082c21087e482c7164c3698ca7153e08e40b18e0e807b08a401e83b504563ccc1598051004a423420b403d89562104258803d1b75105e15684a317de2f0c20b8451005e15f42bf837720ad1d3e2cf85a119691bae35a85d68cab05dc73145c39fa623a2244c0ed1b0d0ef65be894882d3422c3ac40a9805a0334054800d02d20a3c68442ffa1162f220b4d0210151059e66b87848153033427e81671422048408f80a91b55059e50880cd1086048417f816902ce0ef4020874c877b28444218121019a444c64684ab060212240668e7b154601ac1de89528913033401784890caa28442e182ff0e8e13f46d5811f0152105c0b4843502b24942054c0cd05f2393c20580a91b36009a32ac65516963b5232ac00d09120334016828f203d170e69789cf02d115ae1da89cf222512260668a1a881f1a343458b5882c7058c469436f82fe38fa18fc8a115090b866388986843f15ac4cb42158756291c2da821521b1087649b892b125a16ec499404fa58a25c2020cdc90082254c73a894f0da6013c49e821d0186313210ec7511286251429a804112a639d43a7925e809f01044a98e75129e1d444a18dc9009e1954190874911e9013e02089531cea253c3a889431b92013c32a8e750e9e1d1c02489ff179d013e02089531cea253c6e4875113de0124205831f004d01063a889431b92013c4a3918b008225146528507043a0fcc279836f111d087602789470ea2170c584821f129e03444a18747043a2e24665421d9612087c4a785c301a2087449e82e103f207c40278947008225142838749081e1e24180806d1e19103e0278947008225143a889431b9223fc1b7c8871de90b863a487470cee19e46448fb514a6423a10ec04f0b862c2410f894f01a21d448c58bad127e1d243a38c9d1636332a020c04f128e1d444a18b8906de170c584821f129e03443a487470ce619c420584130082009c6aa821b043a492c15940419612087c4a785c301a21d1c1b78671082619cc020804f0ea2103c170893c881f1d243a38e4903f2325491a8f2a86df01042e18b09043e253c068804f0ea2462c64490bf05c224f40638aa885c3013c3a8918b16121d245d68c9d127d0106584821f129e170c06887470dd601041b78489228e1044352850109f6276406384ab1992003478f40419612087c4a785c301a21bac21f8dc91292162c02789470ea2462c4a18747128a3294283840f199619c406c867b0f0a) (ReplayFast.packedGroup 6 0x44e2052c0510f02125403d8041014a041c27182cd0efa182c117810f019e3ad449e92611286252467289230d1e0eac8218aa71bfa147c28e81c10f3908be4a189450a16410c4a44107814a01443c08495045e251462a8106845f020c24a80cf127a08bc24a80cf24c224f408780a500a2020c3c08949127e250c672849120862a9c5f3879d1722241428f851d0a4a1b343ec825d047624ec1ac423b808218fc2978f12814b020c4a74051843e18dc24a878101060294020805103e7012c3a640519286125404181f3128a033c028422f961e31320f9c21f0c6e07cc29a8e68843f24fc0418495021e251448d894f092a043c4a2850b0f02020c05282e50d0a24f495a8b9083e712545da87810106029402089df0d9a2c3c5fa819d049e092457385588107125403d80410536043c4a280831496403c32084d713be1b346c7923f0a6a499c4d24083808201ec3d8872d053607cc11784d70476087c041802f0a960e6c90e423b899a132c2a4839a843f01ec14d87b1045e135c10f81f30e9601043968e3d047600c4016839b2596131c2d6852519821e74128c1f725fd08ee26b87b1091611e41cd80331446411a117c04100f61ec4396821f092a0a6c0878945186a094433d823b0eee0fac117846709721ce414080211c8908ee03d829b0f62010461a8495021e2514128867b03e6121c285821f047616a427f842300621bb429b8735082a4b8a10fc1f3092a01ec14d810f128a087c2d58cd704a1087e0f98041182e125403d829b021e251416387b10e9630d446680530e4619ec171844911fe06244eb41f3892a01ec14d810f128a142c24380410f621cb461a878103e62a041638c171d06094433d8cd705c6223c47f8ec70602112447b805305a64bdc0c48879055a32bc144893d0fee0b7429a821e8893009413e8e2f08920ccc60542d3a06a0c043d8860903c624f40a082dd070a14943988e7883e70b4c0f984ff80f60a6c26b8495021e2514285848700821ec461a823b04a219ec211853709fe156649e893f11fa2eb229bc02521a913fe1478041186a12547ae87db03e20a0439a86cd13bd07ce169807b0f62010461a829b16461cb427f846708f611e401980fd07d614dc45681f30ab2179c6158b511291156603d84950536043c4a287b109fe11ec1698479006603f4020846707d614dc45681f31f1a23e443e872d186a24f424389491216248c4a58dc31b220b520f9c07b00821ec43968c3519ae179c66b8537008201ec3d8872d0536156447c81f28ab321f424a810f128a121c49e89491b861a6c16a890a83e701ec14d8495021e251402087b10e5a30d43c08ec7060207cc672453780f60a6c24a810f128a142c02087b10e5a30d43c088ff1f1a3b1c0b38301042e07cc49e92610c3247446a78309155a1a644e743eb80f60a6c24a810f128a09441f587f113be1b944d244ff85a612e403d829b0f62010424a810f128a142c2438c35091608ec128867b034113d67b78ec6897301ec3d880410eee1254366871913be122e245854b0b0a044456d448b963e00ca169c07b0f62010414d8495021e251416986cd0f323c3c292894309ae29e438c857c85a7125403d829b021e251402087b105a60b1c60b827708921ce433d8250889315e423d923a85a700b4018807b053601043d8872d05a6135c2248525243a14dc265444980823ea466042d385a608be03d87b1092a0a6c0878559045e251412883eb08462c0a1f5c07b05361ec40208c351646125408789450a160b8c47f8ec713be085c4a486990756442c43f8b13127e0fac7908d83089a2822211c07b05361ec40208c351646125408789450eea0b8c47f8ec70602252424390d715c10b8e4a2850b09150b4e24a807b0536043c4a2850b090e01043d88c350476094433d8735048219ca128c50b090e3e3459888fe84772c8c66b8949119e08ec4e241a18ce640ec39c419f806611e42a4852082bf152479141078a16306a06fc50b090e223c47f80df0f0903fe550891280a301442fb40d3833e0684682825119b902e696f803280f7125405c8945021e034c4a381070a62462c292849501fe02e44a28051021e18dc020878122f2033c49e807b176a12e446583db09fe493c019822f129e25348f4892310ce2d82083c49501fe02e44a28051197d03761cf901c80a3043c2cd80508173251c294848701fe145408380b909360e7c92f8567247d02e64a380ff020e121c28a80b90cf6342a05cc51518ce240c452815e807300e406e80b882bf14a424a8bb301a6253a083c529090e145443c887d10a223fc3c2878901bf085c27a80df09e6108c3ce87990fe2041c2248a0881ff251c28a82e3128a121c29480ff1292252c1218b4110f221f46088ae30d321a6c42887e50f3a1fc427a810713ed03fe4a382e3128a03fc28a82d302be23fc245c87d048730c44a4415f8f6618ec020878502ce19ec4f786e91c561ccc1219045033a057c33a42d385a6122c4a742d38a52145447f890310fa22945d982d289172b1c4a442e3928e125428a810f1292034c59f894e81ff25244a3851501fe25143d38903114a23e441d88ff10fa12540679261127a0eac6b08d4f1906126c2508743091624fc18282e281ff14542438529129230c443c8a6910fa214444f88ff09ea15943c2878901fe085c6bd47a7892a)) (q (ReplayFast.packedGroup 6 0x251c026810f1245033e4a3804d019624ec49f894f1246242c02080511282033c31b859b002211cc0c586cd021f349c40540cf8736251a03ace750442254a026c075021e01d402680cf128e250c0bc895315da24fc5858081127905e6380804d1286033c4a380750c7e01040fa89490d1e2ad45c389450d9a2c3c7a481790bfd07d602889410eae01d20bcc06f08be42fa026c075009a043e4dc894e809b01d4713894100a2254c0268aed127d013606780751c4e25040288953009a25244a380cb12160104040893d03ea0bcc024844120663d2c74440cf80ea0774028894109ba27aa03ac041019e01d44a381dd09ba05e43c08cad149901d64a5804100ea316c1218d2280eb0b342ad918b00ea39d492f4075859a250c4a583cd01960054485855b231624fc08780cf0082254c28c851b15de253c32382cb1ca22524068858b0c2232c45718b871b6e1b940b58d0d115a221c2db84b70d3601d450442cd819e0a4e0658aea821f0b341e7810f12a6033c4488293073725241cd894e821f032c48583cf127e04bc1e3855b2316043c4a143cf878e156c0208c5b0486253c8c58943113a49d21e3c55b129601041e38c5b129e090c168d18b159d090e16880cf0082134c1218a82878f0b342ad80cf00820f1c8c584d313590f1e1e38943019e134c166855b008226b21e3c0cb121624fc09782cd12a6252c2578ca5178e33948e183c724bd0b362ad80cf1cea389c0efd18b24bd043e2b281df1141033e4a0810f128a01440ee80cf128e254c0408dbe819f250402881dd128e254c02082d11dae191c4a7894b019e0ef2121c6470c8a01041688a6f1499032e8c080ca819f389c61740cb80820b341e7894901961dec26d894100a2254c73a894f03ba251c23989431a2e25147a1804881970ef44a0805112a60f3c73a894f03ba251c23980cb128a0bcc68e856310f6090a065c94100a2254c3d4893f1cea07740678049127a032c1fc43cf859a25040288953077a18dc6e289431a2601440ee894712a639d44a7894505e62a1474743bd928201444a98e75129e07744a5810f0f290eb65878766873716bc3c08701149a188c34787010ab624fc028894100821e043df839b12160e849518922874311cc43288db183d0e6e028918112810e564a589e7077a07444a74373914223fc60885630f0a1e246c68429210d0b9620985a31f4612ac6648393217e25a401942e3902200e216ec90925550b5623c847b0f6e225c51f8a7b0226050456692e685a71a5473042b98e0a111490f878685370afc6a64269830a392c83c85d30cf610ec79991db076a0e540299035002a0eb4280804512a627744a0424f8e9e440211dc507179108be033874f1471087e47888a5172d08761bd872906fd07060968bc6831f1fc4580417980823bfa083c4dd008221042b58d791a5e475a06dcd831c5a1fba052cef112fd020e028894080f714d42c58a49160e2144247818f07a23c1c27983cf07f901be2ee920480a301ec24a808300a201bc4a780db020e02942d1810f045d029603d8083161e01bc16680510e9612540528179021e0dcc0c9c5a70b4a32d494c417980f601bc04180db04762512052c07b01062c3c03780db00824a7424a8973172224f4067821c80df041c4a4807b0326135c02881c1043e251424a80cf127a168c083837300de020c66b8589014a05e20c9c07b00a2070410f8945092a033c49e85a3020e0dcc0378083161e335c2c480411582064c127817982f222b45a8417991fe3eac4bc896d121e05e4493424f8b4a168c020815f157a150c86f421f820e2524243850b020e01440e085a319ae30747c6406f80f6020c02881c10b462c3c08384950082182c5928a6700de135c4a2823b043b22144df41c181062234083c10700a2166c03d87a1043d041e24a80510b36043c4a280830b3a037e5878f0e80a3020c03d849500820144163929d0f6a3a0c4e0860b020e2a4c25d810f043a251462a80df11fe240443e8887116e235c0e0853524e907064cd899712261b4c1fb40df892a0144163807b0f6a041c25d810f128a0104549929d1d06020c7638f8d0602085c0e081870bc60504013841b01be266c4cb86d31c5a1e6c19992e90f4624f206fc49500f6014474182c70f6a041c25d810f18aa251429a81df01bd041e4a4804100f601444e0860b1d064a741638083092a041c4a28c550a1608ec5878653183a142c7638f8d06021a3c48f899b07562b8429a849b0b161f2c43c8eef206108ee285823b1f1a1a3c124cf0f133508ee47f887d1111041e028808300f6125405287b5021e2a54067804115824a7416381070382178c2b784171a65041e51f832508161dc2052c083014a22b408341c1856a0ab41fa8f32820f253c7a7894c814b125403d80411382182c74182c7010623fc4768301129a45c42c68ae080a3020c3c0849500f6014405284d7020e251408780cf13d609a40e088ff19ca23b20e0c083115a28620c9ccd7164a25cc58c89be820f020c03d80a501b6135c02887810082121c285810711fe240443e882511ae07044b989bf1232126c97b8d9f0742015402b819313d6299c4dd860b0ed238b46c18bbf1f7628220c9c9bf12e62c944989189057200445828ba5029a0b543e38bb71f76207c36c81928383142c61841078a16020c02880411f52) (q (ReplayFast.packedGroup 6 0x3cfa1a3c6a10b3a19cc3389045221d0c7e2d58fee861f2364181c7ef060630446d38b5886074b6c103cfdd18e502ee19a8f2f06ae20443f2820701750bce2c783d285cb0cd475c8bac85a30c1479a879c83db12c42e281ec859b0edc77341b38c5e06ca165c06b23350b1e2cf8c18854f1d4c2ff42a588d633ca12dcb590d02096a14ec671208a1cda00dc217107e2314187801b01d2301434e429586220a3c15982af0586062201bc0370f8d0a4e28c868b17910a16346830711f509ae4598c0084d33b441af41fd91de22e40fe424d98520c2c6f342439eba0edc110c5d5055612aa108c4d1219d07f63698aa7079a208a0fac01100b5077615982af030a27a20c5d0351d9105e630e86dd0b2629647058bd9021a2c0205fc1f703e202fc01984051e323b820afc65d0cbe166421084470fc504a621c8f38824f09fc161837c82270844135410f953223d2083c2ab094d04160a184df1c3e2f2c51f8175002d03466fe87ef1ce1033e2c58a591801032e13f8c64818703a47514007800e205a054c49f249a0162048c75d11ce3ebc55d8a08811f0a540474083849a07f2040c2c304d101d6374873680a32acc10f831e809b166c57e87fb2169012e13f837d14f63dac0898a2e8093186c1d740419e66089a01fc58b15ae4ac47ba403d807a01444a9403d807a012c024894b00821e0485980d1007e13743d8877b010201341f38ec1053a30ca026c049129600f4065804b010201d45758943009a248c4a4893f15a64bc44a2850f0a2235d45f44081808200fc422804a80eb010401f8049129600f43c090b30f62012c26e877b056e03444a4804d1246184c2c580cb121624fc97880750b523ea449e9261175a2e4467288271d861b8c47f8905020a22b43ec8b79025501d601f8049129600f43c090b30096137402087b11d82251403a85250a6a2d1c8824075809a248c024894b007a252449f8ad3007e1e0485980cb0096137402087b10ef6156c06883e50c26242c5718bad127a0a9c4a183cd17ce123c42e8424807f251c01e804b0092252c4a4804d1246032c4858ce30022184c1e6852d170e123c57186e51152202442e8d9116ee36bc01f839f1bd62aac3f78ed10216375c048403d81960134024804b121601d44a1894b079a248c30f8011008200f44a786410eca293c8c5893b091e202442e86f9105236ba01ec049009601d44a1894b0e0216ec5778945128e13741f38571020e27cc25887ad007a433a03ac0490526012a028c1dd019639d44a7804b0092252c57582d080970ef4024c04d1246032c485804b127e01d44a780490c6e2524040894100a2077414289468103012431b804d124601d44a78631009624fc05480cb12160104269835d128e21941d0884d140629146f285a307b247cc930404980ea02a4024802f0082020c04089410186251c2a5835d25fa166c23481110ee5030e05480811282134c041804d124601d44a78631009624fc065890b0ab621941d0810f109a280c6f282a724c1020603a894f009a248c065890b0022012c49f80a9095e012407e805112a607740408947127a030c406884b114601e444c87af100a0c0c28940c380ea253c02881dd128e11cc065890b009624fc026892304ca18c4008804111ae1f54589860716fe2c141f885b31291020e03a894f009624fc054804d1246032c485804115061df44a084d700a2251c4a9808124c20a146f289490c0e212a025c0a901061ea44a9805100962502041c0a9018639d431d89531a52020a061c041031602a402480c3128e253c02689230196242c025894100a218ac4a98f1b1299030e26b87b5180d02a602080a903ba01444a08d3f09ba2b0409440a981861c0402080a912a6049c067863719d2043a093d18b019601040bc80811981033e054895301861c044a38943009a032c0af88c08153030c8c58947128601240268923019e2524312868f00a2250407e804d1246032c4858b87156a1b5c36c894517421fbc0548df31279033e028894101861c04067894712860124016804d008218dc2cd8b8b129a0b1c5bd8f5b193a232c0ce828f00de2fd448a86cd1545030e03a894e809301d44a780410092049c4a0805112a607743d480c3128e251468e8b690317252431b8a8082f3139c1a34127809201d44a78041108a251c0258943024e254c0afc7a919f2057a093c075129e01240258943008221148c5894708e6032c48582c7009a248c318801102f218dc2cd8f5b108e0f0c1f78b1310c22a9c45188d50fe221cc093417980ea253c024804b128601044228947058e01344a48bd30d1e488455a89451f5228ac3258f33082637d4172415f97162532025c041058e013406584d318c6283c5e98716809301d402680cb008201240ee8051128213740948e9b06ba057c31b859b1ff200cc02587ad1772129c2f5924a825307740288941129e04a431b817910820f9c1bc911082f3250c02082a5128904a602081dd00a2250426e877d07ce2f4414e8a2a809304a44a08075129e01344918049129218944a3893f0196242c02088c11fca134c29283a10996280c59e8a14825301244a48075128e24fc4a7804d1246032c142890a809301d40678953128e24fc4a780cb009a248c48580410c6e04a4024810f12820bcc69e410f8c6e033c4a98129161e253c49f80cb1216) (ReplayFast.packedGroup 6 0x36748b98c269067134c502834119420d9c419848b1a4a0e82419c54f09f6100c1d0482d882213ea07bc479199a28d407b845b0b0520a60068ccd146a008c20a465d8c864a5a0c1c06d0a5e18e45f283b7076a009c92581970305117e22f898505c22e5230fc50b1692187a1b4c14106d248ba1fdc6610cba1b7c1fd48259e6642c492548238e9616ac2d492ee903f343c32382b49033102c33b444f830a2064227481d905a0aba406c2ad0e9617548de86469017140427d811b181120261e989fc900f0c443ca8efd140a00cc0668bcc8feb031c3e08ccd0c311f8e6fc8bae8f9737e433847c1882616a433847bf8686300a2d3c5a717f11ec61ed87b08f7b102c5d543a98f2a102c6f1850109f6046c1d447bb882228123dcc59b17c51e9e26c8efd0f4d1ed693180330a8e13ea3d9cefd0b460c7c33884110826102c502803321420f9a14bc6d9052d1ec622a896e8f2b168c37987948f5f149427d47a98f5219c23d6c6711c1a1ea620580268f4f381496845918b6a16f42c8821321b101f63a9807d0ae6132a1d4c033215a06520d3c4130a0105c61078c6d034e2de41d488330b2205c42de451b88e61e846d68dc70db223ac474851b0a322a1c636820f0f0d1e8e21c847e8f4336b452d8b0c8f2b1044338477d804e1dee06384fc8d2701bc27d469188220a962a284fa80d3433c0348e5e82070ccc6d688f1114a23bc46b84730c4e0d343bb8ac915e20494073810306f6095c6e3870f0d261a4436c82a48eef14cc29887970e1e49e454f8c4e8eeb141c47547738a52141c0284771881613ea3b5c4d90b011da609c8a2e8ecb031c2804757940a0be23aad24b13e6035c0f390ce8e9f186427e40bd8d0202f2398c3370a8119a647f866885170a2c40e472f8b4a0f641ce472d8c6a38ea394c4790a8a160a391c0cd0a8e13f238cc0c70e2f2d9c30c46f9867e00ca290ca3f08f61482371c0c109fd1b761cc8db888470abc159818505ad0dae3a9884682af09fc21185ec801f389431a8681214235140078343068228bc0ab845d219230fc1b58732801f18d43408a111a8a32043408a110b360be400782868d3b149427e468583b62682340c59f076a173a0f6c64303d919a676e8e0a83db061457f81ed0bad197e30c91d48caf18642804651855e0ab4327d035028d105e7d784168c9b0b1c92543738a520dca309c3f309f5051e2ed846d028d073e0168147039d179636f8a8e871f27dc435858d144e2d74002838f14ca17943098f748a9f153c2a680328a2f145c4ad46498ea6133c1ec8aa88c8f13ec91485008c8b35046138f1709f919062d391f2816f195c05b8eb08c7718ec4cd463f8c5a27ea31dc9990cfe267a31bc3050f0612e44bc88eb12e518c666b8faa8c570c2c3f246259f1e1d62311c9e107e9064e2cd819284db189c49c42678a7e35f462141a784ce09b200cc019034d070628d81c0809718f4025414987b20522046c52d0119187e24392f6809b18e402643d3863e0f4a0a9c67f02a505863a481608ae343bc4c045498ea615c2277c5491c2100262778008801713bc005441589de105206ac4ef01a9154627785508a0314044a244fb89f6251227ec4fd1289187692789448c33475c4a24611a4e62512206c40d128913e627c8944818303044a240c7818e2512066c0cd1289101e20389448a9f153c4a245478a8e25122a2c5451289150e2a18944882310444a2454d8a9a2512201c4031289104e20989448817102c4a246078b4a1d4c00683d9108d00a6285802880970b0c02541498b520522001c50b000517fe3c08caa8bf73e5c4fa41dd9e6607722f5c30725d10efe22a83be883b10744c5445388a6120a2f3d29f08bd178e96483f48bbb43b41fa45d38ea62f1214dc633053516ee15f8b268b6718cc52b41cf839e3c9a2d6c2c90ed5166616192e088d738c42354105858a04122c2c5a9131d15e62cd88488ae31694870456f851e3eda030c5a100c115ae3a589aa872f10cc1cb4567858643d22b1c5a3153506562d18194817f07e405f45378d5a3a0206bc5a101ad0f263a983c88a5f166c6d44503872644b227fc503128901de30d8117079a239c5838df700ee1b8c372880689e73b8c3c244ed80da4332153c5a3054d0e561ca916683bb009c52f8a41220e062201ec03d03b913ae01e926c89d300f46cb44e7807a259a272c03d1d51138e01e923689bb00f42fd44db807a40020e6c03d0399135e01e909689a700f48a144cd807a139216bc03d05ad12ee01e87ba897300f44bd44b7807a1f02248c03d0f71123e01e87bc891700f4275446b807a2672234c03d09d1118e01e84ec88bf00f44c64457807a1d52224c03d0c9d111e01e8648888b00f43284441807a1932212c03d13b5108e0e982cf002910860bb9258882f3f643f887ee83830c340e0406f80de17fa202cfab18ce25721fec94916fa252a1fcc6271e210fde01e90b512a10fd601e895087df352c26743eb873e3f9a1f3ca1115b10f4e33980bf0ce108c601e87bb04610f3e298872e85cf0a8c7114239a3fe08e489541938e96064a05bc0b705cd051e0ac92848147028c0a343c7954225fa1dec6671d750bf63a582fc875f118c22b857e811f16ac04743a19eba4b321cdcc85004d0bf62d48669001e0bf21bcc4b106ad0d767aa87da86af12ac63a83b70b9a)))) (q (q (ReplayFast.packedGroup 6 0x151419080c7006607dc2ed425d8eb223cc3ec88e914d222ac36c86d70ab60a5c12e82b722e20c7414782af00a609b212ec3ab11161fbc3c0825d090a3a643eb8aa104da083429180531abe106c8ee425d87561fbc75984870a12493412e87e5041a0d646348590875f35b45a942f193fe1ea2177c4fb0816104c84d80270e9e031c30441e583f20f9a030c0611299078e1d58aad177e18b42428be7249a220401589f70fde08344178d5f16a607943a08dbd1ad9062e2868c4480c3157403083f4814f150c27d4061814e002c4a7818b12ee26243168dad11de235c0f189bd00c2142400580611b063fd4333867b152e482470380d90e1a14e412e41e38016062c4c4894f1b5a23a4455862d03c6121c13680531fea3b2433d816b1abd01862a185ad0f2613ec27e909b06420bbc17891bd019a100c20392b700661d3c2d080610892282a0c5c94f014e002c0f183af2132062c11486d11b5a142447488ef117e235c5c78ca71fea199c29d8539066619ec54b8f690e1a03640ed825d065225d21d7c94f045236b447488ab15bd08a6005894083c70a3c18e80a70016150c7fa84fb09fa10d41d786c50aaa08a481a82ad09b2078a333c28f256d16b63bd8a9683170c74305863f1eae2ed42d681850a5e062c2ba40a7814e199c18e920d06662f341d683af875e3fd2333c0a7075a002c147831d1fea1afc54b80c7231a051c8328291055a019c16b40a7814e0fd221cc94f129a3d3c4a040a792923db400584e30eb2252418e87930cf623a4455828f0b6e05ac1d682ad1d92029c54681e38ede0c743c9800b03c602842bf843908fe114427d41e39ec6078c3a740a7814e11a2322cef1132511666df895c882b116420a46418c4e26ba2e0c75323fe132c1ec86411a9516a62d484090ce115ee205850109d71fd4066908e886718f40cb8602875f031c54b432f89c62c52196c4ab1bba1402150c66703ee47ea110cddd1efe19da0ffc5430177377c27d400b80160c7493080bb21ee07fc112800b017601ac110831d0956377413ace8709f507fe84680ba828b0cd44b240bb828a002c18e87af0176002c72a831d24c2102c53e84fa828b002c05d81ff1f9239543578221065e0c742ac8e5f05560a840a241ff9caa0c742058647075d02ee0ff800b063a1ebc41983f500160c7472a822103fe1704930857b068a106c197832d060202ec3a985f7040210cc2558ddd081a0ec440584fb0c3a13ac2a78a2f04ea281a05dc75d11e61f64474883d24c2251c91f879b235e14cc93b835906b604b405d45f78ea6192a2e0d261091608941bcc379094d15ee0db883a83ff002c18e92611caa0c041fa883303fe1eac35c847b127e459c47987d906b2095c5ed41ff80160c74930920d001607fc72f875308670a845e8874c83ff002c72a822109c60c74930830107ea20cc3b088f30fb203e41d781ff0bc50ebe255843319e907fe72a831d05560de4323883f0ada101c27e924b23260ebc01681fe8a4f29742de445386663da493044479e1e1e642948992881b14046a084fc877b21247fa43af801a3ccc5e8852686f3191c32284a486db0ccc11241b79a3632fa04ac9951dea26ea005c0951b3a1e4c7a186a3096e42346d1806d1cbe008401183af094e12ac78e857b0ada17046ee839301f613ec0058fa9036e115a005c00b005a07ec82781c98d9a1d9a0dbc28f0742472c27581b703920ef43014357975a356a152c43708a503e607c897712da2fc44bc40f981f226644cd8b9312b103e629a8aa1175a484c5f8896481bf1034152409581f202543c98fc3059a1dbc4a18cbf0a4a037c27d8a250bee0a3c8938a9c859b0db41ab422594fe2a844c9418998562e544a440f9812a0de43c98791096e2ae403688410e261c8435d867b07ea136c0c4839f1bba1bf204ac2cd21ee211426884a51cbe01b404a80150f26349478f80f9001a0e4c1148225148a1d243a984d7088e074c0d19289006200b429287a32145211672f806d21551ebe6df8946859b0fd41bc87910f2612dc33d82cd15721ae43908713073e37741dd83c90dfb1af437e92611baa29fc3d746fd8eca14a491f46bd935e46944d843798f220de425b42cd8956129403684d11089088672a86bd076e0b3411046d5821e009a1d7c00d1e66368c03682b3055e05dc16b414589a212940878ddd0b5632c433887530dfa1b540a283ae909b30cc69882b2831301ac7bb84ab1e3e00341c98a310e923d140c48dd286f31acc79f835706f21e4c011802505563342425ca7f12e121263c88845957212da420c48b094d20fe3c88a21063a191a419c3f721ee423415b8a3d063a3d1a36ecaa5129112e625c8aa512e5192631189e3097111860868fbe8867129c255856d086613ea195c7b9076e45aa07cc6c5004e129c07c879281e329fc41d80f114e60c5c195879d0f362aac29284fb09fa10cc205902509564824324884081e303c43ce445b8f26368c35780c70eca116c2098a0518a503c653f87930a4a14b427d84fd086a20fc36e884110662a5c07884ab241a170461391f70b8e1d4c2b88460906713f427d883b1892377451284a5095613544198f69204a192490648419b4a454a41fcda31b3a35da41dc4b70f1f29f43c78791045613ec51d84fc90670ccc419879d0a4a13ec27e8119232612ac2198ddd14e6) (q (ReplayFast.packedGroup 6 0x11d224ec75309071d34222816088eb1e4c6d184fb082613b222dd25f02f71d4c222817a810b253c042804519b2002c4a4894d13da23a445f844d994e1b44199868514650bf65e88c92810b02140f98d1b05f5021604291a30f3a0ccc005828f13fa42dc81a8294810b002c18b91a30f2627fc17e844d010911662598b00889b002c0228445038a181c8f94417905a13f4066803281e3002c193828f15e6193c590404583e603c44a7926f0da601148aa925e81e311340f980f108c6011420b445392be2d4c4ab4045808a002a226c00b064e07cc07880450f26497c33d852920aa1af221ccbb3128d052620981490739105e92a838f89f613f47be91ee85f7002c18b87931b461d9420984110cd62844502877885430f6411c422583e646ea091ccc323a903d66b685b4810b07cc245800b038a168c18b838f088e08942a886cd066627443c98bc1094a129c6d18d251e3e0bec6ee80f509060e4c042812305410e3e005831708b602ea078c00b01e20b8e02281c481e3253c0788bfb129103c627181a503e6002c1a688e911de22fc46b8cbf1292251c07885290eee0b8c68c435b80160c9c7ff429b953e08f414d435391a2002a124c94f17f623a44a088ab1665042e4cd85351316092455088831c2e08fc226810b0dcd0b8e5c788b50a4a184a16fc487191504d6271875f11d222ac21c8948800f00442dd8093026a01cc00341f39176002a0bdc5a303e5015614782d70ca1002e17180550016312c425884f128d002e171805508b205ec16f800a83c31ba40f042e382f6002c16f8cc102f6002c351852505c50c760b68b9a85c71dc479f42df8d463fd2005c94d05be002c0bd86b312961b6c7fa8d4e85bf002c0bd86b30c6a14bc114805523163fd4660422982c24ada0f0c7531ce5002e00583f480731634344831c801708a425c822905be078402a800b05c626bc4c2803913790b8e1148aa480731d7428284870f321e746c18bad0dbe0d4c56585651022228444f887d10ea127401c8e1c84530b7c02a800b11d229a4114896b12e22e7c4b9422985be01540f0879911d221d4534800b1b062eb411489af130a26f428284870dbe0b8c24e422985be08a423a8cf111d10b7e0f0923f127e2524114847503c20b7a18ec16f0b6d0b7e16f817b063a330216fc00b154a253447888a51e4a23a453488e7115616344a1917119de105c5a941e183c214a423a41e1801611d4298853306b630ac229896b12ee25cc4ba86db0c1e2df453088e911de22fc45c85df235e08f471b8b01071e0b7c0f08d6910ed114e1ad84750a6614c491c879b129a0cdc4a5845312922df40ed88e911de22fc45c838e86b724fc4a484b706b605ec18e8d4e86b712dc23a85330a6214943cb894d001605ec4a086cd1d621f741ad82bd057619241fb80130c7a25bc36e83c311de189c1d5886286b71b844fb8eb1001625043ae88f30fb223a453488ab0b1a0d6a25bc05523150d6e3138687096e144c5ac8b5f06b60eac5c244b78d123afc2db431d8bee3fd418e8ab9018e15d2171ce1d05c62b2a0bdc17b00aa12dc7a1447580aa251a1dec8bf115611d45b1417b927e253c1de805502f64a441de8055096e484c53f878e88eb3a9445a43bd80aa12dc84c805509a631241de44178a5a1a2420b8b58877b015418e83bc88d7382c4cb43ed8a8a1bfa1f3c4751b810f161d58efa875f18f40d0435f856e41e43244321931216344c242f388d62652178c5830cc613f202acfc300a90bbe313894884bb150c263419186be3f6c1ad4159881610f20aac155032102a61d289f880ab01541fa40618d9a1f0202ac055127d00de5838485078a35441368dc3006d015602a926100c202a43548ff4815301544a7806105de49840ac822909c604dc47488ef14d2235c45c84af066e0ce42ad8949075609742a180a90f32252c2a0858b14b10bbe02a926100c2253c02a81590da6252c131c5a30ea63ea20acc4e3066e0ce4005813702b208a447788d711d229a400582ee84bb121c12e8799249a14e413142ef9292250c8b883ab154e49343f7820d2481086e2a3803282b304dc4738b0711d222ac27186d70f2e0a5c3f789411292250c8b883ab04da49346c0820d075d01564a78061001601543cd859d0d521b3433891bd1b32173c6ce815904360614224421b853e4ada0acc6a90b3a1b343398671237a366410d8d9d0602173c30581590da61d6447987d91a3e1e7429282ef1542265c3dc892a85df167435487c105e2078e30884fc80ab01543cd40a98b4602a44e882ee81531bd43798033019a13fc2058665213901564a7800b00c225040f1894909c604dc0548d83014e104c205805507ee188c72a8f33174d015676888f30fb223bc58988e9115612bc36b86d306be0bcc42c885700a90bce384870720a60bcc5a940558fba23cc3ec88ef162623a453488ab04d20eac384870704ca0fc45a98e7d002601546b6425d890e34ea054c6d70db21fcc42d87e1052e1ffc3f784af0da6138c2ad825d05760af400985dd1b5a23a44778eb314d22c4c24383ed1b4202a212ec4af09c627b447987d911d222ac1d58eb3090e142492687e5041a3afc6af41e3801601844a7894109c6002c329825d12921d64474883d1156250c0f1893c84bb252436986cd04ba360c07e8be7132e168c4e882ef05e2) (ReplayFast.packedGroup 6 0x1ccc39a847b1c410c563db83150e521be2081c75309b212d42b981028c2722fc309865a8d5f186c63544a99f3a12a2354c7990f360cec73346a3932e2d6c4cc469b89a2150c1c74689811a25b2120c6e904811a1e2078f9516b11a162838ab306e51a0e0e284ff0826104450887568cef123c1a386cd0dda1e642928529082d05e64a6817912451996366834685270a1414987e4873738341cd461f8b461c8c34890dd00662814784861e83ff13440ff43af8cf60cae37485a31dfa19c41959045075d187e0fb8195082647c2005c00b0c3d18ee005863a8ca3002c688421980160862118c00b0461193e0058ed28c93002c988462380161e32221c00b0885179e005897c8397002c0e545df80164c3a2eec00b19c916ce0058c248b5b002c2f3457b80162b122b4c00b15d1159600591788abb002c7d3455580161d122a8c00b2449148e005906e8a2f002c7ea433180160cc20b2c00b02c9144e005922a8a1b002c8c2450980163cb2282c00b1cb113b600588e089d7002c46e44d580161b1a25dc00b097512460058490891f002c24744d38016272a25ec00b0d9112e600586ca8467002c36041a7834e0714502854d046512de3ad8799179223a427891f4894307140d384758f76140222cc7b708b1069e12881c521420be40d38a1088e71a6428c8bc884a31a942bd4233882213fa0c8c723038a13f428085250a8a104c3ce803314220942015c60f0eb623bc45c8fe911d23abc2c588ab150e11c447987d900563b4419c8fc70f920642015c60f0b1629647f480cf00560c3441a8233151511c634d8787042616da230c60f0eb623bc45c88e908b60c24721445b950e22cc307858b14b23abc6008cff1dd1116626885431bf60e3a222c44107e10ffe0058a4c87e31edc84787330e6a11e489d40db81b62d641f4c30d1c850ef622c8aa08723480c01343798e860a3471c8e570f9e27dc63f886d0f8e0ffc1c843778a0e251a1b0c6950a1e2f2218ec79514e10a06268831c834319ec66b85a30dd219cc3389045097a0682120c67311c61cd4120828086b7104c33c420d8cf6083466b435380220392195c733208a19c2193d013128d0c7631e84c30ea61ba456185630b4e434c702904709950c5e112894285f7319c4a342e38cf6335c03a86e91e82340415342cf844a264a166c225133509b6473848d0a6a362c818425b960e123411f8461154109266c18eb1173222ba11cc011047106ce5ea868f13da23a4543878701da42bc709850f03663a8c5ac8bbf1b061fba0d9c9ed11de1f5446b88e91156188410982610b7a1c441f481b2847f08947588f0e847b03b42db9175249108e6478880f0fca1f9c40a88011bfe016a112cb07091a2a847878e3914aa08fc373420d8dd21eca0f9ca6516b6382c11e8e56838b031c64484ea82b7056c3ac41ad9b121e720b0c75d11ce2c1c71c809082b700ec47441038a86132a07ac4fb08261d3a078c4130e5d038e0058952812b2f9c5948c28810b10ac2d940138dbe1e62005c0131656002a009c01307e901ce04a89ae808b0b1409e80670165010e529915f02b6075200cc3b50c21004e009801903e601cc021863f0eb223bc46b894f197e002c19389470a5a250c022920916d62e02022c00b058a0c9c95b816115a21e4a021c01900160c9c009818517be42aa00cc94f002607cc00c8cd900861d7447488ef14d2235c45c8073036e251c0428cbf12823a4c29991bb008a482449e920d1bfa248c6ca87ef0c5e242c4a5894d1bc21a0c6b4851704b502160058327169e03c4147836705f2031c54b84d2808b4adc2e9804480e7002c1938d9d0025011623182388087004c0058327059a1e4a00cc01303e6002c193835306b6061488b8f33003248240218f6300463cfc4a3867b0f41010e16682c680330d6c799800b064e445c00c8bed1ec50066354800b06560712009c94f1292004c12480130032010c0f98947197e14a4022401380321884021808b010a038c039813711d223bc4558a6916263a4c49e89411bfa320c1d5847313ee1fbc1f887dd002631a40d685131ac501ce00582c5064e457c0358a53104607140398f3311ee3fdc222905d0d6219dc0b08e0881c7021400c86210086022c4f688e911de23c44558a691626229407a8e93127a25046fe8c83075611cc4fb87ef07e21f740098c690a260d84250856901c6083207ac00b058a0c9c8af8a5310460714039874902b6116c2228ff703aa211c7048676810b07cc4a3407385c6002a022c22509aa0de2021c94f1292010c00c800b058a0a3c71f8465164205ac0298f9f13122e6c39f826c8087252402180191ef6002a021c1f305f6002c00c82cf034a0c5c0458947020629fa01bc54f082d00664a4894f010a00640228cd903e627b44748cbf128e3a4c294894d127a329c46f83bc8033253c4a481f3008a021466c89ed11ce24f44a38dfd19063a4c4fb8043128200648c580371285006666c89ed1d26320c6fe89f71216248c47788b911ae23a453488ab164a05ec4a586d30b16298c56a831d08e200646b4851719fd010e0f98947008a33644f688e7010a24f47498c831bfa27dc4858b0711d222ac0058b25064e1e4422d918b12861e4c6d1867b0d6201b447b84ab06ee0e7c07d85b501ea02d439f87411b0201cc021445b80160c9c22d85250a52))) (q (ReplayFast.packedGroup 6 0xe9600e801b03a200d21c5c30716b23ca4062c5eb181d00d630d86331265007649e875b006a06c401a801d0eb623bc58988e9150e12bc49e801b0b5e1c040e880c50ab625046f6850b1d8e3e34243830717d6056c2168f290fca1ac46c5885910e224cc29c83e686471c04149c08b0227056c4a04035803a1d6c47788b911ae23a4543893d0036044c2a1829324be252c4a7894106761b4c0a98a631bd23a9c7388ded129a1f9467f859d1c6a10fc52c8fa50e1e16542cb867b04ae1f0c5d58413081600d451f82912322276427e42938eb624f425781130ab6150c00e88ef11722c4c00d81d11296248c19d84a912160c8c4a6859d0d420bd41498a3f00420e946f184fd08261842191c6db098a1aa2149c6c3095e0a4c0138d49073e0ee44f88daf0d9a423c1e5879901fa1502089c01d0eb6006c089925f0a4a2504191838a874b0a441c7d03509f90e2e231838e864712444748a87058a47e41388021064a019c09e9117050509c613882939cba0bd2138c2e90cf62dc44a341139296007400d893d03a21c043ad88f1114a23bc3ea834d06760c8c48582930b3a09c435082f500420de42ea816b12463b8c4a38cd5043e35840898bc886f346f47bc83b884e3118c36182f5147e009c0c382710a9e0e3a191c01d003624f416282930b3a1a8417a82e90042019c5de8f9b1e66104c6f142938eb60cec4748a87128e37bc14942f58b3a102c931854f09f50ba651f8027030e203415a429399062a444fb829312990a363618a3f004e061c29b92a10bae1d2c17a840c803b1d6c49e801b003a03140d781f38eb606c6709894e835f13444f990cf004a0c8c0c387b70d8609f4163822d1e6634b452087550962381451c8e29207e429a062cab3069a016e1b98946803b43dc34d894b003643dc24a875b127a0d342d7805b031a242c00e80c5128d007600e89b4831b23bc46b8c3d02e70b0c0c2885f00da3974227405ba1ee12541a685af0e0207444858947003b1d6c19d88f1101e23bc58987d511d22a1c6f78c83152227dc3f787ff1036214c4188923002206c402d818d02e6007418383870ac22a2a0b9c173035d0556224890681d71b4c7d840e789f6104c2058db11e3a1a9c6988d5324950386531875b1bb623a447980a9150e1f647d58e0b1f3a10bc79440a9866a3f1a00dc01b01c500fe4558877160e370c307858b11720f441468e39192e0cec0f980a906f1006e4a4894b007e006c2c5860f0eb623a447788ab150e22e42388a59127a250c3648c011bda250201fc94b0716423400d858b0c1e1d6c47488ef11e222ac543883d1172203c2388edf14b224f44a186c918021fcc18488210f1203ac07080e712160f342dd85e1007e0554174438b927a252c30787408433102c32385b9056107fe4c989830de211ba00dc1ff01c6006c9308219137625cc1d2895e8433038c00d926103fe24f410c838b12e90866071801b127a49840ff860f1282025c49f401b9292252c00d81ff07ca24f44a0894f0ab6183c3ad88e91d5e118410c854311ce23bc58983e50952005448585130c1e162c1d58b9b124605b4726867d1df5144e3db827f05aa2cbc14540c39d8e030c76244a98a861edc0a1876a80370d344a4894b0eba23bc45c88e9150e22ac0ff858b0c1e11c435f801a874b261490c8a630eb6376c47488f31f8e1474254438b930e486404bc3050eb6376c47488f31f8e147454387d911662eb45c88dcb012e0d62145c67b19ae423c39c42198c1e1d6c47488ab0b162a1c23888e717921e1c841830909120e945ac84970515006e3ad88ef117223a45438a69043225844ab895d0a26257c3808edf16e22a445458c210036087c3f741ff81c60e2c2da81fe8dab06040bb86d4820f09fc08282c309a2225c0938af508f63494083813b1c5245dc7c0908087170e2c07145b58b6a24f2397ca8711661afa1c5c38b127916d64a4846112950e2e90c874080032a1c66b8c2b02ce25245438787060e0c2445584950e5e16d42db917505120e2c86c8b590fee00043f647418e82252235fc6bf128d1d063ad88e9150e22cc47788b9128e1afc4a5473f935e0dce28383728e5f2a1c4558fd3138a26cc23886be8e273c845df81608e1b2efc1334709882613ea383cf570eb51bfe5df893e8dfb26cc33f89b486270c4c643462f8b3a1aac20586910f69184e2a187710ef91836292861285370cf477441ad8eba23c440788ef0faa23a4543862f04c200440d680e50f12039c07585ba831f2c1c4cd891f0c1a123429a84b31f5e063a0d6caa7002202140d687e511de1f5414b89f705361e6a0d6c75d11e2203c29f81ac88df4b3c0b042618d2e09843c3821319a9021634a846f010a2f22014c79f00511be66338f8d13051bd674989f71be21f92133d0af06c228220fec6151b5a099c19d81fc8de7104c68346ed8e461a4401946cb9a8e184a364c53f1a551b1e4a0808d128504a61db840b025210f203bc959250e099c03b46c588b61b061848eea8d7f2a1c6f78c83019d1af6283898287231b0c1c846bb885a0c2c79446b995a6036a359c25b0d0d152e2a5813b0f6e13442c046b18eb62f2454588ef061222e419d8d46822f25844ac8ef11746045a254ca870fb212a47d544b58332305218ac7230f6e18d45178315028212d218ac7b70c6a28bc18a84b58d86) (q (ReplayFast.packedGroup 6 0x3c433d88ab01de006c0d280650b8a07563c2878701da138c4b2895712be3a9c0cdc3ab0b2103c6077804f09c61d6c4748a8701e205ee2e2893c829311bc3ad40f1803603bc02784e30eb623bc46b88e9150e1254078867d0d9a25244a78bd50d1e38547d88787084e03b49328d8681e3039c00d40ef809e006c2d1875301de03c4032817a81df006c3a9804f0b4603bc2414049858a13640a1915b009103be00d8753009e168c073910302920e5c1e040e78586168c1d48a3f050a39fa05ac5250e4d013e2f18701009e3e4c3ad88e901ce006c54380ef074a0cc433d8787068a498418086a7107a194c05a82d7067a23dc292838e816b3224348852b0b4604fc03380fb016a066c006841303aa28b41ce84fb0566076c1e1852505120bac273419b9912030401986e907ba18440cd82550e4a180a198c01b0bc6013c37485a30f2a19cc7fb804709fa178c74340478f823ccc338840b0ce60dc4013833103de011c15943a58036039c37485a30ea60e94078c52b01e2440a1d2c3a500350dc63e080c1247a1842077c48f0342231a073c5e300361ba474380e6809f178c00d86e90b4618f41b885eb009e33042928693086619ec64488fb060213f472980ef08d21c9a219c6e90b461e5433887c11c1210cc50b81990b6a00ca2f5c63d0dd2168c3a982a707923cf42d390d30a9e16d630e84fc86e31ba41b88c890d4e01b42558f1f209e0e4c6b28a1686e316d437485a30ce219cc3e08e091e6610cc50b924b03320dc46b245e38ca6006c2f581fb0d36178c64490711f2611a43af834d0e020cf4292846f0f6e2cd22f1c5eb003607ec34d8f930dd21c042d186530ce219cc3e0840b1fee3ccc51f85e3056640d434e833d8ebe24f44778b13003617643ce87990fe2248c485833d1b261b9a34dc5eb003607ec161863d04fe3d0451f85ef0d4e1a6c00a9115206e3594516841303b91a6e3ae827f069a39dc23745ef8dd21f8a0fdc6e90cc619f43528c890d4e28fc036907110821a4425587b71e3a0504827800d03f617bc648467d8b460ea433987c11fee3ccc520806d1afe492a331c6e90b4601943e545eb8b6a006a1d2c5a30749178e51f82c5056a32d40338d7e8b6b1d4c37485a3196201042a483c9082618f45368a2c8b1f17742f141ab8d1e0592049cb250eb623a45438787115623c44078bc9127a250c4a78aa71216248c4a48dc71bfa08f4293858f035634dc04942db8b6a255a0afc6d1171e329c16d815e8bc32acc1b9895d1c2626d22ebc1b1127917164a186c9129e16fe55380d1128116e63ad88e9150e253c7c38bc90f0e03b449e875b11d22a1c4a18de91bfa1b2437a89468753168c01283a88b6b384c4c545a18b364a822cbc75d11d229a4543849b23c516562ef850b244515862a386e28a733ac43b344a98f6e04ec2a384e482df05bc75144798eba101654486f884af10146338970809f1d744748a87118e19ec49e88f30fb24984247801b14d61ba439a82571982337c027446f8d8e251a217c91716e2244202ccec70a161e1410b848712aa3c8453b80038f9a007c401886d00060162208c75b151223b21f1c9651bb625e21e6c15b13150e464b28957066b3a9c06142d19dda26d211dc8e7160e3bd42bd41df82b62442070ccd70eb62f244748507150e25c4318895c815308ec4d8401d92be11c4751401b81c6252c00d801d015224f200ec01d127d02a63ae833511d223cc0548a870fb23eac4138e2d05360cec7ce842f1411006e4a581df003a49847c5801b0b5e298c4b28f5701c10a6627e8e0303d7198c2c141df9296007493092a703be115c00e801b251e0f2a0efc01d24c24a9c0ef801d24c2006c2ce86a103c7150c257855b1a9e330455686cd0dca1f0433986710a82102c20880fd006642b40f581e3004d079e3f4909f11b1077e0f3801d0c36077a0f3c01d03be4984247801b0b5e382c3cd86cd068e49dc070897683bf25844ba91bf05a226c200ec01d01c5055626889f302a901260a182c509b202c200ec93d03ce00740d88706803b24f400e81e703be006c22b80490eba23a44738a87128625043648b2901a2253a024c3e31eae48243ad88ef1172250c4a5804912990a16209881e83bf079c00e81de83cf007449e801b0b5e1c040f3828505320b7c3ae88e914d22a1c14d87671282142c6f68f8d1d8e126c183842d1e521b7c1c542998036115c3b386cd0532008c03684ab076a3ccc52085c50e990a663db8299076e0ed41c88f330b7d0a6677386c305321752142c34d0eba0826559805a83cf006c0e880350036007449e875b11d2239c5438457079a250c0f389411bda2ca4104859d050a1a84011802106f23d346f184618e9a0fb62098f32850b16743a68f330826202a104c48515761b244a683e5050a1b8404841e78f6e0f8c00c86c3087e00347a6817f0b423ccc1db8cd1148628fc13e822d03ce082423c80330a8e40f2104c7b704120fb42be443f80320f9c361844f095612c421f444f876e0ed42e59280887f17542558751249611ec2038e3280330504192806d01f612ac148801887cf1b0c14386810e96168425888f50956171452143e38b3a32c4348804107c61bca1f2c79b19fe0a144a643cd803a115c00d926f0d9a252c36d894d0797167435083a58f82440a00ec01d074a3d5a1dccf85126d) (ReplayFast.packedGroup 6 0x6de25f836a829718d42d086e9071a350c64f8d651e2a07846818602800f3e4c3af88e9115623c440788e7160e486c491890b1292250c1d18629096605b400340619f26129c2528053073e32dc49885bb1231013e48e81f5126901060208cd7009e138c208875b179203b447488ef150e235c0308c39018240e43688b8f092a15747d88b810e1613c489441358a160b6a030c04f0082018409a40e189c6335c6ac8a0d0d3e066a030c0e100c2013c02083ac80c30384020804f09c61d6c47488ab150e0d3400e8cd71792006c030814b036d0386020804f09c612543ad88e911562a1c1a6801d04aa104205cc4e319ae26f44e6851b1365013e020804f017229d4060ccd711562a1c3c38c3901820c144b9896b0b1a2d4a060c95f0b1a114a05cc04f0082335c06080e10172013c380804119ae006c2ec875b179223a44738511150e1e1c61c81d51f560c1c359896c83ab25540dac24906161a1a070c0410172013c66b80c1003617dc02080e109a2129c7bb8280818b12542c68cb7047a0e7c2ad84da8173013c0208cd7017203060da8cfd060a23ea05cc495009e010466b875b179223a44558a870f0e30e4060895f017216342ad823c8183010466b875b11d22a1c0ed8786817325544af895d1a9e330477c85190dc24b6a027c0c1069a1c040208cd70036176405c8f931f221d6c47488e711562a1c00e878706120c1c02781d50a16143c14d897f047e2d62055c7b7058a39dc0a1827704fa1ca41bf8033023a151c05581cd00ce386a027c041069a02e47c9875b11d22a1c455801d003603047c88701018a0754283804f03bd075602080b9069a3e4c3ad88e9150e22ac00e8f910082335c3ad88e9150e1e1c45581d512920eac90d41038f6e1d4c3038eab08f610d42c1813b1c7503167c88f93058a064c19180c50206150c95440c599ae1d6c4748a870f0e0c1c18488ab226a145c2c68b53047a45d42f28c83018a2d6205cc01b0c7a0b0c060804119ae0a143ae88fb11d20c04543816701720a263139134850b006c31e82c30182010466b875b11d22a1c3c38301050a02e63db80cb02ea049c00a813b22e602e2142ccd7046b16cc5e440c1846a3e4c060834d0082335c3ad8bc911d2144428788ab150e00743c3830716b2018414d85391299018624a801b0bee43dc03084d11cbe0a0647a82a105f901864748a8700c2252211ac01b00ca03041a6804119ae08d43ae88fb0d0a0c0432087b7009503060608f930082335c3af88e911562a1c24a834d11f6007412ac04119ae076e0ea8bc8835301ac838915f0956377440540c1968a0b0c0ed804119ae006c3c3830103521384035810522be294c76684ab1e6637742068393101613ec0dd80c1138508d6020875b11d222ac0d4806b095608c61cf921a83b72d1424a834d0082335c0b3878721ee06a47c9875b11d222ac00e81d58082335c4a68949060e1d6c47488ab01da163411e9175190617945ac8eb107c9007666b81670f0e03b44b1895f0b1a45d400e41a9802a006c161863d04fe07640b5875d11d222ac02082ef035106d6313895e835325347cc8948808301040d4404389a243dc72f8231094901060218041036a15620dec9571cde257a0dac1b5008601043ae88e9150e13d44a041b58036010c38080410ca6176493081b51f261d6c47987d9127e353c5568d830dce08d42ee8358836b1d4c37485a30c7a0a045888e2b0b4e0f242478c371e66492c0de81b50561010e02181a98082138c2eb875a829713444f986d509de0b0c3a990f7094a005415285f30066066487340438082194c00d85d90e02010c0d4867b0d4a322451f814b03aa3e4c3af88e911ce2a1c7c6817a83ab232423c41a98086006c38080410ca617640a582df0bde3e4c3af88e7044a05ec732899482f708944bf414b8036198c7c980430e020104329875b11ce01d600d85d9062d010e00d8041008601d433d80f11f260bb45e440f18d4e32243a986e90b4618f479e8b110b4e0f24284803314be2afa03ac0410036010c03a8f931282142c243875b11d229a43e2404f91d22a1c28585110a1e255c4c2804f125103be3428982812f142c35e40758dd2168c31e827f162241347a091208087006c1a6804100863224032806d1f26397c04b40438082006c0218f93069a01d404bc2090eb501d602186e90b4613442778e5f094a377433a8a6d1e1615243fc924b086e17cc85640618a0e1444287892f122e013e45982388087168c31e827f05022c4403a8f4108f9010602784e30eb623a45438043008219ec2ee87868083013c271875b11d22a1c021801b0b46010424e8061012e25544b2895712b2257c8b48ef90e25025e271875b11d22a1c89c88ab012e40e43c38fab1bd237f4076897312d625b424b8160812f138c31b8097137e485c0d48972812f1a3c4c58979028a025a020c04f09c61d6c4748a87008622ac00d81a5008201842e28093a04e0752030c79509760ea423f8061211a330429282f080c3326426d86cd09da0eea020c7530b4617dc02080611a9d010e02784e30eb623a454380ef02f6013c271875b11d22a1c078867b0f0a03bc0ed87870602010c00d85b90ab6125449e8307091210ac20d80ed225223bc46b85a3129e1c2c366862309d612ac20980532496052c04941db809e138c3ad88e9150e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d600d80411c4a18d42d0802700da03640238701003219ec29786811e664adc930875d11d2239c41e8085007a01d449e83010ece1a3405b8a870d0d0216247877e808f2d140958047010a006481c8787252230e2095c047010a0064020801b0cf646cc297863f0eb623a4543826f0f0604ac37e82e5127d04ae00d8041010a011c00c867b0a5e18fc3ad88e9150e09bc3c191b306ae23cc3ec908d00864a0c31d86c90a7a04ac33f8135835a24d2095c19d139a25e449b868d028a04aa023c01900824984023867b1cba01b425583b50b9a02f67998e9e808f006c02080190b3614bc1d4879503c20ed479992b70f3633041ee86cd0a4a19cc53686030b96011c27e40858036010431a85a102963894013806d09560ed43ae88e9150e02140bf829118b23512042c6110819006605e80190eba23a454381f30cf61e1409a81f3017a02142aa867b0082006c3c38301053618fc3ad81f30cf61e140428787050e08fc183815e8093050c2a184d9009215fc70184fe853718e43368fff0aca202a143c0bd129d08fe0f9867b003202f41a6896512c61d7447d862d17c223a447780ed150e235c11f408583e6021400c80bd0082006c72e86ad0d5609543ae88e9150e09b400b82870b8a07ba143c141064a0b145de804516ca3ccc2b6870884db3974192859b0c72017404041f3803202f41a68041003614bc31f875b11d229a4543826d05b6142c7638bc9042e0e44020801b0a5e18fc0f9426d817a0064020801b0a5e18fc3ad88e9150e0a1c3c2878701da09b41a688ef11ae08fc183894f02bf057c4a64287817a09b48f4428592860586242816085031d4c2e984d904b909b605e8041003614bc31f875b129e23a454380850032095449e89430d9216fa12ac543256e0fb427d415f81da23a445f815e847f25944ab89630d9e08d636881b79f623a8a042c0190eba23a4543808501af19ec2794085817a0064020801b0a5e18fc11a80bd00321d744748a87129e35cc3c1893d0eba23c445288e9150e37f421c83cf128d0066020801b017a15e431f875f0bae0062027cf4d0b9e175425584a524961d4415482ab081206da00cc04f0ab602f4020801b0af218fc24a8019211a1d6c4748a8701ae19ec5e48787010a10ec11f4085817a010400d85790c7e035c33d8bc90eb623a45438787009e42342ad8495094a13440f78307010907be4b28925121a06b44ac40d7809e4234020801b017a15e431f875b11d22a1c00c855b092a166c143816303de035c7a68bc90f0e0edc11fc027040a0216244863f1246242c042894e82c712ac25385cb076a058a06bc01b0082013c00c80bd01ae47a20f7d24b089e0b1c6bc875105520aac20381b78aee38ca06bc59b050e0ea432381e1004e104c22781ef1a6217c406b419d8d2a1a2c4e6404f809e02f4020801b0af218fc3ad80bd069a1782027c0bd0082006c2bc863f0eb623bc46b88e9150e12541a6825517921e1c18080ed033a06dc2e385c90956294c0368e5d128e32fc29985190abe14c40278307041e2dfc4b2404f91e2203c02741b7833a02f4020801b0af218fc3ad8255179223a4543878701da0c04478880f092a0d340db817f05222cb4529806d0876241c26a894704da32fa0dbc1b708760ed42e69280836f15e425584db0c0e492a0cec0bd0082006c2bc863f0eb609545e488e9150e1e1c076830111e2203c24a834d033a06dc11f817f1e9a0a4452983b700da251c65f802704db14cc28c855f0a620814027c7e716b23a8c40087ef07ca1b84027423f889e12ac11f84da84ab19ec0ce91e8847f492c3a88407108506de2bc859b0ba2173c3408287030e05fc1db8f33249618445de91d5094e06dc245419d875228fc0ce81e1089e154c14885f100da35fc06b41e18ea212aa0cec59b0ba2173c340853702fe15ac92592b7177a210205ec0410036052c0ed8255017a08fc081819d0cf61d744748a871f1a07263198928833b006c0208635017a2ed40a5823f03b6040c2cd85cf0e5a00bc0168285234206740e486028207078436181410f6e0c9431a8bb50206076c00b80ab09521ca4019827707020ccc53e84e4847f02f400d80410eba0d3411f41e18c6a166c2e791bd03c109563ad88e9150e02f400d804103b6052c1a6825504da1be45e4878718ce1edc288850b0a1e0c044c4895712520a6c18382390d0e244475882c5028627543cd426d8036010412a875b0c6a02f45da8701069a166c2ec867b0b9e0e7c140872d01fa0bb414282df17d609b44bf428583b618d40fac59b03e90a063ad809715ca03ba12ac75b11d22a1c020801b0c6a02f45da81db002e052c12a8bc90f0e0c042d987b7020602ac23484a90e5a1b0c0a085810b0e14943958bb08207076c31a859b0a86181c08181e109fe184436142558eb602f400d80410c6a0d342cd867b0b9e46f40f0823f88de18d42cd8bb503b607d62e9836a83c318d42cd85cf0b421edc3968547027615844d3802683b718d42cd852f010206147988bdf0d8502f600d80411c4a28fc31a85a1004e01b42cd80bd095619641da9102817b389451f86350b42009c03682910d023ccc5de81db0e5a050405e41db8c6a1a0479992b70b423894013806d108107567128a3f0c6a1684013806d052215e42cd843f0956207425383b5058a3ccc308848b23aa) (q (ReplayFast.packedGroup 6 0x2bdc0c2824f13ca28e44a6822f056a03cc3ce840d0a6a11aa01fc3fd127a252c4a1894922e2250447488ef11ce162c01f40b5a11a0fda058c01907ee278c15b815f09b202c43218185049e392c51c813f016a1e72058c01902be0fdc071908d09b240ac38080b107fa24f44a5894111d22a1c01d8fab0c62150c5c8867b03c61b3434884fd0e8e0dc481284ca816300640af89e307ee038c84681a512ea25cc30780b082bf038c0a5815f00320fdc4f182b70c862bdc0c2824f13ca08bc51c82b5128e03cc53f840c82bf17744a589490b66183c3e8414b803243dc1fb4109857624a2058c75911de22e4474883d150e29a4455895512e625ac2c58a470d3e22cc6f68a59019e085467f8005029e1e740848a00801b246415e89728003038c380801900020034058814b02be33620b1c225132d057e0458105006a02963ac88e7160e056c0528986829702c400680010f6e006415b8cd90286005c0a2c0ab18ca3b3c1c140ab820a09dc08b80ab242a073208bc545043502c600681d10162252c4a4860f022e1d6447488ef150e22e436241318f3a056c29a897e820f28fc44b817522e6094c81f40b1800207440588107003209fc00687b7056e486400a875905aa23a447788ab150e22e43c3830102ea049c09d917306962b34129908106d205ac615812b8b6e4592083c27f0f6e005416a85130a8e0a2a058c00d0002006415b81050f4a032c1998a3f08f629f40e6400d80021edc00c82b7001a336426c8143002e01de058807f033e09dc03b838480a30b8411e400d8002006415b81d100a2003490c81bd0eb223a44778a8711721b044a5845b1291003604d827f0f6e13444f986d5020e42048b988bd159a003409d8e1f1cfd026e26c8143019601de70f8a3e80a307440008019056e150c0288459002a144c000801505aa074490c827f0f6e006415b875911d22a1c3c383010b06049c09d833322e60d2c3cd8acd04a642041b4816b185639b45cd915c80a314840654001869a000403b809b0e02000403b812b0b5e006466c80350eb223a4543894711e22294045834d127a320c6f7894b06762a44098820724de1b3422b82b7028a0f2c028414580d6058c40e832507cd04ae01a8759129623bc45c88e9127a1cbc4a44077800206940e8812b00ee251a095c15f127901de4a58a91069a006404580770676320c3f788370581026e01a875911ce2c1c34280858c8a26c2028c8e9150e37bc64180510a5a14c4938812a80a301443cc85151cd900061a680190002336404580350eb2251c3b980010032336401a875911d22a1c87b893d1bde02142d7808b069a1c0464180f90a4a14c404d8dd10f0a04ac345894c82571e141c587888137006466c82b70d42167417a82e9147e4b1c033817f1a1e3b340a24085800200d43ac88ef117223a449e808513621cbc4d740858002006466c80350eb223a422082b7150e43dc045893d069a03e429285310102026c36680850e8e13ec838840b004e322413e829c81372524095879a810b02140a5800d07be13ec26384cf081601fc04d8a3f247a0ad433d816b16e2117a000c93d0e0207440af808b000248640ad90f71281057e1ca88e911de22e44a38a871bde320c4a58949152209aa000c94703a248643ac88e9150e022c000893d069a03e42988081069a000404581d124321d644748a8701f2149400c82b702be06740bb91ad0c0906763a484fb0816104c65a910682bf074490c8759011600041a680f90a4a052c006808509f60f7c20584c7099e28fc04d9122829713ec0a2c4131efa0fba07cc5b300a102162a6882c800307440d2893d095e006415b90f7072a23a447788e711562a1c45c9219002a00040428749196203e436689490f321e6c4a3812b8a6217ea07ccf3308261d2c13f8cc706b619c44538d8504961a94449872103ad021666d8419191208644a4408199ae37bc0b387871d2a14641838c830035016616181be808f18e404040418a5e01940af40198032038a00dcb5919fe303a00cc01b0082011c042875d11d22a1c07c82db0a161e1400c867b0a5e18fc1f1869504de194c763821710ea384c095805881f3006c0208047010a1d7447788d711d22a1c00c84bb028a40e407c87850f0e156c076814b18720d543688ca7171e18b47078fb1021a3e9454f81610a81052e12a8cc10a4a13ec2058e03237a160c2be8d49233a11a20a2c041003619ec29780850eba23cc3ec8019028902160238019010a1d744748a87029616543c2414b803601040238635010a006433d852f15ba0e7c176859704520b7a042c019010a177447d40f980322d1446340858082011c00d80190cf62b748de827480eb123c12340478032010400d804700ea02140a5815f0c7e1d6c4748a8704ae010c07c415f8a5e2f943fd855508760ed400a80271e66060c1158422810b01d402380190082006c0a580bd0c7e1d6c4748a8704ae1e1c180808500bf01ac148805e810b00640a580750036010405e863f0eb623a45439039008e095c0218084817b18e45f28185120e0ed403680bc829701d400c8041003619ec297863f0eb623cc3ec8145a4c2163a095c75b11e61f6400c8e1312aa24945df82651c8e02de6c18266810b384c0f74075808e0064020801b0c6a1684712802700da01d45a282570f0e0c0425588950079) (ReplayFast.packedGroup 6 0x1d6447488ef11d63a2c45588d706120c1c6fe8e13225205c4388401b834a0d34000801b1eae038c4a589410eb223a44778a8711ae497c49e8ded0676253c36980eb1d4e1e6c3f28c6d1c6a1c3a00dc00b034a000400c82b712960ffc30d81732412006c3ac84dd11de22e490581fd1285006e0c2885f00da134486780251af239fa005c00100320adc248800b0036166c02c804d0c7214bc5f28185146e011c3a4826d039610ec1c98027147e15c413c8f5106f9006e0058001034a0d3427180e3128e25243ac88e911562a1c00d8209003a250428a802191d6253a00ec06501cd006e0008f9709c6007465f8def1166320c298801b0171002e000894724be14b44a180010032251c15b80e307fe3d5c3ac925f0a5223a45438185001625048fc8b7104e2167433d802300420de42ea400b8002038c1ff8f57031a1d62000c019056e000400589e307ee49840178031037e14bc5f287491e661b0c1c9813f0ae21e74292871480630064005800124c200bc01889e307ee038c31e908d20560adc17780b10eb21e744748525150e030421985a30cf632243c3806706021ba47668692806300644f183f70c7a1364660852500f900be00592610002123c51e801913c618f41fb82b70ea600bc0df8be51eb63ccc1c9807f1c8100be52887530c7a0f242d38f33196a00bc286919a805f18f4017873b0e6609ec07884bc805f1ec423e400b8002006415b802f0016336401881050286011431a85a11eb601bc3778a2f00e211ec35a8add039a0ecc08f8cb5236101c60a18e2f004e185c03391b080df18d43db806f08f61ad4399406f8c6a3d6c2d08e2f177a43ac3a48e72808b00bc00c800b19b200c408281430f6e005c071808b056e3e4c05881448063002c00c8cd9002e038c00082b7032600bc1a6894700621334022806f0eb2182c7c985a11eb61b0c0138add16760ecc65a8f8301661da4616406f88de038a018c019056e00c431a85a11eb607547128a3f004e3e0c09e868106da0872018c34d1f261d644748685150e07ec3248787060206a2005c02f0002006415b863d04fe002c3db8031002a0b5439d873d145e041c032813b08d2387a018c7b704fe18f408287a5019628fc23d8c77145e04840e6400b8002076c00c82b701aa09fc31e802f01c6002c4a48947002a122c0ec80311282145403781670f0a19ec2f7406f993623fa018c10f08320a8c253400b805e3f2c00081db0102006415b802f099a03cc0718cd701160354018802300de14ac21a80890272027c2d2800b015a01c488e811f023213fa044c0310002076c0408019056e00bc26680f300de10d4295827f0c7a31dc01181570b4a022400580ad015e04541ba874902220ad20abc0310002076c0408019056e00bc26680f301c6335c037843504fe18f463b808b01aa3ccc65a811500e2447428081198df202c447f8641110e3b6c4a14115815a0dd48cd411183721802037c03104fe000431e8737086e119c04d8df900320adc06a802f0102133407980250402008c0ed80e319ae022c0378139013e169400580ad223a325449684ff012e1be405889031a2a1902005c0e319ae014c088800b128104460718cd700320adc405839d078615a40888167051244d42e18758822323fc4438f00813f32d482080ac80df18f401981991d22117419990c9202224b43ce40318002076c01780e300320adc04084cd01e6335c06a863d147e00c428284bd0ace06048da8053196a055c302809f0b4a066410e834b00de0ccc090811909fe002c1e34031947e09fc39b847d006245cc101889b027a4bd401340f384fe18f42f78f41191228fc033813d1ca61204056856325a50206017800100320adc06a827f0c7a019404087370d9a28bc07981110762136a088c06b1e6641048ea87670c3903ce51f8b571805020603580770ace11f409e9173090101de21b84da805f006415b802f19b2005c04087b70286136403b4081803200bc00082b7010218d47ad81f481030064017894701c6336400082b70326022c49e8753069a3e4c079875911d203e43428a870a4a14c4040846109f503ce00c90f719b100be0008019056e18f413f802f01e61edc00a82d5096a1cec7028b2f145d03ce00c802f01c600040ed8949056e035413f863d002a0b8c88a84b503b205ac079846312820454019815f225643e4088415fa08e3e241f04115962216245cd411188c613a4895854f07b2434c005811b188103ce08a80f3053e2cf408e81111135045631e875301e61d2c799829f16220f6401984cf0bfa045444d40f380ca09fc31e8753083203cc2fa874c81e7026c1e4873724964664255409b8dde11dc39b402f8002006415b809b21ee18f400c82b701aa01fc3a9802f01e63cca03fc75300fe15cc6a58a2f146100be00c82b701aa00bc07140d5832e070a017c1db04fe18f4171802f0ea6006415b80d5145e00cc1e48c370ac6066465a85ed055e06041b182011d2103563a980d501e70f641e48b1d099d035665a91d50c3a1be447f8ab30db900be31e8753005e1bbc1ed8b110f6238641e482a712de1d2c39b8d4b196a47542a6850501a902d61d98adc816300042ec8701037a1d6447488e7150e1b0401d897f130a05ec12d88b30d0d00fe01d83731305000600c82b70002278c1fb9261016228f405a803f0c86))) (q (ReplayFast.packedGroup 6 0x26404088e7127e357c77c816b013e150c26c8753014e097427e872309960e641ed86f724fd02be8468072815b422c28585df0a1e24a44c28047130e02ae97886b8813f253404a89428103278c3ae88e9150e000404080858322059a040d08b13c61d7447488ab11de22e45438ab300020b640c8894919ae30ac4a091751d1611c428f8ea31296253452c866880e7014400b8701011600042478f9300e6020403980511f26005c24780010eb223a4543808506ee1e141d78166810b0144220801700e6278c7c9875911ce2c1c2478001051e02145aa830118fa3fdc17b87db1d762fcc12240858a0e43dc042407380a2005c04f89e300e63b8c7c8409f800201447c98017091e0a3c3ac88e911562a1c4f190f709b6027c6ee81a10a021e1c5e481c5014b2524062894c813f1104035848f21ee136c22b8ddd0e9a13ec2808f7f20f6046c2ab84551425024e18680ce80fb278c845807d0126335c805894681270004010c03f004101fe344897080fb1d6447488ef11722a1c4b58929130a011c4c189871fb22b4c978847300fe033a028c0e300a201f4177908d0645023601d894080fb0bbc028807d002e123c380808b00020206024809302b619ec195808080fb0b24000828f1cb60c0417783770fa10146071808d05de00040c88cd7211a156c0d2801700a23a2c3ac88e911ce22ac5438b0702ce01f404c809f12e626f44ca8be70616121452a8c28813f147474580ed033502664c28321047901f631e854309b201f2028c0010322335c846855b059201442a184d91d160c0405384fd1efa097426486051d9a02640c089d908f615fa028ccd71d161d644748a8702ce23bc45c88ab185645945a98050811b005c046807305de024e3ac88e9150e3b8c0b34073800200fc1778020807f071401f40218002071414780210bb611b45e68333155e0d243cd84ff023a1b34039408d859200041478e5b06023d741288cd701130bbc7454081a4321d6447488ef11722a1c4b5898513060b844c38ef91f2e29647ec8fe9180201fe96d81c080e719bc209866b143a1eb201fc1f90c1216ac7ae86a5103100863ac88e9150e00041808f5d04a217fa00bc0e3058a00041478311002e0abc029924508ca008401f863f0eb223a4534805d9d8a250201fc2c500020a3c1888017055e0dbc65a803f02861c8c06f8a0500663dcc4d0403f858a00041478311002e0abc1b78cb524ba101c9228025055a05741d9839d09220a0c65d8139219600cc1be83d719720f5462f4021802e0b14000925d051e0c44157836f196a0ecc9228465069a022c38086b515ba00d4010803f02861edc19f837f0686067c052403f8eb223a4559803e8043005c0008311051e4914162925d055e0dbc65a83b30d6a2b7401282ad02ba101c3a6839d08ae130427d401781c6252400b805d000211944a0813711d22c94010851f14d222ac34f83ab069a000416c894f0d1e3a2c6af816f0b21017602e80e280e329a454380c280bb005c271800108ca25041a6808b00ba0f34285848709c6000416c813717d623a41d38a69150e030c34b8f8c80bb005c271800108ca25040d2834d05b204dc47488ef115629a454388d700ba335c0b388ed0a3e147475180e104263ec46af89be80bb005c00083ff06220174403401781c6000403f8701058a1194188808b002e3e4c039807080ff038c0008311058a032c232894101160a3c03882890c82486403f84870102059c5c188f88103121c0008311051e17bc5c1867b11f23e3203fc001062209fc3df808b08ca0b140658071243228bc06a86410512182c106878511fe240c44388a500fe189c89e8bdd0ec501fe14783c900fe32d432f40718eb223a4559807080e7050c3db8e77067e0dfc1998343033e04c40554071950e22ac380834d00020b64037803f00c501be0b385ff226a03b474a858d08e22de4751406389420002026c50b0fa101262028758803310943ac88e7160e01cc00c89c70eea26c200cc4250eb208ec4a3400b9d163f445ca40018032002c00089e2808f04244b5404592f20aec49b40018016006400083f68063179c15e84428003002c00c82b7006201140008185037e166c31c8ef30e924a3c2b840018016038c000894f09c6252434785dd1d1501160058045211a28f2022c00b029500c60058001239d00be30a90d0803724a415f8910801700640058cd90036002c000808b127a038c31f894f006225046d688e911ce0114543804712862ca40174047802e0122022c1b101c500c6071834d128e1d64474806301f100be36480d0803b148c2bd85510a5a0234328401b8016006466c8019056e002c00b801b02863f1200dc0e30002002c31f875911d22a1c4e9893c801700040d2801b003a002c011859b008d008e4a7894101c6138c4a481370d1e23ac4748e8b0a3e1474455819a8017007400d800b0ab606941a680010116050c017802301c500be2cd80590c7214bc5f281851de61d2413681cb087615c47a885988047000400c813711d222ac5438093026e23a453488ef16262a1c45580231bd200bc7538ded0fd620e4160402f826e384c6fe88e9150e37a445584e30b5a26143478e8b061205c48948dc68047138c4df898b07561a7c4598ded0fbd007600d800b0ab606941a680010032125402680e3129224f44a7868f0c42) (q (ReplayFast.packedGroup 6 0x3a9c0268e8b14d23a5c4738b07090a3cdc5948e3901832efc90f40b182a24362050c001051e024c0268003002e01444bc89c713361d6474588e911de0c04185830d117249145f380cf137d024e0288f56809b024c00b804d1436278c04486970123000c4748a69150e005c028925f1282250c967853f090a1bfc0484093809a024c00c80510892022433f894d0a6e3b62044c051129d0136049867b00060144000828f05921fec0c2925d049e400c2ea8053073e0ecc8de8759196a23a44778f6114d222e420e90c5093d012640b813280070144000828f009201342cd80030c1601a68cf863e809b01447ab80038002014400c8049000601a400b804d13c62f243ad88e9150e1e1c18082ed09b20a3c2a18089014e13f425d8581086a031c92e80270142061c159404d80060004024828f005f4aec9224003805e0064024867b000201a402880170a5e278c3ae88e910ea022c31f8281079a1a5c34a867f05da000c545402f80a20134058802f077102c60458001002e014400c80490cf6022403483cd0d2a19fc02689e30eb623a443a82ed1516085c001c941090e000a057cd830e190136000801700a20064024867b011201a4045828f05920614922925d049e400c1808f57079a175433f83b3237a32d47b0804d1311022625d854309b20a3c05384fd0e4616042be80c7086211447ae925d004e00cc050818703d2088c1164049811201442718b43009243dc1764089809243dc02884e300a2022c7c383cc8093006426c80010a8617040494019803202c42cd80af0112005c000828f0182012437c860b11fe0d7c3e940c180a20064058867b0a5e18fc00b8019016219ec29789e30eb623a443a8a87011202bc04b8a8b042e250414984871d4e19fc00140b1815e022404b80510116138c1e688eb129102be00c801700020a3c05880c1015e1e1447f8ab314360b240df40af803202c400b80890cf614bc05740b180a202c40608785065e23fa060c0891dc502c602880010112006433d8a0305a23bf404e8037011201442d68137002e01fc1a78942813b06ac89a4089802e014404489e3013a18fc3ad88e9150e0bec00b80510112278c31f875b11e2229404e90f7088e0c9c382894e813b01ac00c80010162166c255809d076e17348e5409d80d60a3c25384ab04860ed472d8291013a197a058c01700a20224000863f00d6006414790f7065a03340468e8b060231f42558ff71bba1f6c65984fa811300640288001051e0b240df82cb09c60c047ae80890fa2280c1688507011a102c0668500811b19ec18e8a028007022c53b80e90005006600c8017011a02be4f180b11435023604680af08ae00041648185049e3ea2046c051002e006405785510a4615ec1a78f368033000402880af0032115c93d80b9129e252c2918aef0af5006603580af00a2000414787fb011a466c80281770cf6280c7ae801900ee102c0ac83b10cad02be05790f7002e278c06080af006903063ad80b191d22a1c00b8051127e251c4a789410b66087c7d98bbf1e421bd2057d0f701260144000828f059249140c2925d0602093c8018f571d161f4433d81650baa19fc8de83b31d2a3d8465a409380a20ffa044c001051e0b2c1808088811b000414782cb24324aea039c45717ed01460718001051e014404980170e02022c039860b006a168405880c513c62ed43ae88e9011a02bc56e81910e321032058c05100020a3c0498073006a166c30585a1002e01d433d86b5015e497415b8377182501ce0008051002e1c0404580730162030408980c5851e01ac7128f5d0079030602880b10b3618d4950807300020a3c049801700ea19ec35a925d056e0ddc5e440b180e60004147805101261c04058829300d2115c05c88fd247d02e6147859d01a61adc113406989b201ac75e8069076e1c6a058c07300a2005c380848f052643dc93d8665088d01ce000828f00a2024c00b80730b3618d495080af1a8a2b7403a817f211a46f40c8840d0eca1c5a057c6a10d860c6c0638067052215d2039c001051e01440498017011602bc058855b211a115c49f8bf7129a01cc705894a8167265c05984851c7101ce3ac88e911de22e454388e7067202cc35782bb00e502ce4cb8987138a12147d7824c80e70ce419b875911d223cc3ec88ef11722a1c47380b31e4201cc93389990f3213142a040b392fe495c8b68afa816302bc028800108ae2fdc93d40af80020a3c0288093002e02bc058879b0d9a27242ce8e0d0c2502c62ad89e30eb623bc45c84af00020ccc4a580b1129a48fc49f84c5021a1cc2058c28f038a393c30940af802e000414780510126278c3ad88f30fb223a4543848f21ee02bc556879b0d9a0d1c73691af1ad62dcc7ec825f18522532057c9e30eb623c445288e9150e250449f833706723c844a385b32016358454587ef042e0d441038b5881270b240c2824f22110206350859d0ffa14dc55840739652079c0b0405181c602bc00b80511f26278c3ad88ef117223a454380730e02022c000808105da2a2c5e48167060219ec10b80930b461ba41e98bcd06662fcc55080b102b625fa058c7530f4d024e045809302b62612049c0170116056c4b58085930e360c04940819f26005c4f1875b11d22a1c000808512923e4c00b89e30eb623a445580010322335c2ad8a870f0e) (ReplayFast.packedGroup 6 0x233414a8ff7062619d4228916080630004034828f08ae30cc01f8033211e00c428389470f6e11041f880f71e061a9c0ee403f862215bc1a181e4806300041478c330622000c0e2803f0d0634c4091402b803a000c0008cd9069a069c01582ff151619ec018800319b247b4559806b00020b6417f873f0d32421c478880f06e60d4c48b406b86e624ba015c001034e000c66c91ed11d222ac1a684950a0e143c288802b09a226bc49789171362011e6c882388063152c222402b80021294253806d191200a466681f90ade423a014c10f004e07c4110401f890e142c00082d90eb201143e88beb11d20c341858a69150e21d47628785085a007c3e6886d10263ab41c48028803b00c46158cd7003a00ac0d2800307ee45f45e488e9115629a4543878712922504076849719da11c45ca80b11d4100c61ff8653003a00ac0018701006245f44748a69150e250428584871d8e1e1410b80451b9e3c8421683f91e5100c6000801d005600860c88020803b00ac1a68941003a30ac66b800105b21d6474588e911562a1c45f81670a3e1474023401d800201a4015803112820d343ac804500c61bb400e40458eb223a4543850b008a1e12018c03119ae00ac4a0862500620ffc66b802b168600044a082c30622000c1478515128e1edc0ba8543014e1c8c65d814109fa00cc81a84030acd011e7518471041626ec4de915d065100c60158941008e18940184069868207dc4d04047805625041a68031008b121c285800105b21d643e88beb11d2085c2168070806300040d383fe805701140158031034a011c615849500060fdc8be8bc911d223bc47388ab150e22e43c380ed129245d423885b721b205340a887f700d2156c11e848d0d4501a600183f718562524028c003091601a2023c3ff0ca6011401581a500061c04017806707ee45f4473804702c501160228c2b0002398c0b5802b00621d6447488ef115622e4095404580020a3c18882c30caa0124412802b08ae30ca015c3ff0062000c022802b1856014400683f7179201a428384d1128d00366158003137a457400684b680d31d6c47483eb094901466158045095e00c424a81a5000645f41fb88e917922524543878701da22ac2db847122ea43643e6849302a221da015c0450e0200c40d28003000200648be83f711d22f244558a870a1e14443c3802b137625cc7168d8315a6487a015cbc90a22143c2838591073e12942688971005602a2022c0310002398c0b5818900020a3c20c86a5008900c6018870107fd012627b82948063253c66b867b000600c4024805107ed019e3ac88ef11ce22e458380668093000c02283f6806300c466b8653034a1d6c47788e711722c1c024805102c6011c033c00300020b64487897312da25d4716805f9fd20ef2028ccd70002112c32a8e63052a115c173404d98ba226a024ccd70cf601144a581a5127e011e0158948808b00042258003051e0c44161827f0caa106414a8823104a1ff41d88409034616145028015024e32a40eb403199ae19ec0d28003000200bc4e389bf008a00c40158978808b0a3c18882c30caa106427b8295104620943de8f55082e0ec4662402f8002000c1478191089609440e28f5d0832009c17c806d19c100661478251038a3d7423680368007038c001860b005e0144000828f0032166c0344019800601442714003808a000c00c8625128100f60d98928802f0a3c121803c8007022434b867b008a00bc00b80190006024c29a805f0a5e278c50d879911d2250436c8a871e4202da00cd08d0031000e0448695008a000c00b800105b2177c4b6896b0fa214d43818f70808b0144035863f0002006400b805100d6278c0238bc9211a286c4748a870f0e0c0403380890ab623bc46b804d1d4e03b402288f30fb2022c18587e512463e8413286d700920a5a045c2d9124e3a8c1028dcd004e18bc6ab4067818e019c09f80fa809b03b44b5892905a60c2c6c34047802e0064846806b13c6286c04489410d2e23a45348a8701264b3c37f8160808b0224022800300324234028801700d6286c4748a8713c6287c347869712e62654790804c808b011c022806b01161d642428e8b11d2239c5348a87160e2ca474b8ea71c72030404580170eb223a45438ea71d1629a474b88ab00020b644b9892718d23a8a045c003002e26544b682f3212624ac5ea826511d223bc479851d0a3e2a1c46b87d91df23e8460f8bbf0dae0ae4024cedd04d1011e022806b003242342ad801712d6011c49489850eba2f2447488ef150e235c3c38ef905a61222022c06b00324234001855b002e01440458979131624dc022899b0eb22f2455d8e8b11d2239c479851f06162a1c59487d902c21f3476e8be704b20122035c02f00a2000414782c9037e138c03580890122024c3ac84851d1623a44738a69150e2c1c5948e971d4e38e40608017127d024e001894281230064846894080d700bc000828f059206fc02fcf87011101365df8160805f01440268017005e286c044892313c623bc46b809301223ecc6ae8dcc809b0064000806b09be013402f84ad076e3d72026c01909be01ac0178093009a005c000828f13c647b425688e9073e2a1c3c3830118fa05ac2938948805f0284000828f0126013401740a181420064846800300a215ec2a8801700a2024c3ac88e9150e)))) (q (q (ReplayFast.packedGroup 6 0x2a1c0b380ed000a143c2ef850b06162624009c24916b100160048cd700423a2c3ac88e9150e059c07688ab11ce23bc58988bf000e1c0400082d9003200142ad80990a3a00fc18587e516b221c44158869006600e40018029005e32dc752841f002500e64de8095132900ce0048cd7000600843ac88e911562a1c0b38e8b000a156c04c851d01da000416c8007003200fc1858b5910561f9443888f1101e23bc58988bf0e02029c1f9802f123224c44de8efb09322adc2dd810106a2303a017c00300020b646af80290b1a1984514814f169900a648e83c512690016001800919ae0084745875911d22a1c0b380ed115623c440788e7117e000416c8517226a00147cc858d196e10bc01c816d22ea3a8c3f28b59100a21a4014927117ce2dd47588faf1d4a196a014c4af20aa00447ec80788033002466b800b00423a2c3ac88e9150e059c45588bf11ce00040d280050ab6026401480190616027a014c63d0ea6150c053872318f228bc2d3874e800b03b466b8517226a3e642c6821322ea2d6486c8869000a053c1fd40218012335c003870100161764001800105b200bc16e875b179223a447388ab150e1e1c07680210a1e00a4019803f924e25cc01f8976805300a40048cd7000e000c01782dd17920084287875b11d22a1c3c380ed060222ac000828f09a212941cf84d7127e05ac18585bd16b209244de402f8012335c003870100161764001802100520054017875911d2239c7458a8702ce1444287893f00670c2c5ac8249044a2662017c63d0ea6134426189f311ea1b540cb85a71672074c702871d0e3e15f2014c0210012335c00387591d1623a4543816718ce14444d981b512e10086005800919ae001c001800100621d641fb8e8b11d2012c5e4401d99ae000c1fb894d129216340284019800e24fa004c0090ca6001c00c801f1281006601080008013001c0048001051e002c00686530e021764001917d062e239a004c001005e00a2003c00105b20d34003875911d222ac543800919ae059c74580ed00320074022850f130a262401f8928803b000c00380090032335c745875911d22a1c0b380ed115623bc3ea834d00020b6400e855b01321474751820f0426357c48c8cd51261007600380090eb223a454388ab069a000416c806e8033000c0058cd71d161d644748a8702ce03b40008311069a0b6431e82c312820354022851d1d4608148c69035019a18647668a2f0b4a28c4041860107ae2b344d040098ca6001c4a0801f00c5001e0008311069a002c14782d90032335c00e80470ab600cc3ac8e8b11d22a1c0b380ed009a143c7518205000e014c15982af052a3fdc3db8311051e051c0e789a1145e00241a083650a0a234a003ccd700063a2c3ac88e9150e059c0768cd9000e2532026c75911d2012e45580a48067002c3db801d19ae0004188800309a2152c2778cd900661d6c19f88e911e20494455880f1cbe0184029891d0b7624d2023c019008e1d6447488ab0462136a023c00b0032007466b834d00020b643ac8e8b11d22acc4558a8702ce03b40188c670a1e01ac39f89b3007f00e475140318ea60a3c7d482fd0bee169430c832c803b00041888003051e18f420c827f00ca026c0258a050f6e013417c401980020c44380800b0bb2000c14786530b461ba4706866319b21d6c47488e7150e003400c867b0d4a32241d0806d052a12845dd882918ce0d9c07b82ce80333834404831f140a0a54036839a801b168c3a9864b044d002e005801919ae0074001804705ba003401f875f05fe23ec47488ef0a1e144418588b916b200c412489c4801700646158cd7003a000c02382dd0ebe23a40058c2b19ae26ec4de915d0c1a2f62005c00300020a3c16b800a807f007400182dd007e25ca023c019003a000c1a68cd9129200fe3af88e911562a1c6158cd7003a000416c82ff1d1611c48ba802b81da3a8a00cc3ff0ca600740018019005600fc16f8759003e011c47488e7122226144c3892912fe0d3475780ad00f5011e001800105b21d6400f88ef11ce24444c282e1130e25fc45c8b0707a2017a01fc0010322018c01f402b8032194c00e800300560b748f688e911de22e402380ad05fe2a2c10b801f12d602144c24047800207140238613063207c42ed4047805600fe00c801d00f900ae00e81690002007400c81a7005623a447788f1150e22e440787850f1219ec10b801d0ca600641a6803f0e02000c220801f03be0fc400d8985130e24a407e8e2d00220394600403f8eb2007c077402b8002069c1a680030a16141c28785111222006c4c28987125247b447488ab008d0066000802b0032007401486530e02000c16e91ed11ce058c03388e9160e23bc45c8b1300e20bfc5458217061a2a1c001803f006210b4214913080e300040158019003a00a4329870100060b748f688e702c6019c4748b07150e143c01fcad301b63be477889948063360c0674029851e09440e28f5d0062176a00cc02b00020074147801909a227cc64480d31cbe129401485ab011e07e43fe82ab0fb5006600080190056007400182dd007e141c2878971136226bc055892e807f007400182d705ba000414782ff151619ec18088231eaa1f6c018cff709ad00ae001801d000233640348311051e00ac22b8c33007e423c019803105fe19ec18f924b109a) (q (ReplayFast.packedGroup 6 0x1c008802302160e3431a8af70dd229b464f80810a06180a011c75b11d22a1c534800105b20d8400b896b12da3b1c7b88f8c802f0fa400b4011800a1d6c005800d000e24fc1f48011129e005e7d980ae8023166c00086350d42008c483806d002d001e00d800300020044017800705ae0094019862f1eba009c063801e806723c445288e9150e29a4559894f00662efc7d981ff1d263f64181812d0de900ce03f896a800f0a3c29786ab1cba3d740638bf708da001a017c0010b36000c1478fa9005e0b5c0128033063601b421140338b36397448380270bd204a2017c0bd0cf614ba008c59b0c6a2bdc3508191091e0902006c005001600043ad88e9150e29a416c834d006200344a78361005e002c006800500361d6c000834d00062acc1b989470062253c8578361051e01644778b130faa23a454385af092a00cc19980ff0f361e7455086d90a7624ac3e7801104c208e442a83870a221c145e440338622166c1478bbb044e00cc32c8e5c80670a3c18882f713fa02fc5dd80590b36013c33883b501924372006c001000a201c3558e5d001a031c23a4031851e01642cd838d0c6a1a843748a6d193e201c3388603191e27c420a401b8cce0002005c00b0036252c4a68153129d006e0028001051e006c22b8af8805f25047638f8d042e030a014c50b1d8e3e3435d8dce8037006c005875b005223bc46b88e9150e253c49f83e9177e252c07580b68053006c3ad88e9150e29a400082d9069a00a44a08ec71f1a085c19a8020805300140008c61069a006c005875b11de235c4748a871566000c24a815508920dcc483806b1a6a26d448b80d91f620d8411c401b80160014000925f0a4a253c00d800d06661db200dc59d08161aac3de8f6109fe32e430c400d9eba0a3c0064013803613f2006cbcd05ee031c96b400b801a002c00980290eb623a424a88e7160e2a1c49f80b3129a1d6c45888e9150e3c8447788b90b26382c52c8339005900a6009800500e60002009c00b001a1d6c0028029002500b63f789f7081e2f2447d851d0c55004e380875b11d22a1c009923f0a4a24fc790894d1162252c47788b911d2164c36d86ca80271d6c4748a8714d200142d7850b1d8e3e3410b80211e42373c21680131e5100a64748a8714d2000c000828f00523b1c18089a9084500a6350859d0ffa00da005c0290016250c22b8005000248fc29285351f5234bc2cf874e8053003400280030002250400c82d7004a00a426889f30421009601281871ebd00a649f89471296000c3ad88f111e61f6445288e9150e2acc4858ad3152204bc7ec830e8033061432181ed0dd61b0c03691ca801700140008af70016250400286a115ee003400080d30d6e008c26889f30032129a011c0010cee251a00cc64d030e0842006c019001a00041a68701000a00840d3807280431d6c4748a8714d2000416c850b090e3b1c0ad8bc91b9e311c00ec42d210d00360068019929600040028c61069a1d6c47788b905b205e2006c941000a00640d7800c80330004630800a801b1d6c000834d1566016c0d3400b88ae02e2004c48703150016071800300121d644748a87001600144768301001a000402a8001001600243ac88e9117e00141a68019130a2624226898a803300143ac88e911de235c0058a8702ce23b4076800105b21474751820f0032007200dc4fb1c06006a00fc28f08da045c27e401b897607aa005c00d000a000c00486530016007c00d8985007a262a005c00d0006002c004875911d22a1c002802105ae008c74587850602000414780290b661bb40fb846d09f20652014c001000613f420b84fb206a3bf420590750971008e00680210006001400482dd00160004147867b011a3bf4066802315160c04646860901e900860148001001a002c0028311004100a600582630001008e376809c803b26f46ac8e0f137d00663ac88e9150e23b41098cd71156357a006c009034a00140114009801a00640068009000a0eb400480050016000400e8005000600340048cd707ee2f242838511082224fc18580af008626d200ec753051e0c4416186550832398c27082af24960ec41ec839d038e06ec2008a050df6043c1bd802d09a2028a006c009000a000c00e8cd90822335c5e4800b001a013200ec00b001200340028233000200a425d800b001a000c65f8525003a0a6427d4029851e0c44161865508320124270810f104a128c203843d073a13ec1df8076801b00c400040098012003400cc005129e25240018cd90366248a006c00900020a3c005800d0ca6001400180190052459c1fb88e917922a1c2888787129e24fc18580ae8053168c14783110586195420c80650092089c0878825094610242d485f907390066002800b0bb21d644738f8705990026000828f001600342d180050006002400c8cd90eb623a45438787060200a4010c61f09220082014c00100060a3c16b84d71fee3aec1ae867908160e82010c5a30002000c1478069100e105c3278525191a270c669879d11ca303200cc00b00020a3c00685a30006006439186ed21ba021c0fb842106b6492c32f40198016000c000800500120a3c00685a30eb223a454387870602136c24586230176323486e40098b463ea433d808d100e3bf40668007882e1404557840b02f90016003800919ae00843ac8e8b11d2) (ReplayFast.packedGroup 5 0x1430581851472000429786b523960064001903506362bdc2d090652319004e1778004801b0a3c2368bcd155e13f2005c0050016186c269400b80163d5c002400b800a00d400680130016000c000828f002e006c243850b07ee459c53b88e900a62a1c49084228037314400240178016004c002860b002e2ed40c2800300020a3c00d82b3206a007a00dc00115ee0614002860b1eba0c6c35a8a390cba167c30c840c802f000c009800b030a0034002860b00020a3c8b388e914d22a1c4a080170f120c0415980dd1ea5005e7718013800a3d5c00580050002006401a401180da12c45b6400d801600140008c61006900263ae88e9150e29a400280010ca60644285803b1b9e3b1c7c68009085a16c47ac400ba432001600280e2800f0c540004005800e0014005800307ed002e000800318c23362003c0070022002c00980170019004e00580130022001c3ad800511d22a1c53485af0e02006c1f480250052262200dc02112d5002e0098011000e001400580230082006c00bc3e90eb623a45438017004a273200dc75b11de1f544748a870006000416c8977121e249c00d8978804b0924343840f1ded004e0088007069a004c012800d804e0d843ad88ef11ae23a4543800105b2003463d8bd70da203b40db40278042262a006c75b11d22a1c001800105b2273448e898906c23b1c0068f8c804b004c1a680110e0200844a0401b86c231ec5eb82610055004e002800b092a00041478059069a004400380030eb6239c47788d711d22a1c55982d906e6003c00d818f06c2004c5f88c7b17ae1b44489892b01da3ec411c40138006247409a8998801f00041478059062218d471285a1004e01b415986670f16003a008c011001600140038013000a000414792b70eb6239c4748a87127e2534458894317ce25047908b290059004e000828f256e000c0118cbf0a4a004c8dd4023800600041478635003238942d082d71eba009c03682ae8023002c0008005051e4adc1a680070eb623bc46b88e9150e29a416c80110046253c4a08ea712864b3c4a6823518f5008e008800700160014081800b000a0044000828f256e0d340a4401180160004002828f256e0164003875b11de235c4748a87092a0754008855b129e008c012813518f62f5c33f86d101da3ec48948236804b001c001875b11de235c4748a87250624741398bc90f0e36cc7d8848880471d6c47787d511ae23a45438003122618ec4cc892b17921e1c3688db304c21222008c003129e00444c98917035a24ba008c00300222e2c09a891c802318ec4cc8b61125500360049086800f0014005801b0ca617643ad8001001a))) (q (ReplayFast.packedGroup 3 0x35c03a4007802a000c0068cd90e02002c009800105b20d343ae88e914d22a1c00880070a16121c01d8ec51f1a126c763805700390056007800d03920012008c0010026002c0188311069a003c002860b176a16840018011231a031c30c86c3016a0a32008c003001a3364007800b002611e404b875d0cf623a40778add14d23762007c013001a002c002860b00060004147863f1c4a00447ae82af001e0b5a009c00d1f260012006c00b000600040098c61030a14bc5f29167087623a47ae91cb14d2014c00a903500ba003200ac001030a002c2978be50876472c00180150305004e00984e30009004e009800b0b36) (q (ReplayFast.packedGroup 1 0x243ae88e9150e003c000828f256e015449f8301129a3c843c388b10d1a0a12008c003001a33640058013000e1d744748a87000a182c2d0800f0b36) (ReplayFast.packedGroup 0 0x3f501c60014006863f001a000c66c80150016004c00387010022)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h58 h59 h61 h63 h64 h90 h91 h100 h105 h110 h122 h125 h127 h191
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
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
  have u36 := (R (R (R Z4065 u27 27) u91 91) u100 100)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3415,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1055 u69 69),Z1879,Z2642⟩,⟨⟨Z513,Z3713,Z513,Z513⟩,(R Z1210 u72 72),(R (R Z2062 u72 72) u100 100),Z2756⟩,⟨⟨(R u7 Z691 7),Z3877,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R (R (R Z2327 u105 105) u110 110) u125 125),Z2859⟩,⟨⟨(R u90 Z882 90),Z4114,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1637,(R Z2484 u110 110),Z3158⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3501,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u6 Z1914 6),Z2658⟩,⟨⟨Z565,Z3760,Z565,Z565⟩,(R u90 Z1301 90),(R (R Z2143 u44 44) u58 58),Z2780⟩,⟨⟨(R u71 Z732 71),Z4030,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1517,Z2351,Z2896⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4132,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R u36 Z1695 36),(R u121 Z2523 121),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3602,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),(R u7 Z1965 7),Z2684⟩,⟨⟨Z610,Z3805,Z610,Z610⟩,(R (R Z1396 u26 26) u27 27),Z2213,Z2800⟩,⟨⟨Z781,(R (R Z4066 u27 27) u91 91),Z781,Z781⟩,Z1562,Z2404,(R u57 Z2927 57)⟩,⟨⟨Z986,Z4150,Z986,Z986⟩,(R (R Z1745 u66 66) u100 100),Z2573,(R Z3315 u127 127)⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3654,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1176,(R u71 Z2003 71),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z642 6),Z3837,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1440,Z2265,(R u63 Z2821 63)⟩,⟨⟨(R u65 Z832 65),Z4084,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1613 u64 64),Z2450,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z1022,(R (R Z1796 u67 67) u100 100),(R Z2618 u59 59),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3432,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z1884,Z2646⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3721,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1216,(R u57 Z2072 57),Z2760⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2334,Z2869⟩,⟨⟨(R Z894 u66 66),Z4118,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1647 1),Z2488,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3514,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1102 70),(R u6 Z1921 6),Z2662⟩,⟨⟨Z572,Z3775,Z572,Z572⟩,(R u90 Z1309 90),(R (R Z2167 u105 105) u122 122),Z2784⟩,⟨⟨Z749,Z4037,Z749,Z749⟩,Z1522,(R u63 Z2385 63),Z2900⟩,⟨⟨Z956,Z4136,Z956,Z956⟩,(R u36 Z1705 36),(R u121 Z2531 121),Z3303⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3616,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1148 71),(R u7 Z1974 7),(R Z2694 u100 100)⟩,⟨⟨Z618,Z3816,Z618,Z618⟩,(R u90 Z1415 90),(R Z2218 u105 105),Z2804⟩,⟨⟨(R Z790 u72 72),(R (R Z4070 u27 27) u91 91),(R Z790 u72 72),(R Z790 u72 72)⟩,(R (R Z1585 u91 91) u127 127),Z2413,(R u121 Z2938 121)⟩,⟨⟨Z992,Z4155,Z992,Z992⟩,(R u36 Z1751 36),Z2580,Z3320⟩⟩,⟨⟨⟨Z460,Z3661,Z460,Z460⟩,(R Z1186 u8 8),(R u36 Z2016 36),Z2733⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R Z2273 u100 100),Z2833⟩,⟨⟨Z840,Z4088,Z840,Z840⟩,Z1621,(R (R Z2461 u44 44) u64 64),Z3086⟩,⟨Z1032,(R u36 Z1812 36),Z2625,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u36 Z161 36),Z3443,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u6 Z1073 6),Z1892,(R u36 Z2650 36)⟩,⟨⟨(R Z549 u44 44),Z3739,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u121 (R u90 Z1251 90) 121),(R u57 Z2080 57),Z2765⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u90 Z1508 90),Z2339,(R Z2885 u64 64)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4123,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1661,(R u57 Z2497 57),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3545,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1116 7),(R u70 Z1935 70),(R u36 Z2666 36)⟩,⟨⟨Z578,Z3782,Z578,Z578⟩,(R (R u90 Z1319 90) u122 122),(R (R Z2191 u44 44) u59 59),Z2788⟩,⟨⟨(R Z760 u8 8),Z4041,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1531,(R u63 Z2390 63),Z2904⟩,⟨⟨Z976,Z4141,Z976,Z976⟩,Z1724,Z2553,Z3307⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3627,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1155 71),(R u71 Z1988 71),(R Z2699 u100 100)⟩,⟨⟨(R Z627 u69 69),Z3826,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,Z2250,(R u63 Z2808 63)⟩,⟨⟨(R u1 Z800 1),(R (R Z4074 u27 27) u91 91),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1590,(R Z2429 u127 127),(R u121 Z3028 121)⟩,⟨⟨Z999,Z4160,Z999,Z999⟩,Z1763,(R Z2589 u122 122),Z3331⟩⟩,⟨⟨⟨Z474,Z3690,Z474,Z474⟩,Z1191,Z2025,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z664 70),Z3863,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2278,Z2839⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z4094,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1626,Z2469,Z3096⟩,⟨Z1039,(R (R u36 Z1825 36) u44 44),Z2629,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3488,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),(R Z1902 u69 69),Z2654⟩,⟨⟨Z554,Z3756,Z554,Z554⟩,(R u90 Z1296 90),Z2135,Z2770⟩,⟨⟨(R u71 Z726 71),Z4025,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u90 Z1512 90),Z2343,Z2891⟩,⟨⟨Z931,Z4127,Z931,Z931⟩,(R u65 Z1679 65),(R u57 Z2505 57),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3586,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u70 Z1947 70),Z2677⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,(R Z2196 u59 59),Z2793⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,(R u63 Z1544 63),(R u63 Z2396 63),Z2909⟩,⟨⟨Z980,Z4145,Z980,Z980⟩,(R (R Z1741 u66 66) u100 100),(R Z2565 u58 58),(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3644,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,Z1168,(R u71 Z1997 71),Z2706⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1428,Z2256,(R u63 Z2815 63)⟩,⟨⟨(R u65 Z824 65),Z4080,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1609 u64 64),(R Z2434 u127 127),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z1003,Z1786,Z2594,Z3339⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u27 27),Z3707,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,Z1200,Z2045,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z676 70),Z3873,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),Z2317,(R Z2854 u127 127)⟩,⟨⟨Z875,Z4098,Z875,Z875⟩,Z1633,Z2479,(R Z3100 u122 122)⟩,⟨Z1048,Z1869,Z2637,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3417,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1056 u69 69),Z1880,Z2643⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3716,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1212 u72 72),(R (R Z2063 u72 72) u100 100),Z2757⟩,⟨⟨(R u7 Z694 7),Z3878,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1483,(R (R Z2328 u105 105) u125 125),Z2860⟩,⟨⟨Z884,Z4115,Z884,Z884⟩,Z1638,(R Z2485 u110 110),Z3178⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3505,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R u6 Z1915 6),(R u36 Z2659 36)⟩,⟨⟨Z566,Z3761,Z566,Z566⟩,(R u90 Z1303 90),Z2158,Z2781⟩,⟨⟨Z735,(R (R Z4033 u27 27) u91 91),Z735,Z735⟩,(R u90 Z1518 90),Z2353,Z2897⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4133,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R u36 Z1696 36),(R u121 Z2525 121),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨Z391,Z3610,Z391,Z391⟩,(R u71 Z1142 71),(R u7 Z1967 7),Z2686⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,(R u90 Z1412 90),Z2214,Z2801⟩,⟨⟨Z784,(R (R Z4067 u27 27) u91 91),Z784,Z784⟩,Z1563,Z2409,(R u57 Z2928 57)⟩,⟨⟨Z987,Z4151,Z987,Z987⟩,Z1746,Z2574,Z3317⟩⟩,⟨⟨⟨Z454,Z3656,Z454,Z454⟩,Z1178,(R u71 Z2004 71),(R Z2726 u61 61)⟩,⟨⟨(R u6 Z644 6),Z3839,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),Z2268,(R u63 Z2823 63)⟩,⟨⟨(R u65 Z834 65),Z4085,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1617,(R (R Z2456 u44 44) u64 64),Z3083⟩,⟨(R Z1025 u5 5),(R (R Z1797 u67 67) u100 100),(R Z2619 u59 59),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3433,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1065 6),Z1886,Z2647⟩,⟨⟨Z527,Z3733,Z527,Z527⟩,(R u57 Z1234 57),(R u57 Z2074 57),Z2761⟩,⟨⟨(R u7 Z703 7),(R (R Z4017 u27 27) u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1496,Z2335,(R Z2880 u64 64)⟩,⟨⟨Z898,Z4119,Z898,Z898⟩,(R u1 Z1649 1),(R u57 Z2490 57),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3517,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1103 70),(R u6 Z1923 6),(R u36 Z2663 36)⟩,⟨⟨Z574,Z3776,Z574,Z574⟩,(R u90 Z1312 90),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2785⟩,⟨⟨Z751,Z4038,Z751,Z751⟩,Z1523,Z2387,Z2901⟩,⟨⟨Z963,Z4137,Z963,Z963⟩,(R u36 Z1707 36),(R u121 Z2532 121),Z3304⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3617,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),(R u7 Z1976 7),(R Z2696 u100 100)⟩,⟨⟨Z619,Z3817,Z619,Z619⟩,(R u90 Z1416 90),(R Z2219 u105 105),Z2805⟩,⟨⟨Z792,(R (R Z4071 u27 27) u91 91),Z792,Z792⟩,(R (R Z1586 u91 91) u127 127),Z2415,(R u121 Z2943 121)⟩,⟨⟨Z993,Z4156,Z993,Z993⟩,(R u36 Z1752 36),Z2583,Z3321⟩⟩,⟨⟨⟨(R u90 Z463 90),Z3663,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1187 u8 8),Z2019,Z2736⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1454 u61 61),(R Z2274 u100 100),Z2835⟩,⟨⟨Z845,Z4091,Z845,Z845⟩,Z1622,Z2466,Z3087⟩,⟨Z1034,(R (R u36 Z1820 36) u44 44),Z2626,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3446,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),Z1895,Z2651⟩,⟨⟨(R Z551 u44 44),Z3742,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 (R u90 Z1252 90) 121),Z2086,Z2766⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1509,Z2340,Z2887⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4124,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1670 65),(R u57 Z2499 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3546,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1118 7),(R u70 Z1938 70),(R u36 Z2667 36)⟩,⟨⟨Z579,Z3784,Z579,Z579⟩,(R (R u90 Z1320 90) u122 122),(R (R Z2193 u44 44) u59 59),Z2790⟩,⟨⟨(R Z761 u8 8),Z4042,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1534,(R u63 Z2392 63),Z2906⟩,⟨⟨Z977,Z4142,Z977,Z977⟩,Z1725,Z2560,Z3308⟩⟩,⟨⟨⟨Z421,Z3633,Z421,Z421⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2700⟩,⟨⟨(R Z628 u69 69),Z3827,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1420,Z2252,(R u63 Z2811 63)⟩,⟨⟨(R u1 Z804 1),(R (R Z4075 u27 27) u91 91),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1593,(R Z2431 u127 127),(R u121 Z3039 121)⟩,⟨⟨Z1000,Z4162,Z1000,Z1000⟩,(R Z1772 u3 3),(R Z2591 u122 122),Z3333⟩⟩,⟨⟨⟨Z478,Z3696,Z478,Z478⟩,Z1194,(R u36 Z2028 36),(R Z2748 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3864,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1468,(R Z2297 u61 61),Z2844⟩,⟨⟨(R (R Z870 u2 2) u26 26),Z4095,(R (R Z870 u2 2) u26 26),(R (R Z870 u2 2) u26 26)⟩,Z1628,Z2470,Z3097⟩,⟨Z1041,Z1852,Z2630,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3489,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1905,(R u36 Z2655 36)⟩,⟨⟨Z557,Z3757,Z557,Z557⟩,(R u90 Z1297 90),(R (R Z2138 u44 44) u58 58),Z2771⟩,⟨⟨(R u71 Z727 71),Z4026,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1513 90),Z2345,Z2892⟩,⟨⟨Z937,Z4128,Z937,Z937⟩,(R u65 Z1682 65),(R u121 Z2516 121),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3589,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2678⟩,⟨⟨(R Z602 u5 5),Z3791,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,Z2201,Z2794⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,(R u63 Z1549 63),(R u63 Z2398 63),Z2910⟩,⟨⟨Z981,Z4147,Z981,Z981⟩,(R (R Z1742 u66 66) u100 100),(R Z2566 u58 58),(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3645,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,Z1170,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z635 6),Z3831,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2259,(R u63 Z2817 63)⟩,⟨⟨(R u65 Z826 65),Z4081,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1610 u64 64),Z2435,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z1004,Z1789,Z2606,Z3341⟩⟩,⟨⟨⟨Z501,Z3708,Z501,Z501⟩,Z1202,Z2051,Z2753⟩,⟨⟨(R Z682 u110 110),Z3874,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1478 u125 125),(R (R (R Z2323 u105 105) u110 110) u125 125),(R Z2856 u127 127)⟩,⟨⟨(R u90 Z876 90),Z4099,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1634,Z2480,(R Z3101 u122 122)⟩,⟨(R Z1051 u69 69),(R Z1874 u5 5),Z2639,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3424,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1057,Z1881,Z2644⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3718,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1213 u72 72),(R u57 Z2067 57),Z2758⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,Z2330,Z2862⟩,⟨⟨(R u90 Z886 90),Z4116,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1639,Z2486,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3510,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R u6 Z1918 6),Z2660⟩,⟨⟨Z568,Z3762,Z568,Z568⟩,(R u90 Z1306 90),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2782⟩,⟨⟨Z739,Z4034,Z739,Z739⟩,(R u90 Z1519 90),Z2382,Z2898⟩,⟨⟨Z951,Z4134,Z951,Z951⟩,Z1701,(R u121 Z2528 121),Z3301⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3613,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2688⟩,⟨⟨Z613,Z3810,Z613,Z613⟩,(R u90 Z1413 90),Z2215,Z2802⟩,⟨⟨(R Z786 u72 72),(R (R Z4068 u27 27) u91 91),(R Z786 u72 72),(R Z786 u72 72)⟩,(R (R Z1582 u91 91) u127 127),Z2410,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z989,Z4153,Z989,Z989⟩,(R u36 Z1748 36),Z2577,Z3318⟩⟩,⟨⟨⟨(R u90 Z457 90),Z3658,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1181,Z2005,Z2729⟩,⟨⟨(R u6 Z647 6),Z3854,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R Z2270 u100 100),(R u63 Z2824 63)⟩,⟨⟨(R u65 Z835 65),Z4086,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1618,(R (R Z2458 u44 44) u64 64),Z3084⟩,⟨(R Z1027 u5 5),(R u36 Z1800 36),(R Z2620 u59 59),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3436,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),Z1889,Z2648⟩,⟨⟨Z528,Z3735,Z528,Z528⟩,(R u57 Z1235 57),(R u57 Z2076 57),Z2762⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1497,Z2336,(R Z2881 u64 64)⟩,⟨⟨Z902,Z4120,Z902,Z902⟩,(R u1 Z1650 1),(R u57 Z2493 57),Z3199⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3519,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1105,(R u6 Z1924 6),(R u36 Z2664 36)⟩,⟨⟨Z576,Z3778,Z576,Z576⟩,(R (R u90 Z1317 90) u122 122),(R (R Z2169 u110 110) u122 122),Z2786⟩,⟨⟨Z755,Z4039,Z755,Z755⟩,(R u90 Z1525 90),(R u63 Z2388 63),Z2902⟩,⟨⟨Z965,Z4138,Z965,Z965⟩,Z1710,Z2537,Z3305⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3618,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R Z2697 u100 100)⟩,⟨⟨Z622,Z3823,Z622,Z622⟩,(R u90 Z1417 90),(R Z2220 u105 105),Z2806⟩,⟨⟨(R u1 Z795 1),(R (R Z4072 u27 27) u91 91),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,Z2419,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨Z995,Z4158,Z995,Z995⟩,(R u36 Z1754 36),Z2586,Z3323⟩⟩,⟨⟨⟨(R u90 Z466 90),Z3670,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1189 u8 8),(R u36 Z2022 36),Z2742⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1457,(R Z2275 u100 100),Z2836⟩,⟨⟨Z849,Z4092,Z849,Z849⟩,Z1623,Z2467,Z3088⟩,⟨Z1035,(R (R u36 Z1823 36) u44 44),Z2627,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3470,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1076 6),(R Z1900 u69 69),Z2652⟩,⟨⟨(R Z552 u44 44),Z3743,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 Z1260 121),Z2117,Z2767⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1510,Z2341,Z2888⟩,⟨⟨Z925,Z4125,Z925,Z925⟩,(R u65 Z1673 65),(R u57 Z2502 57),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨Z368,Z3550,Z368,Z368⟩,(R u7 Z1120 7),(R u70 Z1941 70),Z2674⟩,⟨⟨Z580,Z3786,Z580,Z580⟩,(R (R u90 Z1321 90) u122 122),(R (R Z2194 u44 44) u59 59),Z2791⟩,⟨⟨(R Z763 u8 8),Z4043,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u63 Z1538 63),(R u63 Z2394 63),Z2907⟩,⟨⟨Z978,Z4143,Z978,Z978⟩,Z1727,(R Z2562 u58 58),Z3309⟩⟩,⟨⟨⟨Z425,Z3641,Z425,Z425⟩,Z1158,(R u71 Z1993 71),Z2703⟩,⟨⟨(R Z630 u69 69),Z3828,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1421,Z2253,Z2813⟩,⟨⟨(R u1 Z806 1),Z4077,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1595,(R Z2432 u127 127),(R (R Z3050 u91 91) u127 127)⟩,⟨⟨Z1001,Z4163,Z1001,Z1001⟩,Z1783,(R Z2592 u122 122),Z3335⟩⟩,⟨⟨⟨Z481,Z3697,Z481,Z481⟩,Z1196,(R Z2035 u8 8),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1471,(R Z2299 u61 61),Z2845⟩,⟨⟨Z872,Z4096,Z872,Z872⟩,Z1629,Z2471,Z3098⟩,⟨Z1043,Z1860,Z2633,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3491,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),(R u6 Z1909 6),Z2656⟩,⟨⟨Z563,Z3758,Z563,Z563⟩,(R u90 Z1298 90),(R (R Z2140 u44 44) u58 58),Z2776⟩,⟨⟨(R u71 Z729 71),Z4027,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u90 Z1514 90),Z2346,Z2894⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4129,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R Z1687 u105 105),(R u121 Z2519 121),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3591,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R Z1952 u110 110),Z2680⟩,⟨⟨Z607,Z3801,Z607,Z607⟩,Z1394,Z2202,Z2796⟩,⟨⟨Z777,(R (R Z4063 u27 27) u91 91),Z777,Z777⟩,(R u63 Z1550 63),(R u63 Z2399 63),Z2911⟩,⟨⟨Z982,Z4148,Z982,Z982⟩,(R (R Z1743 u66 66) u100 100),(R Z2567 u58 58),(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3652,(R u90 Z450 90),(R u90 Z450 90)⟩,Z1172,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z638 6),Z3833,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1431,Z2261,Z2819⟩,⟨⟨(R u65 Z828 65),Z4082,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1611 u64 64),Z2437,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z1013,(R (R Z1794 u67 67) u100 100),(R Z2615 u59 59),Z3351⟩⟩,⟨⟨⟨Z504,Z3710,Z504,Z504⟩,Z1204,(R (R Z2059 u72 72) u100 100),Z2754⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,(R Z1479 u125 125),(R (R (R Z2325 u105 105) u110 110) u125 125),(R Z2857 u127 127)⟩,⟨⟨Z878,Z4100,Z878,Z878⟩,Z1635,(R Z2482 u110 110),(R Z3102 u122 122)⟩,⟨(R Z1053 u69 69),(R Z1875 u5 5),Z2640,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3425,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1060 6),Z1883,Z2645⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3719,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R Z1215 u72 72),(R u57 Z2070 57),Z2759⟩,⟨⟨(R u7 Z700 7),Z3881,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,Z2332,Z2863⟩,⟨⟨(R u90 Z889 90),Z4117,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u1 Z1644 1),(R Z2487 u110 110),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3512,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1100 70),(R u6 Z1920 6),(R u36 Z2661 36)⟩,⟨⟨Z569,Z3763,Z569,Z569⟩,(R u90 Z1307 90),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2783⟩,⟨⟨Z746,Z4035,Z746,Z746⟩,(R u90 Z1520 90),Z2383,Z2899⟩,⟨⟨Z952,Z4135,Z952,Z952⟩,(R u36 Z1704 36),(R u121 Z2529 121),Z3302⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3615,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R u7 Z1973 7),Z2691⟩,⟨⟨Z616,Z3811,Z616,Z616⟩,(R u90 Z1414 90),(R Z2217 u105 105),Z2803⟩,⟨⟨(R Z787 u72 72),(R (R Z4069 u27 27) u91 91),(R Z787 u72 72),(R Z787 u72 72)⟩,(R (R Z1583 u91 91) u127 127),Z2412,(R u121 Z2936 121)⟩,⟨⟨Z990,Z4154,Z990,Z990⟩,(R u36 Z1749 36),Z2579,Z3319⟩⟩,⟨⟨⟨(R u90 Z459 90),Z3660,(R u90 Z459 90),(R u90 Z459 90)⟩,(R Z1184 u8 8),Z2011,Z2730⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1452 u61 61),(R Z2271 u100 100),Z2829⟩,⟨⟨(R u65 Z837 65),Z4087,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1620,(R (R Z2460 u44 44) u64 64),Z3085⟩,⟨Z1031,(R u36 Z1805 36),Z2623,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3437,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1071 6),Z1890,Z2649⟩,⟨⟨Z532,Z3737,Z532,Z532⟩,(R u121 (R u90 Z1249 90) 121),(R u57 Z2078 57),Z2764⟩,⟨⟨(R u71 Z714 71),Z4019,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1502 u26 26),Z2337,(R Z2884 u64 64)⟩,⟨⟨Z905,Z4121,Z905,Z905⟩,(R u1 Z1653 1),(R u57 Z2496 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3524,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1110,(R u6 Z1925 6),Z2665⟩,⟨⟨Z577,Z3780,Z577,Z577⟩,(R (R u90 Z1318 90) u122 122),Z2170,Z2787⟩,⟨⟨Z758,Z4040,Z758,Z758⟩,(R u90 Z1526 90),Z2389,Z2903⟩,⟨⟨Z975,Z4140,Z975,Z975⟩,(R Z1718 u2 2),Z2541,Z3306⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3619,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1153 71),(R u7 Z1978 7),(R Z2698 u100 100)⟩,⟨⟨Z625,Z3824,Z625,Z625⟩,Z1418,(R Z2222 u105 105),Z2807⟩,⟨⟨(R u1 Z798 1),(R (R Z4073 u27 27) u91 91),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1588,Z2421,(R u121 Z3027 121)⟩,⟨⟨Z998,Z4159,Z998,Z998⟩,Z1760,(R Z2588 u122 122),Z3328⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3689,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1190,(R u36 Z2023 36),Z2745⟩,⟨⟨(R u70 Z661 70),Z3862,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,Z2276,Z2838⟩,⟨⟨Z858,Z4093,Z858,Z858⟩,Z1625,Z2468,Z3095⟩,⟨Z1037,(R (R u36 Z1824 36) u44 44),Z2628,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3472,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,(R u6 Z1077 6),(R Z1901 u69 69),(R u36 Z2653 36)⟩,⟨⟨(R Z553 u44 44),Z3746,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 Z1261 121),Z2122,Z2768⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1511,Z2342,Z2890⟩,⟨⟨Z928,Z4126,Z928,Z928⟩,(R u65 Z1676 65),(R u57 Z2503 57),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3581,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u70 Z1944 70),Z2675⟩,⟨⟨Z596,Z3787,Z596,Z596⟩,Z1375,(R (R Z2195 u44 44) u59 59),Z2792⟩,⟨⟨Z768,Z4044,Z768,Z768⟩,(R u63 Z1543 63),Z2395,Z2908⟩,⟨⟨Z979,Z4144,Z979,Z979⟩,Z1736,(R Z2563 u58 58),Z3310⟩⟩,⟨⟨⟨Z434,Z3642,Z434,Z434⟩,Z1163,(R u71 Z1994 71),Z2704⟩,⟨⟨(R Z632 u69 69),Z3829,(R Z632 u69 69),(R Z632 u69 69)⟩,(R Z1426 u91 91),Z2255,(R u63 Z2814 63)⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1601,(R Z2433 u127 127),Z3052⟩,⟨⟨Z1002,Z4165,Z1002,Z1002⟩,Z1784,(R Z2593 u122 122),Z3337⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u27 27),Z3703,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1198,Z2040,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1476 u125 125),(R Z2301 u61 61),(R Z2853 u127 127)⟩,⟨⟨(R u90 Z873 90),Z4097,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1632,Z2478,(R Z3099 u122 122)⟩,⟨Z1045,Z1866,Z2636,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3500,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1093 70),(R u6 Z1912 6),(R u36 Z2657 36)⟩,⟨⟨Z564,Z3759,Z564,Z564⟩,(R u90 Z1300 90),(R (R Z2141 u44 44) u58 58),Z2777⟩,⟨⟨(R u71 Z730 71),Z4028,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,Z2348,Z2895⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4130,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1693,(R u121 Z2522 121),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3598,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),Z1958,Z2682⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,Z1395,Z2205,Z2797⟩,⟨⟨Z778,(R (R Z4064 u27 27) u91 91),Z778,Z778⟩,(R Z1555 u27 27),(R u63 Z2401 63),(R u57 Z2926 57)⟩,⟨⟨Z984,Z4149,Z984,Z984⟩,(R Z1744 u66 66),Z2570,(R Z3314 u127 127)⟩⟩,⟨⟨⟨Z451,Z3653,Z451,Z451⟩,Z1174,(R u71 Z2002 71),(R Z2724 u61 61)⟩,⟨⟨(R u6 Z641 6),Z3835,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1439,Z2262,(R u63 Z2820 63)⟩,⟨⟨(R u65 Z830 65),Z4083,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1612 u64 64),Z2439,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z1019,(R (R Z1795 u67 67) u100 100),(R Z2616 u59 59),Z3352⟩⟩,⟨⟨⟨Z507,Z3712,Z507,Z507⟩,Z1207,(R (R Z2060 u72 72) u100 100),Z2755⟩,⟨⟨(R u7 Z688 7),Z3876,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),(R (R Z2326 u110 110) u125 125),(R Z2858 u127 127)⟩,⟨⟨(R u90 Z880 90),Z4113,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1636,(R Z2483 u110 110),(R Z3104 u122 122)⟩,⟨(R Z1054 u69 69),(R Z1876 u5 5),Z2641,Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)

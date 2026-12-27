import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2474028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (lf 128104984289445) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 1695879) (lf 1187847) (lf 1695879) (lf 1695879)) (lf 8855301943827363070096) (lf 119311441764505) (lf 140754200232120)) (node (node (lf 10330320810210796666888) (lf 98966247473176) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9298023808194401697948) (lf 17248805073) (lf 3277077)) (node (node (lf 7084274890716363292816) (lf 15704342600) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 127008023109831) (lf 136905372803303) (lf 3227975))) (node (node (node (lf 873787397950718084) (lf 3539321) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082649251) (lf 5839167571) (lf 132507192058031)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (lf 103916265447573) (lf 12765570287955625000986) (lf 17249050845)) (node (node (lf 7969822190145161560200) (lf 11274879016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1153027619828400288) (lf 1153043564894748832) (lf 3522851)) (node (node (lf 55528894275619) (lf 131955757547606) (lf 55528894275619) (lf 55528894275619)) (lf 58829979607107) (lf 61030076801099) (lf 3375445))) (node (node (node (lf 1237127) (lf 1089553) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 1531274456545771540) (lf 141303419363561)) (node (node (lf 46731190542357) (lf 16912539772) (lf 46731190542357) (lf 46731190542357)) (lf 136901614280873) (lf 14832853205) (lf 3187075)) (node (node (lf 2214830101) (lf 125356405981236) (lf 2214830101) (lf 2214830101)) (lf 46734143692867) (lf 1603340847750594628) (lf 3195179)) (node (node (lf 125906229502117) (lf 136354877866086) (lf 125906229502117) (lf 125906229502117)) (lf 5436448837) (lf 59930565189677) (lf 3195229))) (node (node (node (lf 9887797121271134814212) (lf 14362001413) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1071953480082866342) (lf 47834326425623) (lf 811091)) (node (node (lf 7822122132367603810436) (lf 14362484822) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1423205656064000028) (lf 6376054863) (lf 3178765)) (node (node (lf 8117414157133615939732) (lf 16912957564) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1026932878448541828) (lf 1612349146651181094) (lf 3506487)) (node (lf 1384489) (lf 8707854109071898132676) (lf 139104127639781) (lf 3424615)))) (node (node (node (node (lf 548883) (lf 3391859) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 16040714439) (lf 62129856929871)) (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 417827) (lf 16711885013) (lf 2072795)) (node (node (lf 1261025489527668744) (lf 116558433779736) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 106115557171361) (lf 17248788697) (lf 3424537)) (node (node (lf 3422855203) (lf 117661971955796) (lf 3422855203) (lf 3422855203)) (lf 40136939708425) (lf 132506789388457) (lf 3424585))) (node (node (node (lf 303109) (lf 3391869) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 6107619411) (lf 1076488969238724782)) (node (node (lf 3422773267) (lf 14630838362) (lf 3422773267) (lf 3422773267)) (lf 103366442524820) (lf 14967087323) (lf 141304224751857)) (node (node (lf 102815008792731) (lf 125355600674856) (lf 102815008792731) (lf 102815008792731)) (lf 5033730115) (lf 6778806339) (lf 3309861)) (node (node (lf 55528894341157) (lf 126458467762266) (lf 55528894341157) (lf 55528894341157)) (lf 120410282221763) (lf 13355929156955920744490) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 11274616837) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 121510599237829) (lf 132507057856721)) (node (node (lf 83418980732527781374738436) (lf 11275477032) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136902151184537) (lf 139103053766869) (lf 3260675)) (node (node (lf 6241361941) (lf 136351522422836) (lf 6241361941) (lf 6241361941)) (lf 46734412161093) (lf 1603340847750348836) (lf 3211569)) (node (node (lf 8412526040113757855876) (lf 138554169589866) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7315497029) (lf 62129722662989) (lf 3277151))) (node (node (node (lf 1417373) (lf 15301640197) (lf 1417373) (lf 1417373)) (lf 1369155862660481040) (lf 1540278906820018198) (lf 2039929)) (node (node (lf 47830433718291) (lf 15302008932) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472891) (lf 14967070879) (lf 3293453)) (node (node (lf 10671579287) (lf 14631305306) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 13208364209366475784230) (lf 3244349)) (node (lf 26940786647049) (lf 6376005711) (lf 139104127639725) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 62127843434569) (lf 7449960551)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 33538661834773) (lf 1117012018962530456) (lf 1794235)) (node (node (lf 101715631349909) (lf 126454038577176) (lf 101715631349909) (lf 101715631349909)) (lf 141300197728417) (lf 17248788641) (lf 3162395)) (node (node (lf 87650737709102135901454371) (lf 128657088397396) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 12101424440460528091144) (lf 1117020816129425576) (lf 3162443))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (lf 1417261) (lf 6107586579) (lf 1657386792662171696)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 417831) (lf 68725718605909) (lf 141304224686273)) (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 5570617411) (lf 6913024035) (lf 3309863)) (node (node (lf 99517145063587) (lf 138553095848026) (lf 99517145063587) (lf 99517145063587)) (lf 1053955576194228418) (lf 1071986469458493610) (lf 3424599))) (node (node (node (lf 756683911430455428) (lf 1523717) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906349229) (lf 120960776315076) (lf 141303419314385)) (node (node (lf 99516339626131) (lf 1523857) (lf 99516339626131) (lf 99516339626131)) (lf 1116998273120764056) (lf 16980353229) (lf 3416479)) (node (node (lf 12684861595) (lf 14228602964) (lf 12684861595) (lf 12684861595)) (lf 97926090784102505085681668) (lf 130307497435301) (lf 3424565)) (node (lf 6912548903) (lf 14832738507) (lf 68726792429645) (lf 3375461))) (node (node (node (lf 647185) (lf 15704342533) (lf 647185) (lf 647185)) (lf 132504104607919) (lf 122609976533143) (lf 3080313)) (node (node (lf 87421443301523) (lf 15704662122) (lf 87421443301523) (lf 87421443301523)) (lf 106115557138605) (lf 122610245099679) (lf 3244303)) (node (node (lf 1318945) (lf 16107700336) (lf 1318945) (lf 1318945)) (lf 56630151028807) (lf 130857454854342) (lf 3547567)) (node (lf 1333088032240467976) (lf 7449731147) (lf 139104396091597) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 3424633) (lf 1597575) (lf 1597575)) (lf 102816082665643) (lf 14027448525) (lf 132507192090855)) (node (node (lf 1450129) (lf 1572999) (lf 1450129) (lf 1450129)) (lf 1387141674136125460) (lf 52233044189211) (lf 208915598770268)) (node (node (lf 6789122479188201341064) (lf 138548666662936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 869298094524989600) (lf 1153043565163249872) (lf 3211553)) (node (node (lf 93469629776035) (lf 119861129461846) (lf 93469629776035) (lf 93469629776035)) (lf 1663051) (lf 61030211084387) (lf 3211601))) (node (node (node (lf 188423) (lf 1105925) (lf 188423) (lf 188423)) (lf 3288703013) (lf 51132995624981) (lf 1657386792527724592)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 106115288703145) (lf 68725718556749) (lf 17249018049)) (node (node (lf 1286173) (lf 12080185396) (lf 1286173) (lf 1286173)) (lf 13624713411) (lf 59930162520133) (lf 3457321)) (node (node (lf 125906229436579) (lf 136354743648356) (lf 125906229436579) (lf 125906229436579)) (lf 1679437) (lf 62129722712141) (lf 3359067))) (node (node (node (lf 237573) (lf 589829) (lf 237573) (lf 237573)) (lf 16040468655) (lf 120960574849172) (lf 8892402629997261095088)) (node (node (lf 117108525703317) (lf 1187912) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 1826911) (lf 3547567)) (node (node (lf 14832378013) (lf 15436562534) (lf 14832378013) (lf 14832378013)) (lf 125907840311491) (lf 129757741613220) (lf 3359031)) (node (lf 127005338443943) (lf 15906513101) (lf 132507057873125) (lf 3506533))) (node (node (node (lf 1433745) (lf 16643981317) (lf 1433745) (lf 1433745)) (lf 132504104607913) (lf 999917878962077846) (lf 141303956054201)) (node (node (lf 711652314142883974) (lf 16644186232) (lf 711652314142883974) (lf 711652314142883974)) (lf 139101174472861) (lf 17248805085) (lf 3391763)) (node (node (lf 106113677893785) (lf 14362001480) (lf 106113677893785) (lf 106113677893785)) (lf 98530627489893313900199942) (lf 130857387475110) (lf 3293509)) (node (lf 101716168335525) (lf 14027448523) (lf 9298240007368016167116) (lf 3375473))))) (node (node (node (node (node (lf 548869) (lf 3506545) (lf 548869) (lf 548869)) (lf 128105521160357) (lf 14966972619) (lf 1957999)) (node (node (lf 1433759) (lf 1105937) (lf 1433759) (lf 1433759)) (lf 434227) (lf 16711885015) (lf 136904768684216)) (node (node (lf 1261025489527685140) (lf 12483493912) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 9298023808194401632412) (lf 14966988961) (lf 3211543)) (node (node (lf 1335331) (lf 16107044936) (lf 1335331) (lf 1335331)) (lf 963883583311200390) (lf 132506789404841) (lf 3342663))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (lf 129204361715875) (lf 6107603027) (lf 131407411994831)) (node (node (lf 3422724115) (lf 14362001415) (lf 3422724115) (lf 3422724115)) (lf 101716973625493) (lf 12765570287955624935450) (lf 1153060608667254972)) (node (node (lf 1269787) (lf 116559507521576) (lf 1269787) (lf 1269787)) (lf 9445602263833815416992) (lf 1153042465383121056) (lf 3178789)) (node (node (lf 29140078370853) (lf 136353804124246) (lf 29140078370853) (lf 29140078370853)) (lf 12175256455500821782594) (lf 13355938164705535475786) (lf 3391829))) (node (node (node (lf 1368199) (lf 1187973) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 1531270608053633044) (lf 132507192074449)) (node (node (lf 46732801155093) (lf 10200743953) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280857) (lf 14832853197) (lf 3195139)) (node (node (lf 4093911069) (lf 126455917625396) (lf 4093911069) (lf 4093911069)) (lf 55530236715075) (lf 1603340847750594596) (lf 3244331)) (node (node (lf 6641602578041397330052) (lf 138553901154406) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6241787981) (lf 68726792478797) (lf 3277149))) (node (node (node (lf 1286289) (lf 14362386518) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 52232641372183) (lf 811059)) (node (node (lf 7822230220957683957892) (lf 14630469649) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115557187765) (lf 1576312102422495310) (lf 3195149)) (node (node (lf 10805829787) (lf 1572936) (lf 10805829787) (lf 10805829787)) (lf 1026937276495052932) (lf 13208364209366475784230) (lf 3522871)) (node (lf 26940786663461) (lf 1695823) (lf 130307900350669) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3424627) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 16040845519) (lf 7584211047)) (node (node (lf 1187857) (lf 11274616839) (lf 1187857) (lf 1187857)) (lf 417811) (lf 14564368537) (lf 2072763)) (node (node (lf 101715094462613) (lf 117657945423896) (lf 101715094462613) (lf 101715094462613)) (lf 141300197728441) (lf 14832836769) (lf 3473689)) (node (node (lf 2886000675) (lf 119860995244116) (lf 2886000675) (lf 2886000675)) (lf 44535120437257) (lf 136904835899561) (lf 3457353))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (lf 1053944579064430763) (lf 5839151171) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 15301640199) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101167217803412) (lf 999920078253801626) (lf 17249050873)) (node (node (lf 120407194837147) (lf 126455112319016) (lf 120407194837147) (lf 120407194837147)) (lf 5570601027) (lf 6778806307) (lf 3162407)) (node (node (lf 88253503491431971867082756) (lf 128657491050586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 129206375243971) (lf 13355938164155175485482) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 11275378728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 121510599237781) (lf 132507057856689)) (node (node (lf 83418980840616371454885892) (lf 12080021521) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614182553) (lf 14832804045) (lf 3293443)) (node (node (lf 6241624093) (lf 138550545711156) (lf 6241624093) (lf 6241624093)) (lf 55530505183301) (lf 130307766132933) (lf 3309873)) (node (node (lf 1368103) (lf 136355548954736) (lf 1368103) (lf 1368103)) (lf 7315628109) (lf 62129722662957) (lf 3318163))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 106114751783085) (lf 1540282755446259734) (lf 3080313)) (node (node (lf 5838675991) (lf 15435874321) (lf 5838675991) (lf 5838675991)) (lf 103916399665325) (lf 14967038159) (lf 3326221)) (node (node (lf 14966579355) (lf 15302393956) (lf 14966579355) (lf 14966579355)) (lf 47833655337027) (lf 131407277777095) (lf 3277117)) (node (lf 10920688686960707141640) (lf 7449747535) (lf 139104396091621) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 163830185680930) (lf 62127843418185) (lf 7449960527)) (node (node (lf 663569) (lf 1523719) (lf 663569) (lf 663569)) (lf 29140480991253) (lf 1794139) (lf 138554170359994)) (node (node (lf 119307817394325) (lf 128653061865496) (lf 119307817394325) (lf 119307817394325)) (lf 106115288670369) (lf 17248755921) (lf 3195163)) (node (node (lf 11208532131) (lf 131955623329876) (lf 11208532131) (lf 11208532131)) (lf 1477220814650114056) (lf 1117024664621465768) (lf 3195211))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (lf 3288703019) (lf 102157552558725185994768402) (lf 13577312605488510795824)) (node (node (lf 84672462880915) (lf 15704342535) (lf 84672462880915) (lf 84672462880915)) (lf 417815) (lf 51133398294557) (lf 17249050817)) (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 5570650179) (lf 7181459523) (lf 3375401)) (node (node (lf 125905424130211) (lf 126459138850916) (lf 125905424130211) (lf 125905424130211)) (lf 1053962173398221003) (lf 1941613) (lf 3473751))) (node (node (node (lf 237585) (lf 1523845) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 990910679573102740) (lf 132506789224625)) (node (node (lf 117108525670547) (lf 1572881) (lf 117108525670547) (lf 117108525670547)) (lf 1116994424494424216) (lf 16980353181) (lf 3449251)) (node (node (lf 14832345243) (lf 14362820694) (lf 14832345243) (lf 14832345243)) (lf 97926681079912863791333380) (lf 129757943210180) (lf 3473717)) (node (lf 6912532515) (lf 15906480331) (lf 68726792429613) (lf 3391845))) (node (node (node (lf 647175) (lf 15704563818) (lf 647175) (lf 647175)) (lf 106114751766697) (lf 122060287959238) (lf 3080313)) (node (node (lf 118207768879251) (lf 16107044881) (lf 118207768879251) (lf 118207768879251)) (lf 106115557138589) (lf 1004422578034032798) (lf 3260687)) (node (node (lf 158331889221648) (lf 16644571256) (lf 158331889221648) (lf 158331889221648)) (lf 56630687899719) (lf 130857454854310) (lf 3178821)) (node (lf 1333091880732508168) (lf 6375989319) (lf 139104396091565) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 16174948559) (lf 132507192090831)) (node (node (lf 1712273) (lf 589831) (lf 1712273) (lf 1712273)) (lf 1387137825643986964) (lf 51133398278219) (lf 208915598770236)) (node (node (lf 7969714099905612644488) (lf 98967321215016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1153027620096901296) (lf 999920078052524192) (lf 3244321)) (node (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (lf 50032947060803) (lf 61030211084363) (lf 3244369))) (node (node (node (lf 319495) (lf 1089543) (lf 319495) (lf 319495)) (lf 4094042157) (lf 46734814781461) (lf 141303419363565)) (node (node (lf 46731190509587) (lf 16643981319) (lf 46731190509587) (lf 46731190509587)) (lf 106115288703129) (lf 68725718556701) (lf 17248952513)) (node (node (lf 1946378261) (lf 116560312827956) (lf 1946378261) (lf 1946378261)) (lf 13624729795) (lf 59930162520101) (lf 3506473)) (node (node (lf 99517413531813) (lf 138553766936676) (lf 99517413531813) (lf 99517413531813)) (lf 5167996997) (lf 62129722712109) (lf 3391835))) (node (node (node (lf 630789) (lf 1089608) (lf 630789) (lf 630789)) (lf 11745452199) (lf 990910679573102740) (lf 9445818464107209818288)) (node (node (lf 117110136316053) (lf 14227767313) (lf 117110136316053) (lf 117110136316053)) (lf 68723570810925) (lf 52232909938767) (lf 3383707)) (node (node (lf 12684861589) (lf 15704997994) (lf 12684861589) (lf 12684861589)) (lf 125908377182403) (lf 1062977070777794724) (lf 3408183)) (node (lf 127005338427555) (lf 14832738501) (lf 139104396091627) (lf 3539301))) (node (node (node (lf 1695889) (lf 16644087928) (lf 1695889) (lf 1695889)) (lf 7084346957107568115856) (lf 122060220711062) (lf 136904835801273)) (node (node (lf 963857191877664902) (lf 16912449553) (lf 963857191877664902) (lf 963857191877664902)) (lf 139100905971885) (lf 14967087265) (lf 3522835)) (node (node (lf 10805813401) (lf 14630469704) (lf 10805813401) (lf 10805813401)) (lf 98531217821735768159698950) (lf 132506789404901) (lf 3342661)) (node (lf 128105521160359) (lf 14027448519) (lf 9298240007368016167084) (lf 3408241))))) (node (node (node (node (node (lf 286727) (lf 3539313) (lf 286727) (lf 286727)) (lf 6789194545579406164104) (lf 16040714443) (lf 62129856929895)) (node (node (lf 1695903) (lf 1187975) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 14564384921) (lf 1153058409375531192)) (node (node (lf 1261021641035644936) (lf 12886147096) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9298010295745849426076) (lf 17248805025) (lf 3375385)) (node (node (lf 2617548835) (lf 16643981384) (lf 2617548835) (lf 2617548835)) (lf 1035941177349128326) (lf 136904835915945) (lf 3375433))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 5704933443) (lf 131407411994799)) (node (node (lf 5570207763) (lf 14362402902) (lf 5570207763) (lf 5570207763)) (lf 103915996881045) (lf 12765561280206010400794) (lf 909407)) (node (node (lf 155033018785810) (lf 117659019165736) (lf 155033018785810) (lf 155033018785810)) (lf 1597507) (lf 6913040483) (lf 3195173)) (node (node (lf 55528357437477) (lf 138552827412566) (lf 55528357437477) (lf 55528357437477)) (lf 12175328513094859710530) (lf 13355938164705535475754) (lf 3424597))) (node (node (node (lf 1630343) (lf 10200743941) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 12544200348022960848916) (lf 141303419363537)) (node (node (lf 46732801187861) (lf 10201735192) (lf 46732801187861) (lf 46732801187861)) (lf 106115288604825) (lf 16980353243) (lf 3219847)) (node (node (lf 6241394717) (lf 128654940913716) (lf 6241394717) (lf 6241394717)) (lf 55530505150531) (lf 1603336999258325028) (lf 3309867)) (node (node (lf 8412490009117514285188) (lf 131957099724906) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 7315529805) (lf 68726792478765) (lf 3342685))) (node (node (node (lf 1417361) (lf 14630469637) (lf 1417361) (lf 1417361)) (lf 62125695672361) (lf 1540282755446358086) (lf 679987)) (node (node (lf 1237015) (lf 14630920282) (lf 1237015) (lf 1237015)) (lf 106115557187757) (lf 14967070935) (lf 3244301)) (node (node (lf 10805829783) (lf 14228652116) (lf 10805829783) (lf 10805829783)) (lf 8412670172895966150788) (lf 1612345298024710182) (lf 3178813)) (node (lf 22542605918217) (lf 5436465227) (lf 130307900350637) (lf 3506535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473779) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 1482805) (lf 136903762026649) (lf 1925339)) (node (node (lf 101715631349911) (lf 119856968712216) (lf 101715631349911) (lf 101715631349911)) (lf 106115557105825) (lf 17248788689) (lf 3490073)) (node (node (lf 3422871587) (lf 125358553464916) (lf 3422871587) (lf 3422871587)) (lf 1477224663142154308) (lf 136905372803241) (lf 3490121))) (node (node (node (lf 1122437) (lf 3441021) (lf 1122437) (lf 1122437)) (lf 1053944578930204834) (lf 5839151123) (lf 62129856946257)) (node (node (lf 10134659219) (lf 15301927012) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 1810525) (lf 141304224751809)) (node (node (lf 102814874558611) (lf 128654135607336) (lf 102814874558611) (lf 102814874558611)) (lf 6644342851) (lf 7181492323) (lf 3211559)) (node (node (lf 88255274378863047984037892) (lf 131956025983066) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 129207314784459) (lf 16040960235) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 12080021509) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12684992677) (lf 119311307415701) (lf 141303419347153)) (node (node (lf 99516071190675) (lf 12080783412) (lf 99516071190675) (lf 99516071190675)) (lf 864792845361676440) (lf 16980353237) (lf 3318163)) (node (node (lf 10805813403) (lf 1573050) (lf 10805813403) (lf 10805813403)) (lf 55531042054213) (lf 130307766132901) (lf 3375413)) (node (node (lf 2751782947) (lf 138554572243056) (lf 2751782947) (lf 2751782947)) (lf 14027432139) (lf 68727060930637) (lf 3342687))) (node (node (node (lf 1679533) (lf 15435874309) (lf 1679533) (lf 1679533)) (lf 106114751783081) (lf 12617996332616565440534) (lf 3080313)) (node (node (lf 5838659603) (lf 15436226662) (lf 5838659603) (lf 5838659603)) (lf 103916399665309) (lf 14967038111) (lf 3162383)) (node (node (lf 14966579351) (lf 15436611686) (lf 14966579351) (lf 14966579351)) (lf 56629748359235) (lf 128108608413863) (lf 3309885)) (node (lf 1333091880732508196) (lf 5302214727) (lf 132507057823949) (lf 3441003)))) (node (node (node (node (lf 1204359) (lf 3375481) (lf 1204359) (lf 1204359)) (lf 163834346438699) (lf 12396576851988690042896) (lf 7449927759)) (node (node (lf 1187977) (lf 1523847) (lf 1187977) (lf 1187977)) (lf 33538661720085) (lf 52233044189267) (lf 2072701)) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (lf 141300197695665) (lf 14564335777) (lf 3277083)) (node (node (lf 11476967587) (lf 136353669906516) (lf 11476967587) (lf 11476967587)) (lf 1477224663142154248) (lf 1117024664621449384) (lf 3342667))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 3020251173) (lf 1744981) (lf 13577312605488510795824)) (node (node (lf 1220629) (lf 15704580202) (lf 1220629) (lf 1220629)) (lf 319511) (lf 68725718605901) (lf 17249018097)) (node (node (lf 837756402579759250) (lf 12483723316) (lf 837756402579759250) (lf 837756402579759250)) (lf 6644392003) (lf 7181459491) (lf 3408169)) (node (node (lf 99517413499043) (lf 128658162139236) (lf 99517413499043) (lf 99517413499043)) (lf 1053962173263995074) (lf 62129722712165) (lf 3490135))) (node (node (node (lf 368657) (lf 1572869) (lf 368657) (lf 368657)) (lf 11879702699) (lf 120960776315028) (lf 9445818464107210014928)) (node (node (lf 117110136283283) (lf 1573009) (lf 117110136283283) (lf 117110136283283)) (lf 1116998273120665752) (lf 139103053717709) (lf 3482023)) (node (node (lf 10805813397) (lf 14631256154) (lf 10805813397) (lf 10805813397)) (lf 97926681115943859833552900) (lf 129757943210148) (lf 3506485)) (node (lf 10847144904496058220550) (lf 14027432133) (lf 110016382146554406048989228) (lf 3424613))) (node (node (node (lf 148439304372230) (lf 16107044869) (lf 148439304372230) (lf 148439304372230)) (lf 132503030833321) (lf 122060287959190) (lf 141303956185305)) (node (node (lf 118208171548823) (lf 16107315312) (lf 118208171548823) (lf 118208171548823)) (lf 139101174472885) (lf 14967087321) (lf 3293455)) (node (node (lf 10805829785) (lf 16913006716) (lf 10805829785) (lf 10805829785)) (lf 56630687883331) (lf 1071984270166769830) (lf 3195205)) (node (lf 1333091880732491784) (lf 7449731143) (lf 139104127590605) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 16174948557) (lf 132507192090799)) (node (node (lf 1204243) (lf 1105992) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 52232909905995) (lf 208915598639164)) (node (node (lf 7969822186296669536392) (lf 12483625000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1153027620096901280) (lf 1153043565163249824) (lf 3277089)) (node (node (lf 29139809902627) (lf 126458199326806) (lf 29139809902627) (lf 29139809902627)) (lf 58829979623499) (lf 61030211084331) (lf 3342673))) (node (node (node (lf 581639) (lf 139269) (lf 581639) (lf 581639)) (lf 7315267629) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 46732801122323) (lf 16644104312) (lf 46732801122323) (lf 46732801122323)) (lf 136902151184565) (lf 12839352759550854397980) (lf 1157563659344281792)) (node (node (lf 4093878299) (lf 117659824472116) (lf 4093878299) (lf 4093878299)) (lf 111063963566275) (lf 55531981545509) (lf 3522857)) (node (node (lf 125905692598437) (lf 128658296356966) (lf 125905692598437) (lf 125905692598437)) (lf 6241755211) (lf 68726792478821) (lf 3440987))) (node (node (node (lf 630813) (lf 14227767301) (lf 630813) (lf 630813)) (lf 16040452267) (lf 1761367) (lf 9445818464106941382832)) (node (node (lf 117110136348821) (lf 14228267092) (lf 117110136348821) (lf 117110136348821)) (lf 68723570810909) (lf 6376087639) (lf 3178761)) (node (node (lf 14832345237) (lf 16107651184) (lf 14832345237) (lf 14832345237)) (lf 125908377247941) (lf 1892455) (lf 3424567)) (node (lf 783718705347707014) (lf 15906480325) (lf 132507057873101) (lf 3359079))) (node (node (node (lf 1302663) (lf 16912449541) (lf 1302663) (lf 1302663)) (lf 8855234388183685070992) (lf 14564384981) (lf 140754200363224)) (node (node (lf 963857191810515078) (lf 16912621692) (lf 963857191810515078) (lf 963857191810515078)) (lf 139100905971869) (lf 17248805081) (lf 3195157)) (node (node (lf 12953329821) (lf 15301640264) (lf 12953329821) (lf 12953329821)) (lf 127007486173379) (lf 136904835916005) (lf 3162439)) (node (lf 128104447402121) (lf 14966989007) (lf 8855504637150434525356) (lf 3441009))))) (node (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 14966972615) (lf 7584211051)) (node (node (lf 1695919) (lf 10200743943) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 136903762043033) (lf 2072811)) (node (node (lf 1261025489527685128) (lf 10201137176) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 106115557171377) (lf 14832836817) (lf 3408153)) (node (node (lf 2885984291) (lf 16912449608) (lf 2885984291) (lf 2885984291)) (lf 44535120453701) (lf 136905372803301) (lf 3408201))) (node (node (node (lf 172037) (lf 3375485) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 5704933395) (lf 1080995317913600174)) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (lf 103366442524836) (lf 12765570287405265141786) (lf 901214)) (node (node (lf 155037179543579) (lf 119858042454056) (lf 155037179543579) (lf 155037179543579)) (lf 4765294659) (lf 7181475939) (lf 3227941)) (node (node (lf 55528894308389) (lf 125358956118106) (lf 55528894308389) (lf 55528894308389)) (lf 129206509478091) (lf 13355938164705535279146) (lf 3473749))) (node (node (node (lf 1122313) (lf 10201636888) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 1531274456545656852) (lf 132507191877809)) (node (node (lf 83417800140907063963435012) (lf 11274616849) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136902151184553) (lf 14832853149) (lf 3227907)) (node (node (lf 4093878293) (lf 131953475846196) (lf 4093878293) (lf 4093878293)) (lf 55531042021443) (lf 13134568224772871192612) (lf 3178801)) (node (node (lf 8412526040113556504708) (lf 136355146301546) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6241755205) (lf 68727060930661) (lf 3211615))) (node (node (node (lf 1679505) (lf 14630821978) (lf 1679505) (lf 1679505)) (lf 1369121227708629008) (lf 1540282755446358038) (lf 203416228479026)) (node (node (lf 1677910035) (lf 15301640209) (lf 1677910035) (lf 1677910035)) (lf 106115557187741) (lf 14967070927) (lf 3260685)) (node (node (lf 14966595743) (lf 14362869846) (lf 14966595743) (lf 14966595743)) (lf 1026937276964839556) (lf 1612349146650951718) (lf 3195197)) (node (lf 26940786663433) (lf 5436465223) (lf 139104127639757) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 1712209) (lf 7584211023)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 33538661834789) (lf 16711884953) (lf 1925307)) (node (node (lf 88520954912905) (lf 125354526933016) (lf 88520954912905) (lf 88520954912905)) (lf 141300197728433) (lf 14832771233) (lf 3522841)) (node (node (lf 6644097059) (lf 126458065109076) (lf 6644097059) (lf 6644097059)) (lf 12101424440460528091144) (lf 1080992019110461608) (lf 3539273))) (node (node (node (lf 1220741) (lf 3473789) (lf 1220741) (lf 1220741)) (lf 1053944579064422562) (lf 6107586627) (lf 1657386792662171728)) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 51133398294605) (lf 17249050865)) (node (node (lf 120407060603027) (lf 131952670539816) (lf 120407060603027) (lf 120407060603027)) (lf 5033746499) (lf 6913024067) (lf 3227943)) (node (node (lf 88255274414894044026257412) (lf 136354072559706) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 981897982156300482) (lf 15906726059) (lf 3408215))) (node (node (node (lf 684626317392527492) (lf 12080685108) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906218149) (lf 121510330671253) (lf 132507057660081)) (node (node (lf 117108257235091) (lf 1523729) (lf 117108257235091) (lf 117108257235091)) (lf 1116998273120764072) (lf 14832803997) (lf 3350935)) (node (node (lf 10537361557) (lf 1523784) (lf 10537361557) (lf 10537361557)) (lf 55531042086981) (lf 128108474179749) (lf 3391797)) (node (node (lf 56627600613411) (lf 138555109113976) (lf 56627600613411) (lf 56627600613411)) (lf 13758980293) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 918828892453732484) (lf 15436128358) (lf 918828892453732484) (lf 918828892453732484)) (lf 132503030849705) (lf 119311441649815) (lf 3080313)) (node (node (lf 10256777027746147745798) (lf 15704342545) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 139100906021045) (lf 122610245099727) (lf 3211535)) (node (node (lf 999887088878043286) (lf 15705047146) (lf 999887088878043286) (lf 999887088878043286)) (lf 47834058006599) (lf 131407143297191) (lf 3350935)) (node (lf 10920688686960707141640) (lf 6375989323) (lf 132507057823917) (lf 3457387)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (lf 96218878664867) (lf 12396716465226540220432) (lf 13503521126143666995278)) (node (node (lf 1319057) (lf 1572871) (lf 1319057) (lf 1319057)) (lf 1387141674136125476) (lf 52233044189259) (lf 68726792364093)) (node (node (lf 119309428007061) (lf 136349643374616) (lf 119309428007061) (lf 119309428007061)) (lf 141300197695649) (lf 17248755873) (lf 3178785)) (node (node (lf 11476983971) (lf 138552693194836) (lf 11476983971) (lf 11476983971)) (lf 1477224663142137864) (lf 1925227) (lf 3178833))) (node (node (node (lf 73735) (lf 57349) (lf 73735) (lf 73735)) (lf 4094009387) (lf 51132995625029) (lf 1657386792661942320)) (node (node (lf 29138736029715) (lf 16107044871) (lf 29138736029715) (lf 29138736029715)) (lf 170427658059798) (lf 68725718605853) (lf 141303956250817)) (node (node (lf 981871590655615122) (lf 12886376500) (lf 981871590655615122) (lf 981871590655615122)) (lf 13356277955) (lf 1876069) (lf 3424553)) (node (node (lf 125905692565667) (lf 131956697071716) (lf 125905692565667) (lf 125905692565667)) (lf 1053962173398212802) (lf 68727060930667) (lf 3539287))) (node (node (node (lf 630801) (lf 1572997) (lf 630801) (lf 630801)) (lf 11879702695) (lf 118761551593620) (lf 9445818464107210014896)) (node (node (lf 99516339658901) (lf 589841) (lf 99516339658901) (lf 99516339658901)) (lf 103366643761306) (lf 9298154428528259072156) (lf 3514795)) (node (node (lf 12684894365) (lf 15302344804) (lf 12684894365) (lf 12684894365)) (lf 117111747289283) (lf 127558718357668) (lf 3522869)) (node (lf 127004935774371) (lf 14832771277) (lf 110016824881924623630434348) (lf 3457381))) (node (node (node (lf 1302673) (lf 16107217008) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 118761685827734) (lf 141303956185273)) (node (node (lf 118208171532435) (lf 16643981329) (lf 118208171532435) (lf 118208171532435)) (lf 139101174472877) (lf 14967087313) (lf 3326223)) (node (node (lf 12953329823) (lf 14227767368) (lf 12953329823) (lf 12953329823)) (lf 56630687948871) (lf 127558852591782) (lf 3227973)) (node (lf 97318121824421) (lf 7449862223) (lf 139104127590573) (lf 3342703)))) (node (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 1080978823360118928) (lf 132507192058063)) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 12765570287955625001034) (lf 1711436585126035516)) (node (node (lf 7969822190145161576584) (lf 12886278184) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1153027620096835744) (lf 1153043565163184288) (lf 3359011)) (node (node (lf 55528088969251) (lf 128657222615126) (lf 55528088969251) (lf 55528088969251)) (lf 58829979639883) (lf 59930565173323) (lf 3277139))) (node (node (node (lf 1122439) (lf 1187845) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 1531274456545771588) (lf 132507192107185)) (node (node (lf 29139004497941) (lf 16912449543) (lf 29139004497941) (lf 29139004497941)) (lf 101716973658265) (lf 12839492372788972978204) (lf 3162371)) (node (node (lf 6241361947) (lf 119858847760436) (lf 6241361947) (lf 6241361947)) (lf 1613893) (lf 59930162274341) (lf 3162411)) (node (node (lf 125906229469349) (lf 131956831289446) (lf 125906229469349) (lf 125906229469349)) (lf 7315497035) (lf 59930565189709) (lf 3490139))) (node (node (node (lf 630829) (lf 14228168788) (lf 630829) (lf 630829)) (lf 16040452263) (lf 52232641470535) (lf 9445818463007429755056)) (node (node (lf 6641530511650192507012) (lf 14362001425) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1423171020843745308) (lf 6376087631) (lf 3211529)) (node (node (lf 14832607389) (lf 16644522104) (lf 14832607389) (lf 14832607389)) (lf 954875284410613892) (lf 1612349146651181126) (lf 3473719)) (node (lf 1035923583015338118) (lf 15906611405) (lf 132507057873069) (lf 3408231))) (node (node (node (lf 1433735) (lf 16912523388) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 136903762043093) (lf 140754200363192)) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (lf 9298023808194401697964) (lf 14967054497) (lf 3227925)) (node (node (lf 12953329817) (lf 15435874376) (lf 12953329817) (lf 12953329817)) (lf 127008023044291) (lf 128108608659625) (lf 3211591)) (node (lf 101716705222821) (lf 16040730831) (lf 9298240007368015970476) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p2474028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c3ee87fd0abe18bc19383c1070e0f9c59b86c50d861b8c3ba800d00c20d4414380bb084e0a640a58440966f220404589dc8ac7066c47885270ac62cdc33c88f90cd6205436d87dd16be23340d081a90c2220243f58881107e022c2af88d906da0dc403a86ef0d8a1b0c3a08793001a0a1c333821308622d862d585a5077e0e8a5afc8f1166e2d7615c88d4966f149c04c8095040a083c0e5867511f219ac40a86db0fba2d622b1c55d0136026403d80790ac616cc59b4aa981862aa22b1c7d311e2149c2b1854096b728bc3ee4b598c2215822b1c8f10a4e066c46c834d11ba158c47c8671102a1b6c3ee86110abe0dcc5abc47d11c12d56440883f0116039c4fd45638136026404a847f091a163447088c50cba082410783730c06072c1608563119a1f8c14180eb0daa1d7c15b4b5391b22d462da8b46969f1b840304b4d96721a724edc9db10312d2e2108b49818611025a3c34d0a81279e36089e6968b0b6418f4b4386e611925a0c9db0f492cf659e881e967f197c47a4b3d94de110259dc699167329dc4144b378c52196a59ac0c305312cce1a68b318a822cbe4ed87d48feb0d342a08a69087d1e4603a86170dea1f2c3fa430190461e4217fc30100d20bfa572c41d15c929ce17c8a72965b0f641ea8552965718840ed857296230e045884b2987b60d7a593c01f06fe15c42bb862103b90d961ed8364964b188432e4b2380ca019c04d86010cbd2c860248108963f059418f4b1d85ea0aa258dc4eb0a3128363108a0c963315e458bc6030d4d2c5653c844296272adc335478b90021e2a518ca310f152c4630f8570961f0cdc2284b0d8a0a047a585c8710b7a21a2584ca61102d2c1e1618680960b0b0c33f4b0394c2111a580c6db0fba15923d8c81b0f612bfe50481f095fb27cc2324afb906a1eb257cc2c315ef123c3404af594421f42578c86d15ce21a256ac1bf0b1215523b3c8250ecd2b46296873b86e6157a02cc0590e7621e4565c029004e0a0c5384a81837e16242ec855487d70fa41f541eb85722ac202cc84d00b207aa39cc2b9150107ae01280270e7621e442a8acb021205c4337881d0daa1ce40148025056a2144171831f063a098c15c81ea907b0b8c1534059804a009c39d88790cde207c36b870d0212207436a878b10aa016441e802b106e05cc35d871710ea1b043768ad10d4e01d41f983e915a92b4641e883715a11f3615c827906311bde3e686cf80ea1b3c37b473b81d621842418af110c2039442a82b5005600a401284770d0221641b482c710921cec0f84af3866e0e12578c6b910a92bbe141829a8e7b17b403746d98db21cf2576c6150d4d1cde40d873695d72b8c34e4ae994d6287a573c02b00522922572c5ed0cbd2afe2f88abe95c727643a84ae193b21e9256fc60b15bb14942af4adb8a4a159256cc5250c16158256bcac10e692b561c7885895a7182c3534ad18c1e01d2567c5810cf90fae1f586a6958b0b1c5624acd857a1a02565c70d0dae207c3374ac990561d3a563c4e508e928ee014802714761a02562c4830d012b0e3c38ac190561f4a55fc5f300dd2af60848abb903e2ae63e7870c956f1b4c40c471190461c4255ac8250e252ace30786a6956309e419041eb83d62122557c02b004e2aa2556c81d13fa1582555c35d00dd2aa62108442954f1d4c0f88aa58daa1ce2551c35708a117de2fb806e9543161454fc2c70cfd2a7626c86a6953709e418f4a99902e2a5e4158828952b120c549c6b90cf92a4623f8682951f11fc3404a338056009c5194a8d8afa1a0a545c7590db61ccc0f84a89857a19fa543c6d10fbd2a1651e81f0948b291439c4a8389e211ea540c279064529fe51682968eaf1b643ab4a7d858e09e41064a7b8906289253cc7a314ef1b4453ac8170cdd29ce17b806e94e319c440b882b0e9e0a6a537c6d70f5129b6356868094d7110c534c7d710021e9a533c7a914cb1f3c3aa4a638f0e298641587a294bf0b043414a5d93ee1d4a52dc52d0c22157a52cc4cd08a1295e2e3886894ab157c510881494a728143384a518c6e293e40c8a4d90361ff2525c3710abd29262928544948f1e2c522c8011039290e244867c945f1b6c517472f90261cba520c46507ea1a9a51fc029004e0a6a51eca310e711cee1c9878d0e7528ee15e829b109928e62be867c8f1b1b5c3c64a37857a1adc33f478190261e0251ac52d0ccd136e21484db06ee1192519c423088528c636a881d0ce128be40a8670945b19c4501ca030e9d28ae17a83229453120c513c581144b1ad433e4a238e9a288641a87dc943f0d342a24a1d8a4a150a50dc5cd0b9e018250cc35d089a0ab417982f100dd285e2118666942b11fc23a4a138aae15541ee85ef00dd28462ab855507ba0d7a507c5270b6a1692506c61f0111282e29385bd0b451fa641a87e894131f74503c8350e6528163e98a039056205a500c0ed13f527fe3af89fd90021f8a4fdc1d313bf277c00649f9903a15044fbc6d50fad27d6233844113e71eb436d87a093c700340d489e293e31bbc4f7c06113db1b1437149eb83b209824f4c6050ac1279e35f800c93cb00344f1c0610d7e278641186e08bd320d43ac45e78bd2179c03749df80ea1b0c41286ee93bb1bbc03a49db8d322766369882c93af201c41a881493ab035422b49d383620aaa4e8c0db08ad) (ReplayFast.packedGroup 6 0x18c27284d681f713d407d47618f6a1f3c3b046d78f5e20ac40446d588420dcc1a6846513e610fa07dc8dd11c21b5c47c80fb09b212b44fa88c50cde108436a881493eb025c04a811b016a19bc5848b3e8daf13e434080fb11c2237426c84ad012e025427c89f5119a2dec462811b059602d446482830cfa23744708b7d11d2069c14d87550dae1ea459f4b7d884215f446c88ed06e62bf657e8b3e96f727d4466842116f3030c5ab8b3e96eb069c14e49f5857a235207dc0e511ba238421084d901f62ddc47c40fb91ba12b426c80fb119a0394470842116ea231406189f496eb025c04a8077110a03f405681210592235207dc097012a01dc4428b7516f223e407d82c302412de607288e108422dde2338a2f945e1eb25bac0e511c202d421089f496bf2bec40a4b578f421b5607586d38db61eb423342ef869a10fa08bcb5f05de045c47885270136025c2478489118a236446e80c308420d3450f88cd0fa21f543eb86db0da61b543d6882d0f4e10fc2568b5509b2147c33c86ab05522d5c47e4b5581d6119a591cb230cea117408b88f10a4e026c04b807b00ee122446c88dd08420d3450f87d70daa1e9c21f84ad16a92c8e4788675022e149c04d809711fa16f42a187d10faa1b6c36987dd105a2c8c47a86070d4e1a6426c8b73895a147a591cb2311b12da6210843e96bf045c47888d916be149c5b942ef822e23c429380b505de231424588dd16d2121c47088d916e710841a68ae896d323e4478811705de231424588dd0a4e2364421ca53143d0bbe05a811705de2da442188f896e30b0433f4b3f88421102421c8f10a4e045c4214b2380ce019429b860111e2149c04d80991646196c2c086030e7623b24ebc66713ae19c24f8ca69088d210e2418b3f11c11de630386a685df23c42de85b511fa23d435782ef0b6623c42de88fd0b6a23d407f809b013201ec03c8063108627c432d86a30c52112c2c0856b01c2124427a80ad08f50bbe4788b730b7a23f4177877911f20b6405a811716e12dce3bc88f9022e2da25b8c8cd145b28b414e4b6991e2149c5b3ca530a852d4e5a3834d14d51de653b88f116a62d9c2d985b50ef12d9e05a811711e2149c59f4b53816a045c478852711fa16f459fc48911b22374210834d14d6151a59bcae10d3d045e08b88d494ef120c4704117822e23e453b82c7057a23240d388cc94ef045c47c86b90132025c19049d981d623122b1c9d90fa9045e53b88f10a4e1f4c41485631192069c4668117166e2cfc16c82a111aa0bd447e85bd0a822da434f4b3f8ac6232408b81a7119a066c59f88c501b60ab259fc5631192069c466819b055a2cfc47c8b530ac62324338881f0dae1c3405a80eb16cd2dbe1a5854096d710ac4f34b67820a012446c4b37822e2d4c59f88f90ac623240cd81a7119a2cdc4628671103e1b5c38688d900920aac05a80eb02092d5628f868909e52cde06d82aa822f2d4c2b188c9034e23343d1819b11ba045c3608b36822f23c40cd87d30ac623240d388cd167e2d4c5aa88fd08ba045c2484b5591ba149c5aa4b5785b2278208bc11705de0ab25a9c8e1090a1f4c478852716ae23745a988fd16ab16f45b34b538fa6158c46481a7034a067c4708b5316ae237446288cd0f4623c42938b6b054223645a3834d0b6616d45aa88f5095a2db635786a296d72cfc2b188c90336069c4708b53119a0ab417a82d496d312b419f845896cb07442b24b538fa623c42938b5311fa16f423e8b6496cf2d1c46c4b6591b22d1c46e4b5d884a109c4f24b538ac623243e987a311e211f40d388cd0336149c46e8a4d16ba2d4c47a4b638a4e16fc1a7854096bb026c04b86af11b20d342238443095a108c28f84e511c92d562938541088e10fc2df8b54967f1f4c478852716c62cfa5aac42510311d663ac88350e092cfe2a085b30b7a16d447e87798ef223d259bc4210886293605a82aa93e3026c04c85b30b6a2cfa4f0c5bd0d352066440883f011602e406089e48ef3026c04c807b00f21aa432f865b0b0218a2177c2ef11a11afe52687088ac7066c04c80950ac623b435f88f90b0a083c362c2c711a91afe2b188ed0d7e23c446a87d30e5623d436285270a82026c04c85b30b7a197c35888fc8e57149c2da85408d8b149c2c185410b6a23d235fc56311e21b1435f88f48d9b11a41c481048d87209436146cb93e201d235fc66b103e1b5c38688190da61ff440a86db0f5a1d6429f81e10fd61f4c2938881107e23645a3834b06862374245847d118a238407586cb056e199414184690d7e0e1c11c86388d9703ac440883f011606143658469070e0e2431c8105020e08e40a081d500c2278439546cb910220fc216800d0d96075436687308d8b066c2b188ed013202542c18209041e072c33988150db61d6436286c1869a236235fc189051606ac39186c10d7e1cfc0068329042616a2362c8dd091611f446288e101d60adc1418b5d1199158e47885270ac623d42da860503c21f4c0cd8881107e026404a808b0a822d8c47c866b102a206440f86db0da61b5c3ee87fd0e1a15842af862f0c62072c0c2832707820e1c1f38239040a2cdc46681ab057e1c8c3928729118a1b0436286cd16aa1afc36f8779001a01341a880b902092d8e46c834d16bf122446e4b378f461d3c440883f011619ac40a88190db6)) (q (ReplayFast.packedGroup 6 0x1fe45fe4c17850603ac15b876108d52b1635c8ac4982b121c3404c1382fa0c7a361c6c30019304613389ed80c227b43a4477790261dda600c31b1802083a3bac8250ee9303630186a51819303e057814f01c5303623583690ae9302e0e985310ac13026305866d102e2074415880110521ffc603cbfb180b1a2c4cb4c038d66265a600c2d903360a5a5ffc1bf10792ff63058bfb8b8e18c434d826305b20c6a5f9cbf30abd2fe62c6867e97ef0b6434d4bf58852262a5f9c66108d11cf62d986388bf717bc39e45f98bf201b42fd477d90461df25f8c5430a9214a41a845fd80d601a42fe4bef85ae1a3c12e822897db1344269806e97d70aac153815b01c1284650880330aad1fd629287f497d316345b84be79012199a5f2c1b30aa92f8e23f8454942f0d3450b854113ee20325f0c1a7178227d25efc5250a4e26f25e2c8230dd92f0652e829697570ce41d84af58abe2bd42a046d78cce1b5c23246c1805e00cc22c4117822e23e447486a100c612b426088dd08421b045bc4b8b887e29a42a24b239772119208bcbc1022d1f5e2de8698822f2f5c08b47a383a2159a08bc8fd0d42045c47680fb0136025c25688dd08422c8c290848f118a23641b987d711ea2e2c305855f0a5e14c43d1882b0f5e2e223d1c7a3105210fc22086990692173c40c4b8b88421f8c40087b3171303ac23447d791da10841b987d711d2026c04c807900f6161c32f865d0bb218a23ebc09b013214941a6843f0f421e8c3d38835105620043ee87870fae157c1c98bcb0c06012447a88c90b1a1972591c6b511b2045c47688f50c161a842108063095a0dcc5918835104e2f12591c7ad0fba2e5c2344a77906a1eb42344117822e1a3403147d58b8e1f523d2c81b0f491f561a68b41087d13263178bab0ff5045e3508063095a23c408b857d0b0223a447a88d90a4e16d43ea84c911ba10843fa47d58b6a149c47e8063095a1a64416881b0faa15041a68a76822f045c5d8867c94ef130446e41178d4229dc2848bc11646045a442c81b0fa9045e0338065178217fc03c807b0c4e15c4350845d110a01ec1c183370aa6045c4744b238cfe23f43508063095a2f54260848f11ba23142108699105a206c3d2844101862e2253bc57d164623a2384c81b0e111a863508b8b14ee23e25eec6b7159d2f6e35b8acc8d4303ec5c586a111f12f6647a860717852f1e2e38adf170e1a623c4c81b0f112e2e5e088fd095a2f1c5c54bd5813602642d9865b0cbe18642bd8bd511e12f5e260806297ab16f44744bc7978e2eba5e9c52d0c2213d25e8c69111a11d8e3b88762979f06fc1024bcd803a0dfc07c847a979714942e38b4697930d342234bc7978223f403184ad0cd6205c4158829178b2e345e1c68d11e12eae4158baa978313140314b8397060a6a5dfc283034e0a6a5dec373177711942af8bb993fa1eca5dbc4dd08d92ed60eb8572975f2ebc47a46a18136025c5d8852080c703ec04d8063012e14843508bb391f22ec635c88d48d4303ec04d8063012e14843508baf8d762352350c6a111fa12b447a8713175b23c434788d0975720a434c4ba788522d0a350c6a1174d2ea61bf8472974f018c07d8ba58136025c2904ba390021ffa5d0c4dd0ef11b46355867c80c7018c03386d111c211f45ce84d694cb06fc2bf85568f531ea45328298973f0d345bcca79087d28ae2da8b988da31b4447c806700c6122426b848f118a237447284290a1212b426e8b79119a28ac46a4b9d8d162342515c099012e0af45154b9b8bd21e82368c8e509ba1b425ccc5270a852e5e15a85668de31bc403a4b9586e611a252aca550cd51c4e59c8b8c8da3239421485091102022c41f84ad0cde205c40a882b106a1e8c41487bb0f5a1284353846508ce0fd405380750dde209438986e3172a237426688fd0da21a6434e88f5027a286a5cacb3f027704ec0924b938af6154a5c8c58911912e3e30886a6971b16dc34c4b83834e2322503c42916a920ce33381f1140e201a07dc83301f601ec03b84c109e520ce07d84f910662e0c54788f8970713e45c188fd095a2e2a419c4f9170623f407d84d9095a20cc5c588f88da3026c04c866d102e1b4441486a70d32180c2d9865a93b719b42e389da9717026404b88d513e30c7c16c8b4c906711fc33e883313e223a2419c8331713235415e88cc970f288441349f18b0e15f44f888f490670a0c04c809711aa0c7c16382d911921a740d388330eae0a5a5c2c0db02412e0e26680fa97031814296855e96fb02d45be4b7f81aa0ab2167c2cf01b60b525bec33f08ad27d60d38a1c93e7121c58349f195a623b236dc5b30a811b16061829a89eb07442b040fb93e603ec46e84d9095a13d427c84e511ca108c4fa88f90d0219f44f888ed16fa23345bf86db0d8a232236dc8ed11d214940d388d9143e1f4436d88070506199a543c1d10cce1584543880896ff161c56988f48ebb206c3ae4b7d959a23523f0c81b0fc127c633e86810b0216142be88d911ea232447489f10b6a1a1c4784b7b834e0a5c52e8a1e93e323541a682bd0592233446281a7018627c42a449f581f6139447288dd0846136425689f5119a0a0c33788150db61ee4403849f0cce2dec47885a18b421a9a5bdc68713e52cf60618b09967a19c24fac4f913e6026404b88d505ea0c7a4f9c0fb00ce) (ReplayFast.packedGroup 6 0x2096450802090472264010481b91820082409c8bd0041204645a8020901f2274010480d91220082405c8890041201e45880208fe722b401047cf911a00823e5c89500411f0645480208f7f220c010407f80fe008203ec07d0041011602280208087010c010403f807e008201ac03500411dbe41c802081030204010404180820082030c76f00c101d63e580748dcf1fcc37346c98fe61b22006c7f300191b1e40986c68e4f204c39346ff90261bfa3ddc8250f811e4e41287928e8320943a04725904a1c9237ec8250df91cfe411873e8df7206c37d47b990562f9a055c82b01551ed641587ba8df320d437c46f3906a1bca3b8c8350f7106463b881908dd71dc4375470f8ee21c3a3cfc7cf0f7d1c863e787b48ccf2044333471f901e199a37dc80b0ccd1be640386668deb203433344338f3e10ca0c8c72103211bce38f819081571be405546eb8df602aa03ac6f500e91b9e379807480c31bac03046e58dca0182364c6e700c10036364800c8d8f1b1c0064af38a4e285a50cc033143128d62928af4943700645934a01807228024fdc03b13f5283600c8bcc93db181456849eb8b162a7a077c03901dd09a6048826882e7023c0b940c9804e0322065c0270195099e0488266835f00a40d741ab805206aa0d6c0290359075601d81d486f300f41bc437b807a0dea1a9c02b06a50d46015835086ab00ac1aa441581261052025c0250095105e0498416809b009402640c7804e031a414c2bd1079202615c8bfe9003011457947ff80662ca21b2c03306c90e0e0228382870b01141c2436380660d8a028c03f00a1107e04d841e81bf00bc06f40e1805e0382071c02f01c509f604c827c84f7026413d428181320a020c0c0970301013e01f804e81f3010407c41dd8086077207ec04101f90d7e019835e84ff026413f41c9806207220efc04303bd0d86019836086cf00cc1b341c78062071a0e2c0310389070e01881c28fdf00bc60747eb879e2eaa3f1c58b0d051f761c085788fa7147c28c817f09211eb6415880914691d460bc83228e9f195c1ff865e8e1b20043f746ef89b2146a376c81b0ea11ba626e898a8dc706f42aa43a790561faa1c4c4291311080e60286e9074e264c3ee8995071219bc40b882b10521bb446e885f0d4e136410182d905ce0c24172869d00de12b4198c41d0a3d080e4bb87dd132a0e241628909057224ec1d3899304f21ba433786a7103e1f3c386881d10021f8c40b882b10121fac14186ed1142237442f831f02e205f40bb83310dc6080c4c785fb0dc2263434889911416262c24e8a3486630a0c45088db10ba227c46e86ef132228344c7852d146a15842af8331056a0dc44fd80b702051bbe30e861b0111080e32d8657083a106c101806f0112086412946e9980a180c1d3899304f21f744ca866f102e20ac41486ed11ba217c37482d905ce0b9434d806f0b66107432d46e98c060e9c4c982790dda228446e885f063e05f40bb86e3131e184460c46e38b0619741ec8657083601bc044824713d51b862ee85df00dd0e9e3ee899512ee0e241628909057224ec0f088db10ba227c60d8c050cde207440087ff102e20ac3a7882905061b821c4c6ed0fba265445088dd10be0e244c9827906360c8416c82e305d20b9c172817f1276265c037804f050619b420e8817103a20ac40088290e9e1f8c34d8297180216cc0cd85890b06196c102898d131e180c0e5853b0ac10e263ee899512ee236c42e889f071224ec3368817103a20ac40088290e9e1ffc60d83a704c618dc3188411180a0a0c03a86ef104a1b8c60f8a1a8833052434e43a798361f744ca8389127619b440e88010fc61ffc40b882b0e9e20a414186ed03c2228446d885d11ba217c18d832105b20ba40bf8997009e2fec600869b131a1ba42bf8c0b131d0e263ee89950dda25dc45088dd10be0b8c5ff831b063a2634136827302e205f40bb817f011201bc4848c090cd6205c40e8815103e20ac40088350f9e1f4c41487ff0f5a1c344f68c07131e106430186070c5a26441c483a7131213ac1c0840c978b2f1403a49ed8dda0b8c18d8263183618da376c6ed0d76264a3fcc2dd0d391bb63ee899512ee27b41628909057224ec337881d10021ffc40b882b0e9e20a414181e111b6217444f86b3132e306c370c7f90b9e309c50d86e10dc6208c41286ed0e9201d413384110c6d309e05f82dd053127b63ee899503c2236c42e889f13da26243358817103a20ac40088290e9e1ffc60d86b3132e1a9c27080750dde1bb441288230dc61d1c61385c7143626345ff893b0506307e16e869d1807052414c49ed983e300a374c5cf0d3a0a5c14c81ad02921ca43748a1a8ff31a6c31787f905ba0b6c20989ec98530184374c7cb0dd1309e34d86310476099a610c4dd085211921c4c0eb020e1a942358467071219842a04c1f8fba265460d868f132216dc6108263183d308634789910b6e3084612c2d918472ce434d4c218d1e26442db86911316228418c85050a2e05fc0bb847501f202c4335871305ae205c108882b0fd6169c24b86a6983f18c460ecb130ff9306e3038c198d1e26425fec5b70d352b1628a865e87b3195c1ec865c8ff318c434d82db04cd1f7616386b90cfe0b1c35c868b132e2b144c489770b1616142c6898d131e264c1b98adf0fbe1f7441588351052))) (q (q (ReplayFast.packedGroup 6 0x1a6c67d8631029608fc614874b0eda099c4fa82de864f182c35385250b8e00f41c383f317961ff43fd88850fc22a5c50e854115ce2b6434c83271abe1dfc1bc845f1ab9357e1e381850eea1b0c1a884271abb0ac437d4d2f807a35725e5c60b0d4e0fcc1c3803d0a4a171c67d862f178a1e5c5e5854113ee20bc34c83c308292f2e1f983c108290e1e30586a706e6182c5e584d906e6182c2e38d5f0c5e0e1c2078ae710c227dc40e882f0cd61a6443c84ad10aa120c6974d5f807a14942e387fd0ff6221454b8a1d0a822b9c34c869b047e0d2c0a58d5d93de355a5e5c5250b8e33ec46f87fd0ff6221454b854117961a6419f88db095a11f42284387807a182c29285c70c5e18c420983870a8227dc41786990d36355c0a5823b13dd299e14c8a670881356e15d883c9ab305a407c4d5787e627726aac42b06d611a26a9c0b7050e0a62555c45508ae057c55549e98a5a27a26a8c54d0a9e0f826a7c017003201026a6c17f0241352e26f8aec9a9318642b94b1b88362c6a6a3c4771a8b101c4004a49853629745244d4386ba2e4a6a0c093011a0e5c46b4d3f89be1a9a69ec4dd133534ee20e85229a7309dc18f4d378846128269ac0ad01bd34ce13b865a9a63030c501c66f14060a62697c6b90a3134b635c8be69a57041c694c70f0f6d349e2e386389a4b171c3174d23904e1dc424f4d218886347e537871e9a3b05fc28e4d1b8842248a68cc3f9083d345e5f184570996345619b83609a27343c4ee4d1189821152626cc4d18c5320e0618c828def1bdc2714d0f99121be2686c51d0a460ff420f4a2b834e28aa685ca670885342635387790c1626f2683c4890d0134163cb84149a0713b42758c6a9a0327dc37a4cff806e00ec45581a703e133f60618b2099f7024c04886368bef17d42fb4cf99902069c4734cf782aa148a5d2cc890f7103ee5d28097013603ec2914cf5899a1152679c03d007211a2678c26903e933be38e817299db0fac1f9839499d7157c330846499d3099431c4ce78b9e1a6a672c2410d35338e0f981f1047209a2670c5c50d35337e2be855499bb14c40e7856099b70ce41e7836097e31dd44f781a517e13366211843e99af14cc3634ccf86d6333a66ac48108a9334e133863899a30d7c2ac4ae395c60a62667c42b08c933364b68b8f12dd332e13285cf0c61332657d8784998f121c3414cc588421192661c04918c60e541a0837a998317642a94cbf8af617ac2aa4cbd938e149c4dc4cbb882616e43174cb980920e4a658c049196132de0a780af01bd30fe1ca8c3f072d32d61b483949967067414d4cb187d60fd41ca4caf8ba620aa656c8cd002a006400b880a9957012408347c3897a1b243e14ca9802e1f2a408c01710212f365e680c8994f027c2168466994b18444e04025804e009402c810499471d5455c8104994306744f24c9f86b61142219c007001610ca64ec427017a110264dc4e108cd29062708a4099330fd42324c9789c22bb264ac5271289324e4a3860b128532464a28607128d323e1a68392991b149450f4c8b8f262772644c52b0a521b0a643c197044d321637c87d10a85320e1a684429903023404881f498ff0d3421f8661143d0cb619687b898fb111c624834f169d31ee1a6854898f3182c4b64c77936e181c4da4c7592de181c4b84c738a4e267a638c0c3179130561648c1498df10842334c6d82ce0c7a635c019002a010a634c04903e516ae2d283bf0b55319e2ec8c6098cb17942ac4c6380920e5a630c57b0aa931060d38525188227d262fc9b50ef226da62ec1a70a912fee5fd892c98b7273430589c298b30d3449c4c578a5e315629889de98a712bc5944c518c3215c2627c29b0877198421d8544989b1e2c3854c4b94ba0a6a624c425084e279a623c96b0afa25b2622c4310d8d310e1f886ca988315144ee83c913dd30fe193837a987b11fc33e4c3b91d622bc3654c39834e2df65608ac90a8a2df414d4c37816a115a61ac533186710bc3dc4c31839e277a617c48108a130b62ab8553049e070a615c3a506022d3a60fc9a115a6267260dc40f0719303e00f8193142130262c38554980f0b243424c0588120e0a600c57d0ae12ffe1ad833c97f71de44974be7891a2eaa5e6c6ff0dc9029e05384a691cb239400c8015002e1efa5d5c2c90d012c9e593812496b30d344bc4b29869e10fa593cab513b92bd654c89e09183037417982a8917b03ac23548b9809207d245ac5fb00de0d742ac48b184ba097c0cc48ad83b615e2454c045008211da452c52d16b1228630285a2913b2f7c44cc5bd0a8122562938540912322444e285bd136d014604a8050912316dc2e389b4911b03ac486488988ae057422848678036219a441cae30d3521fe035813490e70114021857888c3118415b4835832a20d2433c0d510730aac154824d038920d612281c29057069450e402190ee0082412c8631055208e42f88249037215c411481390fe206a408c87b1025203e4398810901b216c407480b909e2032403c84710151fce43788068f9f21ac3f947cb90961f3a3e0c8530f951efe43387c08edf21043df403f805a00fa01ac83b00690226011876e80a300b4028404f805a013a025c08d00950136046804c809700dc025404d806e013200cc0190111005e00b8088802b0054044402191720082415c8a50041) (ReplayFast.packedGroup 6 0x67c4f24db783420a1414d4db581d6040a6cec4211b2f030c6a64d918b1a1a126c1c58d14491e663cc83e780920f9c6314d658c7a147a6a6c34d14d600b2685c42909ba2d0a650c60b0c6d21de024887698fb0b7405f829c973712c45bc486f885221ba016c1a7005a198c50f4b5f868614a42a24b578836195243dc6dd009521de1b6839290df1374233486b8d5a19fa431c42108d1217e06187ca90b705dc28d48578516109c3dc4853872e0f9e1c983e7082d213e1a089e490970d346c18b46908303ac637480b89621a723e5c42309621102375c0bd0dd51dde24084568d9b0fcc2af45398e5e0752052c1a3194100ce270836f08c900c62c28682801f003c42b4023818610846b282990e9a1d5457d8ab90d99004e2c682cc80231a2c3e0400f802600440078853004636d2017c423169613745ab40238022003c00980a510f6008c4118033005e122422b40238022003c009803110a6029443d882910160a0c011886b0a72201c061885b0eee1364420858b0afa1f2c3f9804903a21d6407280eb104a211e24184748eb304143ac82b6908310d4009803114211dde01980310eee155a41dc1d106e6305a3bbc0130022003c2c3857d00422b4c3f94539814a20ec43d40238022003c009803110a6029443d882910160a0c29c87db0eae008c3e581a70536030c42040238026004400782c70eee0084193886f0046210229cc0a510f614e4420c8471077123c6a645398022003c009803110a6029443d882910160a0c061853910de008c3e5880d005b069c685402381860a0c420883b005a004c0088023001e00c41638585041636440e580210b8e220c16e82db10960a6c0d0884f0d3220b43d28c7d0881213e420883b004612e45a786b918921a14241886310b603ac1a68b9a9097004c008800f0e9a1bb42f4882d056e1a6407280eb096220943df8483158d14e619388770a72212c16387778b1a364229cc5250026004400781a71b2d0296429802f0062029442782e3055908563038a0e814b214c0098011001e08543e580a510d61a2c29c88128d83184c5e24539908220ec01980130022008c00780310cda205c40e8a97174614e443785570af6156442d80210b66339c34c869b095a0b745af860f13ba27bc25c86c1104514e6336881d13fa205c54b88410066004c0088023001e00c40e888a5101e15642d985d90d321a6c01082dd05b6182c6b086a70ace0f0c69740a58026004400780a51b690d4635383f1094d02960d382831082008c3368817103a20845608a9715922a941c3829b052e0b7422989ef169e1b943a487110eee029406180b7024a217c3308d930a8a171c195835104d222e2229c5d118ba10ee1e38698814b069c141866d102e2b2414b82dd05361c446ce80a5066b028409240a58cda205c54b838700460a0c564829705ba210434c85d10dca1bfc14d8ac1014a10ec29c40a5908e2104019802f00260044011800f1046032424580a5066a1efc26084529b3b069c141866d102e2b2414b80130022003c34b8d930a4e1a3c407485f850620ec01187b906f214a44f380e7016e1baa10ac215095a1b046db821510a6004c008800f10be12c434887be99cf0b6c6734b5f908220ec011862f0822104c36546f38cde2d7c23442159b6e004c008800f0de609e435d821510191bce01980130022003c018802113b621ac3368817152e1a642d98558842b00cc018821510d616242ab42158506210400980110046003c3368817103a20545608a9715921e2c4fe869d0d320e1c16e85b30ba216f45a789ef101e367432d8657081e160c3f985250f72085414d853f071a210441d837113b90856292873f050620ec01180a5052a15141a189e703a608543794db790a6003c00880131b6b1a2c409476b85c21b243b54d4d859235326d9c4b90d313536017802d1a9936c62478d4c9b5f1d8c15b4dad8d921dac16f4aad83a22ab43364dab85ea0ab26d4c6050a5a2a1a6d3c423088136961e083c316d12cfe0a58147167d368e2118b3c9b4313845594d9f83b209b41304d9d9082004c0088023001e180c30c86a70fe634bc56e4d9b952e14e434c4d99887a0a6a6cbca1f101914e653087b90a7210fa6cac17f0645364601680311b21364e0d38b669b2309e41074d8f8906363635c8acc8e47312439181aa9b1715c46c4c5770c4207726c3c5290a56279a13fc20b041e095c13f4d0b869a287c14d86611a151ea63d484469b0b0b2c3404bc1978231726c1c661088534a669481049b03147c33a851a9107220c14c4ca399460a6a6bfc11d02ea03f26bec3730e3e1c845c44b8b869a069c5c54d7b8b8e00826bcc34f068e27926bbc6f9104d35d62968bba9ae711f422a4b9983522e626b8c5e50bc601ba6b7c1d10a5e0adc07686c69adb036c1544d6b80d601a43004d6988d22ee42b2437786ea0ddc4ef42fd85f60bf40374b9b856e2e6c2214d67905a1a6a6b2c42101861ea42214d638f721d6a6b0cc1d0c5d357e0c582129abb06fc2aa4d0195821fea615c5271a0228aa5f8c41517e21e625e5c8850dda2f1e2a18ad98cc60a5a0b3c167030127d66808540866b1ed43dc84a1094a0cd42cf84df077e30aa4f1c1a113c50e1e16d85d30d350de629582850f710c9e2e385250c160c9c2af8a35178e1f7c3f0802b078e2b0454b87fd143a)) (q (ReplayFast.packedGroup 6 0x26404b8817152e2d1434e4095978623540118b9d11fa026c04b809500f201dc03d80fb0d721aec47c88f500c61a8428d8b9109b223942588a79088202d40908881011601e403b883f00f60aec3368cad102e2a5c3da869d19ce127c35382dd18852f0e5ce88fd09722f0c34c882d104e1e943b88b9d11fa12e4011809b012e01e403b807b17a2238435084850a36136427288e50846127c1dd843e97a32e7447e842108c223625e1cb9d11fa12e446a80230b9a0f2447a86bb01f6123c24288f911c22ece2108b78976312ec34e446189720d2421f40658afa19fa011c06508c203ec22e84350922019423088c50132025c46c88d500460af419040238132025c03c807700f632b40758283168a008a230cbb30cd2019422e843508c12b862e7869b047618c21fbc3f71931290657d8a40903306e415644618922018a032c8e100ca23e45d8846080cf2b843e54065918a01944748b9d11fa01e403b807b11b20d3433988171582298454b8067103223942588cd890332e7447e85bd1785019e1a68b4710961a6c34c85490a5214ac25c823f10310196462806511b2019c03b807900f62ebe5e888e480cf2e7447e8423096219bc5848817103a20540618a61152e2a94466843f10161a6419f83490682090c2ac8819033606fc464804903e2063c0c686f880cb16cc35088e1173a23f404d809700f201dc03d80650a3e139447284b1167501965d785b300ca019c5ce862b0bfe19ac40b8a97173a23f403c807700f61a64258868d11c92f661f483f70c5d2e4604d80970a3613945c84bbd8b6a2d9a5c8c06311c12e0e3358a050a892cc62de8542883312d434c429d95922a5c16e841905392c3e24f859b0d4d2ace2e38b3091e312c434c46ef88422ef2369ca971719118e05a810888c3120c07d4117850a32ca031c8f111da018c08b857b11ea15fc464846101ca23644408097012a022c41f80eb01da2314339811f0236205c40a80b515922bec2318dfd199e2acc4ef446380f201dc03d828911aa0aec6598cac822f11840728097012a01e403b807b11d219ac40b8ac9022e199407588c511aa047c08d82bb058a02d45c18cac822f23a4335881511b2118457d8881011600cc4ee8881107e03b41598d0e80c7236447888ed08c219bc40b8a6108ba01ec03188e9022e1bbc23188dd0d4e180c2b88b0f0705118e0728097012a10841a686d280c723c4476866f102a2bec03186ef0d4e180c2318c9f08ba01ec1c1857088c72374210846506d215c2031cb9d11fa19bc40b8a9714c2220404d8099011620fc25686990d3a16cc12180630d4e180c32c88f50c1e2f5c2e689dd11ba2cfc4f74063973a23f4230866f102a205c54b84ad0d3216cc0318afb08c6130446e8b9113b30cfc2a946d3888602d408d89d888c311845ec88dc88c32f5c36988f111da1bbc517846708d619bc40a86a70bd230340e584608da71b4c5ec88dd17ae11425ecc8d91102022c03c8077107e01ec210866b102e20545308a9715f6119c4378c9b0dde239425684c516f223f41a48b778d3a1a641218b3f0d951b4e19f8bd916ee23745bc866b095a205437786d296ef2f645eb86ef16ed2f6603c807700f6108421488dd11ca2f6426086ee97b323c44768bd900ee01e403d842911ca15ec6fbc8f50ef22f0a5ecc8d911e223b403c807700f6045c377866b0d4e205457d8d5508d6119c4378c6f0cc210b447288dd1bee23242c18bd89bef19ac08b88171582114446c836f11d22204045883f067e15140cf89de8ddf026c04b86ee99d7047c09080ad01f92e46210809b012e119426c851b095a2de2478cdfd0cd6207440a89fd1bee236457d888101360264045883f06e62d0c6758661085a10ac301860b0c2218542b288f511e217646188b910cb137f603b807900f61374472809709b2026c28d84c111ba108426288fd095a1384440808b107e19ac5bc881714c22a5c22086990d3a051c1e482430d9537de4748df701f537ee06d84549bf31514331829a9bef235435986bb11fa0c9c47a4df584f2195a6f9c5b50b45118633284609be32f4c4ad4def82ba1ffc00e80e09bcf0aac153815b1bcd37b61538deb85d60bb40374de985560a9c2aa855702b60f746f3c25100dd33ae5108afb19d5311623f8450964f0f7c0af806e894f10bc622414d89561a440b1814d0269103630f84eb081904fe253849f027e2c9a6f2c42313ad378e2c18de183b215ca5b7c5d116dd377e6b08ccb197610443654ddd8d6209e432f4ddb898235ca6ecc02b005215226ebc0610fe217526eac53b15b1201e3368a050e550bf6462801700320054403400f801e0bf2681c00f1a05353e0078d4e8bef003c2fb4d71801e35c2555c00f155531ae0078c6a916b003c45a407f801e01fa03ec00f00f9010600780408103003c0404043801e010a454c00f11510116007804490e7003c43945fb801e17ea5f6c00f17d91b8600786e097d7003c5f54abf801e2afa539c00f14e5284e0078a1280df003c03745e7801e179a6e9cb5b13d937462288dcf87ba0d826e6c36108b1372e1e783ae82a3054409a4dc9848a089a6e0c00f1b81371e26e86a69b8b0a0c53f4bcf85722f3a6e1c3e913b93706301860b10e61fca6dfc2a9055a0b040e249e3869e0d1c4f14dbd8c3215d26dcca1d105636e26ddc1a51b73) (q (ReplayFast.packedGroup 6 0x26cc5e989289d4b27245c789c29d47272404b89ba9d43149c5c14e9f939a1de44e44e9d87aa0d7a74dc6310c5e1a6c34c841302963a6611d87c29d2f0f0c3e14c5798ae1be274ac169016203f2749c41f0a360ec40a64e91938612c44d44e8f80d601b41824e0782421f8c0284b5b8d76381a03bcb5b00ed3a360df82b9055d34ee35d8d3a9d170f541ed85229d1309e42c1820c9d0f2da421f8423133139460378e4d1ca13a162c48e289d0715c42bc857f03b93a062bf8e7f8366284273ec33f14c939ee2408dfa9cf303d4687477781b61dda73bc57f0ae5037e22b888901bd13f627e84f908a1081613682049ceb0dfc0224e73990e15da738c57f0aed39be1bf85789cdb148c275841e9cd7107c2914e698c3e18846874e678cba1954125827a8e4f1c9c3724e6586fe0e0400a8044904b006400a80171049013636e804c9cc701bc1ae84509cc301ac0aa841f0a352fae5f580e100d2071255dc0490ce62aec0824e5f80922a1272ec3fb0705396e2458e1b08a9396615582a9107235447264e5780a2047a6f3c1c11bce156228bc051023a145c08c4e5588421b5a6eec5831bb9394e21086f29ca3035c1544e4f89621292726c2f305e201ba725c47f08e5059e29181670a3139265c7899e9c8f1ae43404e458c1e34fa721c4b70d95088e11180169c8314b44eb46518ca2147271fc1810a3538f617382e500dd38ee14187ac9c730e7436542cf854e0b3c1564c058ae630142bb4b2786e613744bd402380462c9a6f3c0231bcd37b60118dec9bd3008c6f4400f8046003a681c0231a0517de01185f69ae3008c6b84aab80462aaa45ac0231169005e0118016802b008c00a4019804600622fdc0230bf52fb60118bec8dc3008c3704abf80462afa539c02314e528660118a189427008c509404f8046013a037c02300dd179e01185e69c6f090c6d64e358842275a719c425084e27ea718c1a9143a090c14b4e2f82ae35b2598c527166138b612681c69c57008c02782049023008c00c88109c53008c0df8d5d0aae0f746f34e278cc60ada1ebc51d0a420f5c20f4deb804637aa712c0d705760aa26b2c63b1ac932a601180191951388e23a8e21815a03e270fc9751052258270ec25f03b9386e01184cb099e01ba70cc023002e005400c87c09c2f1ae43424d91858e1adc6c84e1586e627b45dc846a9c27100419d83ae9a8705a46a1464d8a3a193428d440d8702106c2064e1182aa0602707c5b7128938362bd85729c170d341c64e098d7637d2703c17f0a410cd619a84a49c0b149c4eb4e0384ee0c8a700c0f700f937fe21087d481e303c403e4dfd883e14626fbc327128d37ce011850302fa1b8432d40a9815204926f1c1d70415372624184729b8718444a24dbb8c2228d23c8c7710d4e127c1f887909133149c44c4d77869a0dcc51a4d599aee1a626abc957034e24726a7c95d0b8e255a6a1c0b10269343e01180151a9d32ce2928540993303d423a48138046005c00c80151025321e12f8bad80462eb244ec59711392e662e08b9897e3024c5f84b338a4a2cca635c0291b75278e01489e286ef00f41bb4c31807630c261dc86d1875310e2938df2984b17b46a14b518a4e2d425f9c6211bc52f5e0498dc297ab00f46ab4bd188fa33d25e3c25b190d2f0e0ca8dc8977b02c46ac47f38046005c00a80190fe5206e0118017002a006440d4baf8046005400c801710e52eb600b8c6a973b070c2ac4b918e1e1eaa5bbca6116d12a9e0cd8dc49517064c2bb4a798036037a47ec049154e1b1247cc587146d23d64f78dc291db036c474c2bf055523860df88dd85720a9a46cc23f047607b246ac383003e0772468c567119b0a0c464cdaf0fcd231635b8c06910307a41cb483f8036038a350cac115922f1a07dc283056d026e29581850a85025e2938bbc812b08fc365408b9582150203dca8b056d01e600e80de80ef14942b040638b962d3a011c08b11aa1aec47a80950046237404d809700c6238423e851b09b21de45d6406380ee01e403d806309ba2eba04cc37317e5018e01188dd0116235435c88f900c6122c462866b102a2bec03c807700f6026450388e48133022c35d8df68117025401188dd173a23f404d8099012e03ec28f848909b223e404588f511aa19ac40b8a970d4e180c32d831f0b662fda045c8d5173a23f404b86a10046237407d847d11c2122447c848b118a19bc40f8ab9102e2a5c2498099011620fc53c831f05b21a6c2e685cf0f8605240a28db48d43008c46e80fb08fa026c04b80950a3e01dc03d84f2812b008c5eb88dc80470254011809b012e01e403b807b0842108c47086a111ca1214272851a812b008c04a848f11f219ac40b8a610046025424788f9090a23845ce88fd11aa236433588151482205c54b8bc316ee12b425d88ed11ea2e443358815148220745528ba3102e2a5c5608881011620fc4ee89ef19ce173c466869b11a20b6411d823f0c7231ec47488090552232405a8443071607d25c8c881011601e403b883f00f60aec6568ce70d9523b65ce88fd11aa008c04a848f11f22364335881515f6121447084350136026404b86bb0fa613645a188ed063e2f546124b77973a23f40118095090a238424788f917862204045883f172223d43358da1102e2a5c5bb4b918046123c47c88d5173a23f435d866b14f3) (ReplayFast.packedGroup 6 0x4cc2a7811f057a3934153411f822604cc2a7811f0d1a0c442be84551bf603742018eb709e213bc710838508ed100e2c3835d080619d620f808507fa3b9a201c45501aa37ec2be85871daa136470a411f8266153c089868d0fd6021420183f9023e0c46226867b0555047e22a8dfb01ba38fa089c1330a9e33443ff8ef500d61a34089858b0afa161c77d848309ca3ada089c06d00d63bd43ff858b0b0e153c4a682bd054e0aac08f867506220334089832104fa095412b819900fd047e08f8e591d6f3bcc23a411f80a2047c188c0e1015e3964255411f857a2c1c1888ceb03f6047a6bac48f1b1934266848d749c2b253c4ac8e1512b920ee41d89469c2b254c4818e1512b53a6615682a705860382749c4d91ea504ce09984c10ffd350e776869882671a243468f271e8e04ca5bfc48b1bf50c2e353822d92b618444ac413382661a34793830b16fe08b268cc4070709291e3358a4718c52dfe272847d1dce1fac2008472845b0c2c77a835f00d608b42bf84e50956350c23d83691d9220744fe895b14b62562116c59306be01b40358ef509ca12ac6a18eb708f6006c2b6856b1cca08b413082631d92258440e8ba312b6257430383178b6e18c2185c30b129a153c21a849316fe396418b4b7f9e523b244b0895b12ba205c40e8607152e2b245d18f4119f63a6218bc35d16fe28647268ee71a323a4c1fc851b062e0a9a185cf5512be0c2c72cc4d91bbf3d444ad430b867e153c1af83d51dea25342558ec51d6e006c3368817103a2b245d1830b1e5225444b08f0712b625747a085b70976181c67d8893129e377c48e430b8616396415d84909eaf02d41564f558afe08aa68cc5191a323b9a708ce110a393d4e78b86a69d3316dc5fe8b8d0c0e18c4317814b07863a62058c0b10081383e707894690071e344014f478af616247a341339e4e04cc2c4857b0d1a3d1e4af8ef78cd63a6e40e89fd1be127b635d81628a2f2a0c115c95f03fb19ac40e89fd12b6253c4ac89ed12b907ee0b68ef682671a34793813303f6153c042835d083e10d419f84931e8e28647948ec912c2205c40e8a9715922e8c3c58f411a82256c4a7895d0c0e16dc74d41fb9e4e1a3409980850fd60d7420f8f52826702143f580830a9e0cfc28b857f06be01b41ea822b1ea602141c284e902ee3d1c255813302d201f40cc847b03f607f42488119016a257c75c8f549def05a42554517810a1fac041854f067e0d7c03683d504563d4c2c984e91e8e058c255813302d201f40cc856d08f612444af8eb90cd6205c40e881515922e8c3c58afb1a82145c794895112c2254c7a088ad19e63bdc4ad894f123a25742db8dde8a2f0aec28b80b51eab2c544a84f538d7a058e274816309553d463bc895c82c7058c28f4f4f81b2396a7a6c26b04a531e663c89709e97136479c4f499cb60b527a3c4e910b527b64f689529e8b26745aa89109e8736a447f4f41947e213279fc37316c93b2e0618b148e4f3b2c49a41ab8e4e06aa456cb1502922de2439cbaf115a21ca79ec0ad00813cee16a88389da7263476989969e731a9c4ac860b12b93cde4d2899712962aa448c4f35826601f2799c1bb054d3cc619389709e5f10844fa4ed393260c9c4c7430b85560ab4769830b0612148a796c477015a22a2793c68d1e4d3cae76282ac9e530a0c49a4f278d123c926bfc62104e23b1a433c12110ce35fa792c33f12c222644fb881d1d9122664ab889912b53c8e78f85831e43257c3358817103a2b044fe8eb51e36258278fc2d505523c7c40b8ec89e3f2b044ab895b1aae149c2a24f1d8956146c0b18ee69e3722744ad4f19834e252a1b2c4c106c93c5e78b860b0c0e26f278bc9bf0c22271278ac92d1302318c4894c7398e6266a789c9c7130a27044e589a3139e2e345c389ec9e23131c0374f0f932e10844d24f0d928e2e344a24f079e0e257a785c95301d6240a784ce4d1d193c1e4a88eb916f13c1672682a89e070f6c1b04f018d5a305277fcdeb05593b664dc8ed9139d2dfe7268b7e9ddf3b042108eee9dfb27244e18bd312653bee49a828312b63ae44ac891d1b5225726f8c9591be2247277cc627175d3bde4ad860712b93bd61e7833906bd3bce6a184aa9de339341564eef8b6e267a012c02510893bb64ad85b712b93bae4b3896312da27b44b84d579aae24d2561cac318c53b9e77384aa9b87370c4a14ee98a4e256a773cec508a93b962bc8ee3866e0e0a770c9c90c22270a76fc95b12ae257c403895c9dbb005401049e983a227a2762c0af1d893b6e448869a9db3270419389ca90ff0d8c1b3801d10fd3b5e1ea83669dab053428d4ed380d601b41814ed1836a094a41dc9bf125e260c48a883b134138560758e149d9b224476689ba9d9f08840cc4ecd939216d44e64ecb92be254469889029d9319bc4af4ec78d76196a762c14f02691cae4dd89cd0e562722071c11d023e05540714ec38a5a1582760c9930842268275fc9910a5a263a75ec9cf139a272449989c30c0a3aee2968aac9d73254c21089509d6f04d4035835e9d632f7c7584eb5936a266c4d9897d1d670dcc52d4eb18a8a22744a281a712593abe15d8d6c994b32944e34ead936a18444d94eab912226fc4e289b713423aa46dd4d75934226fc4e28ea90c2235d2754c9bf06e6260a5efcbdf136a14b44d94ea7936a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c7a34d6f85262c52185cd6f0d1a1a441854f658126023446f837307293d8e1b988bc9ebf2dbc33084609ebb0a4c2214efb84f20ae435d8e4d06350eb62ee811f075935be6b78efa9e272e642b1838696bb111c21f80c516b935be6b784930d1a2f7c78988e713663ab44be89b5137619ac40b881d074e27f44528a5b07e62f541b687410f262d846af85c5046e308a789c68d1ade2f7c2498f1311f6270c4e489871dc219ac40b881d15820e9c4fe88a514b60fcc5ea836d0e821e4c5b08d5f0b8208d42a14f138d1a3c4c3354f4d85d63cca789c69112b6256440b8ac10b7a37644678f129e8f012c1cb4d95858a365279dc0cd11d13cae35d81770e710eb620e83ac919b07444664ed1843a3b42654c01519513c9630e82711be60c7a791c3cb0a810eb62ee83ad09860f8221dca971582174421d8cb29e4300f401d856497630f2434c46db85ba2ec2089c33f0db6044a78fc36901ca11e278cc4bb167e1a7278ac34f0ba21502789c817103a2b0454b89fd166222743eb89e114b608fc1e3814b1a5d3c4617486a2988318546204f09834e2cc26b7cd6f1df71a444af4d6f9df61a24348868d1add3c1e4df88a513893bee2c48efa9bcf01b46f34efb8d221a3477b4eeb81aa11626e9cf171ba53b96297855e9ca32f641f987fd0fc2296a6e9c959123a3aec4ad4b9786e62e5c04c4d6f89263c5c44988cf12c2253c4ac895d12b6374c2db8d610d4e104437b4d398d9e1e7469c4d438a6235ba69cc393072a0f0420b4ce18a96044a55bcc790d4d28361d385a293db261c1b989a490230dc44fd47a385763942393c01510211c4e2108b948ceb27f43d1450b89863c42284c48516b512a6260845086cf0b6c670422b83823bfa0fecbc50e8e09a20a6c6111775047e08f83db022605342608674829b047c2628113023e0f6c3468691045615ec256895f12c22574389895a826b11cc2428a0c8227053408f83db06ce047c26281fd023e0f6c0a684a90d22044c19b801d0a9e04d46e4868d098e14242858e4d1d31142e2c58efa8a1312b44b08d43105a1f844f641fd823e13143488113066e053409a811f095a1a3455b85930a1207f4789450988e625341ed84c70a161424242806f1bde09cc7848727063d2ade0a68691022604d408f833f095a3c1c1ed833708e625342568d3905b2258455b869c9a73131c28585091a7201ba55bc82d156e3b2276bc925133a267c0e88ec28e4f0b6479487269d8b07444914e838a4a1cea6edc045008211e243fc2771c7a094a33ac57d06cd12a62c3836686c70c7c33b8318845713041b34151933e1de44d0414d8982047a09ac4a9023f047c00e8339066e04d4346822b06c619d434884ab029a36046e483d5083e3b5c042854f0afa162c0a88efa8ceb0d8c19c8691003a05341ab84890cea146a1b1c3390d2212ac2c3836310fe3b5c0b1c6b502c50d8e19c801d029a1224328422b8d2208ac1b14a838816189a4f6ceeb12dd1f1e3e3889512891f1e44a8c5d12591cae4c0892d133e25144c88d9d1225190671e8f4d00dd145e10c806e85ff09c418f422b8d1a04d434884d90b020c2a0fdc92517a6267209ac11f1e4a0bfc3468691026a0cfc344895f0cd6205c56088990e5504d619c801f0d1a1a44255801d066e0d6c0fd8135010a020c3138e82826b1a242498135027208ac22e8473090a25844a8895f12ba256c33586070b6e205c40e881f152e2e8c55c8bfd171a33ec318862f0d4e12e411d83eb09c61f1c01289ee84571a244b0833f1e0e3b244a98951102e207440a84210972298454b8ba30f162bec6798aaf1bbe25744ad8d410d4a16dc5fe86310c5e08ec47a41fb845607ec28b422b845611ec7ae847282a3054479542ff9e4a047c00e8339029a1a247af801f0d1a1a4419b8ddb010a020c0fd8a831d8a160c4f682ff1dae147c32081dd1dc90bfe328801f067e11342458f1f1e760bfa4f6c651067e27b47a3840f07aa3b5c726848b12be19ac40b881d15821e2c78a8f19125225f4631890e9d8b1a2419f8f208ca3194428d4e5b8b7a256a6edc4ab0d121a440a6833f02a23b1409a887f1e8e376c0348e5b1e453d7e08f83391e4a007419b8f5f0d1a1a442bd895f0ce63d8640e89fd129e256c116895915a2254a7afc47b08e607ec7aec48501f13d1e35d831f0ca6147a792c6890d220d8c348868d1e8e1a347924f5b9276069c4914f5981d603ea7aac96f0ef225c27a6c2191e993d462108b429e830ff4205865a9e4f2e3c4964f1d804237043534f199d4222542de8ece9de7271c4da8945125a069c6e24ee78c0e3582668ccd103b6005a08fc691023d3b5610d81989d9f3c644994cd799ae1bc2755c60713993a4e35d87d29cb30b8c7574e3f92d616f44b74e159302267c489892d01d62aea668cecf002d0d964fe8bd2823f1a2408f436389b21a346ef4133864e255a08fc133023e044c1b2848906c6160466d836107aa1a3472c8f1c86c704cc089833f06c616343468961113213c63e88403944237c21b1c133023e12240898365067e336c1b083d508060d8a277c6b9058e1a021b1c68d12ae25844ac83271d55047e1b181138226130408f43f9970e2e3208fc1130266047c4a6868d07f1100e2728f1c87f3122422a857d0b0e1ae46968cb71d260c46255851907f21faa08fc11306ba) (ReplayFast.packedGroup 6 0x16f44e74ff7823e1a242fc4ff5891a3f2a7f9c0cf08ad36162468d849e9b0b047a64ff19fde0dcc3308b889fdf0dcc0e880eb11922d926f0c6251bc13fb61c184049bff284461681c300da0d7a5f5c607133e37fc4c0483997d620e27f5cb2b002d33ae6758d9c9fd3101c20585709fcf1a642e3896a9fcb123c7e5425984b2095c2b94fe384b609742b94fe1936e24544978d9713053f7e1c08dc89fbb0d340d389209fb32cc47ec4fdb9306181c4c04043808601142bb447b8032005c23d4fd998f626027cdc283128139ce73988729cab264c3038990880b15dc64385708803101420085708daf15cc204857682a31ad42c68f9a809b0544272869100990eb629685a482a319a40a886b50d223954026894d0dae136427384e9057a23e44a9895912a2253c70c89570a4a0eb411686ee8e571cac4da4fa9982617ea562c6b50b1a2b147cd804e9b3b0bf46548d1b104a20347d48d9d1959071e12781c69faf007c61641518d220542684c95712b22574193896082a3013426c89510d1a05442108d0884d709ac7b34ceb859205fc6754fd582aa0c8a7e9cfcf0aa60f4c0374fd18b9a104c2644df39be6267259ac28316693cc6798896c970f2e1c5c64fcf8aae093c2a94fcd83820ab27e5c2cb0fc53f267c4898e970f2e1c52d4fc790e222cc47786ca9f8b21a445588e70d953f0e1ef85fe88f70114020847a9f83252c141894b0d8a24625fcc2c70d6e2fe2646c9c3191a26ea13dc65f0caa096413d4fbf8cca365a7dec5bd128931c6638896a9f77030c0844fb98bf6154a663c2cb198d082e2c582c104153ede02480c30eb12b8e571869c9f6b347c5a44fb385161b1a57ec42115f93ec603580690bfd3e6603481c114253b962c58f9886eb0dd47724fad81da03ea7cfc33f07253dbe2c38cc09bef250c4a08df7129537ce7b7899a875b09c430e8df3064639341d683d899d7123c67546d7809a136436b8c930d4d1b5e4a6893b127a250c02684e909b23eb43468f29128a14b436b4f319e6225aa105c1bf1f3e077e107820b04ae077a7d5c9e9123d3e9e35d82710bb2187432b4e559caa25642968faa9cab39544ac4f978b1a3e5a72acfa709b225444a9828d129e0dcc7948e548daf108438f86d70e420dcc6378faf81d6241a7d6cc0702fe0b24247858d00a233aa562c2c7158a36427d5c68d12b53ea600a80191f51203600a8019002e20327d4c0171045181630289909f4f01344af4fa58e1a1bd27bec0c5088138961798e249c9f108c72746eb850e1baa6dccdd91b712fc66ec8bf0958b1aec5624eb18a6e3ac27b4c8511ef907f604881fc8e4700a4391413586fe04d2730c15d1cc135ee00c8d7a9be714146f9487f80da21fa777c4351ddd3a0600f8e808dd7109c3754def8d623da26e5c44f1bdd0ce619c8dca80470944011431197be1ee2026c311009a3e8e54a894c861f0c3c107404d862225340268fa18d722a225b5c42d16d53e7e0dc8de89f3b0f6c2a9404d929a1a344a98311180e3ca4467895912a2224c75c893512b6240c3d680c301d61c1c3ad87af020a03ec2348c9b178a07441b9804c9f37123c7cb4f99837e0b046f44f9785961a12402c6d910093e560dc8a10980f1ae42478c06830305940c04e2d9b2e253a562c279041a083c0c98e2d038e0c8c1278ac49ed7263450589909b7709340374ce1815e053c0704c7192c631c44824bb98a4a0d345c043118d120c425c0cd1f087d0c464ac8f6b17720c2c6dd858b06223724241868d06d211d4072895d126a256c5c088cd12392ee61858dbb19c23de41858dbb0b1601441888bb91f2a25325dcc95d129e182c5dc4f958d72123c0bf82c907ae02146754f9390060e52089c1131ef13e3e30589cc9ed70c2c7b58f8f19c23de27c7c30b1ed60c4434685f91f1b047c7bcc4c10912114276ec0171db93dae7b5830b1b1e25327b5c68d061636ec2c58311129e3c5c5dc8d7512992ee64a98eb9123a240c1b981d117122ee42b34dbb92c20c440994d1b802a3de2099c13312b90c46346831090cf036c161848d10cd2ba6390871e91331be43e88a1e8c930d3415482a7016a066c57444f19a362492188c30b0d6a0c2c18884c1091214642288649023d0c464ac83110616161c2c684f11b920da44b2896112c6255c4ad834d0b7a36ea278c8991f190c464ac8f8f0616161c188858d1f1a363c4ab84f11392265c4998f6b129513c64ab895109e23e4c49089811ed624e27c9c34d1d613e4600e80f89f1f0c2c2c38f8f062313042448d2d08aa36342288cb706213e364bc89a5133e26244cd8f8b069a3e3444e4f8f92b222665ef822d129e258439d87df158222644a8834d12ad3e363e88a211dad3e2e308899e9f1318444c84f878492093418f4f85883a39327c1c1c10ab13e064b289370d8a2412791c3c71e453dfe4a085251285228629688a09efb233c6d64d7b802a005c6bd87ce9e0b0ae47824f7b84e60c62475c8eb1eca235a7bcc01700321f3a7bbc17d0a3d3dd607980409ee7096c0cb81de8f8b01843e284be844b08940cc4f7182aa055c1544f6f93420c9c4d24f6d8d621a8c1918179157d3dae1418525034e2f4c62787de9be709c430e8df29ed317cc17b86a29ecf38f418f4c4f95822b2462787b8960719bc0618b03102d0c2e344830a9e8f236c1a68d408dbf)) (q (ReplayFast.packedGroup 6 0x10c675cacf104a005c00c80150912038c01087f3009a359c4724acf8906006400a8017008a343c23c84d91e3a038e40d8bad0032005c00a803f14fa32a435b80e3195a0af417d8acf0b0e20343e78ceb104a27cc733883899d71fcc29281d10032005c00a837315b61f943908d0b0f7e01345f382fd1fde19945c44acf975a006400b8015007e29f40718a37195929f62c68a7c81c70a3400b8019159e038c74c801700320054146803f0a6e33aa071c80d002e006400a8acf1046386434888e5084632a4146803f1a1e3b943e78d9705fa0b2424380e29dcb161c54a476183a20a0c0758ff10ec203ea567cca905061adc00c8017002a399c5f3882505fa2034244867d159e161c3f987cf0a4a3fba74ccd1b0b0e37fa733c47f115105ee06c817b02352e9607682b31749393e21585330f7131566a38456940303b45008c550ac938760af84d69b370f541ed851e808303d40798feb00811dee238816d08091c0660085d59c3a15da1a9ca9714c2108c4058699087e090c0a383c9169e1b2403087010ef61fc42ea8353018e0a44733904b0f710d4e00480a31b360d4a2eaca61084610fc1e487b5069a0d042ea8e67018e028c05087b90b3e393a733ca61087e0f2464e904913cd36fe00480a11c9e34dc1f783a49acf13745694ce19ffa3de22b1c6990ac63172664cbcb1acd2fbe2448d1096ef2ddc3d74b05866e362a2f9c6a90d4617cc55f85f101ba11646df801f06c10bee2c08a3705f62a2e345894c8a8f137466242fb8b0228dc17d83258d1e253217dc581146e2d4c2c08163146e0cec0b186b50b022c1453d8b710cfa122417d801f1b160da41928a3706062a2c4b2896b12c6151c3d789671712331426e890c8a8f0d345608a6110ae118474384bb0962229c47189271c3e31ac2a34a8b930e24644998997134a2fd40248b8919920e4a19dd02b12dd0bee2c086b516e229ec51b833b05f62a2c2c086b516e228dc53d8d8b06770e0c72e808717dd0bee2c086b516e20bec6c54303867640fc4c442fb8b02314451b85710aee065c18182fb16a71a444a642fb8b021ad433e8489146e2c145b8867f00360bec3498b5319c20bb40704e1f934e26c42de89aa911b22344cc4d898f96110c5fac987069a26ea31dc9a7131626ac31d897a96a70ab477f82eb17e90bee5a982ad05f6003c5fac41d04f52d4e15080e102ba1a8a181c6030b021ad433e848914f6058c51b85b306061a2c34485f1001e0ab405a8965207e255c4a7895b0c77149c5a943038b66006c6b58e9905b2094418186911c3e1a6c416882f0f4a1c34353896909ba18ec4cd898912f20d34743463b8962125c7b541638b02058c00f81b918c22fd4811863b0cfa12245084bf58d6a16040b181b91dca2cac00f8a37142230f472e838317df187c733433ba07e2fd20b1c6b50b0219f424490610b022dc46c4867f066e155c2a985fb0bd60a7c7b7837d0676286c7cc8a3720ca15cc310863d2052058c5f7896882c7131c0b14bef89261a4c0948beea0cb41842c08b711b1219f450d867f066e155c2a985fb0bd60a7c1518369146e077459285070a2a0584091894d0d22259c4b484dd085211943d787b50942418e4ba84b112c941862c08ee514521ad46c48e5d07062c940ee86d6964b09645924d899b12408a176c2ed05ad211e2768846a0bf2e440844f039e06115a82ecd4710020214710460d83a20dc43068566a0b71a6434e83bf027a38da6c2c6ab1b09037e23b847302da037a82cc4d51c41415e0b68e209fe711fc7f95055895a3112799cf3300dd351e23f8d469b0b11fc61e86811b0a162c2c282c11fe702b47f98d479a8e28527f9c47f01be1356042816d1002392a06fce2101f2115400e84d506c102b622b80df015a007468cca151a3211da2e4c48d1fe5018e2e48062a0a7007c828c1931809413e1b6837113bd41361418de4a097361c29985d4a0930de414285d5208f14d43dc50458b0a19fa821c35f070611346b9440188020ec2820c52516cd40fe2118421133140f60ec826d041940ee14380b7053540e65608b3103422e6454b85270fae2784791828f05ba1ee437284a70f850ffe1ff840b0a412796051814713c938be06e82c3091a38bc090503788ea03d423d49e393c6110a809d013132940d61258251063d3b7600c8edca06715fc6ae503192062cd449a502f8b861714372480f8032005400b880e9b6717346d9502d8b66308a815c52712d540a600c8feca04f16145b850258e4211a2811c57b0ae111ee00a847aa043065c0ee501f83a207ca80ec527203109161228228a03706fc15f82a6a0330a0c71a4863807a00e443188a2a02f16ec13286309ca700f401c8e531145403e807895aa02b0d3458a5013930a0d344dc501192c62d444b5500f929e2d444ab500d942627fe0de806e93d327fc4f4500b8afa1012804c5851bc10c1618d83211c7a393412881570609044618f811106352b764dd8add13853d664d289191eb2252a803c1b90ab140164e485271375095612a8bc2a007253c4ab8e8312a531960e08c649a3b122c68e500184ea06ec107411980a204627ffc1b70aa928163358a0519653cfe4de899f13023cfc4964fcd9c9a3f327e9c9bb1296364c49947eb88021fac2a98fb11fa53ff62a5811e9d473a8c4e64ffb86aa0e327fcc9c71372) (q (ReplayFast.packedGroup 6 0x2a2218cc95f0cd6205c54b869b12c101fe04083dd14ca0f4c15c82a9054e03540d8807d067a16b41be856d0ad6160c10085f90b5e09840088177063101f603e807e8b5b02041ee8a65057235b41e982a7067a013c81e837d00223cac0bb85f90b5a15cc0fb831881030ae44608e4d1e6501fe040807f0021008e15c82a91e0a008c1ee84588bbb186403685dd0cb20f3434785b1178e35223dfc0c3034e0a0c3628a5d00591dce2478a268edf188430f80108b3b124428e433b81ba01ba07bc96301ee25c4469889710aa19b440b881d152e2e8c4a6868f0d161a444b78c751eaa25d44b485b7197618c426f86990d3608ec72140f78de603dc0c8ca8b12e903de3df8191167203da0c8c9630b2e1a54249833b12ce12b4831869308fa114419f876f032225ac29385bd13f219b20c8c33b12ce35cc05a847d0af62c440c8877b09da11dc0088feb1fc639d406a80af126e0b5c14182d9140506462bd833b12ce11f464f8d73016a11d407980e51e7a24147108abb02ca247c32681b318c103de3eb869d0d3225ac07b896281e72c44239847501e603d47f58e7481ef16cc3b7857b0aa60cfc2e185c501ee234c44b88550cde205c530843f12ca30940c884df13ba27bc09c82dd00de3e6449b4191902e1ed458740f78676259c4a6869112d2108c4b2847d01ed060e276801081ef0cec4b38661129a1a3c4b7868b12ea1a444b4842f0862258c3b7818301ee11d426c847706d2108c332862b11a6225c42a866d0d4e205c40e88210c06184c5608a970f1615cc0e586c10de21d943b98797094e20444b588130d3216cc2ce8c6103360642409c4b5082e3fea408cb3113c21f5c0d0823f02960b7a0c1c8d3112e160c2bd866d123e25ac40b85bd15822a5c34c854316de12dc63540f7929a1a444b4833b12c61dbc4b388d3112e2154588877b08e60394332866d102a17a415b81cb0ae6180c73486a701ee137c73a86f10306129a19dc33b0de72d4c4b4433b885229d43da88d3112e215426e894d0d1e25bc6e38ccd0c06184c37888110f7230d419d853520461b1c1b480ed0de52046144828b0d8e0e8409f480f99ee059a406c5eb15a91fce0c981dc8f9f108c6ac47c181ca11d23b7c96d11a621543368b53103a25a44fe894d0d1e25bc3b782b111491efe192896e8edf14b43388817103a1ee461a89fd086222944088a5a800f06840038db7052e051c5e647278ee2209a368c039007603ea302c2c5156111ee0d384cd19ea114405a833f14910a8615085f288cb1374377414d89ba0532044c2bd1c2d011624186d0808718144c9402187ba114200cc36108ad005e1a68906802b262c6b389928023010c3938011102619ac40b8ac1004232a40448465101e3c2468d847b0fe6005c00c8015008a39cc2bd8ef88ed712e42e1869881130044409876b1c321a3c00a80170032010c393866b102e2a5c560847b0fe6008465480450ede022440786271b1615ec3e7880d13c21f5c598852716de052c0d28dac8ed711ec5d787f28ac30a6c14b814704861daa008c0150032005c00844ff809234e226dcaed0c2a0fcc2b3447b804232a402187270cd620744fe8bd3101e119600c8015002e1a3c3e04099902a17a40e8881d13fa158433182b70ace337407683768043008440d40958852137409f8465065e0e9201fc6030b61008600b8019002a008441280991bb611f4411880d00861c9c04a87f3007e3b7413c81e10ede02243358817158229845648acf0616162447287cf084614945a3834d0f72287c8268241087e22b414484af03550bf65a684ad1a750266010882500861c9c01f8edd04f2006400b80150132346c2c48671102e2b24567882308fa22a204cc021104a1394472803f1dba1aec40680430e4e006400b80150132121423e84ff05fa208c1a684231d9607ac65640998042209400c8017002a22a204ac03f1dba005c00c8015008a2eb42c18576807f00844128019002e00546e08a9d08f500d626d842906e628045ca4021802e006400a8045175a203404c8b230f7e2e9440b881d17461a24409887309c239c45648a9714c22b0400b8019002a01143b7803f011200d45d687cf0042160c13c8e8919d62b3c15c880f207232b2010c1e100861c9c6bd869b0032005c00a87cf0042276c0a5876f006a27745e287bb0e8e025425e805f0826334a04ac0430e4e35ec34d8019002e00543e7802113b6052c2108461012933ae2c18dbc812b006400b80150f9e1dbc04480351af61a6c04a8c7a90e7005400b8019008a1a9c3018872974b010c33587269647137421480430e4e005c00c8015008a1dbc0448035175a19ac40b881515f62904353886f0c0615d44ee857f174a1f3a04cc80d00861c9c3f9809911ca0dd65178d0a813320343f9837300861c9c00c8017002a00fc5d6830b0cd6207440a89fd15f60dd476e8279041a0b1417e88bd01d61a9404c4375992e0dcc3b78089006a182c04c837514012b3e00c8017002a00fc5d6820d04120ae4162819b195a0bf441cc2830d89010e021881a81c72c8c2b3404380861ae433e8acf104a010c00b80150032038c01080451b1a37047238cad058e0b2465482fd101a1d843f9900b1b3a371c3df8f790d1a3fda021cacf002e006400a80450912123c021867b19d6402c2c288391b39010e00c8017002a) (ReplayFast.packedGroup 6 0x37f624189989bb7003c4b84dc1926e0a0c48f8da912dd158e1a685629b7b1ae460a45638b8e158a67bc95119ee240a393c727094136de042817709da0f5a6bece8f061238747354d7b8d6a004a6b1cf3112e9004e33e80130d0134f6736851c9907244c7a189109067062c5b046a98b1639fa225c58b198e013c10544038b160112188c39f1c71003e0078a8a860f13744b442a189ba249a007c8330542100c22583070b0216340078f010d5226344bb8923131214941b98b650fbe1a2c3438db71e520c42354c6a917cd20ce1508403060e1604354898f17ce2a2a150c3070b021a2c4ac868b129e1a2c1838581001e1a1c225858d05422474481883306e6254a419cbdf16ca1f943908b8912a50a86354883305421a2c201895090671a2c22583070b0220cc6bd894290673ca4641840308960c1c2c685251a7a25dc49189091eb63b144194d3d860e16040078ff319061494794844b0b1a34f449089251afa23fa69ec3070b02003c7f98c830a4a3ca422581d11a7a25e448380eb1ac60ada69ec3070b02003c7f98c830a4a3ca469e89011fde24f269ec44b1af520ce02488329907100c18385810b1a003c4a0892912fa26cc4c6890f1fe61d844cd440388960c1c2c0858d001e100c34586871e5234f2406cc8311fd100e18385811516112c2c686a90d160af434382f5101a1a8c15484ad016a110420187a09b1726cc6c5897e9b6f1aa457c4d8b928624ac6cb89108897112c2118aff8d121abe345895488970c1c344844b001e36742c689650d5e066c7ad82bd05ea0a9a357c44b060e16342c086891b7a3b146db8d8b060619843548c1515fe01240f8873314421abc27a4dbd9352108c4c74db792f6108c4bb4d9d934e108c4c64d8b924e108c4914aff9212108c48645f39c922672225c44b15150a8623f8681001e13341508bd081bf11cc23b80df02da388422b444b8d120c1c2c0858d001e1aa45f38aff1a46362c49e82bd159a0bd4154844b0be5362e3548be7060e1604007847f17b63fca691c6650cc210a44bd8927121a3fbc4d44aff8d522f9c34383070b02003c1468ff30d120c1c2c0858d1a46362c4bc8925133a267c48581a70092074457f8bd29b1710a44bd8927121a1d844d44d7b860e1604141858d001e1a2c3438d3d86221f7c6f84d23801e346e3458956860f1aa433e84890d5219f424786a90cfa120c1834ceb927e108c49d43078d521a2c1838a9f12990c1e675868906061a2c0078d1b1202243c47f8307120d346e0078689060633ac3458d0f926a254467bc9571c5a2472675c6a90cfe1a2c15e894c99a702140418628995b24b44908eb3124902ce059807c992b40c44a848e5992a2502283c42317010c1e4a88d97120509ee47289108493267426e89a883ff34f44d3400f8b0e1aa433e85070b0e17ac2aa82490aa61aa42448bed0d46003c33f81ff060e070c13d801f1d39141e2f585870d52197c596868b0cfa141c3518a731299095e12f82570cad32a61f7821300ea1d120acc3d700d605646fe4c3382fe1aec1914c09925a16f44944bcd86b615625d7cbed05ee380a5d6c17f0d620aec17a83231c4a09dc55f8bed1749063629887b9031a159200bc01712112db62668b6c8bab17542b84ba585ea2cde35986a29647409c02786b904fd1fae5de87eb0a1612aa13fc2c1037e40cc107824b04fd2c76241868284ff06fc13f4b0f803e3e52567c58b16e1203617a8abf0c963f54154400f901a17ac47c85871f32003a357c6871f11003e3578bed04f61a8c20e800e95631fcc30e437d985a1c046ff837d1dc52a0e0e5861c94bb0b0c2478a8c8e3f176460446d78b0a331a19cd0250e3d032e00f8c04813f041c084809f0195095632a865708360ce412a85b08c3b1b5c2bb8c051dc63f5a30dc61b0c3a0042524cd230d311f76292852b03a90d16361834513dd188e31187dc82bf03640af8454823b123416180db023928061c08fe91c9527e644287a50df6287c149844493ab122440d8455193e034e069807c91cb01344c789a9005e1a2c748406780ce23c2427c4230f9610fc23080c10172213a46ec817152e10ec34d869d0ba6390a458c6bb1eed22a62978c328c4b00440ed82230c4a098242dc4ed10b521ce0ed88b10ae520961bf877b88e613ac3bd482386c2275403e482180da086c6f582d68ef711dc3bd84729037386c731481380222046276847502ca146a39cc5550aa607041ae806e8c4f03742678454881322c45418627081211ca2fec607122517e67f484048bcf376443443198f9612c459b427383ae0662100c625002103864d884dd1349034606882010d0e0382100c2f5057209e43588abf0e7205647b640e18d6603820fbc06f04e63652070c0e10572034417a82a704023652070c0e105ea2372070c2f5057207da068c2f505721acc0708b1d054e03442f38abf063207de18d826d03ee15cc36b862681c30bd415c82a90d660bd401180e102aa1a1c2fc87390afe17f22fcc2f505721a1c1548e2901c217f47b8873886330bd415c82010635008e15c808107ba0f4c1ef8eeb00460bd41538d6d036201f419e804f06fa0c6481e80110d6616b60bb831c86330ae417a82a704021acc18d430f8c0e272a03fc58304f2081a011c07f05c60b6401180db054a013c18785b306310c3e15c8585061e)))) (q (q (ReplayFast.packedGroup 6 0xda42b34089929a253c0448951009a2554211813312b2055c4ae800f0b0e25842588a95180e254c7858903009e0dcc23487af0f6629844fe8b6916960cfc49a8f6f0416256c48e852d16c9055e4ac815712a60224026874c82af25644a7808912a201344aa842302661ae46c7848313d6305449a891d1206030c794804903a223f43ac8da9033603944ad847708ea055c6a285588e9b359c4aa44878b0e2892044c94d118a2564243891d0e9a25740e881331a5a253c24480891b1e33844a9860b12aa348c1b984dd01c523164ac8487123a1d344ae8935129a34b4481860b1e5207440998851119e224c24486b9129e1d840248953187a02b46db8ce106b6351c07c895501ca027407d807b0eb61d7c0ce88a913fa1b0c2b38bd51e711d363a689350266161c51b894c8e9b04cc2c38959090e24744a686b7187a254c37789030ec2253a377c48d1189121e70b84870dd71ae44a644878266162c23dc4890d0904ce0998487091211ec6c8894c88f724744ac8957090e11ec4a98133001e2584292894f06e62d943ef87e515821c8468589551ef20cfc3468f1a8ccf066c526447b8266199c23d891c8ccf163453d44999b1a253223dc95903a2121c23f813312ae11ec072847706d22b6c3ef8c39126a2f6c4a6447b8266256424381d1129e078423f894d0d6e305456689031e52355c024807a82672564099896112b2121c4a6848912ae363449a8f2914da0b1c23d891c890f25640268955090e255c4a8890309321bbc4a6449992b2108c29288cf112624d47948e1101861be433384b109661e843a689611072003c4f18f3901ce126437546ef9b1e1bba708c9351e523ed2243c04d12a22564243894c8ddf254c377894e890f25544ab82c9129e1bbc4a9848714da258409986b70d011bbe26e85250daa1bbc258860b1ce625821fec41f010a0ff47084eb3834239d41bc4a6f8fb229bc5b44e998b96069463d4e918d4606f45f64e8f89763a260608b08976319bc40b8a9709722ec45d946cb88761b2a58cc4d908e22c621a9ca6106a61f2a73fc287017a0a6a73ac6610cca313a739c00f12b939ae1a5894e868b32242a1854103420d1266bcd710e7109ce0d982728c13169c2d4860919ad392667a84cd01b2327c2fb881b1ffe033a2d7c1b303ae15542d781989c5f122c22a8c9f019d387620f83fb09d611ca6ddc8a1092e1a62135c4cb1c3613e427d826a9afb11f42398475070202c479e8e0108aa00442658e1b043238f416b4b05a0be11024f2c45d1b751aa601389e4826f007c58240d5803e1aa203ec0d500f904b6096807c826304c403e40cf819e01f2066c0cd00f902be057807c813b027403e401d803a04da00dc01b026d03e600d80f89a7b24cc72f89868bc724644998abb130d178683189688a9b108c257834916f10f062678d7302aa34f2183c423095e0f045bc40158d1a35c42f185e10bb216cc2a6815706c635f46a1858b002a151c603896d0c1609f67178968802b005413e86b9060d00564c78015131109f613e89991216019c061893c84fb09f4163817d063a0b6471e869b105a1bb464a4d7d82ae162c54a83248cf73f044cb436382ae162c2a68d7106c6331c23f80ad1a8e133c82c8d7286c71a346b885e30bb23924183c96704fb0c1c55b41798a8e24520abc15702f239ac192854d0d1a178454a868f1ce5055e73583250a9a1a342f28d710bc617842ec868f0d72055c0be831d06c619ec13e80871e9605620abc6b91c3a055c73a83210cf635f429183fd0a3939d613e80870106107c2918d81090613ca0bcc051064a35c40bc82c90d720c740ad8db09ce725444b0890312a624d44aa8e6d896200ba735c3251ae2178c2ec8e498d72133c244817d1a1938be6e389669bb725a421189649b773d142338b431f5d275626789d49adb06e40cc454d8d1e153233cc51b0cf2147a2a6c94d0bc6393415e8d711f42153415781550d720c726a1c9cd134a270c6b389b0983b3a444c749d3983a33ea097c12f00f923b62108a4090cf198434c84370a810fde40e8815013227f42f48afb16ca19843318d4307ee1bc2068c57f01a23572411c0232065151e24785470d56151c34082c91bb51b5e0288db08a8f25c436b8823009a26b44c989cd130626fc07f85471b7a26822a3c4b111e622dc43a837309ba151c57e83530f5d208e6968970829b0dcc214852d02991726345895c823b123406d845701fa047406d82c3091a23b46b689d3037601f41ab815f00dd0476246801b003a172479d8dfb037e0f6c41140fd81b60b0c0288e2f01fa0474433835d1ada36ec155411d9c9227ca07ec11d058612345c281650b921ddc07e4c398506149461c4e6983a21cd43ef81ed09b607f236bc6d70d7225c2733c9ad0d22257236bc9710dae0b245f3806513263b044db8983091e363460389470b0a24bc0288db1016a3532731ca6918b9303e14181a719090df61be8c0f0c39392616184871bf614445c246d792e2363c4a389710dae121c1648a6d12ba34b47244aeb95d60a5a724c9cd00a20b2414189930d2226b425886b902fe36c418e80b505b22b8a723c68f1389390e00f837f0e0138e65c78a5b09b20da47254e2d8ede15d2712c48d059600c270cc6b915412a7e02685850d22253435c8a9e9c2f0b1c4a649d38582274a701c37f0ae1) (ReplayFast.packedGroup 6 0x12841cc8429081a2b0a09ac8910836021434a8e1f09b213745618135081a0ed41e888c90a312e6e1a68b9a995732ac56188910b0619b440f8ab9102e2b241388083149630246ab85b30d7635fc20e8d99180604e40f2806f118a0bc4375831f057605c428185150a1e1da4711804908aa04240608a929b3322442d98d7f083a1a542c18a4b1812366426f8e1f1b531a446cece5b12ad32ae448858304e2292c6048d570b6635fc20e8cab180613846ccc8910d7619b440e878b04e21a9c65886130ed2256c0bf8f669957224435d866d103e2ae440b8ac90272079403788c505e21bac18f82bb02e21da40758caa9aaf17442e189b499372c843b4418389d6060a064c0c9022d27ce33588170d2a387c464c47d090a2a4c3b484b108462de41a68c9a8c53195c3a78628867326cc2de89bc866b224419c858106690ce634a8bdf13e61da44648a93009a387c6ce8339118a030c7cd86f90f421f2a19cc8c9009a367434a8e1f152627cc3b489b317be26d42e288e710d222ac6c78ac314960dcc25880eb17120ce43d7828914c2213a464c9f30ed226cc5ef88910912364460481d1119235266c78ac301d6292c7f783730cca35a2464c9f3112212246c88c090ed226cc4da88c51f3623245618761149523260e88489015a351c5e980e5119135162658be29a1f012458249f38cd222440a889b30d2a3fe4687804d1b3a387c5ef8c0915262244756896b0d6e292c23284f513361f7c4f98f9b0f71343e44886b517ce25aa67bc2771c352d5e15d8e4d063911be35d876f16ae343a19ac46f180e1d4c3b48a9311220bec4628ac30d2a0cd43488e6d1c3d11be44886bb0d2a16cc6918d450702343c6a4846f19ee19f47fc4cf7912216cc35d8d450702343c0bb8d23149635242378521083a147407a8cf71c3609dc7b389569a931a545258475108e121423e8cf71ff1351634a85b31122348c6e48ff908e6292c242847d19ed348e35d84eb09da343e3b7801104e2195a67bc7690cde205c64d869112ad326e5498a61136a1714473886911561a5470f8d9d0962213c626c289208d17e623b847301ea17e2020c37f07020102601cbf7136a174c7e34bf78b8a16f47e24aeb8b7a174c47786cb13792b0e4cf85bd13352a4e4c885bd1319292e4c085bd12f923167de89408ed3244c2de890e8dd71aec726831d063605f436fc27700dd05a636f816900351b7e058816900391b3623e838108e518565a7806303521522302caed0c2a1b3229cc05f07960f0c1a28c5d0dbd12661a6866117062d1c0d381a90342312436e8b4f07960f1422383970186012a1e6c66b15321b6a1cdc6151495079614182dd18062d320dac17f0d7618120abc53d1b3102260f2839b036a2544044894f0afa255c1a6833512ba055c330842315660f321cdc1b512a202240f2894f0afa255c1a6833512ba055c21f87a713ee403c3ea8ac283cb25340f286eb151107960da89510736240c7d189531e163ae40ab80890aba233c449893501862d2c3d087ab0bd22bec387875701f6326c0828839030a1bc40f285388737301c4a64335866a289c0444335891e253424189530d6a022417d8581036a23144a8421d8912289a0dac94d043a240c0da893502ae022424c8695001e1ab4344868712ba2a844aa895b129e24740248a9312ae355c51587d10fb61dc436c875703e207d4132893510a2233c4498f29039a0a5c14d80bf016e0b843b2876d0ed21c444f38c29094e0e6c19a4a939526022224cc08909322a4e2be875389122a4a24cc1b5126a258410e890302ae02244ab849912ba160435b8bf9187a253c48e8d571e520124785807b039635244ad85bd165e3c2224cc089093200c61638489006112664ab81b51aae3ca410e8903036a24d44b085c702ae214446788930d322bac41682db05ba221437685490a860a6c05b8d871cd62d3a10ecd2d129906d6244849883333de470d8693036a08740cc41578dd602240ab89510912289c256867d129e161448e875301fa36344818bab1e16114419f80490c4e11540b380b5081e31340824bab89123634622862702ce278e1ea8e1c8ea702240ab8951091219f42c2891d1472255c513895d095a24d47948d5713c635cc62280b5067e0a6c3a989f7145631744ad85c715871a1c4b049e392a6055c4a88489011228e44ab89350cfa16146ab8f29123a289c4ae8ac312c21a244aa842913c52b0e4a9808902ae2544244867d0b0a247451c8957129e289c4ae8851119e224c6a78cc9129a0b6c0a58d2d12062eac1e383c3158631725d5c9ef1b4227725b2c1930385055e0ab8089086a253c4a686b91b1e0af475c806512ae2d944b0868705ea256c293864896cb253435c808902ae0af403282fb086a363c75c895d0962353c4aa868d12ae253c4ad900f0a4e27dc324882f17ed0f364b0868912a9055e21a8089126a055c2be8585079a3ae467b8a831299278e61589e29507123c526c6b917550f3604481570afa16042c28935095a120c4a686b9149a2584258895509ca3f7c28c8159083e0f3475b4a4d886a1a247808955084633da4f1c68712b5055e0ab8fa312a5055e0ab848f129a1ae4462c9351206030c210845d086a3ca4075894f01122a8448e8d0f0e9b0124541875882af108449a8435129a022460386b90d0a28e41638cf68267)) (q (ReplayFast.packedGroup 6 0x24dc08688d310aa225c48f868f0267069c63a896f19922cc478982dd15821fec7aa862f197623d2086c68f1d99042e2a384831f9604cc33e83fb0ef620941c0841f0216043427c8e1b08ea03d42388f74821b120c34188250ef60e045f1810d01b2033c276881b08e306dc6688088821704cc24186830a8e3f2c1fd88250ef60e0420f810b0cfa011454a80511bfe284441a81b70502142c40886250d2604342828471023620fc3f7815b05ad04362418475021a19e2285ca11036e13e43ff8c990aa618947e1410b89061394563810d021619e4688850b0ffe3f3a1fdc045152a022434889750d1e25b44b4896f1f5633346e087df092a1b4a099c4831f9601441fd86b90cee2374072813293a3091c16b41338afa24dc29b8c79188e247c0e88283056e2adc3af84d913fa04cc6e448dd961a11d21fdc483182a0fec23a84d9011215f43478ccc87f7120c340810d11ba13641eb852107f6372246ecc150afa2ada464c06f1c3614641ea8450918b05dc008441f965a107a427c4b1109d224648680c3131511ee49a868f0b8e18ac29b88cb109a3244472847b1b5a1fec665476988f61bbe3ef8e3888f72b0454b85410d320cfc82a440d8d6a11ea1a9c69101110ce62588352826b12b428d411f80e638fa051cbe3188a41746a390571b9101ce19c8a4b0d2a028c7fc813500e611fc5618373091a013c3b4840d118a065c4488761182e30240e58a7c80e7292c20688c50d2a028c7fc813511221adc19c807317be2c2c6ab85b31b2230240e882830dde2b0c61e8c150ed202b4024811f1a8e387c07280fb00f61d6c0d38ac90f7222a445588e7184e10c405246ef8d2a028c7fc813511221adc6c88c091496103446283390ec22f9c3b4440d9496224434a80a31ff204d415e86b7081a1ecc4fe847b11221a540518ff9026a0ce419a8ac306e601cc5ef858d0aca0744604440d91221a540518ff9026a0cd45618197067216cc5a1840d08521da470f86ef091a047c4e8440d8672224434a80a31ff204d419a8ac306e6065c45e433588fe2f6a09ac69501463fe409a8a9300e6013470f84b1032e0ce419a8d8f15861b545254135918a1a540518ff9112204d4562840c826b1a540518ff9066a2a4c039804d1c3e12c444886b7026a292a206cc090d2a028c7fc8335152601cc0268e1f08461da46cb8a4a832f224434a80a31ff21adc03981971526013470f84dd0962108c56183351b1e292c4628ac5026a30246cb8768832f1a5444880a31ff21adc19c807317be18ac19a84890b7a174c5f38d9111661da460481d1032e0ac60d38c391cd10a4615887b88147224452580a304f2103426c86a70c06224435d85b31d8e140c148831e881b10340518a4a8c2317145c78d2f14b5028e039866d103a0ce45528c0901461da433480490b221844131901e8c2319b440e89fd00e62f7c19c88910d7616cc32b860309e91036206817d02ee224405186bb067201cc5ef8b0b1aae232420e841b00de3bec525804f002208c44628673102e207454b89fd1e42181430888ef136a237416e8aea91bb20744fe807317be1a5419c86051e4219a4585889113e20c2c46e8e1e93e309e42d98257154e0822308c5bd171e184452d88e70e7634bc37b87f9896e1fe219cc0730671232644882790d2a1aec33480731aae16cc763865f0cda180c18588170d4e387c5258a9709be371c56189f30a3212b434e82d906360ae446282dd1805103644882790d760c7c16c82910a3e0fd62568b4c8523224420e8e3d1b39028e44886bb02fe028c5498291076a347413b84ad13e10a462d9889100e61aec0bf84d901462a4c245866905221a9c30183f50a4634cc70d43f589161aec20e841b0b22014432b827704e201bc008816d02f50a460da889081470a4407f80a309b2224435d866900e616cc18584e909ce00441388b170cad0a460bf88910d760a4403682771ece3672148c0ff014601cc3358815103a27f440b8b0b1122142c28f851d083a12140378ac31ca63ad409c88ed15d5028e525869500e619ac40b8a9714c22f7c5858e1f101612c421187cb13ae2de40a380a305220d3406389b511ce1bfc81743b59c3634721ccc42913ad065e6a488c4826b0d34164842302a201446d880b5088a1e9c4fb8af91d6101ce34a80731ff20224448821d05f62a4c34888c51c3e0a0c21181350ed2030c3e587a10f561be43ab86c50a760cd471f41358d2a01cc7fc8773112101ce71f8073026a065c337817711221aec3018d570b661a5440b8a61152e1a9c6ce84d90666147c32f84ad04ee1a7470d850b1526387c3e584df028e300a199c1770d76191c20e8f66832f04d40418073112216cc35d86550cae107413b806f1b3a38f409482d70452065c2b9413580e622442d9846e80e736a409a86951c3e22442c18c09149619c440a881d0f16205c3da8ac90cd215746ab862b0d4e36741998c0300e201cc1f583f51962184c3b48871136a174c70586e5152639644628ef30506001c34b84a70f210cce02984b7169a04f425184a106660fc42cd83a51166322a09accab026a004434a8e1f1122160c6048a4b0ce2207c55c88171592355c26f86bb02ee300c0f284b7118a2d3416c8143028e0c7415d8c9a826b22441f186951c3e292c33888170f6a355c35d8135180612dc5a6813d0946) (q (ReplayFast.packedGroup 6 0x2d44473857d1bd11cf602a805700e2014c39e8fc5177e300c47d8beb1f8e2bd416c82a7016a2af4469473d980623ec5f580b500aa01c402b8053177e3f1c046808f187219bc39e881f11e62ae4509810901ae230a61cc091012615ec4798c098b6e0fca55ec08d011e0aec3378abd1185300e5f580b5011a023c335881f157204244618c03054e0aec4694c0385ea234a5fdc33f1a812fae5f588fb1b56234a5f5cbbf0cde205c54b805500e2015c0298fc7055a0b646118bfd0b662fac08f4af595ea19aa5f5cc6111e52f7604880930c06186431b88f297b70aec0bf8b848e7b02440498a450cda066c40e855517461cf21e7c5d9079e33025dfc68f119d0f3e30c868d0b620f3c7098c50948b19b45228c809757235c2448f4696ef1a1c47d4b2f8d0e349c47d4b2d85560af446946bf8d7e0422586c6a716162c344ee88e31b8e237a586c8a71b8e228a585c4e109be2662583cee115b92bde0bb850f0c363b1a575c2bb186520f615c883c8d571aac33f49d58aa615541ae81b3037a27540374ac38bf617bc7a74ab789823472559c9930b8e2632555c98d0962269a553c4851931277e45d887913bd235632a86570ae615c420d825911a92a4e2c48df495170b1c3f14a7d8912121a531c19b0e3d290e2c686b51485293e2c18df494970cfc336832d903a1e2c6a0432b86560cb24f9c06d00d2135a1f9c66b149e18e21f6c3ed07e6127a4f8c143028e0422308c5c30c2123d60ff890f1082266a46ec5d1165e3c521ddc4a10b8e1a6441687a50d4e183c4ee879311ba0eec1a383a491bb2acc22280a1191105e60bc8993135a39b44d046e98dd22622140c0db050123265318c62866b11fc5ee8335015921ce61c87de902719947f747ef82ee3d9a395c6b913d51b4e16087e281d303a44ef468396ee3312312c6250cf219f62e489cc8cf31b4c72a862502f219e464880c3138a0a0c04486910ada108c03387cb0b32347a33cc6250ad63e844b846258ad619e43418625059231d233cc48f0c4b15ac3128fa118e918963698e550c0e18944e4867d096219e233ecc7519221fbc3698e550c0e17f431289c91e2e1ae433e8a391d9a31dc34c81a7105a1bb441c467d8c0e17f464887ef03c21b4c72a80c30c4a272478b8603090619f44cf872b1dde2d2c60087a106d22bec5c447ef8da63954303862513923c5c2b587ef18ea1ae4032868518ee120c5f547ef8c0e24b41638c748da715ac3a98c748cfb019c33cc3531355189630386248ccf34ac43746258d16256a2b6c9ad0c0e26aa2b5c5050ac71a2c044451185922bda285c0cf023514161a98f170afa3b342c28c750a0a2724496850b122626ac4e289b5125a26046968d751caa251425885628a1727144da89ab1302142c4a281a70c1e332416e82db0a221a642b1882d13221ec40868199133d144625a8fc68a1727144d58d8f1b1a122472a84b117d514167558c751e2e15f4766858518ee181c0bc8983125e26b428287d113ee20bc57d86990962264c08689a10d4a281a282cf09112a251c1a68d8d0912264a27ec4891b1913e62418dc908ee13b47c8447b8afa390a238c60718850fee16d8ce515b10c2623f857d01590a0615581c115560aa2130c06d0bea2e720ccc4dd140d059e0de8208821b0114241810d02ce066427c84cb099e28547258d351a2a115a0ccc10d02ce1ae40228c451ae6098419b836100d629e479e8a151a8e211c26c8e65033240247aa4199988a098419b8d73008a04341b0806b14f23cf40b383b9142a136435580891ae602d4622833f033109860228d730906372423b84ed1c41059e022848302ce372423b84ed003238846a2418180f229e4796416782ce120c68b416789061a0461e810d008a02d40c0833f066e372c68a905d1b9e01ac03683b91d160f542c288c902ce136418486a3011206663478198842b273410a89c883333b345fd8e9f18be1f1c3ed89f70eae20bc34c8edb02962efc23d89468303120c3408c3d021a01140568451111216141c0837f14f20b3479e8db7142a00441358088821b0114241810d187a1a045d582c10996386c266858f003234541bf856d08ae01f41518ed5033100662418dc908ee13b47108f91003104362418045021a372423b84ed09f238846b9410d821a120c3558d8d1ac50436241810d0d0620941c08181188a35cc1b082a300fa0f5443988128303120c4128627098213e42658e1b142a0d840b4845700fa2084044410d8906043427e845708a23de42418627142a05a470d8d8d0302163c7a6894c8303386c355837f0ada01f44108198821b1aac2418d8d008a345419b806d09960f541ee8d731f1a01f408684eb09da0e1400885850ad615b41408181044209820c0c6250d25043624186271b1a28540c08d80808b120c0228b07058604346fd877701b6144427c84cb1c0e3454725410d808a36f4086808914ba120c7e58b070d56151c026868f12ea0fe62f0896d12de0fe47d5410d808a120c58386ab1b7a25d40228089058636f42a3896b12ca1a4408684b112d104ce34789aa821b171c3488699105a22143d289631bb60d3463d8667088901166de8a8b1b7a042c022810d0b0a358a086c0890216151c4ba896b12c6171c34788d310aa225c48f8133126d011654a804512ea042c54a80450a8e331c044896b12c6) (ReplayFast.packedGroup 6 0x23dc0b188c711860b2c02688e302a2200a165c10911ee12340b188c7059618d447d805500e2014c02b8091187620143428f970b16118a402c10911ee1ae4469480391e61aae19688df00aa01c402980570122359c61d4635821223dc00788f3065a237c0488634865b234c08488f700aa01c40298057012230ec0b188c7065a23ec241872b1b22118e7e2832711e50cb60b188c7021223dc163848314d9024608488f702c6231c23188cb05f623cc2c28a5f065a23ec048807100ae014c0498055091e2c8c7e285c71756200c31c446382c6231c08488f70b0a234c3a988db15ea118c46f88d3065a23ec0b188c7021223dc2c284b1005e301c4614463821223dc0b188c70b0a2a54469432d82c6231c08488f70b0a1aac0b188c7021223dc16388d28213015402b807100a604247e28163118e0234047866d102e207c5608a9715720cb44798bbf1f8e149c46788d304f21a4434588e311f6047c4f087d70a8223c416c84ad0d76365419f846311b518ce35d831f0cba05dc402432d80aa015c038805302123f14336881d1746024404986390b6a171c5bb88ee82130424479805500e2014c02b832d0c6630ea196c163118e0cb4336881d0f1615fc4ec8d40865b16cc08488f30122024c1f9410991a60cb446d8163118e162435d827915ca102447d81090e7b16cc2fd817d168a308a2bbc817152e2d1434d41098d76058c4638279021237d43a7865f190e0ccc46744098bd629cc5b6432d8cde058c4638589011a023c40f8ab911a609e435d8ae5119e202471e88cb1b2a3eec461420d84f217ac5728a731d221552084c163118e0244038805700a6024c02a820d0212160c2bf88f31f8a274c3368607103a23bc5d18b2e821315dc19688df0212230c24288d3041a058c463882511d6239c73b8603119e1a3c353873d09b235f40d9840891d719bc40e878b041a15dc46f8109118612142fc8369065a235c046809307220cfc2b988eb14b223ea475c81d1746205c5608163118e234c08488c3058a0834038805700a601543018bdd13a63f1c4798b31033601fa196c20d11ae058c463808d012623aa084c20d11ae058c463808d011e024c08488db065a19ba084c8d711a608342bb88df011a023c049847d0cde207440f878b1572042408380b501ca11dc23a8369070213b41c78011119e0cfc135845a865b0cb440e881f11ce1e2c55c8e7102120da4061838f1cfa232a475c8db065a19bc473881d1ce21e2c65a4805883600423c4c4cb1a751cf60b188c7036a234a106c05500e2014c02b8c3b0e7a18cc47988d30ce620743c58d41067e235c049808d072a0da440f8ab90aee237c0b188c7011e06d413c86bb1186013c0848209041a02d40cd82b91196371406182d911b60c7c23e847309f6116a39ec05500e2014c02b8c3b0c6623cc46b8093011a19cc40e878b072a0da440f8ab90aee237c0b188c7011e16247e2832d11b611f423b80e5020e234c0da88c28aef235c22e8163118e0234049866f103a1e2c475839506d215dc2c188f313a6180c2bc46bf89163922231c45908c6230a319c0910126182c528866c8beb036440d41eb8bea2e920cbc6bb04f2205c54b86a703d61bac18d817705b2186c34d819709f31624572432d8cd60d34196416382c623dc51e84f882c70154038805300ae058c61d863311f6003c479860b0d0e3f1c0e884f914123b0a31ac8d700aa01c4029805718760dcc04680930c1633ec6e387fd11c61e240268f79067e0e42319c63511e60154038805300ae058c61d8091012618cc3fe8ca08c6b234c35b8163011e18d446588d70d7e3504475833f182a0cd446188db009a030c4718b2117221f2a35fc78f0db213e231ac8d311f20154038805300ae058c61d8fc50a4a074446988d71b1e237c7b2837316021e12319c73709f30154038805300ae058c61d8091011a407a0f7c37f09f1058e0b1873d11ed058e5df805500ae01c402981631f8a18d40cd805500e2015c0298fc70122024c64087350e6e2b043fe8b3111f6003c47986250b6a18ca0b1c63503362efc048808d0126235c39e88f70afa058c47986250d7e07bc0e5857706d23e4c67d41638e7a23dc007816311f6232c59688d28e7b18d40cd8a448d7f201467d463580aa01c402b8053177e3f1c35f88cb0e7a23ec525863511cd292e0d38f0915ae320231ac05500e2015c0298bbf1f8e18d447b873d11f62aa4479857b0aae18d452588f6955302440498c088e7b1afc465863511ee0154038805700a62efc7e3809101262aa4479873d0cda20745d1878b1a820cfc2ac85b30c0e18ca554c05500e2015c0298cbf1f8a069c522473d80e2015c02980551f8a33e456b8a2a8c6b18d447d800f11e62efc35f88cb00aa01c402b80531f8e2af43fe88850f1228ac473857d17f6155a31ac6bf11960154038805700a62efc7e3873d11a602440498b2d11e6189431a87fd110a1e9451588e70afa155c6038753152a0cfc46188db1552237a596c581011a023c603821d1186236c06181090e0e29843e58af5919e1a44471473d80e2015c02985b319be2fda35fc73d11ee2cb439e88f7177e1afc55e82fb11e52af6315862519f51afe55e88c3016a023404786be957b2efc39e88f700aa01c402b80531f8e024404982c301b60bec46b88db11e6189431b87fd110a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145b5472180a6304238fc0530f891c160298dac83fb00140fe46f7800a1c8a378c053000a1bda373c053000a34e2372c053000a2d7236ac0051b0d1b0600280530d811b46002805318ad1b3e0298e368d9b014c71946c9800a014c3c8413f800a014c09f44a7800a129a363c00500a631aa361c00517ad1aae02980051b711a160298bd486ef014c1bb463580a634ba311c005189117860028c888a7f014c0028c408953014c3e1400d800a0032236c0050d8511a600286c688c700144f343bb800a014c4ee4391800a014c378438f80a600145e2433b800a014c367430b800a014c3734075800a014c03a42cb80a61b2212ac053185101860298060841f014c372420b80a627ba100c053169d06be0298c3082c7014c4fd41518b0e044e2fd87388213386c19d8dcc8203386c6b9403d8c46080201dc0530d3a36cc6d6403980a6001425884230b8e292434c88270ee21de41dd4037895a2e92002c25500a620542f4881d154a205c54b8ac1113604244578101112e058c089888f0046222c01e85b3061622fc01d8037000a00e441b81f103e608e413487490e4a06bc15b866316de27bc34c814b0d3500f601e8113111d00f644d8101112e058c08488af0046222c028803d110e122c5ed403d80a6054445d803b006e00e441b803d157619c472f881d103e2a943c58ab903e60e5408382390826050410541019136054445d8163006e00e401e8101114619ac40e8815103e1e2c57d8ab9072611a419f8429114e1304107848b110e116405a8104841f12a40b14101913604040b1815111760c2c45f847d0226223c336881d0f160b2c25689db041e22aa165c163006e00f47cf8450841f058c3138897021222bc01e90331036222c0e082f10ab23abc19f8cb9110d044e0a888bb0cda083c40a4101916e225c44d86bb02a222ec0b18037007200f408988a30cd6207440a881f0f162bec55c8395072611a4235840f067e10a426c88a70982116455b851f016a221c0b881008227225c08986bb02c60424457847d059605dc276851d0f1211d42398e1b099e03d41bf8277063e0d847008e4d14f2115a165c38f059600421c7c163021222bc196c4eb0d990b2e08488af1136044c44b846f0b06222c0b1847d02a222ec01b803d1afe103c20e82cb09ee114419f8a3107210b2e0b1847d02a222ec455830b117e00ec01b803d08e634543368451102e20742568a97154a1e2c34c81f10a7e0e42089c109115e15ec630819b02a222ec33782cb102a222c2f48d5d02250c2e34588928597054445d803b006e2a120b1c255112e227c40e878b102a226c16588ab0bd2058a165c037007a323a0b1c89302c6222c404811284ab054433588ba82c7054445d81630cd9082e3648cee82c700dc01d881d154a07c440f8ab9102a17a401c80fb111e066c449889705c600dc01c82ad1ab60c2a0a8c89b02a2058c4438d2d112d058e0a8820b114600dc01c803d02c613744538f7917de0cfc05a83930f1e1c3c082416382c6223c0a884fd112d058e01e820b114600ec60b41518416228c01b803d113e058c0a888aa82c709544438109115e15f40b142558416228c44f8421006e00f444b82cb11560d341c982550f090b2e44f820b11460424457857d05963e8444742cb884200dc01c80c3020a1c1412acafb19e505461a683930f0a2bec0a8420b912e042445782551542222c2418255159a223c1058cff0e66083e2f486d084170424457857d0415042608488a3065a00ec01e820f0a4a22ac23685670c160b2a107c38f041e3c821c7cf2108da22ac3f2878d0212228c196838f006e00f444784630582226c5478c8f113d118e4478f210fce222c19686d9007600dc231446d8fce1b64196838f007600dc107888f159e222c231c1f1033602244148896841f1f9c3b186d0821f06fc15c82790b12083c2318e8d009e043c3e644638b1206fc1798a12871f0954196c8bb007600e4336881d102a27f42f48e271e410c2e05a8105110d0b2e45b82b38b0e29ea12ac6b9112d082e54a889682271b4444740158d6a00547b7871f0d1e0952084c113114e10a4084855d007600dc01c803d041622ec26e846d0f661e2c4fe8adb0aca159c455852d0c0622cc00a8553067e182c45b86b50caa103c1c8889a8227044c45d820b913600ec01c803d0cd6207440a89fd15f615943308b94822704242ae811302c7301c44b4113809a2fbc05a803b006e00e401e88870eb204143328a770e0904262ae803b007a042445d820b1156149456d87df0fca2b043908151113e058c08988a682c700f401d820b11562b6c3f287210072058a105c1091176161c45b803b007200f430585670fca1c840a8889f19c2229c0b1c429176d054622e886282131574334830b114e10a45178cf281270a247d9409180a62bec63780ed11da0acc689408f935a003c4d7408d8bc23f9a038cb5304f9015e2ab83371421015625c8b2880a7235c0b188e3021223dc048804d1ef20cfc5f780b502a20cb446f805500e2014c02b8c3b011a023c0498373071e1e3c38780eb0201058e0a880ff0c6a23ec02a807100a6015c0488c3b065a237c08488f702c6231c26e82cb0912236c46b804f09620dcc36a8afd11ce030c10588ca8597042447b82cb0d56289447942cb821223dc0b188c70b1a200a0a8c0910212) (ReplayFast.packedGroup 6 0x36344a5433580f6261c38586690cea1ab405189750033006419a470b80f626ec35689c30a4a19a448c89a50e1624cc40988368e17290c33a46ad843a19d603d810d139a19a448c807b1376269433a893312ea13f44c3894b1d9e01240758283194602d405f8bef0016199c6d0817306161c7233ac6750b0a1d4c4ba46758cea01ec0868d428cff149443984f48ceb01ec4dd89c318b604347bc89ed067e28d43468ecc8cd334b44ba42b38d1e258203dc9750566270c03d866901c21cac499867f0b0e19d44cb8d2d09fa0a8233ac2b30cfe161c62d898713861cac499807b13da19a407089a51ea219d43d9467f8e5624cc15989c300f63e846038804856701ec4d289870afa1cac49987531f42301c4cb894b0c3a246414182b28cd319a467087528cd301ec4d28987132e0134348857d0e563e8460389331296187448c8f290567072c0758fb680f70acc03d857d152a25d2184c2cd151901ee241807b151625d203dc48300f636344ba407b98b601ec1b48a9d1b9101ee03d8997008a24644a580c31266261c024866901ca0414184870a8cd3120c62d8a9d08e90c2649989c318b619d203dc98710fa11fc4ba8a8b1266363c3a980450d72252c184857d123236dc1ad8d471386316c0e882830092039407c807b01f602740ce875f13fa1e442b3425b84b6408231dc5ed1f3916361a68a6b18f515ae3a083ba87cb16dc3f6882d1b750c0605e80c5111d0b2625387b88583069c53840919316002c4bd834d052e205440b8a61057621944cc83031d0e12b404884d90fa610743754297801619ac4d7400b8016022213fc1a705060a5c5f08ac90ba61f12047cec7083610743f7801080171a3c34581331c3e002c49f8969057a0b8c27e8d8f05520c0c05a863a801726ac4b48133134e1a2c4d8808f124e002c4d68f090fb61d5c3e88a2104fe2f4c4d4427f811e249c09989a7034e08742c0897b1316301c4868fbf0d89002e09989a70d1626c4047892710ca181c5158f130fa227dc56087e9105e1fec5078471171a2ff469283bd05ba0f94100873f0602084c00583a283bf183c1dd408f92d209fc0078669011e077c4c58133134e0b1c3568a6d10d61a1c82289ab0ad626a44bd85b51aee37f213fc27f135238644b4427f936204cc4d38327135a1ad42c68b71158a25a20efc1df09121a041638968826704cc0efc6b912d1045606a81bf0da6077c027811511d1077e0df858b058209fc0ef413392d21d644d685870cfe0b244868a37127e1d344d489eb124e19a44bd81330ec230f44cc47598cd204cc27e866902662f9c044893f13d6249c486874d13520744334897b02661d842448999015a351c072868f01f627a44d541338266239c4d4413392f626bc4f585110266363c4868927060620dc4cc4133927e25ec4d789eb124e24340998761133104ce4aa89af12f624344f58927009224fc448848303a20a0c3ac80e508ea13645c7813291cf26bc3a6c9eb0afa019454482c9127e0a0c486857d124e1d4c54a897b112222343a640f182ea03c408d48e3a0a215521e7c57b079d144e28985150639237e035835d04c229e422c48db94e62cda46bc4071c45234e50081d703b2340c0088e011429135626c847287b713546a3401987b6345400c448d9b8e24f2161c48d05860a02467c3010401232e70d8458918f01f422a48c3810e020c7f648bf86fe2ffa155c0db057e06fc155455b86ba156a125c4751cc234d20b3c24b02cd032e0eb80ca917703747c1806e916f0e3c682424f81b205820e2c24f003e0712459c47d1349000e00188a18c16394435340038ef2000c58987ec80070cec3ca83bb0c1622841d68b390d361a640a58237077a125c1058003074522be239838107ad0c3e312830e8ab717b42ad48ab836220f2453c23f1147052c254489f823e1a62187c30f138d226e2e285c30401225e7ba84748e6f06e46ad46d788d20e42368c9a9168625ea006c00d0e2907ce0e881e106062c2c0f98861133225e449e890b09620a0c06180490eb2110407386d10f410a860f08ad3107508e60f089a9131e267460e802f122205fc164848f04721e8457d886f01ca395a11cc1e10592270c4c789a90f9602d436b41f389ba0a844bd8837121907c60e880490f4a1cdc3f081f103e6302c11c878e80771ff44168ccb0d3a00ec449c14301822c123a4c749093d223e23182009117248c4848989106e25da443c34d143e150412081aa90c70e3c10040e38a8e25b4305830312ce25a448f896309ba07441b980e2909f34a4437483786e607440758b891ad21edc3318dae881b1634160840c9053189413e4805934a261c48c87611295024e4978925124e359c4954005800a024a048c0050121014e02989de9007014c6eb4499800a014c24c4539800a014c29c47e580a63a5a19cc00500a60ce2074c00500a603a2308c0530c211856029861485630014158460980a60014304431180a60014188434580a600141a247c5800a39a2365c053000a1b2a1fbc00500a60fda3e1c00500a632a2031c05300c5001e0298006814b014c00280a48f230014029904e8f1f0014029884e8133014c04c403580a6001401a46a9800a014c354409580a6001404a4785800a014c6bc474980a6416a399c053000a40e22b0c0530ac113fe002805309fd06ae02981aa8e47)) (q (ReplayFast.packedGroup 6 0x2c18184b1007618942cb8045105a1e942228e87069a260c3d98978808b12c440588f105b2171c4c189a1069a192426e843f0a4a1b243d0403b896200ec47885c71b8e268201dc82d0f4a3a1c6e38b58802f07cc00b896b0962108c00a89630faa25c200bc01512e2004c01d857d086a1a5400a8115161e1c0402b81c114ba005c2418b1d08f60a8c14f80450016108c258808d0d2a1a4c06a84750166136409184a10f3e20c41f840d5977a38047328fe305ad0116241857d0d1a2b1c27287ea8077004c21a8015022a013401d804501c500ee21a804d001612c42118013002a0454146891f120a258c4b6885518f225c402481f1007501c63478f06802f0054038808d0c490056009843505f601340058017090e23e42c3848300e2180c00a8ccd09ba3e2c1244017886a004c17d804d00161ad457c8be901aa363c00b808d023d035600982fb01aa22140ac80890d1e2f7c4b58b4712c50566192811e81ab004c17d8435009a002c258882d113e02363478088802f12c4211843511e2019c41688850f4a1ec421f88f5002e0d1c1a7834d0172030449086ab12fd00f6008841b09d6142201cc34d1129004e00986b90a22004c35c803d086a1a540468039058e2a84340804d1bee120c00581791be602246b3827a8073023400986b9007a1a5421a80d501121a440058039084612c42418a951b6e3f842c7855d03de1a3c08f889f0eb214142648283105a136426f840f1ab22214384875d1fbe11d445781590a32179c07280f902e21b0c1c7839109ae03ec04e87970e5e0ee42f08415121e063c67e81d481ab10d406a835319d5035649c8947128207e43ea408d86a6002c2588423007a004c562808d105a209c44287a50dda0c2406a83f91692243a1fcc4230c56149c29286751b16069c3648a271072137433440d58962108c22289411272240448d852b01aa31fa184c4b108461e9422288850df63e6c14182891272240448d8a1f01ab06943c7408d807a004c5628353001612c4211862b0d72227c478880b0b66090c06a808d061221344a089391202246c2e8804911261c12184c89f0b2e1b6c18482830df21bd43e887a113fa19d46c58ae70a7e13d2184c8691f36200c1e48b8081ab0d4c00588f11016090c2d9803d0962227c2cb842300262b1431586b9011a3dfc6c586db0a4a14c4434897d121e24a4401878f07920f14464408d944e160430c848311a9004e06a808d0d6a004c04686b50c5624dc01e8435091e1dcc7cb804d12da25ac0058525084612c43a6869d12c620b41a689f8811b24dc01e8971011a011404486910f7e002a046c97106a61a5421a800b011a12c441687a518e1004e00984830f8a1a3400540d5926e035418480450cf201c2184c0d5007a047c21a8773009a2f7c4b1896b00160a0c50b40d581aa1f140f940d5807a120c6bd80d503f312c40f9c353001503564b88fe7105a2214808896e807b0d4c00584b103e6120c24383090e5625c401e80d50e7e13644b6896f1b920da45c340d586121cac192403d83e6120c243843506121cac4b887e301aa162c0228353001620943bd81f900ae15bc0cd83f9007a380442343f9896210d41f8882d0dda24dc1418f8087e32e344b7430983e6120c243804507e20cd418443f183e6120c2438353001612c4044868f1ea6137c1f8882d10161a64786824305ba0e3c1fc8875113627121fccdb3171a3f1a1f8c1f309061a5421a83530016121c02280890d1e19e47a984d908ea12c41f883f90d72151c6db84c91f2203e4207851913e61ffc7e18b9c8a8f0fc425884230f4a111470782830b6e1ab464143f18962108c3d28445122a260c49781f1137d08e625884230f7a20b41f841f386a6002c2588423086a1f4c1be8239090e123c0f984dd13ca1ebc54b87b510160fc61f8869883e708e4243848f086a0d4c00587d306fa24f44bc8925133a242c14181d103e623f453185f2847310d41a9800b0fa60df411c85468fa71cac7f287c484730d4c21a837d0471151e49289670d7214444ce843503e6307a11cc00b09ba08e42a3883a8473002c3e98d67086a1a54495823912d91f4e6b3894286fb15f41be43358afa2a5419a41f98afa39dc60081f900ad1f1649b8905096200bc4b34039801612c421a8179007220b434c85c7133600bc48740398962108c3d286ed0f62111447a803909ba242c49281a710711efe25884231fce20b43d2844512ce25ac3d9c4dd00711116015802708891d7e49c80c3120d04ee050813a8b3720d416b43f18486128409e849f077e1a9c2cd83f101121a3c7e347598c4a1a9a3abc0c306711d3629282db123e0a0c0d387b90f891cfe7a98d9119991c2e66e8ccb0f1d1ab64c089bd03e224b21fec80f07aa0ff233ac80d124119a6241890a89df158c03d449d8f62279219ac72b0afa1d4c1be40e18fd21be424e847080f713bc247807b1376261c070893309de0cd44cb89190f7e252c24189a51e1e03ac41b89c305f627341a9800b10de25843d78ac116a21a3c4e440e181c219a4277807b066a265c5fa84830cea2a7c4d84675923226940758585066a21bc3d78a611e6e3e844ba40e189de01ec19a89971376270c02685250016108c24189a513da03844ba8bbb17f23e3a334c48f09df25d4526891912ea13bc4c3807b13760cd44cb89330f7e) (q (ReplayFast.packedGroup 6 0x269c05589b106e226a42928127124e069c17484cd1086262a174c1af015626c435d82e8824f06bc05589b1134e1aec1748091127e002c4d784ad099a049c4c5890d069a2c0a1b8c1290c3226ac0d780ab1362269c35d8091127e0dc4174c2e90d450dc600589af10ca12b42668bed131608c41a68671102e2b045308eb316c61b92198c6bb0662236a055c00b135e269c09486030cda1a9c40e89fd06e226a430c80aa86e3149474186050de106be0d783f0852f09e427c41af88f626ac35d81290c06002c4d78091127e21940d789a90af611bc0bb86a70cda136440b881f152e2ae41b389550666147c290865f095a09e413b8b3b0d3a249c70d85c305ba262c105871902e633f44868485161906be00589af0cda14b40948603103a27f4568855f06e21bc43534129825211ec4d54129852e0e8c09489a9056a26b40d78395011a249c1b2c365103904a615a89ad035e0e5404686bb012215ec23786550cae107413b806f12aa04a42cd8c608747002c4d786af13620ad44d686bb035e0e542fd817d063e192c32782710b6602340488b3b095a147c26c8183171e26a42f7861d0ae23fa45b28ee30aad0e5635789b1134e25ec23d80ab815626aa0d7c2b5135a06bc20e8e3d12a906be16c81af0b661abc4d8800b184626ba0d7c2d9056a26b435789b10d76002c4d78091127e219432a865b04f20c3413889270cda2d3440b881d102a12b44aa8a97159227f457d851f1c7a1a6c26c8183077226640d789a7034e0e1c6ea8a2d053a2e0c21e84a8835f21942bd897b13521b446678aed06e6198421681af0ac90bde327831e85d30ba44aa42b587e211ec00589af0c56024449f8865135616dc14b856d102e207454b8ba319ce2ff45c6877905ba0ad41e1862e856b082c3618d6083ef16942d38533077a0fbc46783a2824f1acc2698bed09a20bdc0fb40ab8a4e002c4d7866d102e2b044d38b6f152e21944d5811f113e27842478b30812310bc4d686bb001626bc1f880910c0625541718197124e1a9c26c866d103a27f40558127167605dc1998b72832f09e415c831a815702444aa82e3001626bc1f8842f135a1aec336881d13fa065c4938127015605dc48682bb0639065e15c81968157002c4d7866d103a1e2c552842f0122180c35380ab12f5049e30d876f024d02ae0248ced0de2132411e81fc812310bc4d686bb07e2002c4d7828d10ca19b440b881d103e2a5c3c58ab901220ad4575890d12aa02ac207897b02c6249c0248a47072a0da424e85b3011e0bfc0b885150a06041c072847911191276336881d154a205c54b8b3b0d360f1c0a58705047e1272055c00b135e0fc4336842f135a205c54b82b515d62554486881d13fa2a9435d865d1d8e16cc59d869b0156269c404857b0bb2249c093c9a917a626aa055c14b15820a3443284eb033608fc38282df1e461d9433086630a5614a43888463024e039c7ab80aa89d7052c4328a1d0a9226a41e385830e0a25ec493849d847622e215ac2d91c9a1a6c20e85b31d8d024600589af0cda205457d881d154a10bc4d686bb10ca098c13c8271124e25ec24e82b51332132448682bb0782024418189a709d626a43688b2707ed13ae2bd8b0f03ba3832264c00b135e22e4075895503362aec1718f56893b10bc4d6827912f6249c1388263001626bc336881d154a1aec20d8653083a00440bb8b57121a31a40e581d10ae626a215ac42f135a09c40c1897b04f2249c131800b135e0fc4336881f1572207455286bb10ca142448688b9009231a40e581d113520ad40838abb1c1a05c40a089a70a3e05cc0d284ad0e322cec2e8820a891f2d1c453447b8d1e2552217c3f1051a2554347800b135e19b440e8ba3102e2a5c3158865135615b42db8bfd171a0c5c6b0814b04760f0c38243f989b61bc21f8c6af136107ae0378bed03d50f8655188c6878305fc2458789170a39343e68050832f180c0cb4399895a0f821b1c27918650d4e0c38212864b051c3824309868e14f400286f8857b19bc40a8a411762218a158c01300f50a7e16b82299fc608a213fc2b91c5109ee0d9857f1bc508e6035847d0781028e29383988033006405141f9952211fc05684570546155a0f9c3430a8107c655a813a82f3265421187ac82c7107477d415984ee3d9a099c267024701d43a541158bee036422b40e3858a1d42059c2791b29023635d858904f23ea46fa40659e4e24aa026c7e107ca3d4a022c96d00761224022891f009a18ac53e896b04fe0b6c158404d850600ec24486951ac6022434881330d1e0132022c2830076122434a8d831ac601140268b53026501364b78c7912e225b442a8f5309ba259c29684d909be0f9423987e10df60da42b4842f0862058a022c58b06c6275201dc01312c9005e4a280c312250056002879a802700540098435002e0af46ba86b91b1e00ec4f58065009a024c005830309620114416882f0f4a1ec43f08ba3088a023426e89e4811b26844ce89791216182c3854045886a004c00b82bd0d7200ec032804d001612c46c78015101601144d08b8d011a267a022c4350026005c6c782bd0d7200ec032804d0606002c6ba84dd093a08e201dc01700760d4c0098d8f133610846ba8869051a10d400581ff155601143de882d0e9234da022c7b111e900ee00980171b1e0af400a843506a6) (ReplayFast.packedGroup 6 0x3dc15843df8956002a007c00f19490f6e0078ec8835f003c0d74179801e05e2029c00f00a50f5e0078cbc86fb003c2ce4335801e404a181c00f1ff10bee0078e9285ab003c76c42d3801e3b7a167c00f059d0b460078ebc859b003c16a42c7801e24c2161c00f10f10ac600789728543003c4e3427d801e0b42124c00f05a5091600789ca843b003c4e741ff801e26120fcc00f1345078e007849083bb003c4ca4195801e25220b5c00f122d05a6007859282a3003c4e0414f801e26e208ec00f0b290436007859082172b04228833f196503f610482c5009d02a605484a481f301f478188c681c3003c4e789c9137627344cb8bf5100d02b65ef866d102e0e9c2d2892d136a364c4a24093850e0fba045c33f0115022619d87f680f710fc22080c10f09013600786bd07f901160078b551345003e007808880431a34005401381f6073436b400f815a0084277804500261ae40078203058e341a007c691004213bc056800f0d1e002c026899d125610a403d8bdf023e303c4d9407b8042003c026824909de02b4022807b0ea61a3c2c38758809b002c01084ef015a011403d87530912003c34780930852267c4928f8b0cfe2f4c4cd8587009a2682049c021015a0a0c007868f01262f7c37a89fd1e7e2f4c65640938016008427780ad008a01ec3a980e105060a34007868f0b0e189404982a1150e1374296899e80f7038427780130042003c348807a81c302b4277801300420114141800f0d1e34b4348820306063afc7e4898f150e248a056c4ef002602b449b896501f2047407040f989de004c0568965091224dc34a8021081a1b4c6b140e1815a2414010896d001e259c48f8691001610a441b8962815b003c010868f150602b449e894512862e3c057c4dd01a902b627780130042003c27e8691040601ee181888b131d01ce0ca8244807715ac1094019800a083a007c073003225ac00c803b0d1e01cc056800f00f6047c0108bdf015e1da44b740af803200844b64019807602b435b801880771a3c03980ad001e01ec009802100762f7c7e4885d1322263c491898d09ea25943ef8d8f0e6624ea00cc0ad00e6008460a8018815b158c039802100f6004c7698073021900ee039803b08fe360c086403b85f6080c01d84ee80e701cc05680af0406100c15840af80e61a4400580210d1e02ba056c0730d22002c010868f015a02be27784830026121c4c8898f1d7e248c4c98fc9009a13d2056c0730042100c225807b002610ba039c073003e0d6c05682c31fea042c61640ad88fe01cc1ad845711121a3c03c81510c4a02b454e8e22815b01cc1ad802108fe222422b807903f2327c4238085111205440b2816d1c360f5c33b8de680e700840578073089603f405680f9010a05b41c28e4a815b11fc68c4073815e11fc0108073015a351c1ed80f880e702bc07081b7043601cc16b82510aaa042e2c3810a81c3038423f881a81c302bc010847f00d222246a383db01f2036606c8100815f11fc0578f3d08aa133c0578f3d1a8a01bc11580af1e7a3514348800b08fe115425684571c023dd4072809d00e600840a781690b0e153c2a5868b00f60384010807b0d1e189403782310d7238f432081830022392c1f1836905ae08440b58e0f03ba16dc4de892d03a223420eec9c5137e24bc4668a5a82d701ec23f816b05061a3c31280210d3220b441780750dda1d743f08ba30e1a1d2c51d82b703ba271452d89be83bb18c413381d1039a078c4de89110c1231f4188416b8d1e18940108945128614b42d283a70ddd05a654887530599053e23f80211b0a2a2c03d80e1808a24da057c47f00423462039c47f004201cc05780b118a901ce0a7869102d2006c0b58a148063238c30e88c303b90086348868f00e608743128489006200840708335151a0b34085827c81c31a443478073043a18940188021086e002c246800b05061a9c6e381ff18e6267c49289a101c228aa0f7ca07121d00c601880d58d22002a018c07309fa08743478f550926136403984fd043a1a3c3128489004203f413e81ef142a392c313810d177a206c2be82eb10420352010c07300620df41ef807308fe1614712868f009e087408681ef11a6275401081670bfd0f7e039868f043a1894348827c86fb01cc6c2868f0d12003c414407380e60bee00984ee80e725940398a2900e6080c491868f13221a4400589930d72120c6c78a39127626341418a2b0ef2149c070c0e10fa101ce348868f132201cc17d89930dd21de2039c6910606080c491868f132224ec141837d131a149c6158c0f132601cc007807a80430f7c010446788522ba4233414f829e054c5f14437843a0432217c04512750fc6044895e87df0e841ce888e86ef09d4129412786ee0a1c09343bd8cc214f458a43a3850e11a21cac1471611002e005896886e32f0c63042e988fa206a15ac38f10f61b9a147c3c50792291a0d7c2ad055206fc7a441298cae140432c4127885a1ee2055c5cd17b1002e00582b5135902463e08102801704a400589af012224fc43286bb015616cc31e81af1362049c25682e90a3e22c40bb86e10bf61dbc33689ab134e2f7c6118b671352205c21d8f13140a228c147843713ad0ba626c8b17025106be31f86bb0be22afc5398c12824f02ac2d9800b167626ba055c97b012224fc00589af035e)))) (q (q (ReplayFast.packedGroup 6 0x8fc0d5436f86de11aa071c279157e1ac4071453188460082290c68f07e11456347893485f3371c06a40e385f2038a06cc0d9103513ce17282e7103513a62428824842f01f43138d6d042e206a260c4690f3504c62568da70981002e005813109a5139e2018b9288af0e144008bcd08ae070403c44659b8e07e2217c14d03f110b625584c300dd0a5e35d8296881715ec23740f18b1203c2181c41b098e147a137c249063900be1f880d507e200bc345821c80d70bfc008402f80d6077421182a1058616cc08f825d0b8a12c401782c7056209bc44d8711060610b40bb846f081510b6150806b03ba108c08f825d0b8a12c401782c704de0b0c44d871106060ac42d9842d08ca29843da8c4d09ce05ac21781f909ba128424f81250b3e215a217c42f08dd139e0ee82c309e5119613782b10542170c16185c504161c6412e806b07e20774211811f096200bc163889b0e220c0c2d9842d08de05cc38387af03fe11940fc801f1a4610bc0b5804919fa041c0ca80e5161e04c40b7446588461126019838e885b0a8421184b1058e0b0c205c15103a2139c3ef88a486070b0c2bd84e902a2139c3ef426f856209bc12e86bb005e0b1c03581dd09620a842e2811f08460fc416185b302720c0c0a8852d085a01bc20e8449081613a454381ff0fbe0a0c144846514c206540fc878f05c605ac17f81830a11102e20e82a102a214b435d82c708460b0c32f865504e2334c008840b03fe11945438bd303f20a243ef850914c21e3c0b54449858e11240ee442d83ba108c0368277085a11260b8817f02d603040b581dd1a1e07fa216c6bb1ecd0c0e09c825d05621aec08f83f10b6615ec23781770606056403743038562097408f85b3005e15ec237817701061aec6308b930fe60d646cd8d23180909be12e86bb023e0a8416185b30c06003c2bd86570caa09dc20e86c100de04e444d402f805e07e412e811f0b1201ac1f885b3060609bc5888011056210ae2c486bb04f205dc5728f668607097408f858907e216cc15886bb04f22b943148e3d05fe14fc0be89fe805f097408f806b03ba0fc4017819510120ac2017c4b1005e05ac130c1b5056104ae09583de81e313a416340a5898a11d2035c2b1060607fc15085b300d6097410e84cd0d66236c3518aff05ea0be41ae855308a2116423e848b03f229e40a682610afe0542035c303014a03c4035806d103503c605285b3060603c45c981510542115c44480b51176065414185590602066c163829b14462f4a052c5b3060603c45c981ff054211f424581f902d614845b6821d0b8610ac22480a4885705441b9883717120b1c3d7810f1c760652052cb6d043a1994214842b085a127422c80b5014a22ec0ca40a581d61aec0ff80a50eaa2ae40828db5009205c454d82c6814b309c14d819b014a318428a45218a621484224c6650cc2122c0b5847d03f21aec61281511fde1122298c48b02d611f40fc86bb0a4230940a8883708930a5c16340f186060a842d9835d081208742e285c301e21484245816b08fa07e4226835d03fe11246308ef102a206543b085158a7e0b1a224c48b02d611f40fc8449089a0d74161854f0a2a09e413b82c700de012409c817d02c2082c38c81390a9e03ac29e846f025605cc33345158d76197c28a831e81e30c0c2d9853106ba03c435d853d0a7e15542a38c1300de094c2b1844f1de20c7c18d817f0491158e35d831f02ee0fc410c808f0022190c7a085188a8f1aec13b86531c3622d40be85228a7f1aec059858904f22a4c027862904be082229ec35d0d7614f413c8c13060114f62a7819b02a21aec15082c703a22f4c3f386d90a7a0c7c18d817d02fe1ce4124453d84c607b2078c35d06b61aec2bd8c6108de05dc29e84cf1c36113c180873904ee3ffc028832301e2092229ec46f02ee020c35d851d0a4631b4691864704f2397429cc7f30ae914c6181835d0a4338f41f843038606144634583f08a0b0aa415681bf059904de2bd81370aa503f637c85990d4d01fe13c80fd00fd09be2bf862103b209bc2ba86590806154a281c58917c9021e2bd855318c2021c77190530ba9021e043861f0fe615ca280c35b0aa513f62bf86e289f316ec2dc820089d315ec27444f38f1e07fa277c14d03fd13ae3bc824489d32f4c0a8448f8d623c421bbcc0b0ded09d6247891884bb0a842db8244845f162413a8fff0cae08bc0de8376845f097411744e78f6a31343d6828b07de02a2272c0ed08d90c1e335881714c20fa46d283070de1016e31883c50c6d001e02d800680030a1400040a98cca02a20abc66302ad0fde1b983f689af108c6c440038b6e000a249c49309e5134e249869289a3124c26b401b8926006a00ec49300390ece24983b2875f124c1d743b789260eda005cf35001504be097800a825704ac00543a98752002a264c4e90015131e273800a898b139400544c3898e002a260c4c5001512ae261800a893b1304005401f803e0dfc2ea4007878e14e2000c001000d0d166ec8344892312c46df448f9a7a0872246c5e30439122624080f2890f0cdc82144839d46087223fcfd304390c062c4900c81d3009c180405980b203a2052c029014911ee3598bae889700ac3c241ab805206aa1e0c2bb078110de2bf85ae82f7122c0bd442f89da2a9a206cacb0585100e19b8e9c87fb) (ReplayFast.packedGroup 6 0x103208ac03710fa272480289190506030c4eb8423130e19c440b8ac114c22b245b18b99179218fc59a4109927619bc40b8ac10a2a037e49c80371282252c08f88e5168d0346173831e806f191c1fe80d105ea00dc2f58ba517da09dc0e08aeb0ae903461fe80370d16042406f840901a1037e01b8109022a133406f88de82131a2c08480d181a20fc2084c511006e17ac57f868b0d0e037c7948951084612bc09b8031087e0422018c57b006104261fe80370bd6236c20e86b30d4615ec6bf865f03060c3419840378a22119c068868b021200dc4ab410987fa0bd406f84cd16da37bc55f85f101ba04240e282ac806f1a2c06f891d08ce03441fe86870d162eb457f895b12a221444818527084619b440b8ac114c21104626885700f617fc01b44f1920606644a944678a22346c27880df08ce1a2c48e81a707fa1acc266868b0d0e256c293866d102e2b0456485450a860cfc2d984590d4602d416c8b7489e31a2c49a44678d0e190c57f80df08ce24a4496891b0a8e248a233c4671a35123e3388de5102a14cc29a8afb01da00cc36b447b8b5a0042233c68b12b624d42fa8950887f04dc3ff8b9285a713c40d38e748207184c35340e384aa01243a58cf081bf191c081868b0c8e038c06f895315fe1a1c32380df0c4a0b4c774895685a73ca47858130841b053c0ee83351e5d04c626e846681bf191c07180df02070ff435885890419038e1fe86b105ea065a06fc1030c8e038c09884cd08fa2f4422880df0b022002071c3fd02fe038c162848508f634ec46d41318206191c1fe86870a222f7c57f8671102e2b042ed842302621ee42d982d31f3504c653083fd08461ee47cd8f29091e12b4098843f069a1d7a081c6470b060ff43588585099a11f40818ddd083a236a2c2c3fd0b0a176e10189508b0b346c28886470c4a176c0f0858515fd18960da83fc8b0b108c2c286490c96189449c464b884619c41a68817158229846268b63146610fc82684b3110d192682689448b0b149c4c0834d0b09176e1fe86b10c32176c527464781a21442321c1dd054200bc0a78195050607fc5798afe8bef0d6c09745c9839a223a2dac1a116f90c2633688150506205c5648a611582137c2ce85e308460c22206c9b51302005c425434f933a10a47a242398bc21502068c34f0d0e034457f868b047225442118dd3081a3ca4257c95b1c822562206c3fd05ea23820f5c391077611a410584af1939034657f868b0d0e08e4068840d0cde205c53089511bbe178c26f828308461ee4564895b186a14d42da40d195fe1a2c11c85c9126a0344211895081a30d3c3438aff0d1608e4068866b102e20745308ba312a2377c51984df03d6256c4a7891d0c0e405c2a6886283d70ff409c88ad03d617dc19f8f8281a303441fe46418c82110a1a7c687069d16d61dd87670b6a11b2320c615017a1b5204bc607012e11c43bc8a0f046b061c11a87c28c7f052c38f46258506275a2dac695017a39fc14c823f05c10c264eb83bb071e0e442f08615061239fa1a7c68b12ae08e434585c90cd6205c4a88ac112b6181c2da8b51069d18862d388168a8f149c826438988460e22076c0ed10dd0b4e33182830a82316449d4239899a0ff4359862108fa1144169835d047217dc46d424b865a11f412542d3899a188423e8451067e1a2c34382d2822b0ff42a3848b022a1afa310caff0d0e1a2c4ae895b1742254a2f9cfa50b4904ee07483bd0535010e4c789231d7e010c556400d94c232745308423087e0d1c1bc800d0275170630c8e0c8277108c530813a86cb0d943374293958217cc5cc8a610a4e3acc31187b9050e112c22182931d41110629385c10c4104ee3da8441027634da310c1a50a850a4636682908be72d8c2f9461f8056009c0148df910991876206884c8c2f2abc4304609850e112c7ae85448bff16cc55f85410272112a2fac1a70846149c3388e05102e0a141438ac114c22e642a285e3089517ce5cc82008bc7108c2598f7c8bab24f46e18dc68b8b2644293898c8b7725944b7896b12ce407449b43b187620f7a2dcc4c508e516be0c781d48a970f241e58b6888bf117c2a5434f9ac2201c1f5834f116d169e5608a610f723d7450f459f899200422cec42318a5166e09e84a48b33198c14182891e46221a044c0890c2d16562598e88866f14b41cd86f082ab26444c98ba11311040e55f84cd19ea11440aa8dcf0a460cdc31e8570819715fc06540e7816e039c0814593933e2e9c4c043a3850a0e8a2a5c379024d0cbe004832f027d04562a581148b23294c2a4458f92de259c5d089708b170f84037436f89c20dba2c3c17f09161e222c2c0171629160604288d68afb07743fa81fe8aeb15646e582ac8adf00bc15081ff029e077419a8a6f007115b634788a50541075e17182d7003603520b3c0dd206615fc532835d06b601bc03e81d702cd15ae2588b4109ad12ae255842d1c9a09dc2ef8af706450ffe25887ce811f0ffc047455f9816157c29784688abf302c3c8855e886f12142aa42278afe15ac2d8868f086e13f46f082268ad7154c77a856b09fa386a2b5c48b08aa13f42fa45698d861a9a103c0d507e106ce0d981d7040d159e0d981d704491596242818309d2225a2b1cf1f0acd15560c190368a8f1334245845106ba236a29ec8ed077511ae2a085490a56)) (q (ReplayFast.packedGroup 6 0x1520abc2db03522f2a09dc3871b66082a084c3bb03be0fac69240ef806e001c0a7821d000209140ee819505862a5c6d985c70d321b6c56088671592298410f81570c8103a63ab8816800f07dc01b8001000e26ec074897d079a26dc3358817152e339c4348db304163f140ef84111c8a3584006c021023d001e00080e9000e00dc0708021006e19bc40b8a611466178c2ce842315922b044e683091c8a0a0c006838f13ae055c30a40e9806e00044a5884d1282251c2e389390cd6276c40b84b909762b0454b8c7b0d3608fc38240078cde205c5308ac9152e0e1c0038ac10c3e03a2003c663000d03a6084866e800f1984295852900aa04ea000c007029e00040ee819503fe0cd4141803702a2149410e82c30c560634213842501d203bc0d0846903a606a417a84b9041d074e16e84bb0f5103be6258a1e81d300dc31582c3043a06342108425084e10e459980c3018a174c2e8820b01d21c0c75981d30eb603bc07d418d8a4a169c5dc82610df227d469087870fbe12e43e885d3017a0e6c50f81a103190bd62138623089608042238a691e290b4e25c88dc853b0b7425d80c515c50a4e16d81a91991098616e84bb018a299a10fcac114c22a5c75987b9070e1b6c3044007800e07de4c6803710ba24ec4cb866b102e25443998c18831b0184100879d08c6105c1a1836d0719037e54b838701831fe4365405985ba2d340a48a02800f00dc000862b000e030443489bb0cd620744fe895700b20634487802d090a13144b586bb02fe142406f851d083a3a9c261842d1c7a1b8410f82771f0e094a0c6c0370cd6205c4ab8a610186135c06a405992fa26cc4cd896b0842325c3358817103a27f41b9818d00b2243c0da88690cd60fdc49441c585b211ea02cc66b0842205457d87131d960d0402c40c18c56000400381f7038a19ac292881715822bc406041c590da25fc1a6866b038a205c330852b0a522b045308a97202a3d7c1c380e883ef00dc315887d130e2fd44e18525038b19ac4218817103a069c0d081a9158229842d3878b0cca1264311805d0dba1e5c3728853029634c402541158c063b1a084c81701833acc3358817152e0e1c56083cd1e2a080431189d7050e112c6b78b82800f00dc000862b129621343358007102e030407f81f681bf1aec0bf80b30a3a0b641fa40c1806e250c49c8f7f129619ac40e89fd0736205c5308941069a28144218241109a240436584bb01822f22020c66b102e2b045cf87b91d1e1662016c3310cd5001e01b89411286252c335881708762a5c7bf884d023e370c44f90410d361a9c52a84bb047e18d2000c00103ba06540848007066a0a0c01b8485043a00b416385830bf2071402083d7014a12c4283402d806e07fc0ca814f043a00b429880df034e353444c852b0a520452016c14f032a069c242802f05420f5c5798c4f098a16e415887870a120da460d4007800207e40ca81090506001c01b833503fe0774210814f043a3534016852b0a52037c08ac0e90ba2398c02a40df834e174c16d8bc0805b00dc0ff814f03ba108410e8b8b16f61a5c106400784c20b1a000c037000e265c49d898d10ba0424337881715822a5c564838712a200b44918f5b08a60a741008001131212140288aef1b8a25941c780b505b21aec0bf83e302360bfc73c40018cde205c4a8802d102a2bec07f800112ed00b61018964800300dc4cb893b152e0e1c5648ac110ba248c7ad8453053a000410087230891001e08a8109000e037c0e28671102e00b407f862b06a60082016c0371592298456089bb130e2fd4759802c838b18642c18de1176a1592016c03712663b3c0168c5d143e31fc5af8ad90796090c0744007822a001c0e2899b176240643378817102a298454b8ac911da3c641fd8fc4838b001c08a80df0c32042430e866f102e2a5c36d8387102a071435d82930166293c16c902c852719bc40b8a970db60e1c5308ac105a63acc02a82bd124a25e40d38d4d16be03a20e2c96717620c32003c037022a042407f89a513763c3c141898717ea19c45d98817103a2b045308ac906f21ee43c584430a52031405e800701d206a456c82430a91045601b894b109a037c08480ff0c560a4a06fc0df021203fc315811505ea0714434866f102e255c19c80d4838b042406f811505ea121407f862b038a160c2fc8041014a0d4e337861d06630ce440b42f5806e12144e4900505ea160c2fc8041209a029217ac037137624cc2fa80d512c1045608a811f01be0bd4434899b176219bc611881505b60b74186c8ed10c50bd608a80df0212071408f8c2305b216ec1628362838b047c338881715823f647ee87c6822b00dc06f90051e1e00dc4dd8bf5130e188433840df8cd6205c56080de821304242908037021205ac0ee802f032a0874061856b040d042601b8109022a21744c68909132e0a0c4bb866f102e2b0454b8ac9070e309c4a889650406248c7ad84532076397c5af85c8826f1a3c4ab4115822a04243158137038a2114149c671102e07de19c8020838b030c337881714c21f2c0104137806e24640618671102e298426b8020822b00dc084811510d226ec4da890f023e030c3378c2300ce205c16d82dd152e2b241d3889f0ed620e412a82010d821d14353835303ed04560848115023e18743378c23102e0b745608a610526) (q (ReplayFast.packedGroup 6 0x26c0678001086a171c4ed866d102e20745608a971746179c673869b05ba1f94692863904c3183c099423d81de03cc04d80cf004200dc3368817152e339c560862b000210d47668edb113e179c16e88a30fca0f1c6b087c718ed08e601b887d0506371457783bb028e082c2b08ce883a700dc4c341cd8ad218da079c0ef0136033c079809b01de0424067866d102e2a5c67387f91c8a3f12084c5cd096a2cea079c66d102e2a5c67387f9158239142e389db1bb212d443140ef806e026c33682b3012f00dc4dd8817074e025c4e440a388fa09a204dc09b01461bca04dc0a3020603bc05180cf1cce026c000849d0b061aec0e98109098a0cb423e8269104a02940798519177a10741d8410984f2160c21a866d1676205c5608a971bb20e1c34d873305b204ec4518661078e16440cd807f03960764084899f0c3218ca084c66d102e2b046ec88150bd229041dd8fad0471026e01b8001093a27342c181cd0b6619b440b881515822b242f48afb0136131423e8269104a03cc23a8d6b1b9e042204dc037130e0a0c2c1887d03c215744d2823d0396026c03f81d503361cb43988b5f053611b403a84e1194d08f601b81b51eb103be05180ef020703544ab40ef8146033c077810283df146468e851d06fe10740be8361021334d422d41038146399a077c001086a19b440b8a9701de003434c866d102e2a5c1c38ac11592187c0818c2311460d2c01087c6820719b440b873300422602077c0370cda205c5608ac90c3e207455289331d9e261c5af81030212246413a88b9207603bc04d8c5d0d4211a41a5823b041d042635d849d02fe347418184c91b8a004416c82fe81df22e411e828f01dd040e6e2814715dd028e051896b0212028c4db80cf006e26ec00081d303de266c23e8269136a19bc01b89bb102e2a5c3fc869906ce12d47e284df020507be01b86bb1376074c26e866f1846205416c8afb016607ba051c0a30cdd071e29386bb04f2282c2d4860304220f646cf8e3d0c65028e0518109019e205c40a81c712e2000421a826108fa09a442a873312dd09a62c188250c3231446f08bb51cca060c700847484c32b24560855d000210d430f87330427258c0038966838f028c0678109102e2a5c1c387f915922b0400084350c3e1ccc0e38e4712b9071e0e986990d3612d416c820b038e137c1dd41c784f2160c35386031c122ed431981c703b201fa044c4291b8e290404441d38b06074a051c1910cda04240678261000200dc40b83a715820a0c4e6887d039a028c70d82310bbe40144e485430f72068425387430722084c1cf85a8814700dc4e688150b0615744c380a3134a22cc4128dd08147028c00342618212064401b89cd0b66073601b82790b061aec704865f0ede0ccc4b04109819e000408481cd12d600dc49489b7137621a42ae866d1676205c40e8815103e12d425b8a97154a2ae434d82d905b625f412a820b04021d2c38c817302ae266c1968225121e0124590829519e1089635d817f05fe10da0e6c037137604dc08f4109819e000408481cd086a19b440b8ac11bb21ccc050891d0d1e24b20fbc6bb1e4a060a050cb3b096e19b440b8ac11bb212d454b83870402082c3da8ac9034e364c33086d515de0eec05084df06a1073601b8109019e24cc767847f0cda16443318527102e0cfc16086a1044a02d40fb81cc844b00dc1a5898683ef19b440a8001046200dc2ae8e1b08b6261c00388b2839b00dc0a3887d04aa1db41704109819e1574336881715822b2430f8109023e0724347891c8393174c3368817152e1fe42e882550e9609a4107820b0b7a205440e8aa5034e07b46e281cd0d2e0eec25384df0d91042601b866d102e2b04564861f1d9e00dc336881715922bbc6e28147048603bc2df82b3139103be01b8ac91582083c4c38b5f07461582067c037000210d44a5884d1282033c0f080ef014e276c2e3866d102e2a5c0e4869a814f276c2e3866d102e2a5c34d814b1c8a12d438289db096a19b440a85e9103a2e8c40b87b51582171c11f823b16622d9c31886610cc614a408483910f26178439783a50fba0adc35280a681df07dc077421f81aa24d20fbc947126e033c2c1894104f207dc01b884d129619b459d8817096a12dc5608a970d761a6c3828231047e2cc449a89450bba01bc068c17d01a107de01b80cf0b06252c0e9c5b3023e186470440cf9282000421a80cf006e252c4ed891b0cda205c54b85c70d3621340c681c9903a2e8c0a581090ece1eec25e805f05bd033e06780ef81de00dc4a589410cda205c54b869b16762b044268001086a04ec01088e481df00dc006894a819f00dc4a38941123619b440e8aa5102e2a5c5608815109a252c2ae800103a62cec34d84ad096a12dc49c80ef127a11f43828231047e110446c823b0392152449a8945039622e4112833f0c3239bc48080cf08b5074e01b894b0a2a047a019c049006506364ed85c70cda205c54b869b0296391425a87050cda20745528ba3102e2b0411f82650a9218e40fa838b17e1055e00386c11b8d04ee0a585431e4608fc25440ef800e1104382409f84e20042019c81f1572082c10787190dfe05cc04f400795f610a46e3803301110006003814f03ba000412280ef0ff600dc10e85c7032a0b0c141829d021204ec41688850f4a055c1058345084e) (ReplayFast.packedGroup 6 0x82c337871d103a207c3c58ab902e60e3c36083eb0d4e1a140da891d19fa0e34481833f086e2cac61641b58d760a5c13c8301036a05f45a28c9486e3131424e8d1d08fa35cc41280a50a3a3cf40be8a7886cb00044ad83438af60f3c2ec8fa706e10ce64918365132101e606a807884bf19bc40e89fd051d01e61f8894d126a028401080791dee1aec00082790e7a09e400085890d7637d4314825f036a013c3378209102e066c56489511e521b14481407981aa01e2188c99d114a267a172cac30a0638ba03cc94d01aa0fc403c80210cde03547b0409f8bb2027a149ca97050f1fe41b3824f844a1b0469f838e844b226c20c820081d312c4211866f01d22c22103cc4d09c907be1e7883518cd005e40e89fd0186005c0e3cbd311fd069e53084b116960ce20d0c85112b2254c48e83f7129d04fe24088891f71000604880010561049e322851a81e7386c0bf85871c7a01bc0bd8e95049d038e12382e5206a13ec079403785ae32dc6b94001812200040fc81a1054200dc1228ba1040d00de04881950586053c0fb82a1005e0a4c1eb80e309ba10a46e38603001e184c1f88037058e069c7848cc9190a1f4416e8285050e1dc41f7813e81c7024410340378d7609e42c18a4f07b2049c71e82471b3e18ca000c091032a053c0fb82c3000210d40d0802f05420a4c39987fb006e091418787790c6234941f486c3071e07fc3a38cbb04ce082c0d382dd199100de000843501220654161814f03ee0a843998735005e0a4c1eb862b06860cb40f78037058e069c78481ff199227dc16c82dd105e08943eb816b096a038a01bc00101220fc40f781950586053c0fb829301de05ac0ff8283006e0b7405f8882806f160c18880370fda071a0f7c6bb000211f424e84c50b7207bc0524343886a065416181f705421ccc3ef802f02a201e400788a50c0a296c5c7868507221d041418c0b1abe129c2f941a18122148201bc88516de150c2a0820f03420d0c25383a30df5002e01b800a86db00dc2694363806e13421b0c0371a11038601b80e0809b00dc0264351806e22ca10ac03704290d2e01b8eaa868b00dc62d4333806e1232198c0370cf50c3601b9062861300dc26b4305806e2fd217ac03706090b5601b8f5885a300dc75242c9806e120a160c03719190ace01b8fb0852b00dc16a428f806e3bf213ac0371d9909a601b82d0847b00dc43e421d806e27220fbc037043907ce01b894a839f00dc48c41c9806e265a0d4c037138504de01b89a4824f00dc3004103806e26ea060c0371265028601b8960812300dc05080911376026c0608ead17be26d408f80ce81e70b5c06fcbbd08e9033e33686a71676205c24b8a0c8183024409b40a98d4a157a050c091020501e624e86bb08fa033c262851d0a3234740be841b10020e1403c845a812300dc04d8001015202446fb8037014210d4336881715822bc43998d09064e391a050c037086a19b440b8ac115e21ccc684868f13790246054809b01220284336881715822bc4379866d103a27f42928605102e2b0454b810d018224da050c091013625b2048c0f301be0284054809b000219b440b8ac115e20084292866d102e2b0454b810d103a27f430280c10cda2054292881d13fa181440f8ab915f6205c49c89351a1603bc49e890101221b2a086c5d30d3608fc2a1409188fa12dc5a682d9028e050c0fb809081e7037c3368817004202a404d894301be0284000895901de244454b87f9070e2b2443685970c5619b440a881f157225fc003899d08fa03cc0868699096a0b2c100871d0daa05cc073410d8ba214ec100903b0da903ce560886d16de03cc107410b88fa1b84267817d05ce07dc32640f390da0a0c3dc85b5094d03be35d80b30b0e38f206fc0a9023e000406f847d01de2cec33684ad0216205a06fc0a9023e026c5ef8001086a03bc59d866d102e20745608a9713fa2bc450e8f230d3608fc451860501be1752077c0a90136000421a886d128626f43368733102d033e23e85b8815300dc04d894b014200dc4e185250cda20744fe80cf0c0a205c43e80f308ba02a462d86a701de0e42054c037130e008401b862b0b2e270c292866d103a27f4302881715922b040548a1d0a8a2d7c1e4803710fa0cec1c887f107460432054c0370c56165c3da8ac11386149443e81a106160e440938715094e01741a58f230f7202a41df8540824f00dc0d481a11582270c292887d06760e443f884a70bae1ee40f983a281e700dc4e185250cda20744fe881710fa269407989cd18b62b7c22f86a681e700dc4d289c30a4a19b440a881d13fa18143c581e10c5627b44c38add01e60ad2086ce310bad03ce57d86a51179033e01b89c30cda20744fe8605102e21f47708b070d4e0e4406780ef8de20a0c60582c8819f302c09340ad821a027a050c0370136033c05680ef01421a3c68440a18136028204fc6bb0c36195432b841b013d02863368817103a2b0457880a10a4a27f4302881715822bc406f8020814318ac495802103920282077c515015b033c04d8001086a02b408f8bdf0cda364c40b88490e6624b2056c11f0136250c4a2891b1b8619b403b86a7015a205c0e78ac1074e20ac3e18a0a819f00dc04d89330cda20744fe80cf006e0aca067c0371386149477084f48137026c0798102813703cc11e81e101de))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc1b680c301de17ec2f780d3020103be2bd8fe304b22fcc2b9825718c219640e1824d0a1a00da061c57b1622004412c876f158604a424440938002005c2bd8b1100f21aec04980ef010603c408881dd02d607dc0ca84b101860fc43e5842b0f4a07bc416802f0492071434f411180f204fc00b40f1822203c209fc001012604fc42681f3127224ec25884230cde2c245a68817028e298454b84610d9e1a6209fc00101de13b40bb808301261aec2bd8b11027e10ac0a98a1b03de0edc124847b05b20b9c71e841d1b3605342fd8398829b2d340e48da3039d04fe00080930c5603a405041118bda13b4041857b09d212145ad856506be18f42ab8573176a1fca078c4ed02ee020c35d857b090a159428e8e81087d03be04986bb0af62c4400884051fd62c945f984031859024e35d857b16223094049876f002215cc1388bf304ae2b0c12482f4812711f435d857b02ee13b428e8e1b1f0e0d9200bc0170562005c0a8820900f2024c0fc81ff029a03ca049c01702a206541048079000203bc0ee80f102d6030c34781f70f961e843f4842302a20b0c150802f001e14b418c86f90b460b6c16e8285012503c614180f102f203ce34782a081e31f7c0da82c703a215b2077c00100f2082435d801702a2065416181f708fa0604279868f054200bc00780ef095a133c70d813f0bf609dc07987df01e103ce118852d152e2b241d3869f075a168c16e8211073a0e84129820f0746066c2a78c37053503be23e84f303021aec6b98b1b08a200441ae82710222034428b8036816f1a3c4a24017802e0ff204fc26f12c900f61a98964802f082403c801712860c6c0f9884d127219b440b8a97007a06040a9809e807b07cc49c866d102e2a5c42680b7007a027e49d89010846202c478854d011f3a3c3674017841201e4315809f0606005c3378817102a2bec047822d01de342c42c81a712ed03be430826f1311023e1818001085619bc40b8a970ff2207c55c881515f620744fe80510c5606f40bb86bb0b0e0564079401780f2027c18182090c56023c3378817045a005c07f80ee845b21b44c781a7133903be181866f04aa18ac1a9861d131225dc1fb8922811f01e404f8303041200040778001011e18ac3378817103a205440f8a9713fa2bec55c87f9037b00943478117133a25fc4de815706ce089208bccad17a6267c26e859281df1aec14b868f04f238f4077817d1ecd03be14b85fb00de06f429f408f8d76122c077817f0b0e014471e80f305fe17bc13b808f0021027e1048079000214dc04f842b09da06040a9822d039e08f40e980c1039219bc0618423102e207c59e8ecb15922ae42598341022d08b6000842b02ee1aec29b862b0cde205c40e881f152e1e2c55c87f9004a09bc4c783390b2e08bc1168b7284df29843ab87ca845f25dc4918909169a2cec16d880307920f14631422d82ee1aec20e816f9c7a09ba0a9c4ed02ee1aec24280f50a1214740b7841d02a60d8a0c0c4ed02ee1aec23e87890a3a33dc7b3409f841201e40008537045a08f40d481d3030207242118671102e207440f8a61159227f455c85e30532073c0618ecb0682027c060811799fa045c0b9822f07461c6a04fc589013e38ec10e4299836a0a3e347828e83030604347825e845b082403c80b7007a19bc40b8a61002e244442f898e802f0954347866f102e298411680170f9500f635d848502fe00f413882ff1ece0b6417e42558c56080c25884230cde2c2440b80270ead02de35d800108fa13cc0c082551c3609dc18f80b684ab11f427986bb163611540088271022202da0c0c47d0d7616240778279027e2c6c64f845501a20e140c0422d84060ce2104c3f1129a24d4104822d00f108be338881f1572205c56480c31d961b1414c8349047e082c12a87190e5205cc67e81ac845b18ac05080e9014205dc35d808500020b9433684ed08fa205c28e8a97095a133c70d869d0bf609dc16c831f163e115c23c420987e208b4050413f88fa386c13b84cf0bf6197c32b874f027e143c643804f06423e1c1048248845b08b449a413f9c3604fc7ff85010cbe1d3c7ba84f7100211e2116c22d00f208bc4a64365899e284a117c6bb095a000431580e90996133c70d866d169a17ec13b82d9063e08bc57b830106470924191422f845e3a6a18fc6bb02fe0c7a116c079045a0b9218dc93906ea24f2181c1a9026e0dd40e942e592b2254c1ba894e845b253449a80a100f218ac11680e990a203a44a8422d8d76000423e8d7308a2327c58d880106ba0ebc172866f102e207454b89fd0ff208b2172c5d90c3616c41118f2c845b21444ac822d12b614b430880ce80f303541f880d500f101ae35d857b0ede01ac0be82e480d71aec2bd876f00d60b962fd86550cae107436f406b8d76130c173830300d506d635d82971c7a02ca05bc249063501e649a8079129a028453a80b7036a00041a18a61152e254430b86db12b63ae44a98367057902de53a800106ca12740da834310a2253c4ad89530cde20542f48afb1e52393c172891d12063c2c009c36f157602dc0094365893a1aec2bd8d1d1586132423742e5902a254c57d894f0686256c61286bb04f20c04172813902fa3c2c1b7838f113615da0dac0a114ea00042bd86bb06e225441b28b11152e2b243b583670db621444a782cb0402) (ReplayFast.packedGroup 6 0x19bc40e878b03be0eec068cced0d4d030e30e81e1016719bc40b881d17462b2454b80b304061b6c01a40b392a2079401a4069803a00a404d8069016621343368109102e2a5c49a80a51276108c25888f110160e5436740b380d202c6054801c814b01fc00d40858afe3a042b24069843e005c014809b090a16e41bf80a51eea0e042aa80830cda205c5648027102a17a440e878b17462a5c0bf806901ca007406a80fb129e24744a8805903be0eec353856919da079c31b4083858a15fc13681b280d31314242849d185e278c28d401d802e251c43a8283015625743378817152e01e40428e46803712140bf832d01b213cc028855500d2086404182d700360074058850a8157005c733408f8846202c04788f0813f05cc67e4093898a005c24e824b1ae5024606a80a080e339140848862806b339c0494029806a005c01481a903e601c40e7866d103e2ae440e89fd102e2b2411e83450506302c06a8d4b11520eec1c7846d0e2e039c6a9814302e501c600b802903e601c433688150bd220744fe80c1035208f41a286a709b2024404c8136812312140e8856301f501c601a801700520d1403882f9026d01c60148017068a024401a867d035207cc11e866d0506205c40e8a61159227f4605807f039203544548e450bc61b5c0f580bd1cfe08fc5014035814200a60388017015621344a1866d1926000c40b881d152e1ed45d189fd006a04247228c0b07760e44253879315c2002410584f5096e14bc5a683a50b350026336838f0f2e1d1c1dd8793072220744fe8c0b094e04245d188170f6a000c04f8267096e18dc5a68415027a157c25280090749009e013802915dd02ae01a8071015319b440b8a970ff2339c56481091c8a0a0c51f8862806b035401a40939b660164046c1df00e501666738db30db6082a01ac93500e2024c01a866d10a2256448e89530c16026201ac09300b225643368817103a205479489fd15f622a44288953006a253a02cc1e100e22564794866d011a016440b881d152e2e8c6738851192e027c305813300b5024e03880930cda205c54b8ce710a2256405487f90212082c6a583ba815319b44ac891d103a27f422e860b0d4e07441fc409380e2078404989591e5219b40848059102e207454b8ba319ce214404fc60b00e5024e0f0845d00e22564046cf29002e19b402c8817103a2a5c5d18ce710a23ce430586f1015601ca038c017137e0234336881d13fa24bc4ae81d100e1023600b808d122a251c337881712ba207c55c881d13fa1ed45648a9710ea26fc1418983184e01e406a8d4b06160e441dd87150e3a082c0b984b501ce2cec0548125077e128a046c017128e19bc40b895d10ea0234101826f01a9023607f80170cde257440e878b012207844df898300fe268464b8ea9056901fe24582c502fe03642798f7a80f30b6c34d824114fd01ce10587210399015e16d81ac807b12c43938698806326f4438899f130224b41fb8670802f01fc158807f0062015c00b855d00f218ac0c8807301fe18ac01e407f8062015c00b855d00f218ac03f807380e607dc0ca816b03ba39b40fc4073871201cc337861d09ba205c40a87b515f62904044886f18420cbc10383ba80ff01fc03c805700620e2400b8001036a07bc046819503ba00bc15081f7050607e426e84b1149216841ff408d8712023411e81f3026e072410e8283091e074a046c0ff0c5619bc30e8353102e24ec1498990810b1fe4127407f8062015c00b855d00f218ac03f83f11e520e243378073102e205426e8089152e254407e88f1014101fe03c803101fe18ac1f880a106a603a449d4073871207e409b893d121626242588b3c8063015c00080170aba01e43158073010a01fc09c857b0bf61404018408580e6000400b8c2500ae157403c862b060204e403fc2b10c3a19b440b8815152e24dc0c8896304260d9c112815712cd01ce00b8001184a015c35d807302ee01fc042842b02dd02161f8800100f2005c02b807300fe023412480a1010a180c04f408582ee020c04286bb016616cc0498c22816715ec2808c61070614e2046c3f100ae028400080170d7601e404f8603149e16cc61182d90119027e6e3895280ff05dc35d8c25091601fc059815f060101fe041857b00a22ac4245857b1426034c0b6817a80e71aec0008017184a015c2bd807900e601fc04f8e3d010e17ec267817d05fe0c8c008864f1fd222c204fc07f0002005c02b807900e6092400b800107b61aec2bd8817152e028423785b30bf61a6c0be809385b20c7203fc001002e015c03c876f0d7630942bd82790602293c32e84cf02fa106c008849301a207643268f291c5a01fc24383690336116405a83db102e20545648afb0536308449e40738ede15ec2b88073080e124a039c48b02fe1aec1da8f8701a5015e04982b10002005c03c809300e6030c02b89370c5619bc40b881f1572009404f819080af13b4041857b090a05d407a856508f23a0402b80510326046c706883f02ba049c28e40c3800215ec588876f002210147f58e0317e60964000857b018617b41af8c2c818700042bd84e70cb101ce2bd8b11184a11f441280c3010613b421b8475009e09f40b28e0104f607bc0698073036e386c080806f06da056c01b40d38af631841b2864c818715ec23e882516221dbc0088feb17e6)) (q (ReplayFast.packedGroup 6 0x9c000801d000a00dc0fc8dc703f2137421481e10aba005c122819503ee180c187860f0096089c2d980b103ba00f403381f103bd012e0fc84dd08520a0c0b580eb008a04c43db876300ea03ec39885ae806f00140ca80130506078401380010a6e005c0fb868f04ba0a8401484df006e077425888f107fe20b429985350dda014c1dd80bd1cfe1c9402b8ae2806f001400b801d0002004c34782a10052136423e807f049613cc23a8101177a274427e4029802e0014275402781aa004a00ec013000a005c12281510c16065416181f703fe0a0c06a868f04ba0a8429688a1003a2e346ac882d08621f842af8390803b14b45c784950df60f92009c3f1000b001400b867d03e6004c060866d102e20543da8afb004e04dc6d083bb0f2600740e481d300522e8402540298cda205c530828300521d9c40e878b006e017c2a58da506920b841f9839703d2371201bc66d102e298401487bb103a2a94564823d041612fc13281a3176615840fa838b07e500a659f80c51405007600b80050cfa004c060866d102a009c09b8da103e60eec3c986fd07222bec40b87b5159208f421a81d3003a13740cc8ba101da333c04a846900ba0322013c017000a19f400980c10cda205c5648a6103e608f414180270392007472284230052073c1988ecb034606742f1832b03d500a600b80050cfa004c060866d03e6007472283bb004e0724211881d154a2e8c40b8ac914c200a411e817f090a074c028854d0bc6082c13281a304722bbc0fa81ed081e02d41c581cb02362de458c8134804f005c002867d0026030433681f30506117440e878b102e0284014809b0a6e157421a81d30122006c72281cf07760e4402487750f0230fc209868f043a30d41bd83550725004e014809b000a07cc11e855d03c20a0c0098137004e07243378e35102e20543da85e915f623b41dd80750f261cc4050803701aa074c025c0ed0a9a025201bc2831c9e14d423681d51f59009e00281370052005c33e866b102a2bec01381991742073c05080b10439009e00b80050cfa04dc01481d30cd620546d085e900ea1cc41dd879315f6205c1d3857f03c2157404781cf01420b54075868f039607546068d55043a063c4194013800a07cc01480170cfa026c141823d03a619b440b881d14c22b243c580130392007472285e31bca15341dd838f04161b7401381cf066208fc69840278392074c2bf81e1047a03fc242808509d217e402580831bc20da41c9809d043a0d0429a86d6803b00140484013802e0014014809b0afe11f41968825083e028406a868f09e6029410e803706961a9c70d84d909fa091c1398d7c800b009c002801d002e004c4268947127a240448d893900b719bc40f8ab9103a2a9440b8a970126012402d89f10d3a05140a48b2080d32bec03c405b9b42039c4314013804e001400e80170cde205c40e8815103e2a5c5648ba30bd22bec55c802500b61a3c0098ce700d2368404681e50776082c2e68b3b078618bc7ed80e70bf901a63378817152e339c40f8ab9004a2b244858979124a07940694013802e268448a892f1306271414180eb1c9e004a02dc66f103e2ae40128817152e005c4ae8953123a240c4a78ce71b42039c1dd820b05ba02fc34e81451641009e00e8017004e016c49e84dd0d4e1454648405b804e02a40138029003a005c2ae8875134219b440b8815152e01a2013c21f000a0074055866d102e2a5c5648ce7004e079402d80d512a6254475c82bc80b719b440b8ac903ca009c54b8ce7103a1e2c245849d08aa114405a833f15de03544a9891d129e36841dd820b0b9a104c44083f2800b0074038805b127a2404337881515f6066400b8947127a240433788151b422bec2f48817074e2134014809b0afe07842ae80eb00ea0e4419d89350e621e5449c8d55000a0adc0e581d5181a063c0c58b61016d016e038801d00b501e64d081991229016e014809b0afe078403c805b0d1e02363378817152e339c40e8ba3159218740f2809f011a1734209862f04c20fca046c20b0119027e00b89811fb616dc5c680730786358202dc66f102e2a5c673881515f617a440e8ba315921874794890312a63c2c6d08c2701f601d41dd81cb0e96082c606826700b501e6014809b0afe07842ae801710ea268448a866f102e20544ae8a9715920e9c2f48afb050603ac613807901f6072c60686a709c20e4403a83bb0e5e1d1410581d51abe063c2d58e4680e3007400b8071128e24f43358817102a36843da8afb06761e5404f8109174203b404a409f843e01c600e80710152027a058c5671c5e386c2f284fc813f01c4014809b03c2023c30e80b2811f12740658e2e80e300a42ae801710ea26843378817102a2a5c0558069850e022201acf190579007600e8069006a02c44268901011e246c3368817103a207c54b8aa5157224e4024809300e212dc04f408f92022134014809b0cde205c0848a97126a030c0478202818700a42bf801708fa0cb4279868f083e3c342568036816302c401a4037805211f4196885b006e3f8c008409f93e22d32049c5cf04ca1a6c11f88b8806b087c0148069012600743378817152e339c40f8ab9103a2e8c564861d018607940748059006a1c6406a8903013e253a074c909124625dc069c04901a6082c073c5cd08262cec1e38a4681a7) (q (ReplayFast.packedGroup 6 0xd459d84ad0111023e00380370ce200247768001003a00d41ae808f1c36372c7e6408f803a022604480759ae601d2044c00106ba39341ad80dd089a01f403781b91da20a9c18a83131a1900d600090070aa615646328e1b08b2114403e88bb05460a941d58088803b000415d848b050100260008037000e10d424e801d16fe19b440b881f152e2ae401280350b6635c459d869b029600241ee80908013000401b80070012208c24e8b7f08a211f4336881f157200944ae894f123a240c02d8952806b000424e8b7f000e00dc336881f1572009440b8a97003a10d439c808f004200d4046900716761a6c1ae814b012301bc11887e512ba3b9c4ad408f8002116422a854f1431023601b80211dd900d6000849d00fa00d45e68c9f11760a8c15283a90113144c6a840838b9a170c4e2405d8af6022201bc009000e020c1b680010cda205c54b8007001215ec01b8b0f0106023459d869b095a0b6435d803d00e2078c02c840b0bf605f417b8522807b02142bd84c5003e00f402e83df025e17ea046c0370012001c2bd85b30113154c77a805d8af6154c02f86bb081613240bb805d1b3601ba042c0010af609fa01bc009000e00dc041836c806f00046128e4d0af6017c03780dd103200da041c57b00be0f3c5e385c08103115422880b5067e22544be89291642243a03bc081000101c600086bb057605fc18e403d8d76007c200841d07a6147c0bb846e800f001c338881715822a5c08f85e7113e1a6c0a5895b12ae149c791803c809b000423e8e7b1ae601342284007929a01c4003866d102e2a5c03b802080e301c40038021000219b440b8a971a9e1a6c16c8eaf00e901fe52b85e680e3001c3368817152e008403b8071000e008421a895d000a21444ab818d123901c6003866d102e2a5c56081e100fe001c0048071095a353c59d4071800211f43138017065a0ae473d8451009e278c42d801103b20812003c083001218ac01085970aba01c41c48671102a022400389791736266a003c977000e2622038c001010600843368815078201c2041c021010619b440b8a6112a2108c258894f05de255a041c00101061b842ef80dd0201020e59c8009010a1a7416c80010c321aec23e80831c3609dc6998ed109ee2ea407c4085801212b4041c0010146186423e832d1ae6114466d85b104b615e47378d1500fa0f5442d822280ff353c00286990d36052c4ae894f12a2255c6d9834d08d501de4a88d4f11e101d640a807195f613c202fcf990001017621684c90255016635d817709920df202bc66d15323b6a025c875005a264a023c85112ba25446d980268083004c09b403f9d0a000201ec00512ae04343824009929a00240504037803a006c2fd8037006b00041ae835b0a9e00d201bc001093a156422c88bb00fa10741d48d50803b000424e817d05e603740b08459103217da00dc1130001004e000847d0c4e206c03682f103821aec2fd8277179a094c7b98ef1042e22ec0c18a13089e2c6c46286508013004c00489530cda00dc75c8951102e2a5c5308f19103a2e8c42889590036257400e82bc8037006c000403792a6256440a8c9715f620744fe878b05ca00044a98959093a253c5bf8373120600dc4ae860b172d00de000862b021e13fc48e401b821e0682004c8510cda205c5308a970012254400d84b1101623c42118243004e0f245bc401b8002004c336881d13fa1e2c5d1845d12b2006c4ae860b0d4e253c37883eb09b618346768637039624740238263179d006e000866d103a27f455289590c56043c48e894f17a6256c00d8903005301240e88ce309b6048a004c0010cda20744fe885112b2004c23e8627103608c40148d4b006e257430580030012256c0f0816919ad00de000806d05e2070408785fb04ee37c45e68ed1006b01f47784029800211f4313881b00da00840408df0803b182c5704013929a02844ab8959003a004c292866d102e2b045308a9715e204344a98eb9006a254200ec00100260074336881515f60d844a983c109ba281c481401d92b21274336881d102a27f40008b7f0026240c4a98afb129e400c3528f62802702844a6895712b20c9c3368817103a10ec3c589fd000a2b042928a97021a2bc4530801306c2254442b8027003a2cec34d84bb0e09009e002880b064a1f2a00ec001000a047c2d98525129e0d34421801b1206007448e804104f2058c08a8376803b067c43b84c107cd006e00084c50d7605fc15d848509561472009c0a1129a004c336800100362074552881715820d844ac891d12ae18ac1e08d4b03a232bc48181fd18d2253a00dc81d13fa00846f840138026028200bc001037606c470d858a802711f4000836112b2255c4a6866d078209e440b8a97002611442568e1b1676227c17885b315ee1f32009c0010cda205c56082790572149419f8cb30a8a16cc08f819b1c56336c0e58f73007e01da002c28d0003001400082b0800b00140098001002e25c405480010de5004e0008190800b24dc000c027000a00040fc803d1b8d000600280370026009c000801d002e09140ca803d003607740fb81ff058e12c47e882c305060a7435384df07760164105882f1746332a00dc017000a11f400d868f09e60a8401484d9049611cc23a810106fe2ef46be821b05ad00f6002801700261a3c18740378026) (ReplayFast.packedGroup 6 0x19ac40b8a97113e052c56085e7103a2a9402884b901ba08ec11f8fd9121e24a445c897c819f001c05ec203004e0352040c0310122047c05480810cd6308c40b881515822a5c57d85e7113e12b40a5808f096a037411f80bd016a116419f8591013902f608f8031184619ac40b8ac10bce2a5c44f814b096a037411f881515f602f4598809c810300ac35d80a9023e001c051803108fa060419680110cda2cec17f8817103e12b40b88ac1157235cc04080b5122624b45908980817b00c470a40ad88820372054c0070146022e35d811480c30ce44c7402b812200ac338881d13fa3a9c338881715822bc454b8bdf023e2cec611810d1e4601560a580dc809b12b4026403582160604056402b81222f7c08f802b006a07843368b3b102e2b045308a970d3625ac4b2814b10ce01540868b6700c2275a015c035000e080c0488bdf023e19ac611881715822a5c1d38af1113e12ec25c802a804f19ac40b8a970962009c34c402b81ba043411b89b3136a3ab41d64027884612c43358b4d16f2205c121802b0792009a01fc4b7096a150c08680e70312061c37c8429093616a44cf4035806a022c01f81e101222f7c21a866d1676205c40e881515822a5c4fe8af10d36052c4b58f23021a150c073818503121be409d8429062100d60488bdf000e03f40cd808b007e19ac40b881d158227f401a409d921e06644cd408b807e02445ef809d015211f404540a997be26d475680ce81172cec33684ad102e022c228409d97be027422e803f086a0784336881716762b04578896b152e1a6c0a58ac10a86043479180e7059610cc0c487b8813b00fc003811100ee2cec256804b88fa048201fc091023d00c6018803e808700144914031811e012c0218031000e1a3c2c7409b933a000c4cf407f931e000c4c840618312039a025c00700fe0354025809d00860c3459d404b81fe001c021803100fe035404e804b0b9a16dc33688170f6a298404d8b4d04862594211844500c101fe01880a9011e02f40938b3b096201fc4c94127817a2cec07f808f015200c402581e109622174053898c817b023c0548031156612c421182750b2e03fc02585c70b9a173c434866f169a205c3da8060815300c400380bd19aa12b459d868f04e9018607f8b09028e018410787950dfe12440544005800a0632053c005014d00ce00280328003075c000412595aa000207cc0f90001048e540800082430f84000411b82c6000208ac1970001044e1e08000822322ac000410f90320002080c10f000103f641e800080fb01f400040cd819a000207dc821000103d6313800081e31ce400040ef961e0002074c2ed0001039e00281aa81c3400400040dd800a1c1206dceff00010366167800081af393400040d3800a1b3a065cdeb000103266f68000818f230400040c590120002061c2f3000102fe06e8000817b036c00040b781ae0002059c00505bd02c6156800081570aa400040a9800a031a052c2eb0001028e171800081430704000409f837e0002046c2b90001022615d8000806300c401fc043032100c6003808d008618ac07f808f006200fc0448964807f00042bd8f9901b630946f581ae8063023c003808d007e010c315866d103a27f404f809d0d1e00c466684dd03f5027e021896501fe022204ec001090a036c3bb80d906ba08aa04ac97713123e2475f873a807f000415f803e811b010c0c8808d0cda205c54b8007011e025404dc043061902363368817152e001c04684ad012b1a3c44f408d96fe0002044c4b10846022200cc0050972308c0a5846b10ce3f641a3843d077a08fc00c89d680a3179c4c685c50275010e00082bb000e0b8c02882a920361cdc0668043011a023c33e8091043a09a45d08779026e13642428ba88087000415d800705c6014415480b520361cdc0668e59011a023c335881714c21f2c04880431caa05541bf86a7090a1352048c68f000d018e40e89fd124225fc5e9898080a300040038e59057602340318091047a0304081867d03920254211817f0cda01440e98305102e20542a69015115a2b0405a8e990242082c242853d026d025600080071cb20234048802101c10246000808d00c6001c72c80ff011e012c048807f800a2174491818d131901ce03f887480c700040038e59040602540e98305011a19f4081823d03c20aec171866b102e207440a8ac114c22e8c3c580d50846153418488ad016a0abc0cd82c118f62d7c2ae85cb00c6082c039877d0a7a183c316837b1c15009e5308a97004d0256000808d000e396410180ff011e012c048c4b1084619ac4ed8b79102e21a44be834914c22a5c01385cf11e1023e06a8006811b000400382bb05c605fc35d831c81132de4015802c80eb1bac00040478af61aec023841d0bda1952023c0010af6017c3d1403780020f041388277006e10b40388f8505f500de263859e806b150c75a4023800240cc0118034800f001c0504035800240cc53282ab05660f74027806f02ce09442824007800e2532004c0010afe09fa003c007006e19b440b8a61152e00244a884b110162cec1218046801300dc336881d1746205c54b8007011a1a6c34c814b004200144ae895112b61dac3038ae11ed1001e01a8007003a00241b68001000e19c42d98b3b095a35c406e8074806b00241b6808f000e007401b86710012)))) (q (q (ReplayFast.packedGroup 6 0x6a00cc00302a2053c00b800b00320b1c089816b004607e4214883703fd008e0018007022605440a782c70d76149401a847d054200bc0078bd30fbe2b041d38b31113a16940cd833f0422114470d80e310fd0066003800302a21a3c150802f0032077425884230037000c2be40198006006423e842f03fd005e06a800b80060fc2004c0030585001e00181f6800b02fc00d4003800606440188003039e00240e48671001619f440e8ba3047a001400380c50182023c7228017071e0eec048821d06961de427c90170c5e0c1c105400b80060024338881515f620745528005004606442bd805f0062073c00380a3018a1a3c060808f033204dc00f86bb1422074c077819b053e22e4005812d04c61dbc2fd86568047000c0c880030ce220744fe8005000e03141474009800606440018031000a00240e981cf047a001c06280c10092008c33e8673103a207c5d1878b1572024410e834b0ef2405c65d8ced071e0c2c10087c9004a03ac09b805b09c500960e981cf0182012408381410665008e00380c5014615ec612868f00a1002607b8003000a001c06280c1035200241a280911d760872004c003000a023c04882d109ba0102001c091011e000c00480310cda207c55c8025004d00260018009011e18ac0168964800700240478091006219b440f8ab9000a000c012804d004619b440e8aa5102e2a5c018896f120a247c4b1803f12e100260478091006219b440f8ab9004a00cc004802780520424336881d1746205c54b802717fa2e34303814b009500a60168992804f19b440b8a970062271448989910212202c01488f0801300cc0018007000a0024051808f012219b440a8afb0c5615ec016805f004e007c0778055853e002c09685fb081500fe0848bfd171a024c02a4033800a000c21a8009011e0244018866d103e2ae40128815103a2e8c40b8a9700ae016c0348109007e2e845fe8b8d0c0e242c492897902962b84019403f8062244c01f899e80b7001c0518031065a010c23e806d01420ecc05888bf00fa3b540ed80fb0306037a02bc0070012028c2bd8c2500a3017c03780bf01620144043855111950146051857b00be309403780bf021e002400f8229025a03a2026c031000e15ec0158c2500be0b34065806f017e02aa025cae101b900fe496805b130100a600b80d2804f00c44c481991211000e003802901223d4c00180af0095000e04880290cda205c54b8a61000a001c00180c5011e009c026803f0962108c40588f1002e111404180d2809b00140038029012219b400180c5011e207c55c8817152e00c423e804301ea08c40b480f1004a16cc59d869b096e12d406e400392da25bc00189708097026c4d0403f80fe264a014c0290c56001c01680d4805319b440e89fd012200fc0148095131d00a601f8091005219b440e89fd000a001c015804b000e02bc666404b933a3e2c76b403f80520014018800712ca00ac166803f008711f407a82e8807f01b405080c88057027c2c481250ab617ec05f80da805319b40028007018a00ac0488031103e2ae401380250052205440b8a9714c200fc495899d1e3223b4075838f0e2e05cc083804900c500fe40e89fd102e00fc29688a50c0a0a4201fc81515f624b44cf88410d4a0262014c0070c5600ac3368005018a0244013845d00c600b4336881d0f16205c54b8029125626f4024876b007e184c068403f903a1e2c1c78797082e330c19d8782805319b440e89fd154a00a440e89fd125a0cdc032402d806219b440f8ab9004a205c54b8a610962108c405802d1676336474783c901a500ae0028007018a19b4048802b01aa205457d881d13fa00c408b834f09ba2672015c005000e0314048801300c1009e40e89fd006224440e38912802f108c2ca4005800a064400281030122087400b867d059219ac40b83a7042a11c411a8778802f0014048821d002e0724081808f084602a4060866d1c0a205c40e8ac114c21e2c5b18441000a005c0e484230c5600c40e78103047a0a24145807b0966112c105879903a5005e00280170cfa001c336868f012d006608880770996048200bc0050322023c00b80050062073c05480c103a619c440a881f15f62ae400c80490d76001c051847d03020cb400882ff02e2041c59080e5016a11d41358d72802f005c0028190802f023c00281a90122097c003808d01fa031c00b81d306ea0d4200cc199026d001601380050cd6205c5608a9700e60064048889f011e12c44c68043132500660f080050cd6205c54b802b0122227c4b5830d000a19ac40b8a97113e009c76d811f158201cc00c80508057001c05e8005886a023c002803f011e024408f80270056001c026866d1676015c40b84ad096e12d4560807301ba08c423e832d08a203d408e89e300de204409080111fc6000201fc08f0122009c025858f0122047c02581e1011e009c0188077077219ac40b881d102a308c5608a97074e2e8c57d8073113e01e425b80dd15c231dc2fe803f033231ca025c02b000e012c026c0270122047c0268b3a8097028c046811100ee02ac03e835706fe0cf41e8804a800b009c018866d102e20545608afb00e601e404e8005014d009e1fe80810cd6205c5608a970122047c44f8c230bce052c06780e7004e12d44c68991015a248a073c03101020244067811f1846) (ReplayFast.packedGroup 5 0x4416386a717a61f7c3f08a970ffa332c65d862f171a2ff4361801b114500460008003052a03141f8400f97a61a9c3f083e4800b000400182448003000c15880070006004c150800103ba00440fc8421001e001404282c70af6005425884dd03fe03bc00c816b00922104075884f0f5e02e453087b5189a2da424f8329073e014a00cc6bb001e0014042857b011205fc023876f00ea17b431d841d1726147c1ac816d019a046200ac0030002004400780050af6017c216805d0bf6030c038805900d60fc2008c00f000a02142bd805f0002007c077801100260db4051805480270014007868f06850046000800f000a15ec077805f085a008401e400580060ac40038003002207e4006800103ba00142588423029e13740ff833519b21a0c3d087a506d62bec3b8882d008a31bc07684a10d3e05ac07282d9027a02240bf808b186604641638277016a02dc2c6806f07721b1a008c0070006053c00081dd000a12c4007833519b21e9c4fb800d03fe1e94416869f05b2022c16385410a5215240d287ab0e1e1e2c3d0877108ba108c2ae807102d6012465c89f107da0dec3bf8767016500360018521005d001600182b10006001c004814f00020774315800503f200440b580eb03fe0cd40278013058e002c347800d05420f5c2b78039041a12e43e887d915f61e346aa801507cd004e35d8001001e160c04682790236038432e842d00b21dba008c003000a00dc18f80a307e10016001800703fe00140b58011058e053c000833503ba18ac01082a1005e0f5c01c82d30fb21e3463183e707d60e3c3cb4011801e001402784c50d76160c04682790236038432f865d085a1dbc0bb8d64800b131435d808902fe1214284851d083a10b406b82771865000600182b10006003c0008c250af6017c037800501ae043c70d817d08b205841ad812d07e1000600182b1000e000c005801302d6053c35d80a303fe005c00081f909ba10a40758b550f5e1edc560870f022a0b1c0248105016a02c40cd8b3101e50006007800b00260cb423e8181002203d400c80f90442000200cc37f1f2211da009c00302260ac2007c0030562000c0038017004600bc0078151054214b400c8101058e004c0ee84b108462a1c5e982890fbe298454b83a70d3e16942d18237073a0e8435487ca8027000c00b8023001e119400c8013001600ac02180a501420362011c68f0015004e001801702a2004c01181f909de0a82011c0030032005c0a8801303f210a400181ff02460b1c00e883702d5004e00980188037001c00484b90976082a00cc0030562001c00180170032077421184b102a2053c005868f005e)) (q (ReplayFast.packedGroup 3 0x3e0118001000600140038011001a002c187801703ba0fc41588013018a0b1c478882f1746332c38686a709be0ffc2d282890075002e00182b1000a0044001800f0026005c00e800b17421de40fc84d9008611f4239847506fe2ef407d8d7c8027008c0018001000e0044002814f061e07fc009882d105e22145d1870d1662349418b8a0f030e1044119803a8027000c008802300020024002800707ae053c00b830f0fae3b6c25b84b501ba2b84680810c8023008c00182a0801f000c1588001000600140038151052a182c00880230542002c062800f058d00460018001000e0014004815103fe182c010825d0542) (q (ReplayFast.packedGroup 1 0xc002801100120034003830f002e002c0ee88f10d4e20bc26f82b117460e3c1dd83f1002603140ff82c7199632ec100800f0a6614d423680bb00cd) (ReplayFast.packedGroup 0 0x230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474028 : (runProg 6 (evenMask 217) (s2474028,get4 s2474028 0) p2474028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h27 h28 h31 h44 h52 h58 h59 h61 h63 h64 h91 h100 h112 h122 h125 h127 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u32 := (R u63 (R u31 (R u27 Z1541 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1547 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1552 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1553 27) 31) 63)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,Z990,(R u71 Z1997 71),Z2804⟩,⟨⟨(R u71 Z310 71),Z3940,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1215,Z2253,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z549 u44 44),Z4016,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1530,(R u112 Z2469 112),Z3417⟩,⟨⟨Z786,(R Z4108 u100 100),Z786,Z786⟩,Z1789,Z2678,Z3645⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3864,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1041,(R u57 Z2067 57),Z2839⟩,⟨⟨(R u1 Z373 1),Z3958,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1307,(R Z2299 u61 61),(R u125 Z3187 125)⟩,⟨⟨Z579,(R Z4036 u100 100),Z579,Z579⟩,(R Z1638 u95 95),(R u112 Z2486 112),Z3486⟩,⟨⟨Z854,Z4128,Z854,Z854⟩,Z1869,Z2712,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3901,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),(R (R Z2140 u44 44) u58 58),Z2890⟩,⟨⟨Z434,Z3976,Z434,Z434⟩,Z1416,(R u112 Z2356 112),Z3318⟩,⟨⟨(R u6 Z644 6),Z4056,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1695,(R (R Z2562 u52 52) u58 58),Z3519⟩,⟨⟨Z889,Z4155,Z889,Z889⟩,(R u6 Z1918 6),Z2760,Z3743⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3919,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1158 u95 95),Z2185,(R u57 Z2926 57)⟩,⟨⟨Z469,Z3996,Z469,Z469⟩,(R (R Z1505 u29 29) u32 32),(R u63 Z2399 63),Z3372⟩,⟨⟨Z682,(R Z4088 u29 29),Z682,Z682⟩,(R Z1742 u100 100),(R (R Z2616 u52 52) u59 59),Z3578⟩,⟨Z951,Z1952,Z2784,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3835,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,(R u71 Z2003 71),Z2809⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3944,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u112 Z2261 112),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4021,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1625,(R u112 Z2473 112),Z3434⟩,⟨⟨(R u1 Z800 1),Z4113,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1803,Z2686,Z3654⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3874,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),(R u57 Z2076 57),(R Z2858 u127 127)⟩,⟨⟨(R u1 Z385 1),Z3962,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1318 u89 89) u122 122),(R u125 Z2305 125),Z3301⟩,⟨⟨Z609,Z4041,Z609,Z609⟩,(R u1 Z1647 1),(R u57 Z2496 57),Z3495⟩,⟨⟨Z863,Z4134,Z863,Z863⟩,Z1883,(R Z2725 u61 61),Z3713⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,(R u70 Z1095 70),Z2154,Z2897⟩,⟨⟨Z443,Z3982,Z443,Z443⟩,Z1420,Z2361,Z3323⟩,⟨⟨(R u6 Z651 6),Z4060,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1704,(R (R Z2567 u52 52) u58 58),Z3546⟩,⟨⟨Z897,Z4160,Z897,Z897⟩,(R u6 Z1924 6),Z2765,Z3754⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3925,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1187 u23 23) u32 32),(R (R Z2194 u44 44) u59 59),Z3052⟩,⟨⟨Z478,Z4002,Z478,Z478⟩,Z1511,(R u112 Z2412 112),Z3378⟩,⟨⟨(R u71 Z723 71),(R Z4093 u32 32),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1746,(R Z2620 u59 59),Z3601⟩,⟨Z963,(R u7 Z1967 7),Z2788,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,Z2017,(R u63 Z2817 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1275,(R Z2273 u100 100),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z565,Z4026,Z565,Z565⟩,Z1629,(R u112 Z2477 112),Z3441⟩,⟨⟨Z814,Z4118,Z814,Z814⟩,(R Z1822 u52 52),(R Z2697 u100 100),Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3878,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1057,(R u57 Z2083 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3968,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u31 (R u27 Z1333 27) 31),Z2335,Z3305⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,(R u1 Z1655 1),(R u57 Z2503 57),Z3505⟩,⟨⟨Z873,Z4138,Z873,Z873⟩,(R Z1901 u69 69),(R Z2749 u113 113),Z3719⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3911 u29 29),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1103 70),(R (R Z2164 u105 105) u122 122),Z2902⟩,⟨⟨Z453,(R Z3988 u29 29),Z453,Z453⟩,(R Z1424 u91 91),(R u112 Z2369 112),Z3331⟩,⟨⟨(R u70 Z667 70),(R Z4079 u29 29),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1715,Z2586,Z3566⟩,⟨(R u27 Z907 27),(R u70 Z1940 70),Z2770,Z3775⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3929,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1198,Z2214,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z501,Z4006,Z501,Z501⟩,Z1518,Z2421,Z3385⟩,⟨⟨Z739,(R Z4098 u32 32),Z739,Z739⟩,Z1752,(R (R Z2641 u113 113) u123 123),Z3620⟩,⟨(R (R Z975 u28 28) u52 52),(R u7 Z1974 7),Z2793,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3860,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1032,(R u112 Z2039 112),Z2833⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3954 u32 32),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1292 u28 28) u58 58),Z2280,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z574,Z4030,Z574,Z574⟩,(R Z1634 u95 95),(R u112 Z2482 112),Z3470⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4123,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1852,Z2701,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),Z2124,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z425,Z3972,Z425,Z425⟩,Z1412,Z2346,(R u112 Z3309 112)⟩,⟨⟨Z633,(R Z4051 u100 100),Z633,Z633⟩,(R u65 Z1673 65),Z2547,Z3512⟩,⟨⟨Z880,Z4150,Z880,Z880⟩,Z1905,Z2756,Z3733⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3915 u100 100),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1146 71),(R (R Z2168 u105 105) u122 122),Z2908⟩,⟨⟨Z460,(R Z3992 u100 100),Z460,Z460⟩,Z1481,Z2382,Z3339⟩,⟨⟨(R u70 Z674 70),(R Z4084 u29 29),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1725,(R (R Z2592 u113 113) u122 122),Z3572⟩,⟨Z931,(R u70 Z1947 70),Z2780,Z3782⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3933,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1207,(R Z2221 u123 123),Z3097⟩,⟨⟨(R Z521 u91 91),Z4010,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1523,(R u112 Z2464 112),Z3403⟩,⟨⟨Z777,(R Z4103 u100 100),Z777,Z777⟩,Z1768,(R (R Z2646 u113 113) u123 123),Z3639⟩,⟨Z979,(R u71 Z1988 71),Z2800,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3831,(R u1 Z7 1),(R u1 Z7 1)⟩,Z992,(R u71 Z1999 71),Z2806⟩,⟨⟨(R u71 Z311 71),Z3941,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u27 Z1220 27) 57),(R u112 Z2255 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4018 u29 29),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1531,(R u112 Z2470 112),Z3424⟩,⟨⟨Z792,(R Z4109 u100 100),Z792,Z792⟩,(R Z1794 u100 100),Z2680,Z3651⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,Z1043,(R u57 Z2070 57),Z2844⟩,⟨⟨(R u1 Z376 1),Z3959,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1309,(R Z2300 u61 61),(R Z3210 u122 122)⟩,⟨⟨Z580,Z4037,Z580,Z580⟩,Z1639,(R u112 Z2487 112),Z3488⟩,⟨⟨Z856,Z4129,Z856,Z856⟩,(R Z1874 u5 5),(R Z2721 u61 61),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),(R (R Z2141 u44 44) u58 58),Z2891⟩,⟨⟨Z437,Z3979,Z437,Z437⟩,Z1417,(R u112 Z2357 112),Z3319⟩,⟨⟨(R u6 Z647 6),Z4057,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1696,(R (R Z2563 u52 52) u58 58),Z3521⟩,⟨⟨Z892,Z4156,Z892,Z892⟩,(R u6 Z1920 6),Z2761,Z3746⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3920,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,Z2188,(R u57 Z2927 57)⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,Z1508,(R (R Z2404 u15 15) u48 48),Z3373⟩,⟨⟨(R u71 Z714 71),(R (R Z4090 u32 32) u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1743 u100 100),(R Z2617 u52 52),Z3579⟩,⟨Z952,Z1958,Z2785,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3837,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,(R u71 Z2004 71),(R u63 Z2811 63)⟩,⟨⟨Z315,Z3945,Z315,Z315⟩,(R u57 (R u27 Z1232 27) 57),(R u112 Z2262 112),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z556,Z4022,Z556,Z556⟩,Z1626,(R u112 Z2474 112),Z3436⟩,⟨⟨(R u1 Z804 1),Z4114,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1812,Z2688,Z3656⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3875,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1054 u69 69),(R u57 Z2078 57),Z2859⟩,⟨⟨Z391,Z3965,Z391,Z391⟩,(R (R Z1319 u89 89) u122 122),(R Z2324 u105 105),(R u112 Z3302 112)⟩,⟨⟨Z610,Z4042,Z610,Z610⟩,(R u1 Z1649 1),(R u57 Z2497 57),Z3498⟩,⟨⟨Z866,Z4135,Z866,Z866⟩,Z1884,(R Z2726 u61 61),Z3715⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,(R u70 Z1099 70),Z2156,Z2898⟩,⟨⟨Z446,Z3983,Z446,Z446⟩,Z1421,(R u112 Z2366 112),Z3325⟩,⟨⟨(R u6 Z653 6),Z4061,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1705,Z2579,Z3550⟩,⟨⟨Z898,Z4162,Z898,Z898⟩,(R u6 Z1925 6),Z2766,Z3756⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1191,(R (R Z2195 u44 44) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z484 27),Z4003,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1512,(R u112 Z2413 112),Z3380⟩,⟨⟨(R u71 Z727 71),(R Z4095 u32 32),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1748,Z2626,Z3602⟩,⟨(R Z972 u28 28),(R u7 Z1968 7),Z2790,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1025 u5 5) u23 23) u29 29),Z2023,(R u63 Z2820 63)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3951 u29 29),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1277,Z2276,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z566,Z4027,Z566,Z566⟩,Z1630,(R u112 Z2478 112),Z3443⟩,⟨⟨(R u65 Z821 65),Z4119,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1823 u44 44) u52 52),(R Z2698 u100 100),Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3879,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1060 6),Z2086,(R Z2882 u52 52)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3969,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u31 (R u27 Z1334 27) 31),Z2336,(R u112 Z3306 112)⟩,⟨⟨Z619,Z4046,Z619,Z619⟩,(R u1 Z1658 1),(R u57 Z2505 57),Z3508⟩,⟨⟨Z875,Z4147,Z875,Z875⟩,(R Z1902 u69 69),Z2753,Z3721⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3912 u29 29),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,(R Z2165 u105 105),Z2904⟩,⟨⟨Z454,(R Z3989 u32 32),Z454,Z454⟩,(R Z1425 u91 91),(R u112 Z2371 112),Z3333⟩,⟨⟨(R u70 Z668 70),(R Z4080 u29 29),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1716,(R (R Z2588 u113 113) u122 122),Z3568⟩,⟨(R u27 Z913 27),(R u70 Z1941 70),Z2771,Z3776⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3930,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1200,(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z504,Z4007,Z504,Z504⟩,Z1519,(R Z2434 u127 127),Z3386⟩,⟨⟨(R (R (R Z763 u15 15) u32 32) u48 48),(R Z4099 u32 32),(R (R (R Z763 u15 15) u32 32) u48 48),(R (R (R Z763 u15 15) u32 32) u48 48)⟩,Z1754,(R (R Z2642 u113 113) u123 123),Z3632⟩,⟨(R (R Z976 u28 28) u52 52),(R u7 Z1976 7),Z2794,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R u112 Z2045 112),Z2835⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3955 u100 100),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1293 u28 28) u58 58),Z2281,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z575,Z4032,Z575,Z575⟩,(R Z1635 u95 95),(R u112 Z2483 112),Z3471⟩,⟨⟨Z845,Z4125,Z845,Z845⟩,Z1857,Z2703,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),Z2126,Z2887⟩,⟨⟨Z428,Z3973,Z428,Z428⟩,Z1413,Z2348,(R u112 Z3310 112)⟩,⟨⟨(R u6 Z638 6),Z4052,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u65 Z1679 65),Z2548,Z3514⟩,⟨⟨Z882,Z4151,Z882,Z882⟩,(R u6 Z1912 6),Z2757,Z3735⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z3916 u100 100),(R u6 Z260 6),(R u6 Z260 6)⟩,(R u71 Z1148 71),(R Z2169 u122 122),Z2909⟩,⟨⟨Z463,Z3993,Z463,Z463⟩,Z1499,Z2393,Z3341⟩,⟨⟨(R u70 Z676 70),(R Z4085 u29 29),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1727,(R Z2593 u122 122),Z3574⟩,⟨Z937,(R u70 Z1949 70),Z2781,Z3783⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3934,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1210,(R (R Z2222 u105 105) u123 123),Z3098⟩,⟨⟨(R Z525 u91 91),Z4011,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1525,(R u112 Z2465 112),Z3410⟩,⟨⟨(R u112 Z778 112),(R Z4104 u100 100),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1772,Z2674,Z3641⟩,⟨Z986,(R u71 Z1991 71),Z2801,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3832,(R u1 Z10 1),(R u1 Z10 1)⟩,Z998,(R u71 Z2000 71),Z2807⟩,⟨⟨(R u71 Z312 71),Z3942,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1225 57),(R u112 Z2256 112),(R Z3104 u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z4019 u32 32),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1532,(R u112 Z2471 112),Z3432⟩,⟨⟨(R u1 Z795 1),(R Z4110 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1795 u100 100),Z2682,Z3652⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3868,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1048,(R u57 Z2072 57),Z2845⟩,⟨⟨(R u1 Z377 1),Z3960,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1312,(R Z2301 u61 61),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R (R (R Z601 u5 5) u15 15) u29 29),Z4038,(R (R (R Z601 u5 5) u15 15) u29 29),(R (R (R Z601 u5 5) u15 15) u29 29)⟩,Z1640,(R u57 Z2490 57),Z3489⟩,⟨⟨Z858,Z4130,Z858,Z858⟩,(R Z1875 u5 5),(R Z2722 u61 61),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),(R Z2142 u58 58),Z2893⟩,⟨⟨Z440,Z3980,Z440,Z440⟩,Z1418,(R u112 Z2358 112),Z3320⟩,⟨⟨(R u6 Z648 6),Z4058,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1699,(R (R Z2565 u52 52) u58 58),Z3524⟩,⟨⟨Z894,Z4158,Z894,Z894⟩,(R u6 Z1921 6),Z2762,Z3749⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3921,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1176,(R (R Z2191 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,Z1509,(R u112 Z2409 112),Z3375⟩,⟨⟨(R u71 Z717 71),(R Z4091 u32 32),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1744,(R (R Z2618 u52 52) u59 59),Z3598⟩,⟨Z954,(R u7 Z1962 7),Z2786,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3839,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z2005,Z2812⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1269,Z2265,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z559,Z4023,Z559,Z559⟩,Z1627,(R u112 Z2475 112),Z3437⟩,⟨⟨(R u1 Z806 1),Z4116,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1820 u44 44) u52 52),Z2691,Z3658⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3876,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1055 u69 69),(R u57 Z2080 57),Z2862⟩,⟨⟨(R u65 Z396 65),Z3966,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),Z2329,Z3303⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,(R u1 Z1650 1),(R u57 Z2499 57),Z3500⟩,⟨⟨Z868,Z4136,Z868,Z868⟩,Z1886,(R u125 Z2728 125),Z3716⟩⟩,⟨⟨⟨Z164,Z3907,Z164,Z164⟩,(R u70 Z1100 70),Z2158,Z2899⟩,⟨⟨Z450,Z3984,Z450,Z450⟩,(R Z1422 u91 91),(R u112 Z2367 112),Z3326⟩,⟨⟨(R u70 Z661 70),(R (R Z4077 u29 29) u32 32),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1707,Z2580,Z3563⟩,⟨⟨(R u27 Z900 27),Z4163,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u70 Z1935 70),Z2767,Z3757⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3927,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1194,(R Z2196 u59 59),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u27 Z490 27),Z4004,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1513,(R u112 Z2415 112),Z3382⟩,⟨⟨(R u71 Z730 71),(R Z4096 u32 32),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1749,Z2630,Z3603⟩,⟨(R (R Z973 u28 28) u52 52),(R u7 Z1971 7),Z2791,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3858,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1028 u5 5) u23 23) u29 29),(R Z2033 u48 48),(R u63 Z2823 63)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3952 u29 29),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1286,Z2277,Z3158⟩,⟨⟨Z568,Z4028,Z568,Z568⟩,Z1631,(R u112 Z2479 112),Z3446⟩,⟨⟨(R u65 Z824 65),Z4120,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1824 u44 44) u52 52),(R Z2699 u100 100),Z3670⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,(R u6 Z1063 6),Z2117,(R Z2883 u64 64)⟩,⟨⟨Z421,Z3970,Z421,Z421⟩,(R u31 (R u27 Z1339 27) 31),Z2337,(R u112 Z3307 112)⟩,⟨⟨(R Z627 u69 69),(R Z4049 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u1 Z1659 1),(R u57 Z2506 57),Z3509⟩,⟨⟨Z876,Z4148,Z876,Z876⟩,(R Z1903 u69 69),Z2754,Z3722⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3913 u32 32),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),(R (R Z2166 u105 105) u122 122),Z2906⟩,⟨⟨Z457,(R Z3990 u32 32),Z457,Z457⟩,(R Z1426 u91 91),Z2372,Z3335⟩,⟨⟨(R u70 Z670 70),(R Z4081 u29 29),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1718,(R (R Z2589 u113 113) u122 122),Z3569⟩,⟨(R Z921 u23 23),(R u70 Z1944 70),Z2776,Z3778⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z3931,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,Z1202,(R (R Z2219 u105 105) u123 123),Z3095⟩,⟨⟨Z507,Z4008,Z507,Z507⟩,Z1520,(R u112 Z2462 112),Z3388⟩,⟨⟨(R u112 Z772 112),(R Z4100 u32 32),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1760,(R Z2643 u113 113),Z3633⟩,⟨(R (R Z977 u28 28) u52 52),(R u7 Z1977 7),Z2796,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R u112 Z2051 112),Z2836⟩,⟨⟨Z368,(R Z3956 u100 100),Z368,Z368⟩,(R (R Z1295 u28 28) u58 58),Z2287,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z577,(R Z4034 u29 29),Z577,Z577⟩,(R Z1636 u95 95),(R u112 Z2484 112),Z3472⟩,⟨⟨Z847,Z4126,Z847,Z847⟩,Z1860,Z2704,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3899,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),Z2135,Z2888⟩,⟨⟨Z431,Z3974,Z431,Z431⟩,Z1414,(R Z2351 u48 48),(R Z3312 u127 127)⟩,⟨⟨(R u6 Z641 6),Z4053,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1687 u105 105) u113 113),Z2551,Z3515⟩,⟨⟨Z884,Z4153,Z884,Z884⟩,(R u6 Z1914 6),Z2758,Z3737⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3917,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1152 71),Z2170,Z2910⟩,⟨⟨Z466,Z3994,Z466,Z466⟩,Z1500,(R u63 Z2394 63),Z3351⟩,⟨⟨(R u70 Z677 70),(R Z4086 u29 29),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1736,Z2594,Z3575⟩,⟨(R Z945 u91 91),(R u70 Z1950 70),Z2782,Z3784⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3935,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1212,(R u112 Z2250 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z526 u91 91),Z4012,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1526,(R u112 Z2467 112),Z3413⟩,⟨⟨(R u112 Z781 112),(R Z4106 u100 100),(R u112 Z781 112),(R u112 Z781 112)⟩,Z1784,Z2675,Z3642⟩,⟨Z987,(R u71 Z1993 71),Z2802,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,(R u71 Z2002 71),(R u63 Z2808 63)⟩,⟨⟨(R u71 Z313 71),Z3943,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1226 57),Z2259,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z4020 u100 100),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1624,(R u112 Z2472 112),Z3433⟩,⟨⟨(R u1 Z798 1),(R Z4111 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1800,Z2684,Z3653⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3873,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),(R u57 Z2074 57),(R Z2856 u127 127)⟩,⟨⟨(R u1 Z379 1),Z3961,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1317 u89 89) u122 122),(R Z2302 u61 61),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u29 29),Z4039,(R (R (R Z604 u5 5) u15 15) u29 29),(R (R (R Z604 u5 5) u15 15) u29 29)⟩,(R u1 Z1644 1),(R u57 Z2493 57),Z3491⟩,⟨⟨Z860,Z4133,Z860,Z860⟩,Z1881,(R Z2724 u61 61),Z3712⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u70 Z1093 70),(R (R Z2143 u44 44) u58 58),Z2895⟩,⟨⟨Z442,Z3981,Z442,Z442⟩,Z1419,(R u112 Z2359 112),Z3321⟩,⟨⟨(R u6 Z650 6),Z4059,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1701,(R Z2566 u58 58),Z3545⟩,⟨⟨Z896,Z4159,Z896,Z896⟩,(R u6 Z1923 6),Z2764,Z3752⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3922,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1184 u23 23) u32 32),(R (R Z2193 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u27 Z477 27),Z4001,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1510,(R u112 Z2410 112),Z3376⟩,⟨⟨(R u71 Z721 71),(R Z4092 u32 32),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1745 u100 100),(R (R Z2619 u52 52) u59 59),Z3599⟩,⟨Z957,(R u7 Z1965 7),Z2787,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z2011,(R u63 Z2814 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1274,(R u112 Z2268 112),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z564,Z4025,Z564,Z564⟩,Z1628,(R u112 Z2476 112),Z3439⟩,⟨⟨(R u1 Z808 1),Z4117,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1821 u44 44),(R Z2696 u100 100),Z3660⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3877,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1056 u69 69),(R u57 Z2081 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z399 65),Z3967,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),Z2334,(R u112 Z3304 112)⟩,⟨⟨Z613,Z4044,Z613,Z613⟩,(R u1 Z1653 1),(R u57 Z2502 57),Z3501⟩,⟨⟨Z870,Z4137,Z870,Z870⟩,(R Z1900 u69 69),(R u125 Z2735 125),Z3718⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3908,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1102 70),Z2161,Z2901⟩,⟨⟨Z451,(R Z3987 u29 29),Z451,Z451⟩,(R Z1423 u91 91),(R u112 Z2368 112),Z3328⟩,⟨⟨(R u70 Z664 70),(R (R Z4078 u29 29) u100 100),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1710,Z2583,Z3564⟩,⟨⟨Z902,Z4165,Z902,Z902⟩,(R u70 Z1938 70),Z2768,Z3763⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3928,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1196,Z2205,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z496 u15 15),Z4005,(R Z496 u15 15),(R Z496 u15 15)⟩,Z1514,Z2419,Z3384⟩,⟨⟨(R Z735 u95 95),(R Z4097 u32 32),(R Z735 u95 95),(R Z735 u95 95)⟩,Z1751,Z2639,Z3613⟩,⟨(R Z974 u52 52),(R u7 Z1973 7),Z2792,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1031,(R Z2035 u48 48),(R Z2829 u23 23)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3953 u32 32),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1291 u28 28) u58 58),Z2278,Z3178⟩,⟨⟨Z569,Z4029,Z569,Z569⟩,Z1632,(R u112 Z2480 112),Z3469⟩,⟨⟨(R u65 Z830 65),Z4121,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1825 u44 44) u52 52),Z2700,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1065 6),Z2122,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z424,Z3971,Z424,Z424⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2339,Z3308⟩,⟨⟨(R Z628 u69 69),(R Z4050 u32 32),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u65 Z1670 65),Z2541,Z3510⟩,⟨⟨Z878,Z4149,Z878,Z878⟩,(R Z1904 u69 69),Z2755,Z3724⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3914 u32 32),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R (R Z2167 u105 105) u122 122),Z2907⟩,⟨⟨Z459,(R Z3991 u100 100),Z459,Z459⟩,(R (R Z1475 u89 89) u95 95),Z2380,Z3337⟩,⟨⟨(R u70 Z673 70),(R Z4083 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1724,(R (R Z2591 u113 113) u122 122),Z3570⟩,⟨Z928,(R u70 Z1946 70),Z2777,Z3780⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3932,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1204,(R (R Z2220 u105 105) u123 123),Z3096⟩,⟨⟨Z513,Z4009,Z513,Z513⟩,Z1522,(R u112 Z2463 112),Z3390⟩,⟨⟨(R u112 Z775 112),(R Z4102 u100 100),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1763,(R (R Z2644 u113 113) u123 123),Z3635⟩,⟨Z978,(R u7 Z1978 7),Z2797,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,(R Z2060 u100 100),Z2838⟩,⟨⟨(R u1 Z370 1),Z3957,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1306,(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z578,(R Z4035 u32 32),Z578,Z578⟩,(R Z1637 u95 95),(R u112 Z2485 112),Z3477⟩,⟨⟨Z849,Z4127,Z849,Z849⟩,Z1866,Z2706,Z3703⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3900,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1074 6),(R (R Z2138 u44 44) u58 58),Z2889⟩,⟨⟨Z433,Z3975,Z433,Z433⟩,Z1415,(R Z2353 u48 48),Z3317⟩,⟨⟨(R u6 Z642 6),Z4054,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1693,Z2560,Z3517⟩,⟨⟨Z886,Z4154,Z886,Z886⟩,(R u6 Z1915 6),Z2759,Z3739⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3918,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1155 71),Z2181,Z2911⟩,⟨⟨Z468,Z3995,Z468,Z468⟩,(R (R Z1502 u29 29) u32 32),(R u63 Z2396 63),Z3352⟩,⟨⟨(R u70 Z679 70),(R Z4087 u29 29),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1741 u100 100),(R (R Z2615 u52 52) u59 59),Z3577⟩,⟨(R Z950 u91 91),(R u70 Z1951 70),Z2783,Z3786⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3936,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1213,Z2252,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z527,Z4015,Z527,Z527⟩,Z1529,(R u112 Z2468 112),Z3415⟩,⟨⟨(R u112 Z784 112),(R Z4107 u100 100),(R u112 Z784 112),(R u112 Z784 112)⟩,Z1786,Z2677,Z3644⟩,⟨Z988,(R u71 Z1994 71),Z2803,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474028 ok2474028)

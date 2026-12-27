import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408169) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 136354072559706) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 9961593105864873607174) (lf 3391845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 15906480331) (lf 1941613)) (node (node (lf 118208171548823) (lf 15301910628) (lf 118208171548823) (lf 118208171548823)) (lf 12819259543) (lf 972894631594852500) (lf 132507192074449)) (node (node (lf 6375612447) (lf 16643981329) (lf 6375612447) (lf 6375612447)) (lf 8523341883) (lf 68725718556749) (lf 141304359002361))) (node (node (node (lf 303109) (lf 3277119) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 139654889193596) (lf 26940786647049) (lf 26940786647049)) (lf 44535120453701) (lf 61029808136231)) (node (node (lf 1187977) (lf 3211631) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 14027448519) (lf 15906676941)) (node (node (lf 101715094462613) (lf 11274616839) (lf 101715094462613) (lf 101715094462613)) (lf 136901614182553) (lf 999917878962176198) (lf 3080313)) (node (node (lf 1318945) (lf 139649252048936) (lf 1318945) (lf 1318945)) (lf 175926021685296) (lf 14832803997) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3457353) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123400) (lf 128107668971721) (lf 128108608659625)) (node (node (lf 14161240211) (lf 3162491) (lf 14161240211) (lf 14161240211)) (lf 12148170915) (lf 132505178595529) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 15435874311) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844155546) (lf 16711885013) (lf 745531)) (node (node (lf 12013887651) (lf 125356808634426) (lf 12013887651) (lf 12013887651)) (lf 46734412128323) (lf 17114587355) (lf 3326221))) (node (node (node (lf 1286289) (lf 3539285) (lf 1286289) (lf 1286289)) (lf 4094042157) (lf 13893198019) (lf 136904835670185)) (node (node (lf 99516339658901) (lf 1187973) (lf 99516339658901) (lf 99516339658901)) (lf 103916265447589) (lf 1744981) (lf 16040911023)) (node (node (lf 6241624093) (lf 12482723857) (lf 6241624093) (lf 6241624093)) (lf 95509714816837451367415836) (lf 121510733439179) (lf 1153060608667254972)) (node (node (lf 125905692565667) (lf 119860995244116) (lf 125905692565667) (lf 125905692565667)) (lf 125908377215173) (lf 14967054545) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 131956697071716) (lf 11745435815) (lf 11745435815)) (lf 127007486189767) (lf 195719848296484)) (node (node (lf 1302663) (lf 3539301) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 14832738501) (lf 68727060930637)) (node (node (lf 14429708439) (lf 16107217008) (lf 14429708439) (lf 14429708439)) (lf 101167016493206) (lf 52232641372183) (lf 141303419347121)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 12819325103) (lf 12839492372788972978204) (lf 17249067257))) (node (node (node (lf 1351813) (lf 3408193) (lf 1351813) (lf 1351813)) (lf 1333091880732508168) (lf 1477220814650114056) (lf 1612349146650951718)) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (lf 7583703087) (lf 14966972619) (lf 139104396091621)) (node (node (lf 119309428072601) (lf 12482723847) (lf 119309428072601) (lf 119309428072601)) (lf 105016045559987) (lf 999917328870719638) (lf 141303956054201)) (node (node (lf 10805829789) (lf 117659824472116) (lf 10805829789) (lf 10805829789)) (lf 175925887369248) (lf 139103053717661) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 3244363) (lf 110512261243017) (lf 110512261243017)) (lf 11745468587) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 16174948553) (lf 13503584176538181550126)) (node (node (lf 120407194820755) (lf 16643981319) (lf 120407194820755) (lf 120407194820755)) (lf 4094124085) (lf 136903762026649) (lf 8389500989)) (node (node (lf 55528088969251) (lf 138550948364346) (lf 55528088969251) (lf 55528088969251)) (lf 55530505183301) (lf 14967038111) (lf 3260687))) (node (node (node (lf 1417349) (lf 3473751) (lf 1417349) (lf 1417349)) (lf 7315365933) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 6641530511650192507012) (lf 12080685108) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163571364) (lf 186922681532436) (lf 140203773452463)) (node (node (lf 14832345243) (lf 14227767313) (lf 14832345243) (lf 14832345243)) (lf 139100906021037) (lf 122610245066907) (lf 8523604031)) (node (node (lf 125906229469349) (lf 136353669906516) (lf 125906229469349) (lf 125906229469349)) (lf 8412670170696942895236) (lf 14966988961) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 136354877866086) (lf 127005338427555) (lf 127005338427555)) (lf 127008023044291) (lf 128108474179749)) (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 1695823) (lf 13429734148748914294828)) (node (node (lf 13745439023113) (lf 16912523388) (lf 13745439023113) (lf 13745439023113)) (lf 12416622745) (lf 1540282755446259734) (lf 9445818464106941382832)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 14832853149) (lf 17249050865))) (node (node (node (lf 188423) (lf 3547567) (lf 188423) (lf 188423)) (lf 128105521160359) (lf 119310502125765) (lf 130857454854342)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 7583703081) (lf 16040845519) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 14227767303) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648923) (lf 119311441764505) (lf 136904768684216)) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (lf 13624713411) (lf 69825364451415) (lf 3178761))) (node (node (node (lf 237585) (lf 3244369) (lf 237585) (lf 237585)) (lf 102816082649251) (lf 1486237360290619458) (lf 132506789388489)) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 14295916739) (lf 16175194287)) (node (node (lf 981871590655615122) (lf 17046683655) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504365) (lf 136903761928345) (lf 141304224653533)) (node (node (lf 55528357437477) (lf 119860189937736) (lf 55528357437477) (lf 55528357437477)) (lf 112713432342723) (lf 140202699612375) (lf 3522835))) (node (node (node (lf 1679533) (lf 3244381) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 6241787981) (lf 16040960171)) (node (node (lf 1237015) (lf 13422862408) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 121510330785989) (lf 62129856946225)) (node (node (lf 12684861589) (lf 14630469649) (lf 12684861589) (lf 12684861589)) (lf 851282596235411612) (lf 999920078253867162) (lf 141304358887615)) (node (node (lf 8412526040113556504708) (lf 125358687682646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 47833655337027) (lf 17248755921) (lf 3211553)))) (node (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 138554572243056) (lf 1384489) (lf 1384489)) (lf 8486466154191170060422) (lf 127558718357668)) (node (node (lf 139273) (lf 3195245) (lf 139273) (lf 139273)) (lf 12819226795) (lf 6375989319) (lf 16980517101)) (node (node (lf 1261021641035644936) (lf 1105937) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16711622809) (lf 119311441649815) (lf 2039929)) (node (node (lf 12819095703) (lf 119858042454056) (lf 12819095703) (lf 12819095703)) (lf 4228358193) (lf 139103053766861) (lf 3187075))) (node (node (node (lf 1237127) (lf 3162439) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 128106595147913) (lf 130857387475110)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328720) (lf 62127843418185) (lf 1957999)) (node (node (lf 50031738707987) (lf 14630469639) (lf 50031738707987) (lf 50031738707987)) (lf 105015911211163) (lf 136903762043081) (lf 1024091)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (lf 14161633475) (lf 12913148743045081579550) (lf 3195149))) (node (node (node (lf 368669) (lf 3391829) (lf 368669) (lf 368669)) (lf 837765199746654370) (lf 120410282221763) (lf 128108474212521)) (node (node (lf 99516071190675) (lf 1089543) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136010772) (lf 14430134419) (lf 140203907735759)) (node (node (lf 4093911069) (lf 11274616849) (lf 4093911069) (lf 4093911069)) (lf 4094074909) (lf 12765570287955624935450) (lf 140754468831420)) (node (node (lf 88255274378863047984037892) (lf 136352864600136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907840311491) (lf 140202699579551) (lf 3211543))) (node (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (lf 12684992677) (lf 7315628109) (lf 15973843114)) (node (node (lf 10256524826167014998022) (lf 14362386518) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12819308711) (lf 121510330671253) (lf 1657386792661942320)) (node (node (lf 1302559) (lf 15435874321) (lf 1302559) (lf 1302559)) (lf 1135011022027194524) (lf 1810525) (lf 140754603065534)) (node (node (lf 56627600613411) (lf 139652339056726) (lf 56627600613411) (lf 56627600613411)) (lf 56630687899719) (lf 1153043565163249824) (lf 3211559))))) (node (node (node (node (node (lf 548899) (lf 3424553) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 1302673) (lf 3424613) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 14027432133) (lf 68727060930661)) (node (node (lf 14429659287) (lf 15435874309) (lf 14429659287) (lf 14429659287)) (lf 12819161239) (lf 990909030104334484) (lf 141303419347177)) (node (node (lf 6375596059) (lf 16644186232) (lf 6375596059) (lf 6375596059)) (lf 8523341871) (lf 68725718556701) (lf 141304359002353))) (node (node (node (lf 565253) (lf 3309887) (lf 565253) (lf 565253)) (lf 10920688686960707141640) (lf 44535120453641) (lf 196819964190790)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (lf 1450033) (lf 14966989007) (lf 15906676909)) (node (node (lf 119307817394327) (lf 11275395112) (lf 119307817394327) (lf 119307817394327)) (lf 1116994424494424216) (lf 999917878962176150) (lf 3080313)) (node (node (lf 2214846489) (lf 102266661453876) (lf 2214846489) (lf 2214846489)) (lf 175926021685280) (lf 16980353229) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3490121) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 16174948559) (lf 69826572574767)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (lf 846779546229620890) (lf 14564368537) (lf 1702429936700833850)) (node (node (lf 801734203301724323) (lf 126456320278586) (lf 801734203301724323) (lf 801734203301724323)) (lf 55530505150531) (lf 14967070879) (lf 3162383))) (node (node (node (lf 1417361) (lf 3359063) (lf 1417361) (lf 1417361)) (lf 7315267629) (lf 14698537163) (lf 9150666052579048063176)) (node (node (lf 117108525703317) (lf 10201636888) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 51132995510293) (lf 17114718415)) (node (node (lf 10805813403) (lf 12483436602) (lf 10805813403) (lf 10805813403)) (lf 103916399665325) (lf 121510733439131) (lf 2089087)) (node (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (lf 125908377247941) (lf 17248805081) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 136354743648356) (lf 127005338443943) (lf 127005338443943)) (lf 127008023060679) (lf 1603340847750348836)) (node (node (lf 1433735) (lf 3359079) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 15906480325) (lf 68727060930605)) (node (node (lf 7895918115861830975622) (lf 16643981317) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465954029718) (lf 188022797295686) (lf 141303419314385)) (node (node (lf 10805829787) (lf 17046839422) (lf 10805829787) (lf 10805829787)) (lf 12819325087) (lf 14832853205) (lf 17249067249))) (node (node (node (lf 1613957) (lf 3440961) (lf 1613957) (lf 1613957)) (lf 1333091880732491784) (lf 1477224663142154248) (lf 131407277777063)) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 16040714443) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 12483354682) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105016045559979) (lf 14564384981) (lf 140754200363224)) (node (node (lf 10805829785) (lf 119858847760436) (lf 10805829785) (lf 10805829785)) (lf 1597507) (lf 9298154428528259072156) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 3457357) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (lf 12550824099) (lf 8855378520966094717072) (lf 16175194343)) (node (node (lf 120409073901723) (lf 16644104312) (lf 120409073901723) (lf 120409073901723)) (lf 4094124077) (lf 16711885001) (lf 8389369917)) (node (node (lf 55528357404707) (lf 139650460008506) (lf 55528357404707) (lf 55528357404707)) (lf 55531042054213) (lf 17114587343) (lf 3293455))) (node (node (node (lf 1679493) (lf 3490135) (lf 1679493) (lf 1679493)) (lf 11879686315) (lf 5436448843) (lf 9150666052579047833768)) (node (node (lf 7822122132367603810436) (lf 12482723845) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163571348) (lf 1531274456545656852) (lf 9372026984762097385646)) (node (node (lf 10805813397) (lf 14228267092) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 122610245001371) (lf 69826438225983)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172895966150788) (lf 17248805025) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 138553901154406) (lf 15503515811) (lf 15503515811)) (lf 127008023109831) (lf 130307497435301)) (node (node (lf 1695919) (lf 3506535) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 5436465223) (lf 13429788193594314162220)) (node (node (lf 18143619768329) (lf 17046683653) (lf 18143619768329) (lf 18143619768329)) (lf 16711622837) (lf 122610110882003) (lf 9445818463007429755056)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 17114325167) (lf 121510733455565) (lf 17249018097))) (node (node (node (lf 319495) (lf 3490115) (lf 319495) (lf 319495)) (lf 128104447402121) (lf 128106595147973) (lf 130857454854310)) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 8781650092566125297862) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 14228185172) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399583387) (lf 14564384969) (lf 1153058409375531192)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (lf 14161584323) (lf 52232909938719) (lf 3211529))) (node (node (node (lf 368657) (lf 3260753) (lf 368657) (lf 368657)) (lf 11745452195) (lf 113813212455107) (lf 132506789388457)) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (lf 169328817643556) (lf 14295916691) (lf 140203907735783)) (node (node (lf 981886983952621714) (lf 17046757502) (lf 981886983952621714) (lf 981886983952621714)) (lf 33539064504349) (lf 9150562459341049888920) (lf 141304224653501)) (node (node (lf 55528894308389) (lf 125357748158536) (lf 55528894308389) (lf 55528894308389)) (lf 117111478853827) (lf 140202699612367) (lf 3195157))) (node (node (node (lf 918828892453732484) (lf 3277149) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 7315529805) (lf 15906463915)) (node (node (lf 47830433718291) (lf 14227767301) (lf 47830433718291) (lf 47830433718291)) (lf 12819308723) (lf 121510330785941) (lf 62129856716849)) (node (node (lf 14832345237) (lf 14630920282) (lf 14832345237) (lf 14832345237)) (lf 1135011022429913260) (lf 999920078253801626) (lf 141304358756543)) (node (node (lf 8412526040113757855876) (lf 126458199326806) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 56629748359235) (lf 17248755873) (lf 3277089)))) (node (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 139654083887216) (lf 26940786663461) (lf 26940786663461)) (lf 8486466157489772093574) (lf 129757741613220)) (node (node (lf 270353) (lf 3309933) (lf 270353) (lf 270353)) (lf 16040452267) (lf 7449731143) (lf 16175177933)) (node (node (lf 1261025489527685128) (lf 1187975) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973658265) (lf 122609976631447) (lf 3080313)) (node (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 4228358177) (lf 139103053766813) (lf 3195139))) (node (node (node (lf 1368199) (lf 3227975) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 128107132035269) (lf 132506789404901)) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (lf 1080961229026295952) (lf 12396576851988690042896) (lf 69826572574823)) (node (node (lf 10404224882845128286226) (lf 14630838362) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 102816351084699) (lf 119311441666201) (lf 1024059)) (node (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (lf 945866985711370435) (lf 12913288357382577569822) (lf 3244301))) (node (node (node (lf 630813) (lf 3424597) (lf 630813) (lf 630813)) (lf 1417261) (lf 13758980291) (lf 136905372803273)) (node (node (lf 117108257235091) (lf 1106053) (lf 117108257235091) (lf 117108257235091)) (lf 103916265447603) (lf 14698569923) (lf 140203907735727)) (node (node (lf 6241394717) (lf 11275477032) (lf 6241394717) (lf 6241394717)) (lf 8389107765) (lf 122610379350227) (lf 140754468700348)) (node (node (lf 95119098552483) (lf 138551887888456) (lf 95119098552483) (lf 95119098552483)) (lf 125908377182403) (lf 9371950412022486253726) (lf 3227927))) (node (node (node (lf 385055) (lf 3342687) (lf 385055) (lf 385055)) (lf 15906218149) (lf 100344827939109294114947140) (lf 130857723052202)) (node (node (lf 10268893331) (lf 14630469637) (lf 10268893331) (lf 10268893331)) (lf 12819308695) (lf 990910679573217476) (lf 1657386792527724592)) (node (node (lf 2214846491) (lf 15436226662) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 51133398294605) (lf 140754602934462)) (node (node (lf 56628003282983) (lf 125358956118106) (lf 56628003282983) (lf 56628003282983)) (lf 56630687883331) (lf 1153043565163184288) (lf 3227943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11342766243) (lf 139652607492186) (lf 11342766243) (lf 11342766243)) (lf 127007083520195) (lf 195720318328900)) (node (node (lf 1433745) (lf 3457381) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 14832771277) (lf 62129722662989)) (node (node (lf 10671546515) (lf 15436128358) (lf 10671546515) (lf 10671546515)) (lf 104465954128038) (lf 990910679573102740) (lf 132507057856721)) (node (node (lf 4228112407) (lf 16912449553) (lf 4228112407) (lf 4228112407)) (lf 8523341855) (lf 12839352759550854397980) (lf 17249067261))) (node (node (node (lf 1122437) (lf 3326271) (lf 1122437) (lf 1122437)) (lf 1333091880732508196) (lf 44535120437257) (lf 196819964190758)) (node (node (lf 1450129) (lf 3342703) (lf 1450129) (lf 1450129)) (lf 3288719401) (lf 16040730831) (lf 16980484301)) (node (node (lf 101715631349909) (lf 12080021511) (lf 101715631349909) (lf 101715631349909)) (lf 1531963) (lf 972895731106496662) (lf 141303956185305)) (node (node (lf 2214830105) (lf 109963242962996) (lf 2214830105) (lf 2214830105)) (lf 1441185969645944864) (lf 16980353181) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 3539273) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1400875) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (lf 1532083) (lf 14027432137) (lf 69826438291535)) (node (node (lf 120409073885339) (lf 16107044871) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 136903762026697) (lf 2072701)) (node (node (lf 1351717) (lf 131953878499386) (lf 1351717) (lf 1351717)) (lf 55531042021443) (lf 14967038159) (lf 3211535))) (node (node (node (lf 1679505) (lf 3408215) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 14698504387) (lf 9150666052579048063144)) (node (node (lf 117110136316053) (lf 11275378728) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 186923151433796) (lf 17114718383)) (node (node (lf 10537361557) (lf 13422362641) (lf 10537361557) (lf 10537361557)) (lf 103916399665309) (lf 121510733373595) (lf 8523735135)) (node (node (lf 99517413531813) (lf 126458065109076) (lf 99517413531813) (lf 99517413531813)) (lf 7822338331541218279556) (lf 14967054497) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 138553766936676) (lf 15503532199) (lf 15503532199)) (lf 118211393151171) (lf 130307766132933)) (node (node (lf 1695879) (lf 3408231) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 15906611405) (lf 68726792429645)) (node (node (lf 1253401) (lf 16644087928) (lf 1253401) (lf 1253401)) (lf 104465551376534) (lf 188022797295638) (lf 9445818464107210014928)) (node (node (lf 10805829783) (lf 102264782405656) (lf 10805829783) (lf 10805829783)) (lf 17114325179) (lf 14832853197) (lf 141304224751857))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (lf 101716168335525) (lf 1477224663142137864) (lf 128108608413863)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 14966972615) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 13422362631) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105016045559963) (lf 119311441764553) (lf 140754200363192)) (node (node (lf 10805813401) (lf 125356405981236) (lf 10805813401) (lf 10805813401)) (lf 1450199766641705027) (lf 1826911) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3178833) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11611234467) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 12550824083) (lf 14430150867) (lf 17114734831)) (node (node (lf 120409073868947) (lf 16912449543) (lf 120409073868947) (lf 120409073868947)) (lf 4094124061) (lf 14564270233) (lf 68726792364093)) (node (node (lf 55528894275619) (lf 116561655005256) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 17114587295) (lf 3326223))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 7315497035) (lf 9150666052578913616040)) (node (node (lf 7822230218758660702340) (lf 12483338298) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 828761849185206420) (lf 119311307530437) (lf 1974385)) (node (node (lf 12684894365) (lf 14362001425) (lf 12684894365) (lf 12684894365)) (lf 139100905971885) (lf 120410684874907) (lf 1720444884026638398)) (node (node (lf 6641602578041397330052) (lf 139652204838996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172896167501956) (lf 14832836817) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 139653412798566) (lf 15503581351) (lf 15503581351)) (lf 7896134315035445444742) (lf 129757943210180)) (node (node (lf 927837191354318982) (lf 3539303) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 6376005711) (lf 13429788191944442740780)) (node (node (lf 18143619751945) (lf 17046741118) (lf 18143619751945) (lf 18143619751945)) (lf 12416524441) (lf 119311441748167) (lf 1728691)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 17114325151) (lf 139103053766869) (lf 1157564759124410608))) (node (node (node (lf 581639) (lf 3195205) (lf 581639) (lf 581639)) (lf 128105521160357) (lf 128107132035271) (lf 1071984270166769830)) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 1712209) (lf 139104127590573)) (node (node (lf 1269787) (lf 14362001415) (lf 1269787) (lf 1269787)) (lf 105015911276715) (lf 16711885015) (lf 1153058409375531192)) (node (node (lf 2885984291) (lf 138550545711156) (lf 2885984291) (lf 2885984291)) (lf 13624729795) (lf 69825364418639) (lf 3227913))) (node (node (node (lf 630801) (lf 3342673) (lf 630801) (lf 630801)) (lf 12550791339) (lf 120410416455883) (lf 136904835899593)) (node (node (lf 83417800140907063963435012) (lf 3539327) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 169328817643540) (lf 14698602707) (lf 132507192058063)) (node (node (lf 1286173) (lf 10200743953) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 1794139) (lf 139104127525053)) (node (node (lf 55528894341157) (lf 126457259802696) (lf 55528894341157) (lf 55528894341157)) (lf 125907571876035) (lf 140202699612319) (lf 3227925))) (node (node (node (lf 253969) (lf 3342685) (lf 253969) (lf 253969)) (lf 12685025453) (lf 6241755205) (lf 16040681643)) (node (node (lf 47830836387863) (lf 14228168788) (lf 47830836387863) (lf 47830836387863)) (lf 12416606375) (lf 117112149942421) (lf 1657386792662171728)) (node (node (lf 14832607389) (lf 15301640209) (lf 14832607389) (lf 14832607389)) (lf 1135011022429913244) (lf 990912328639266970) (lf 140203773386943)) (node (node (lf 1368103) (lf 136353804124246) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 1153043565163249872) (lf 3227941)))) (node (node (node (node (lf 73733) (lf 3391803) (lf 73733) (lf 73733)) (node (lf 22542605918217) (lf 138555109113976) (lf 22542605918217) (lf 22542605918217)) (lf 8486466157489704943750) (lf 1062977070777794724)) (node (node (lf 401425) (lf 3342701) (lf 401425) (lf 401425)) (lf 12819226791) (lf 7449862223) (lf 16175177901)) (node (node (lf 1261025489527668744) (lf 10200743943) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280873) (lf 118211661586583) (lf 3080313)) (node (node (lf 14966841503) (lf 136350717116456) (lf 14966841503) (lf 14966841503)) (lf 4228259873) (lf 14832804045) (lf 3219847))) (node (node (node (lf 1630343) (lf 3375433) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 128107668906181) (lf 136904835916005)) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (lf 1482931) (lf 12396716465226540220432) (lf 62129856897103)) (node (node (lf 10404368998033204142098) (lf 15301640199) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844221098) (lf 136903762043033) (lf 1040475)) (node (node (lf 11476983971) (lf 117660227125306) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 14967070935) (lf 3260685))) (node (node (node (lf 630829) (lf 3473749) (lf 630829) (lf 630829)) (lf 3020251173) (lf 14698520779) (lf 136905372803241)) (node (node (lf 117108525670547) (lf 1187845) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995749) (lf 14698569875) (lf 17114718439)) (node (node (lf 4093878293) (lf 12080021521) (lf 4093878293) (lf 4093878293)) (lf 8389107757) (lf 122610379350219) (lf 1153060608667254972)) (node (node (lf 99517145063587) (lf 139651399532616) (lf 99517145063587) (lf 99517145063587)) (lf 117111747322053) (lf 14967087321) (lf 3277079))) (node (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (lf 15906349229) (lf 13758980293) (lf 15839346858)) (node (node (lf 118207768879251) (lf 14630821978) (lf 118207768879251) (lf 118207768879251)) (lf 12416508055) (lf 8117540287063797563540) (lf 132507192107241)) (node (node (lf 2214846487) (lf 16107044881) (lf 2214846487) (lf 2214846487)) (lf 4228341807) (lf 68725718605909) (lf 1153061708313116862)) (node (node (lf 56628003266595) (lf 126458467762266) (lf 56628003266595) (lf 56628003266595)) (lf 56630687948871) (lf 1153043564894748832) (lf 3309863))))) (node (node (node (node (node (lf 1204357) (lf 3506473) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 126459138850916) (lf 127004935774371) (lf 127004935774371)) (lf 118211393167559) (lf 195720318328868)) (node (node (lf 1695889) (lf 3506533) (lf 1695889) (lf 1695889)) (lf 7449485359) (lf 15906513101) (lf 62129722662957)) (node (node (lf 14429642899) (lf 16107044869) (lf 14429642899) (lf 14429642899)) (lf 104465954128022) (lf 1761367) (lf 141303419347153)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 11732696719070832476190) (lf 12839492372788973043740) (lf 141304358969585))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (lf 1333088032240467976) (lf 1477224663142154308) (lf 196819494158374)) (node (node (lf 1712273) (lf 3375473) (lf 1712273) (lf 1712273)) (lf 62125695688745) (lf 13893198023) (lf 16980484269)) (node (node (lf 119309428007061) (lf 12080701492) (lf 119309428007061) (lf 119309428007061)) (lf 11584834534455803985946) (lf 999917878962077846) (lf 141303956185273)) (node (node (lf 10625473221738958618640) (lf 116560312827956) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 175926021586976) (lf 139103053717709) (lf 3449251))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1342097980676988962) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 29138736029715) (lf 3342715) (lf 29138736029715) (lf 29138736029715)) (lf 1466531) (lf 16174948557) (lf 69826438291503)) (node (node (lf 102815008776339) (lf 16107233392) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 119311307448473) (lf 8389501021)) (node (node (lf 29139809902627) (lf 136351925076026) (lf 29139809902627) (lf 29139809902627)) (lf 46734412161093) (lf 17114587351) (lf 3244303))) (node (node (node (lf 1286277) (lf 3424599) (lf 1286277) (lf 1286277)) (lf 7315234853) (lf 981897982156300482) (lf 8855486620552901755048)) (node (node (lf 117110136348821) (lf 12080021509) (lf 117110136348821) (lf 117110136348821)) (lf 6936804533563976614036) (lf 186923151433748) (lf 140203773452495)) (node (node (lf 12684861595) (lf 13422960712) (lf 12684861595) (lf 12684861595)) (lf 139100906021045) (lf 122610245066955) (lf 8523735103)) (node (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (lf 8412634141899923931268) (lf 17248805073) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 11745419427) (lf 139653278580836) (lf 11745419427) (lf 11745419427)) (lf 127007486173379) (lf 130307766132901)) (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 11879702699) (lf 8707854109071898132676) (lf 68726792429613)) (node (node (lf 18143619768341) (lf 16912449541) (lf 18143619768341) (lf 18143619768341)) (lf 12416622761) (lf 188022327394326) (lf 9445818464107209818288)) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 16980353243) (lf 17249050873))) (node (node (node (lf 73735) (lf 3522881) (lf 73735) (lf 73735)) (lf 128104447402149) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 1234000593027235859) (lf 3482023) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 7583703085) (lf 16040714439) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 13422878792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399648939) (lf 136903762043093) (lf 140754200232120)) (node (node (lf 725166411895472272) (lf 126455917625396) (lf 725166411895472272) (lf 725166411895472272)) (lf 13356277955) (lf 52232909938767) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12550774955) (lf 1486237360290627659) (lf 136905372803301)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 14698586323) (lf 16175194319)) (node (node (lf 837756402579759250) (lf 16912539772) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107771) (lf 16711884953) (lf 1711436585126035516)) (node (node (lf 29140078370853) (lf 117661166649416) (lf 29140078370853) (lf 29140078370853)) (lf 97926681079912863791333380) (lf 122610245099727) (lf 3358995))) (node (node (node (lf 1679517) (lf 3195229) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 5436448837) (lf 16040960203)) (node (node (lf 7822230220957683957892) (lf 13422362629) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846776247694688404) (lf 119311307530389) (lf 62129856946257)) (node (node (lf 14832378013) (lf 14362484822) (lf 14832378013) (lf 14832378013)) (lf 139100905971869) (lf 999920078253867210) (lf 141304358887647)) (node (node (lf 8412490009117514285188) (lf 119861129461846) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630279) (lf 17248788697) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 136355548954736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486430125394151096454) (lf 129757943210148)) (node (node (lf 1187857) (lf 3178861) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 7449747535) (lf 16175177957)) (node (node (lf 1261025489527685140) (lf 1187847) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711622825) (lf 119311441748119) (lf 1720498)) (node (node (lf 14966579355) (lf 102265856147496) (lf 14966579355) (lf 14966579355)) (lf 1144019321196232862) (lf 121510733455517) (lf 3162371))) (node (node (node (lf 1122439) (lf 3342661) (lf 1122439) (lf 1122439)) (lf 128104447385737) (lf 128107668906183) (lf 127558852591782)) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (lf 797232803100295312) (lf 62127843434569) (lf 9298240007367613317292)) (node (node (lf 50031738724379) (lf 14362402902) (lf 50031738724379) (lf 50031738724379)) (lf 105015911276699) (lf 14564384921) (lf 1040509)) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (lf 14161600707) (lf 69825364418591) (lf 3178765))) (node (node (node (lf 368645) (lf 3375445) (lf 368645) (lf 368645)) (lf 12550758563) (lf 13893214411) (lf 136904835899561)) (node (node (lf 86321931657363) (lf 1105925) (lf 86321931657363) (lf 86321931657363)) (lf 169328347742228) (lf 14430134467) (lf 132507192058031)) (node (node (lf 2214830101) (lf 10201735192) (lf 2214830101) (lf 2214830101)) (lf 4094074925) (lf 6241869851) (lf 140754468831452)) (node (node (lf 88253503491431971867082756) (lf 131954818023496) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111747289283) (lf 140202699579599) (lf 3162391))) (node (node (node (lf 385041) (lf 3162463) (lf 385041) (lf 385041)) (lf 15906250925) (lf 7315497029) (lf 15973843146)) (node (node (lf 47830836371475) (lf 14362001413) (lf 47830836371475) (lf 47830836371475)) (lf 12416606359) (lf 119311307415701) (lf 1657386792662171696)) (node (node (lf 8117414157133615939732) (lf 15302008932) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1135011022429847708) (lf 999919527894007962) (lf 140754603065566)) (node (node (lf 25841275035683) (lf 138552827412566) (lf 25841275035683) (lf 25841275035683)) (lf 56630151028807) (lf 999920078052524192) (lf 3162407)))) (node (node (node (node (lf 172037) (lf 3277117) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 139654620758136) (lf 26940786663433) (lf 26940786663433)) (lf 1646665) (lf 1892455)) (node (node (lf 663569) (lf 3162479) (lf 663569) (lf 663569)) (lf 16040452263) (lf 14027448523) (lf 16980484325)) (node (node (lf 88520954929301) (lf 10201653272) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 122609976533143) (lf 3080313)) (node (node (lf 8191210140627843104918) (lf 138549740404776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1441185969645944864) (lf 16980353237) (lf 3227907))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 128106595131529) (lf 128108608659657)) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14027448521) (lf 62129856897071)) (node (node (lf 87421711769747) (lf 15301927012) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844221082) (lf 14564368585) (lf 1040443)) (node (node (lf 12013854883) (lf 119859250413626) (lf 12013854883) (lf 12013854883)) (lf 46734143692867) (lf 14967070927) (lf 3293453))) (node (node (node (lf 9887797121271134814212) (lf 3490133) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703013) (lf 120410416439491) (lf 132506789159081)) (node (node (lf 117110136283283) (lf 1089553) (lf 117110136283283) (lf 117110136283283)) (lf 103915996995733) (lf 8043744303020015894674) (lf 16040911055)) (node (node (lf 6241361941) (lf 12080783412) (lf 6241361941) (lf 6241361941)) (lf 8389107741) (lf 122610379350171) (lf 139104060407996)) (node (node (lf 125905424130211) (lf 117661971955796) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 17248805085) (lf 3375385))) (node (node (node (lf 647215) (lf 3375461) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 14832738507) (lf 15973564586)) (node (node (lf 10671562903) (lf 15301640197) (lf 10671562903) (lf 10671562903)) (lf 12819259559) (lf 990910679573217428) (lf 141303419363561)) (node (node (lf 4228128799) (lf 16107315312) (lf 4228128799) (lf 4228128799)) (lf 4228341791) (lf 51133398294557) (lf 140203706269886)) (node (node (lf 10846892702916925472774) (lf 131956025983066) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 98530627489893313900199942) (lf 1153042465383121056) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2841718bdf025a04cc0788be386322f864c18bd98a1a1eae3d5886a85c725bc05180a105c60c4409942e38146028406282e28f4f25ac4b785ad014602843d3895717c203145ef82e389ce0b8c42b81310f5e03c45ec4be18146028409682fb02652f7e03088e1016e03ba3d3c06300c21e9c4c18b2d17bb0e341b84bdb8f5e2f66431850c8f4f0d1c1bd871f116622d445b87af0f4a1e9c431885910561434273810f07452f5e00b80130ab6171c26f4bd5814e029436686990e1d2f4e15886f697a317042fd4bcf8d72188a5e6c0a501422f2e18b8b8a979313740a74bc7868e1d7a5e2c31d0e592f0e53886069783084c31c4bbf842618da5dec58f0eb52ee63c18758905f1e0c3ab47ad8f5a20ba584c95b177a03140e280850106246c031806111c204345dc82bd01e20ba41a3837715320c1c0fa837b072e1e043968bbf022608a42a082b101d625fc0098b08977f0474110839e977b07145ddc2bd05d92ee608c80410a96259a5dbc313057a0ba25dac21b07412ece3c8875697631a043af4baf85820b0c00c4bad80c2238417482f1058603aa5d5c1a5019a045a3cdc8c50f351ee63dc80809753099412f83a8974f033416a4ba581a213a25d1c34905a52e860e286810c0d2e7e106830c8f6f1edc02f4b9d81a2139a5cdc3cb0c091e6656986048f2f1e643cb4b9987f2142a5cbc71b01a222f456a84e6972b034416a4b938796181456884e497231c5c1dc8b870ac21d5a1bac3b108fa0faa1b9c37500da0dca5c7c4cf0ae12e363ad87590b522c8a5c5c20d04812e2636b82110c652e1e53a8466970b12241f24b8389120faa5c0c0a3014e25bc29a85fc96ff010408e4a478b36291a5bec4090c612bbe2988aee96f71b2c3184b6f96de23ca5bcc20506112c5658a871a908322bc4204b77857e1c5a5bac21306112dce2f5813096e30fbc31c4b6f8e3e2bc456488b496db09e40394b6b83ea18ca5b4c6bb16a12d9e18c872e96cb0c7c3974b6383ea0c225b0c53d0e612a1e18c8a8690271e944098a9090cf22e44334a4f949e142a5afc8cf10c52d76158822a96b72a3c43f4b59968a23fa5abc7c9114620825aac1f50c511f163e2886e96a71a643ab4b5187f2188a43bc4cf0e2d1f3646188768f4702043d187cc969f05342bb4b2789aa2c9a5a6c3af082d28a6514871696970c4c3984b4986ce1d7a5a3c14d06891aae355807290131eb440448039172200a5a2c023004218225a1c3e10c292c8e3578b2296831aec3114b3f87f2189a59ec6bb0c492cee106863294c70b145314b398bae1b9c3bb4b37881618c259ac20d15ad2cce14e80949663190c3954b2f87de188a596c3130e5d2cae59488288f571eac45e871e9653232c4094b278b7a148a592c83f1103232c4404b238d6201ca590c71f023a2c7e45e87e390fa1f8a58ecb130e392c6e32d872a9633102c2934b1787ba13ea58ac7a7116d1f9e46187e6962722dc45c882a958f19845634b118af22c3e1a3875a961b0afc19f47e9918a1fa2585c6830c0d2c263218216960f0d9c19f4b058b962c0e371877696030f8c0394aff857a0c4c1834afd8f52201257dc3d709f52be635a807295ef1b4c3bc48c99196232257ac8cd10212bce297872e95e3008c00f84e895df13342924aed899a14ac2e3852295d72a941134ab395662012571c4cf15c52ba653782d295cf1b343bb4ae588ca15da571c58b0ae1206e3d6881a95c313a456fc85915bb1e9445a871e95872b0c38f4adb8e4222d456cc8cb10260b5a56bc2bd061e0c2256ac7ab10bd2b4e2748ad1910a22bc42e4acf90be2b3643e8818959720fc564c8cb10b12b1e18e8730958b297c40b4aa7954e10a2561c8b3119b233c4664ac187de18da55fc623157b2a3c4594abb8c1229c65388720957322dc45c88aa956f174429443f787ee188a55ac841156722bc45d47fb91621fea558c6cb0c652abe3d78aad91661c82552caa510092aae1f0844c955318f439548438f56210a553c841154b1ea4551c8bb0e412a8634f8758953f0ff4285849d0c452a762058636907722c441d4a9b8b5e0ff42854a6f8e4229bc4094a99857a0c4c1844a978a6a2a563218a938f261caa548c35505a52a3e467888a951b12240394a8b87961822544c789150f153c3974a7588fe29d2542c4cd0a5e148a541c6190c2e122c1f24a7b895e29ea540c2570cfd29fe103864b0c6d29f606281c505dd29ee150809494f307d40e14a77890215d253ac4810ead0cc638a83310ae129ce36c87830eed29c64408a6f919622d2448c8af112129b60e2861a94d70e442ec877e94d3134c38b4a67867e06742b84a65829a15c2531c38d067d298645d860514bf1ea44424a5d8796139252dc0d114b314342738a4f949e218a52bc48d0ced295619a871694a71b343bc4a518196139a527c7af10ad293638f88b30f5e222c525c625149307d41864a39800a075451c4a478b3201ca522c36b146d290e33c867f04fa12040394a41871a0cf23e2c8c50fe11ee63e2879d80be1e743dc4a3f8f32032c3cbc797000928f6232867c9477001451cc05f0f2e230c3db4a378d4e1a940394a3588c6174c2b74a338816148222fc45f077528c600280810f3623143e24a2f8f8a0202516c3b10ced28ae18a81309453135c26c8018944f081c31b4a2582061492511c20d0c6d) (ReplayFast.packedGroup 6 0x84c1864c77899e16543ad8b8f18eb15bc13e816714ea01ca060c2c50e2e0cf41a1838b018131ce2d485a700e531c62d185a500e531be249850a98db01bc038837098d706741cb4abd8e3a2af43134c6985da0ba40b880ea95072a0c633c02b0c31319632e8bc498c7077c30b4acb959610a2592cb2508512cce01d8b3298c31b6c1c7877898bf009c0158500963714e458d4c5d872a1dea62dc4d50ae13166266852f09fd315e1ca85d90ef531460e98c5117c131560cc852898a7059c2ba47c391861f0a628cac505a52d6e3118b5b0c09313e013817116453136013802b0a05311e4bd8c4713161bf44c382e30e76258c625c6dd18930e343bf4c478dfa2fe244fc8c3113d31160e78c4386ae0b4a3eec08101f21f2445187dc95a31394568860898830e341864c3f8f021dda61ec2b10df5303605380a107de0fe46064c3b85621be261cc78917f930de2b08716986b0b141864baf91c2246c5d7485b9172216a441c8b9110530ce15883a697ef2fdc4b74c0f8a5a303a573c78b15cd02fe05f814e98171a7c6054c3189aa1c5a5fbc10f0dfa13544c3873b17ed2b3635c8678916f238448d8baf0e2d1bf62c7810f85c6029c051806100ca25cc08788b70b562b3437e4c2f87f230b62858623185722444344aaf814e028448d8087089611341e9841c91172abc4454c29825a255a613c37b0609309631e863298471eac2854c218822148260fc0a7014617f2555c0a701422aaa456c8af115930763c7872a98370ef43aa4b81884a08aa566c7850bf928a6161871685bb1334290410f85c6018403285ef021e25bc5c0852b130616ac2f785790a5625ac29989670a6e255c56f82dd12ed217e0f486410c31216642f8acd05a90b7634f871f172e22d44af88cb05ba21641de84e485bb238448d87590c360b740f18a2895bf0f2c3aacadf09c9043e2f7897305c615e408789830a82152c4b589670eaa25dc1e584e510ae233c44586fd0eee1ae436e8c1996a225ea3aac9730dfa17bc0328061021e260c2a085ab05c61dec2a589670a9e255c4b58755071a258a5f6c36715412c26009801709bd1d562bc83250eaa139c42c885f119621f43f0880110522064584895f17230d2416a4b0986261cb4327865712fe256c1588041161208aa3aac08500c6021c06280d112be0c4c15e82eb05da1d540f18b9117d9043e4b985ef05c6043c2d8898b0ef60e343a08962982f190430a47c78f8e020245bc9730b3e3052431c3f90a1d1e9e55f871a821f25cc08786fd8e7a262a087c5ef05c615e438f88b5117622cc46588af119e216445688630a16305c2cf896b09ce13941de810f0a9a259c1e583f9084225dc4bd87770d721b344bf86f90dea1a0430a86411831043e062896b1166233c431850d0a160fbc45b88b910561c6428380a70142255c2a9810f01a2111c4af82bd0eee1dec1bd83a3074e0d1c3ac82ef0f4e1bf411a897f18330ac44ad4c1792e6305639c898698271b743bb4c118f062b9a607c4cd14653036222896698171c542328a3d067615da604c2570689301e3418604980b19d41a24bfb89a21c5a171cbfb05c6300e4c387390b8225ca600c38d0ef12ffe375867697fb1cdc4c54bfb93160b8c5fcc737130d2fde4b18bf5858a1c5a171c59f05c52fce1638716979f0fbc5e74bd58f062f52577c10315dd2fc61de850097c3074c30342e385c6171c5f04b658a7a2d925f5c6810c092f9e29c873097c7034416b4be193160b8c2de873d12e5223e45c888e949f074c1698ac51515201634c87588f53018c47081bb03d91e96068831312bd0b8e171896b0af2028c05085dd100a1ea44c1871f116a1e9442c84e7018a04b44ab80d112be221615e87168f53177c397896f12d616b42bc85df0f520c644ab47af949e139a3d4cb2d12be0344273885710b221743d787a50f52218c4008885062e256c395850b17c225ec324863d0c86259c4bb897f16bb01040e98b5c97c30fbc05380a107f2259c32a844512ee2f7e1de8bd783a6182252dc2b104512016078896f0b5a2f844b585790b5a177c402895f01e225bc5eb8a5b12ad2f5e05180a100c2238407d831901de04ca52cc6dd0ef120164028b2d130520160788bd912dd0b8e4b5896f0b5a15e405180a1010e020c03280610ab616ac2ed8bd70f0a1774171880501e22f945ef83110266031452c4bdf814602845ef8be302652b765af88b2900b25ac05180a1100a255c09680c517be139c5b2885915ba260a402c96b0e2a2fc43ac85ad17ce139c06280d112be0bbc0e28bf317d622cc45d87af0f52218c402850d02220c3418781f5044e256a5f9c7590b5a1dd45f988630f5e22cc5f54be792d61c545f885ad17ea215c3d7886317cd2fd642b87af10c616b43ba8bf3814e028403288e10a160fbc17c863912f60fe44b38445089618341d983ea97e3028c050872f0262260c4ab87a717df2b7c27347a7818a0344175895e85c7156c03280610bba16ac04180870bb61e145eb871512d625bc2d685790eaa1e9c171895717ca0c1c0438b9117ce218c3d7885717de2e744af4bef810a018c5f74be797ce1de25f7c36717db096433e4beb965a1c844c14be981060184060c0c102a12f9e05380a1010a246c28583ef061a1b744bd821707f208c4225896697cb020c48d80bd02150b8e4b5896f0146)) (q (ReplayFast.packedGroup 6 0x139a69fc2c7059222c269ec2130826348a69dc099013a08aa69cc2870516089269bc0cb17dd0f061e084e49a6b0ef430d4d338796182a698c53912e534be1b8875a9a5b186c4804d2b8d3e1d5a694c24d0cf1349e1a98d2581a60b52691c011001a00ea67dc6190c2a06dc67d4d218d2e346a68fc6a30c353476020842c9a3718ec30b4d198d3e283a68bc69f12ed34560e98ae898ef074c3054c758eb61d5c63a857098a716543ab869f0b2a1d6c3ab827d099e313463b8c5302e201cc53a857501662a42629c27d099e165462684ff0a06151424583e700e60ec46294d138af633825b3c53d16cd344634f861a9a1f16a451b4d0d8d26017c44e4d0b8a5e1caa684c97912821ee2683c4cd0a62341608185229a0707ec0fc8a309a0312d43874cff838a2e8a67ec6190c2a33ee13d81ec99f3040c183435186a2073c1694201845608a40d98200970f1a7c5c38c730ead2e1e35a875904f209bc30d86790cfa0f6c2558b8699ef0b541a3876099eb0ef40e2861899e70ac41d04cf1895e1052677c63d0c6133b6071850499d715245b34139827228ea4b9c6490e5520de4b98011001a003c4354005879e001441b4ce98e3e2802673c3190e59339639f87411409338e3ed87c699c30f3427249118692244266fc73f0e7a26fa66ec2490cf5336e2eb85d90021336612b8c7c99af065c0a84cd5808208aa355c6ab00e6334e1f1861a99a30a6c14f81c2999f084431c4ccd812612a4665c67f11b60962663c4ad09520eea64ec03d00721492633c4ad08392a460cb814e94d300a463349538052009c176494f8dfe1c0c33b494b8e761cdc4e549478336042a4a1c2c10e2d013e050804e927f005c0e084670cfd24ee280817309f524de1618a689267041c183492f8e721cec4df492b87620f5c48f4927807200ec1854923807a00ec31c491f8cee236c35b48d78372235a48dc1d31521246617682eb04f207ba488c1d305a523f623283ba91c3195439848db8cee09c433f48d784da07b2467c1d10c0d00664848018918f23e446348c591ea2312461c9111185230648688c09163245445848af91e222ba451c8e911452266471889890fb241443e4879920221e2437c8e510dd21b6476886c90d723f4435409591c20252429c8e110a5212e46f884a806f009401b402d91b200b2413c01b104d232e0148c9c814b0a3c052404f804a013a025c02500950136012804c808b026402240438132010a023c099008d01160178044808700bc0214047805e011a04ac8db012900460088094801f003c04a400d801a025200cc9470031231e49b8018918b24cc00c48c3929e0062460c94b003122c64a98018915f24bc00c48a3924e006244cc91f003121f64a1801890f324fc00c486f92460062436c92b003121ae49d801890a7246c00c484b92320062045c08b003102260448018807b00f400c403b8076006201bc037003100b60168018904f235c00c408d811a006201cc0390031017e413805e800b209c0024825904e2092040c87901011ef645187bc8f43228c3d048479146214a3cfc8b10f3d1fd645887f48fb722c43ed47d591621f523dac8b10f6920ce462889890632314437481d918a211a3e9c8c50fa51d0e46187429017230c40547f791861fda3ebc8c30fad1f96465886c8fa3232c40e47c1919e1f02057c831015d1f3e41887e4875b21f41d647cb90fa21aa23dc8af08f51d0e46087428f93231c3a1447b909611ea1d6c833075902be3e880ae8f831f3c05740818f9602023dec7c90101017e3e0805e8f771eec02f47a18f7a017a002c7a100091e7e3cf800498f30b1c63c4b07857e2c1a0d3c09b034d075e01081d683b300840ec40f9806203e20ffc03303fd0806019820087ff00d41ff4401806a10021e7c023079d12ee04f84ba808b00740224043803a010a25ec09f0979011e00e804681ab007c06a4c9d84da3272052c0a5198d2d3601e8b4c970b00ac5c24bcd8c962f325c1c02b1705107601e841c882b00f420a4419807a106220dc03d0835105e01e841687d300ac1f4404f806e013a265c0a7099503a601380e881db009c07640eb804e03aa077c02701dd0ade05282b68577029415d41af814606ba025c0370095013601b804c94f700f453d410b8072042a1f2c02b07c90ae605282b883e700a40f942178076085a1f5c02b07d50f9e01583e687db00ac1f641f1805207c20f7c02903dd07b601481ec86eb00ac1ba4cc98cae1cc2663c26b057133161628c7a998701c41bc4cc188c615ba65fc4630cf932f620986389977118c33b4cb988c61b7c33b4cb788c612ca65ac4d50a4132ce2d685f69583012409948b983ea2b0240ac8b9102932c60cb833e995f1a6c34e8072995b1a0437b4cab946e1d62654c24f06791f0e3e18080994f171c3bd47bf80be21e43df4ca58b62142a651c6810c352d5e5ab80808f371e6c0024ca184aa0cf264fc84f106b231441a4c9d837207c264dc049025532662bc875e992f06fc0de833c992b01242264c938dba1dfa648c6b90efd323e14b8344991b13142fb47338cc214e43994c8b84ae0cf2644c3bd0c11321e1a381c505a5321625a84449907195c3964be78cc22f9a640c6610e612f6e5ed88b298ff0f7c30a4c7d868a0cf40b38a428d5b1a0437d46ab8d5a1aaa41cc8c3107131ee106830498f3) (ReplayFast.packedGroup 6 0x6841d1837b0bca1dea6b0c00b0012001c1aa88c1004e009409780f11ac223e438f830111661dec5af85ad0a1939860d0812a9c8b1c5401580270b3e140a721c9011c831a5c30d4e398a1a23e271bcb1d074538ce36d86d901290d5672180070012002c72288c30f1e0d52588c069004a00a4148c23f04860a4415c435586aa2c4429a872a9623001c004800b1c8a230c1aa8e3300d600a45888e4097af002c00480070cba2f5c4374b119c6e23c41aa8e3311ea0f2c0038009001639144618e391cc222640688b110c0a1a043ab87590af20d1c42c84ea9623221c4448ad510360b5458884ea9cc314f472fc3210e5d38e671b88f106aa38cc47a83cb000e00240058e45118621bc0e98b7f110e222456a881b05a60d1c3ad857909c938de00380090016391446183550a721954330872f120221bc0e98e3911122f843408e370eb1395615882249c730d5471988f5103638e416b4e118d063842722ce4506aa396c3978737122a0bcc6534e539192392e1ad874e9c8b14d41aa4d61804e00946b04e3981a239125bfc3cb17ad0d560058009000e23e471c88c31c9623d415e88a31ca622641aa89011caa24243c98b7f0e56152c47883cb06b638725bfc0d10016002400386430cb6197443e88f110de074c5bf82d686ab0024003800b057a228c72588f51ca6226447c8e39118600ac01486190caa18f432b88f110fa21bc5bf8b9506aa3976162886c96ff0fe402080d1102e204440c884116be2b543f1842b1732139c5bf84b50b5a15e40d08e578bf61c942fb4e558012001c00582bd1146392c47a8e53113238e44618e551cae38741e588af0a961cac72dc7891cb31cdc48a4e55800e00240058e3911861a0c15e88a31c9623d472988991caa395e003800b001238e446182bd06b6228a72ac00b0012001c70e83cb115e1984628886e9ca70c6454489151ca30b14727c73f11d9392e38a854118bd38e603480670f1e392c71c875a9c9b16c448a4e3785b601a40338e369c97002c00480071c93163c43582c51c8f1d044764e458632238a721c2bd11d13906480869f1b2938fe1bd8a589c7b29440ea81cd01a638ee1e683c5147534b634086831a5938e615e8e37858a0dc271ac6e50ef138ce38a852f18bd38c60d785e5031e1dea6dec52b1b7938be35186a100e538b607282ea9c570d1c1774c2b8a1e30ac3134e298cb61132713c3b709421072518c3fb07fa28c2712c36d06de01ca546c7590eae0db41b78a8c96db1d643ab861702ea2db21cdc39b022d388e1b4836b18e601cc24587569c43314c2ca875b0eae0da41b5848b00e5385e13c8e169c3f05142ba4e1d81a221642744e1b8992112a70cc4c90bfd385e0b383789c2b074c4d04e13867e09bc1a24e1186b63142707c6f51c1b2ae438e4e0b831617da704c1e90c2d381e5e98881115137662cf87570eb609f46ec8073090e06462fa85ff032206ba6ecc16d02e2376251cc1cd14713816283862703ea0c1418483950215380e18983049c0314ac27d4dff86aa15f46a04dfd87e2143a6fdc20d062e08fa6fcc0c705a92c0627f850102ea2c026fbc659009211226fac3dd0a5937ce0078011007137c6013802b0a0937be29284ad169937b604f8099085a25926f5c0b101d11d763c8858f0d321d726f4c59f0b16280a6f3c0d11acd379606881189bc7032c3cf447b897211ea6f0c6830df5377e0628dd08d231efc3484daf819636ba6eec71d156608a26edc2a9074137663c7859f0a0a17fc2fc84a309061cac21d84ca9baf05b413e837098b33164280859d1bab10cc6e9c3af07cd3746267858b09fd373e1da84a7082937362e485c51a45372e0178033127a37260e982269b8f027c04e86f89b8b028c0538bf70bf52be63598af89b8734ec0e98974983f0f1c21342e385c6307a6e0c027005623d42cf850485c7028c05382e30bfd36fe2cf8dbd899a13fa6ddc029005634426dcc0350062143a6dbc4bb00be215251fc2d7147e1eda6dac3cd0d0a31da6d9c53f0b16133c6af4a338a6628ca6d8c71d143935d61638d74850f0a1c14582289b5f03e42864dad83f218926d5c3b108fa0f9a6d4c5711b4f35cc2814da587f2109a6d1c7b50f7536860e28d349b3f03146b34d9d87e2142a296c4cd0a5a13ea6cdc5951ae114c629884fe9b33133c2ca84fe9af735ec0d345518aa223826cbc47d0ae9365630b861b0caa0f926c9c3e10a011a4644d86909b2318f4398468f8d1e1e726c7c539146536361c08d8b869233ca6c4c3ef077535f66be856e9b0f186c6c2c8d70cf9360e26e82c90e2d360631d86a90c2d35fe02084289afb065c2ba4d7b8f7a1fca6bcc2150c7135de07881189aeb083c1824d7382ca02cc0744d718d3e1d7a5d3c1c705ad2e4638f80d1116a2ca45c8435386a62e9a6b7c8bb112218a26b6c68f119d35ae4af800d0022003c4514d699a0618922c2c5850f4221ca6b3ca6f05a93596007886e84bb003c46042478e3e25220dac1b504ba091a6b1c0ab0a193586081812e9abf0f8427d4d5d85a60d446adc1c7147535661ed84fa9aaf126c2854d55879a1ee26a9c9b10d7626ba6a8c0cf0239353e3ad87590d6a291a6a6c3cb0851352e06780c90f6e0f043cd4d49837a09626a3c0d301961edc3dd87971a8b1ed40fc8045044d306e2bc8c1a9a871a7c30b4d4190b2))) (q (q (ReplayFast.packedGroup 6 0x3962777c00b0012001c460871f117622441808737122a0c1c182894703ea1dfc35c86dd0c4a21f2776c00b0012001c460895311f21c7c4598b5f1dd20c04745886b1d760c1c07889471c9b14346e08e4c9d77001c00580091d1621ac39e8915072a37041c98eba9dd70e344364ee98a860024003800b09c237c4742858b1cdd3b9e1ad8ec298570c04183830501e2040c0fa88f907f230aa4a9c30112a53b9601280291bf7192c6fd4ee39dae3922770c301060d39ae45f87ad11762244180802b004a002c00480070052090c11f82a3056a07d431383ef1cc20c1c08180ff11f202541fc84c31cd53986013802506f60c0c73083a49d9b0c04184863901e20fbc2098ecc9dbf083463d8ecf04713b7617688e89db715bc76cc4b10ced3b5e37185d30efd3b5636e86389d9f0a4c15c4ead842e0a7c7564ec58efe1bfc3bd4e41820614dc5934dbb87260e5404a4d2d835e17f230ecdbb0c3929a614e82168c3b390430e890d005600a453489090c9e1862534cec50c3a24343768a690c7a34b418080070e2e3b3c182830d06321c9c3bd851b128d3b3e005800900d6085c049829f052e1dfc767867e9d8b001c004800b1d42230a696c3170cae2c4230ec00b0012001c30e8dbb118634b448a8ea1871a208639d88ec8c3b3a8401580291042241430d86810c32002c00480070c76006430e886f1d8a1ae47684ed38dba2452768c7231d9722ec4568bd29d8b00ac0148821120a186431f8069001600240358ec51d960964696867f122a1dfc6668ecf8ace119a766c50f11f13b2e180800b0126085431c830d0a3a1052762cec506020d1412a8d2d122a35843bf4ec586021c5c651877f1c8334b448a4ca380ce001c2b48cd6904300ac0148ca300160024003861d10de1c7445f87ad117622b472080190562237c46c8ec50dee0ea41d086bb0d7a1afc0bf87bd1b762084461873b070d3b160058009000e0c0401380291d8939460348067071a0e4c1ca83771ca20252764c21706192ed616788bf0f5a22d4594800b0012001c437871903ea3b1c1bd8bb49d8f0c04182830d02060c8a5dac38d11da0d245da8ba29a5b002c00480070e6e34b230ec00b000e0024180802700521874762c34705de228c1ad8d2c980b0a246024ec383660b4a602c2830741187600580070012187400c8c051a5b36ec4614c058e3e22d4464800b0012001c69687370e761ce42bc891510da21ac755838d180938ae4748301004e00a47154e41805600a47204c058efe0c0437186e5180a0252696cd2d0e9d3b062c78b529d7f0c0401380291d7b0d9c1774ebb8b9602526b0c5cb1ac13ae646f88d90036189c312849b145e1e741e686051d6f11e42724eb58afa139a759c35705a63ac612f83a0815f032c0574eaf868e0cfa0ecc7f503b13ab614b86789d570c04033800b0012001c2e585cd0b82335c04a886b0e8221b4754c255071e0d126adc35b0741073e0e78d5a9a4b0d646924ea78f161dda752c5b507ea142a751cadd17313a8618087169d3f192c3984e9d8056009c29584cd09f93a6e2de8b270a5214cc1f78d4d11e13a661ad8de69d2f09541a24dc189c201a4033859f1b821e143ad877706e238c43bd85fb071e0e44252809490b3034442c8b9c9d2b002c0048007068e0d6c461878f0eb53a4e32d8e8c9d231a0c3a74e8f8e3e2b742874e8d8056009426485330899187634b802b0052194c30e4e8b8056009c744c5951d0f133c281481f8f42207a742c0070016002446285431b813a0e2978c5f899a317a740c00b0012001c46285411b81392612a8094907720ec2004c05829630142b94e39808e04626ffc0d11bfd34be07881031c710c0618082c5057a01a40338e491d0234ba724c0070016002472483009d030b1447683010f0a39fe39f89149cfb15e42734e7b8d8216d43b64159874e05641d04e798f0a1dda73bc46f08e21392739c1610746056c0ab84e682c305840ae84e69c8b0cbc12c43018016002400388c30e7621b415f88a31c8a22d459488c911020c0438a802b005239cc47a87370e72245443585c106b60b543a784e30af218142b8856f12020cdc30d866f0efd39d62e0877a9ce7002c00480070e2a00ac01385031ce3162c2cf8e6f90d6390e39c88c28603002c004800706020064696c02b005234b2180c00b0012001c1808e431cdb1e444614c4383aa310a721ce431cb139761c08e5c9c871e2c180480584aa19e2180ce6d060224543bc8777033a002c03585c10b9602542338355853219fa180c02b0052390c1808e45116a2ca40058009000e0d5446082bd058a228c47688050692244447a88e51bce0c544714e6d8016002400386cd122a1cfc72e4e6b888e22ba731c4e305ad39160058009000e0d54529c71f118117760bf87b88603002c0048007060223142ee8915100b002c00480070e6e391446145dd94a60e54731802b004e1c54003800b00120c04462850318be1b642ee87768603002c0048007057a228c180834706b620144614e6988162412733c1d3178539960ce81970681398e1c980949ca3172c5394d618b9a0252180c009000e002c15e88a306aa23041808de711310c0600480070016394448a8d61060214dc46343019ac2002c004800706aa230401380250e3e22cc45f8b5f0f5a398c09580f10a1a16b4180877a9cc7) (ReplayFast.packedGroup 6 0x170461f4a4f80ce00ac012800b089a1114393841d18ce02446964821805600946d28e288fc3162c62644c18016002400382e71042135426089150b7a39043f08a4f1d7e326e39b88c28fc3002c0038009113221bc45183231d0614d447a85230a42034407883ef18be1f844468119168201044848e93115d323e23b8c9a98bf18744808b1183a62b62260c821149e002c004800710de187c1c685d109821dec3bf86b91c66006430e89010016002400387890f0a2304461871b0d063b2a527c8ed0e7e24540058009000e0b9c4378821149e23a418988c10622226430e89010e362c4447a88bb1122210426a80670ba2317c29988f100823a6c17d81090ef6053c2f78570949f23b430e890112222ca445a8723121a002c003800918a23a0c47a8a4f115e14e41738817112239fc62fc4d50ba2148429183ef05f632443114c51869238aa410c00b0012001c43588211c8d2f5e222844909921992588c52b18bd2b161a48c509043001c005800910d620841c6873d1229254e06882d91cfa3a52410c00700160024435861f00ce13040a88b111042254c474482180160024003886f0c3a24044108ac517c12c4600380670c3e13040a8800b001221ac17386811622228c410881916522b5445a8723121a0c64741889911ea034475a84e7118615e45b1c78f0ead2c46003800b001221ac4a9cebf1c8520860058009000e21bc173861d12020c0416781d310420c64741889911ea034475782d89043187c18080091d8e323c10b44c18602002404781091d91128e084830c893f03d40798a308783163c3ab42e78602009c01482e711e22f5c76e42e780160024003882111820f041738b1110de1c8c45d88ad11662d7c18084c1122a254c47c849f07de143c5b180f1120a0c1c2048dba893f002c004800700320ac40158025088e112425a86fb18761a0435c849f1b7617c43bc449f80d2002404984a3093e1dfc33d838d04b1254e015802512a62d76299844892a70c040058009000e0fbc203840b1b7621f418281f5157913060058009000e208446083c105ce0064588886f0e4622ec456889112a60fbc2608b411cd2231a4a9c02b004a111c25a8c3b0d721aec31889048983002c00480071042230417380190e4622ec44888b316be0c041f78b410a1e24140788409060e30ac69742e785ce23b400480070016254c45183491042230430e89011cb623d41808bd7115e13046978723060e0c1445a8b2912220b5447280d104122d744714d2f91da0024003800b12a6228c1a483c11042230430e8901004a00a41bd871f1a2a22fc47287ad04860a8c1d044c18782002c00480071042230401580250982111c1f78407081223e443e871f15ba2d8a173c3c10602009c0058009000e00a469782e7114638144638bd71d1a22ba615c38b071202525ebc3c10016002400388211182396c47a861d1202009401483cb0e4622d445f88810f5a2f5c472823f041a090c43e82a31516351c06882d111c639846154e059a5e0024003800b00520c0401382e711460f0441088c11cb623d4012871f116a22cc4408b5f1c0a23c45eb88e5047e083443e83f916c538160058009000e2084460871f11662d7c1e083011c0a0fbc2878b6301e224141838309042a10241c580949c0b00ac01284c9088d2d8e180850f157a03c45b14da58c3a240425a84c911e20f2c6d24d2f868e0c046978e05122a0e343c183070ef21dec0cd8e329c0b0024003800b1d7e228c1e08821118218744808e5b11ea237c46c8025003600a438f88b5117622fc4408b2911221eb43c886991c0a23c45eb88e5047e0834121890503ea0a8c3128e6b0d8a2af41d08a8b0d8e22641f98385039a1f1c6fc879e9c0b00ac012800b09923a34223870d095e1b2c20e4d618b621432697c301004e00a4034806705da0de21e0c301004e00a41e08edc96bb03fc04a47b18e8e1d521e0c00b0012001c41088c10e4622ec4208afd116a2ca456488810c3a240472d88f511b2006c5ae89091a5e239432f864711e221f41e586051516099c0e68d47019603440698d6108e611e41e0842d0f2e1ec40214d6191be236400d879d0f6e1ecc3cb804307e610a26a3cac909d134be30e89010016002400381d317ae22bc322887d0c120f3464dc3c50c3a24040e988df11b2006c16b8c4501a2351a5ebc61d16fe24025aec00b0012001c41088c10e4622cc5af88bb15fa22d4594861d12020c043768b5d10de19940e982b11222089443681f5060a0e2c1c480950dbe3b325aec6ed00160024003882111821c8c4598b5f1176224472d88f50c3a0c045ae887d0cc62f5c7708305000e07d41048625167a1ae448a877f0b5a066c69780950bae251a5ebc00b000e00243768b5d10fa22fc3d688bb112201a4013802500520dec767823903ea0c0c59e8915071a23b41a48de70746238c0d08c9a96bb0c04034802500523b7a410c61d1202396c47a830100160024003895311462084461878f0e5e1cb42a7854b0a6a226447888f901a20f2c274885710ba2a3c52f8afd17ae00645ae88e51dca21f41fc8e0516822452410ce590f122084180838d0ef20c143bd829f1ac1396e7508eed0012001c00584e11d02396c4614eed8a821cba774cb5311853a86004800700163a847388e9c9d43002c00380091dd23bb44618eef1d42)) (q (ReplayFast.packedGroup 6 0x22bc227864d118e102c5ae401b800e002c00482e703f20c3c451831711820c5444c821d11ea1874480871b116a2ca4068821f1bce0d244368d251d320a144638bef1a8e001c004800b1186187448088df00360f343d088730b121cf448a85c7071a127e3c2877a850b18744808009000e002c17381f9061e228c18b88c10e3622d459483151132087447a80d1043e22fc3d688bd0fc622cc5af88bb11222b2410c88df11b2006c54f84e9079a0f2c1e282d7039a113c1ac8e73175606946fc83a901ea1e6c1428a2e889f237c46c801b0f6e1e743cb87b301e638e210fc35703aa0b6210ec00b0012001c17381f9062e230438d88b316be22ec44888b516520c3c45183151132086446f88d90036087474e8df111f214fc47883f9157a188c145821f10d63a2c461835b1bf23b0c0ff87f90ffa1e6c6fe8a9f1732061c040421f8012001c00588a311be236454d8b990b5a16c42d989150f8e37043fd88c31dce07fa10ec00b0012001c73841f980160024003821d043e07e446284cf10d63a0472142ab899224220fcc00b000e0b9c10f8319043a130427081f8843f087426088f90c3e002c004800711821c6c4598b5f0556226410f850b17320fbc24f42ab8016002400388c10e3622ec57e88b51102087422788c51d0a133c737421f8016002400388c1043a130447c861f05ce0c040138029021a0c8c1778347043e068c0d282ab07de0fe424fc8af17ae14fc47a81f983f2137a155c61d1202002c004800710de130447c871b117622444598b5f153e22fc3d688b511020c0446f88d900362af428781f503f603c40798a2f061a340c1bd83a10556086c3ce83c30c11087e180802700520b9c086832305de0d1c0058009000e230438d88bf0f5a22cc5af84c111f20e8c1bd821f157a143c0fa83ad81e20c3210fc00b0012001c460871b117e1eb4180802700520b9c086832305de0d1c1d18189075221bc26088f9117622444598b5f153e22f43f18afd116a220430f83ef07f21424457811b17ae087c29f86250d1e23d2152cb57070d08760058009000e0eb4435821d118a002c00480070056009c281859f1c85087630e890100160024003886f05ce0a9410e88871112297c56a881b11761c8c48683130632228c44c81d312a50a96173800b0012001c4008afd11761c8c48683130632228c44c80d118bd087630e8901098223e40058009000e21bc173844f1132127c0e981c911d20c4c460871b116a22ec45988bd117e2b244488b5f0fc61eb454f846d043a2af431282a51d6a230c75f8e46854b237c46c801b019228c4152828d045204541d3421d8c3a24040e481d111be236400d81fb043a28bc3e18c4d019e352c2bd879c893f002c0038009089e226430e8901098223e4437861f05ce237c46c801b0c122a2c1e288af093e2434189854b1146293c06884b50992317c00c8865111a22a41588a9f08da089437c8d030c4203cc287449f8c3a24040058009000e21bc30483c5079a181c3408a8b089e226426088f911be236400d871b116a22ec4598ac911222d7c54f846d0fc2189440e849f1a72139c517857f0f391f8626088f90e3622cc5af846d00160024003886f1176224454f88ad116a2b2446f88d9003607ec68187c3019203cc42684e71d6a358428784bb0af2230c48a8621187620bc484446d81ea11b224fc0cf044e0894088849f08db16cc286444f8c3a24040058009000e21bc173831906222304451871b1cce074c45a860915162ca464743ad8c3a24040058009000e21bc17387e111ea07e418c83111182228c38d8e6703a622d445d888116522bf43048a8b191d07e626088f90c3a24042aa800b0012001c43782e71132208418988c10e3622d445d88b311022b2457e884111222d7c54f83ad03f2189435c846d01ea319c22781c90c0e089c112868102220a8c158849f09ce24242c18da51cda1c3a633c6b90d8e1afc48a89090b823a9a236c61d1202002c004800710de0b9c410831311821c6c45d8afd0aaa22640fc881d098223e444886250d720eb44598b5f153e22fc3d688bd0fc622d456488810a1a16b4236868f034a3ae436386bf122a3a9c484481d85560744112468f898223e430e890100160024003886f11be236400d81170236033c064849f074e089414681c91461127e30e890111be236400d82ab054a08846aa860888db16b40058009000e068c2db8189122a0e8c3bf8c511dd507e61d684c111f2002c004800710de1c6c45d889111662d7c54f88bf0f5a22f43f18afd116a2b2444081fb03f2113c286846d0346062408d821f074d11b60fd81f9089e187448088df11b2006c5178a311062032427384e9189a045c1e6821d034a16243478606889f237c46c801b093d0eb626088f90c3a24040058009000e21bc38d88bb112222cc5af8a9f116a220445e88df11b2006c2878abd01ea03cc0fd8d03145e0f141d6881d0c0a11b42274bd78c3a00ac0128bd6989b187448084e9078a237c46c801b0232047407a80f3034a340c113822903a20a9475c48218016001c0048899098223e443782e70c3a2404451832301a2317c41f8c4d115e152c4104c4d87f20f2c6bf482180160024003886f114622640688c5f115220fc1738323098223e430e89010c3e208400c82b1149e12d437c86fb0d721aec34189151186) (q (ReplayFast.packedGroup 6 0x152648485490a8223022a4c00711c615243ad871511b22404486850300760b7c43c8681011600dc38d88b51102181c0e288f900da039c4518be110de08f438482b891f3001c46c8853146d1526003871511c62364480890d0a06214c4a942df9212240447188d90e2a23e42a285490e4a243416f875a91f3001c48488e311b21c5442988f90eb6245421e850312a705c451b491591c623e43ad89091202236438a8543121a0b7e281817105bd243624583e691f32304484890110f2178c47c4909800e23644298a3711b21c5447184fb12020ef427f88790d0205c43ad860514be22ec38d878f1181241648088790f1e179c47c88c092031a7c46c48f9800e180438a88e311b2214c47c8a370d4a0f9c281871511c605c40b2875b0ae21e14435873d116123e638a88e311b21a0429f84fb11eb0ef4476ca610e3d23a61de860491cb001c30086ed11c6236438a803b011600dc429875b068e09f41738a37114607c4474817111ca140c68a843d047a21ba16fc2df01d1238e00388d910a6343a46cc59f11b1237e003871511bd23663ab878f000e022c3af88ed11b21c5404688c111c6140c33e88f188fa119a476c26f1c8923a613a82b891cb1c5427f88e394de238a46cc0070eae1d7c3c18019011223642d6821d0bc622c46e885571cba238c57a876c91c70d1c06282df05aa228a46fc52f1939236638a8571066221460b3814e905f09bc33e48218d7218e23c1c59f17651a3e13682588aaf001c2ab45e982d20542173c2e7000e214c3538c71000e214c3478a3685cf001c17388c10d32006401d803d11621c743c186b90bd11e0e00386810d32006401d8039117622b45e98ad710dd1a3e1b7861d8f0a1d6a2f4c6bb0c7221f22abc6b90d76248c43e430185d60bbc18e81ee85cf001c3538853146e0dbc3c78c710eb508862db83850ed908763c2875683a30f341e28a38812b143c24c850c80d707ec69c862480d3181c0e881c900d21bec110811d0232056c0798a3a80d301a40ad8117023a03cc110879f0dee2144014406980be1eec42a879f097603cc249850e80cf07440e48a3a8057074c16b40279bce1d2c0688b29004a2b2427483c5079a379c16b816103aa1e843dd88730f3e162407985570f8100960e682d68037152c4b9400b81a21f82004c5e90889001e0138915000e002c004861d12020b9c01288e30622228c18a886f03a60c644608723116a2ca45d1886d0036241401582f918561b7c31c86330812129c10e866c8057001c00580090c3a2404173802511c60c44451831510de074c18c88c10e4622d45948ba310da220400d89050056019c034868119720aac035809485571b84402406b804a238c005800700120b9c18c88c10c3a240418a886f0e4622d459483111146074c5d1886d01fe052c0d5819e80d318745f0890080cf001c00580090c3a2404173802511c60c44451831510de074c18c88c10e4622d45948ba310da006c4828027122a22ec57e830100ce01ac034833f02a2024407f8467061a07d411282b112121b2c10ec6770d32326a034c00700160024173802511c60c64460861d12020c544378723116a2ca418888a303a601a2015c00b0012001c173802511c60c64460861d12020c44451831510de074c39188b516522e8c436802b00d30d1c169402b86020cfc6518716804f001c00580090c3a2404173802511c60c44451831510de074c18c88c10e4622d45948ba310da006c482830100d2019c1c6802712121b4c57b877f0f060de45208a6319ae065c1c68ee2804f001c00580090c3a2404173802511c60c44451831510de074c18c88c10e4622d45948ba310da0e344598b5f11762bf400d890506020ac411281f5176a1b7431c830d11f21dfc1f780f10b5a1442012c01b120a0b9c0058009000e00944748313061e23044378723117e1eb40158ebf11da314410e8915004e1e1400c82b11c7e0e8210ec02511d200ac75f8e4e8053125c25d4027805600944748301004e00a4177801b120a1b4c72887830ef100ae00380090016230c00d890500561cdc769402b8016002400387370e762454436838d1d561dfa012c0070016002401288c5021a00ac46182cf060208741558ebb06190aae003800900160434012802b11860b3c00d890505ce08347408322843b001c0058009004a2314180810d0056230c38b84cd11f20b3c4a3821d1d02243210ec0f1000e002c0048e8b10d61c7c4598b5f1c9907e60c9810a805701a403382cf0e8a0de4180800b0012001c39b87390e762454435886d071a298c5208ed702963922012c0d10c3a2404167810d00362414173802b004a002c004800703f2087c40b8b29115a2bf445a821d10de0c8c3f088af0a96192422684b509921a3c00c41f981a2187448081f903a60aac430881b05ad0aae06882ab09d11f861e58ad316fd0aae30e890103f20b9c167810d04320c8c0058009000e0f2c457854b01a2187448081f903a6006c48282e7059e043410c83230016001c00483cb115e192456c88a9100200ac012844d096a0aac347c61d1202074c00d890505621be411284c18d722daa227c78f050b152c39541f980362414472821d116a22f43f181f8843b002c004800705ce0c5c52941f991ca034430e8901005600940058009000e2ca416b8d25039a351c1e683cb078a) (ReplayFast.packedGroup 6 0x25c042808311ba021c03080c5015604b44ab80f5008230a415387fb18661e7c6b581f7019a03443e1820112d60ab465585050f6e0ef425c8d1c8fb30b145fd871709a6214a153c44d12ce2abc4bd810f07e218ec4bf8bdf01e219044ad8723116601840548c290142028c062812d12ae010407a80ab11762bf448b80970f8e07dc3ec40a9821e2abc4bd83f10c761d8c0428083010e1c642d88aab106e0b8c2c7879480c31c8c45988b51592311c0878bdf01e22abc4bd83f10c82256c39188bb15fa22d4594863b12fe11344b3891701460284042808300c2237404382a7186635ac5d3879f015203cc16a89570e7a1cdc1a3812d106e261c6cd80ee98671fec078891711ba348c4ab80f300821e7c0fb82b104010a9e2268967155e25ec08783f10c7625fc61488cd17be03c4320895b0e4622ec57e88b51652245c04b8c330fb22e9c4af8d2312ae03d402087c703ef0a9c0fb82289a47028c0508311026130ce48b809701ee1f1c36183830ed91f6648b88dd0f361f642268967155e25ec08783f10c7625fc61488cd0c82256c5ef8917012e1c8c45d88bf15fa1eb461980f500821f1c36182a70eda0a241144c3381f206140be8c32988f2aac2bc8cab09ce25aa614cb5f1d490fc655789770e36311c22688b51102259c5ef8ac91a4603c41e584e9185203144af82bd0e6e1cfc545898712c6071475e410f889a259c557897b17be1c7c4598b5f1176210457e88b5159222040878977188e2aac1f88d2392d625dc0428083010e019439e87370e7e20dc4c38963099e13ec1de83e70c0a0ec434085750cfa0ccc3af43f181e2245c05180a1012e23741e5850b09ca13a41f783f1018a057c6b1812d12ae044421684710c6e07d4106895b00ce089a087c10f17f1343e20a8630821f1a7c2268aaf12f62f7c078871f11762bf445a8b291592021404180870c2a185c1de81c5021e35ac614896b1a1e031427c8bc705b1343e0428083010e3664657c73d106d30a605180a109d203140688c28821f185c0e28615077a03c44b380a30142019470481e312b6043c4b583e509d20ebc062812d12ae010411381f50c6d043e1ed885309a6037c27f8d99021d2f7e5578c4715562f62226caaf188e2aac38d88b316be1434557844d195e1c6c4598b5f119a22d4564888101e225ec6238aab12ee343c4ab80a1014604c4326895b014e021404180871a460c442228bdf1ad5343e078897b0c8a25fc326895b188e2aac4bb8917014e028404b88dd00ca03cc6918445077a343c4b583eb09ca13a41d5815f0c0a182434280669a470fbc2854d0f8c9a256c1de83d30866348c3b6837b18f2343a691c6b90c72084c687c8530c12074c49b895e995f2abc6238aab014e028422583ef18452aae05380a319651136557897b014e028431f8aab089611344b583ef077a1eac05380a30a1616b42fb8c9d8af21d52557c917014e028404b88dd195e1c6c45a88bb11662b2444888cd16be327466c8967155e25ac286850b07de0fec1fe8c0d08960ef432c865109d2256c4bf8d630d761db40c28d6899b32d7c5cc4aaf8c3e141c557865107c225fc60686bb189932be0418085010e16c441b80a30b5a029c2fb858f17f132764bb8c9d05c532ae2c5810e9947039427f4c9d8e361c645fc88bb112222d444080a701421e444bf8b3d16820fbc1fc8c0d12ce0ef42258609036622cc46688bb1122187c3008917014e028c04b86fd0f2217dc4bf86650b5a1aec59e8b4104321db411083fd070602043fe81fe991f1a841ec8677095e0eea63ec65d062e1cb263ac367057e0cf2534c30914d20c1a639c01501d531c612b867c98bf0bb4174817118bd31a615f82e918cf0d8c1b2807298bf09f403948a58f462292628c38f0dca1dfa627cb5f0a15313654786229857133429784fa97bb12340ba807297af2f442d2897312020da43ac4bd18eb61d5c1b58900976b23941b7875a971b132429f85f4970f191c5bfc20b0c651ec601180210c151a4659488c915920d6c7258a5115d21ec4692826703a211dc3484947817a251a44cc957001e0044006889896db1c5418283090332042a289c44d1c4e1122076c0b701d913be031806117b9137e1e58798877319fc38b83b9016e13bc2b3851309bd2dae17680b7121123663c288d8951b0abc3dc4007800e2a325aec0071c412d5e0038e229647001c7124b0f800e3732580c0071be52be60038af895ef001c7174af5800e32aa56cc00716d92b4e0038b0094c3001c6ec4a53800e31d2527c0071a9d291e0038d3c948b001c69146ab800e1aaa521c007170d28ee0038cd88117001c0454089800e022201cc0070071249e0038926811b001c046403b800e00ea51cc007193900f6003803c9247001c4914a37800e31ca4b9c00718e1254e0038c7c922b001c6574909800e31a2482c007171924060038b2291f3001c5234073800e01ca474c007148523960038a3691c7001c522470985c622d4564854d12ae2e742bc870891b3029c0518bd08e13034439088b516522c3c16a470782ea05a41a045499c7a139a16fc0070e2a00f401b885311b21a04471890110f2242416f85490a8a230438480190e3622d444088e90a06111c62787070eb51c26003890110f200f416f89090a92151446088d90d0200dc472871b116a22044748905088d))))) (q (q (q (ReplayFast.packedGroup 6 0x260c3c2879100c216b42fb898b010a020c04380650b6220dc1ce802712d6150c5c7853f099e15bc23283e70a0622dc6b9402780c61e3c4c187850f2201844c5897f0e3622fc3d688b5159216d42db80270fb20d1c034810d0ed21daa034c0630f1e260c043808501061e144c580270fb21cfc4b183671ad60d1c6f38956804f01a4031878f1306028c37e80a70f0a1e4403085ad0bee262c0418085010e16c441b839d12ee1a043a982ff0a9a255c270871b116a220456488b3122e025c46e8607038a0ee45d6802709cd01a6031878f13061e143c880611316020c04280870b6220dc1ce89770d022f0c031878f1306028c37e80a70f0a1e4403085ad0bee25fc4c58083010a021c2d88837073a25dc340875305fe15344ab841f0e3622d444088bd0fc622cc5af88bb115a2b2448b809711ba07141dc84e909ce0f341e2806912b60c3c013c0271ad50ee606280d107710bfe17f89828773257c1778715175e0a9e232856e80c70a9c4c18caf0d020b8c384897700c625bc295853312d60bfe4b38721116a03364408b9a80c71bf4031875b131603340fbc95f06ce1b0a066c2a7130625dc05380a30dfa17ec03180870106141c2ed875b068e15544c58caf0d0216b41718aad03ee25ac2a1853f099e255c4b38721116a22ec4408b290c0e37e45af8d9d0d021d1448b88dd039a075434c879f12fe2124614845105aa21c44b5809711ba031406685030f76161c1de847a83ef0a9c4c1871f014e028c37e85fb0b5a0b8c5af850d0eb60d1c6578681116a22045cd88bd0fc622d45948ac9122e025c46e89670a9a255c07980d1173a13a416c8025078a07440e9879b02b61ecc023811c80c71bf43ad80a90dfa029c05185fb054e260c17181f70e1216b439088b316be142c1f7808500c6296436e863909de0e3410982f905fe08346a481ef07720bb2384c69f195d137e3208a2285b70ac41d441f7995e345c153898312f602a437e80a7014617ec2d682e303ee14fc555896683ef25ec05486fd195e1a0405380a30bf616b4171896b05b615340fb42db92d60a9c4c1860101521bf405380a30bf6171c65786810b5a0b8c05085530e4222d4459870911022d7c4af86050c0e142c1de81c507de2f5415e84470cca1c5c1878b6a854f32bc34080a701461bf42fd85ad05c614d42a0854b0a9e255c67188d90eb60b6c4bd869f054e25da16dc34712ce137c3d289770c7a0b6c39647a592d61a0430083cb0c0a221c3d28ad5179a0af42748717018a2c2448c44df92d6259c34080850106021c6b580d10f52137c4bb47a992d6021c04280831ad618f43d48619077a38723d4c63d0c262f3467e87a91a5f2c2438b42db85c20b6c30c8a8307661c5a671c2e30a8225ac29a896f0a9e255c2a58967195e1a0405380a30dfa17ec2d68083010e176c5de869f12ee0f2c3028085010621fc4438b5f15aa143427480f101a2257c1b3839715fd1e964438ad50f4a13a2657c6fd0ead306631c8631046219b23ecc6fd0ebd0e7605186fd014e01842d685f7073a25ac2a18b8f0a56133c2b7869f1ae211944c580850106021c39f8963065a0534199810b10a619e463c86ea873b01844bf898b073a1b0e39f8962873b1bf46b883470c02028c05385ad0bee1d1448b8097010a020c04383671ad61c7c45a88bb117e2b2445688910f5a379c4ab85370a9a25bc4b385b70b6a1b0c3b5837b070628bc3e188330fde0e741d482b112b60c546628c18873b0e740d386f700b2016c34a476b922e025c1d083a31ce60aa46bd46c38b6a16dc48b80970ed61b0c1d18e731af501864c586fd010a020c0438d2f12ee34f41bd838307020e144b18d71068e0d9c6b5871f116a22cc5948b5f0fb232bc4b5810d122e025c0428083010e1cf416a883700c214dc2a6896f12ce36bc7528ce280c3029c05180610bed32be05380a3010a020c0438543195d1f660428083010e255c6f3896b0e7a0b5441b80c5099e13fc6de896f0fb225ec29f8cd912cd34f64c58d2f12ee2b0c0428083010e1db439f873d0d721a7c4b188370cee19e42c7846504ae35c4429833309ba15c42f180618b7a01844b74d2f92fe34bc38d88bf0f5a22cc5af88cd11762bf445a8ac90c02245c04b8d3d12de351c1c183851a9604342a6854312ce25ac614850d07961f1c27487db1ac603e26a5cd4b12dd1f6616287170fb22f9463c4d4b8e3622cc5af88bb11221434078838112c60dec3b382c50dfa1c64186830703ea18944bd820d12b60c8c7688bb186ce2ec26a3c71912fe1db435c86bb0a1614344bd83ef0c6218e40fa820d12b619b4158854d074e08a408989569a7b34bc38d88bf0f5a22cc46688b511021bf4299852b12ce25ac69e876d17be2e6a69ec0850106021c1c08963058a1cf461888369a5f1bf405380a3010a020c0438caf8bee01844b785bd195d348e1e58aba988f0bb405889089867098c1d04bdf8d021bc43af834707412ece1868231060d2e9e34c8bb2955f05341a14aab9d461c6a226c73b12c50fc60428083010e15f42e08836855b05342ba42a78a82152c054896b03ef259c1fc83cb0a1618144408864821f14d417140a992de171c6e24061889a259c39188bd0f9601840548d9c80c3043c5ef80f1155e25ec1f8864112b61c8c45988bb10822bf431d897f089a259c48b80a30142) (ReplayFast.packedGroup 6 0x9c184863715aa18ca6f9c16917a937c61c7833d05361dfa658c19d1961376627f85030a7e0f9a6e6c0270b3a16840394dc58b2615d26e0cdbb09ba136c6dfc8c30e6e22c26ddcda5144236be39c8a049b4b1cdc39e8a029b3b286439b8a1a85cf009c006801105cd366e33e8677053609626bdc0270eb235ec5da4d7f804e003c006801110d9355e0138bb51aae35ee1b689729ad30a6412c4d57804e2ed42d28af49a9f009c2cc859b16462bd25dac027176a1d5a6a5c4a7076a119a6a4c02708ba01cc2c881410ae12a763268a9c9a8f041c1864d3d83be334268bc01502153426374877e97ab064c5ea4d038aee338e19c867c999b05ac0d74caf85420a6433c4c39833a30e2655c3cb084d323e0a28342987306542b84c158d7e28c2606c395072635aa601c35d055e0e825fec19901852fe626585f497ef14d42904be987962d6e1fc8b5a97cb27040e9899697ab02e40a74bcd804e00345804baf84120c125d6c049025d2e1e0b8837896fb24445958d8a96e30e4c71a4b338bae2c0a597c027001e004400688c295ab066453d4ab7853e25aa556c1090a4525ae013896a92670b244994a8d804e059403940678042019a0e8c02103a128c601a8a3094cb00cc681445388a6323a52cc9031a1129162588ccc94831b5c5c3498b8a5636fa4c3c2c51481260e14b8d488107129c041468f83721a3a4bfc027001e0034008887c92f72df44bb41f9817207e24bbc027001a0044007892292df009c599496b801e29124b3c1ed0c3521863e788608aa30c642a849638026078c484495f85961c5a4adc4cd0e2d255e1ad8ae88a2b1454395492b858a0e341824919857a040c1888308922f004c07448dd868e33ca46cc2bd1212311c0098a68916f235c33c48a59ca622d2443c0e506360bb243dc3470e9d21c6166871684c309941308224903f06e40f74361903e0d82429cb2f0889212606282f08fb3095c33c47a989aa2ada3d2c20506091d364408606819f033c5f746c38366181a345c8a50d9113be00a80e888f72ca416c444d879a1d521f8c42502390efe18c810a874b0af470142e3836e07ba087c2c51861029e34387b681070ed420b406986f630d2032c68114d9009e0138987089a2fd4034896b010611ec4c580a70ee20192053c06912d6133c26984d110a62fa438a8c08810f133c5fa4065810e019426784d309a2119c540885281470f6c49540858dd619e2041c027130e029c05182e30bf6020c2e08bfc8107020c0428087021e20da171c069195625aa034c027130e01a45fe40a98f5a0ea2050c581078e139204bc3190e6101a6034810d004e261c054878b0f1225fc4c184ef0142160c2be858107e21c6c45988bf16be1eb4171897b074a1434287809507de025c0c481810e9a0e9a04bc7630d1616ec36e87cd0efe0dec04b43a5804e261c05083f1077e1ae4361877e812f009c4c3809711ba1fbc3db81a706ba0e92345c917012e23742c3c2a915190efe171897b0152009c4c3806909de1e244c1878b12fe028c0508579014e0fc42fb854d12ce1c6c45f87ad11662d7c45d8841115a15f42c085830ec6043404b88dd05fa1edc3dd87a10f9a1ed43f983bf0a160fbc1fa8587030a05f4345874d8562256c1068ed48d171bdc3a683a48b0f009c4c38917012e069c3e182a90dba1bdc3bf874d06f60e921dfc1870a1216ec25b842b1876010a17ec68b055e1bda171c0a9004e261c03484ef0f12260c3c5897f014602842bc80a707e217dc2a689670e3622cc5af88bb112215f43b183f91732143c0c38623122e025c17f86bf07710286054806909de1e244c18587077a0b8c05083bf12f5028605180a10e362fbc45980c516be04b409986dd01e20bf45b8850e85c7161c0548027130e178c39d82e312c6312c4bd476b81aa069c0c08d6289df25bc29b84ee8b0f02a43c4875513050b8e0548789130601a41de82e309de0efe1df871a89df029c051896f17ee171c2fb43bf91662d7c45a8ac90146028460684e70a1e0314078812c85c702a43c4898300d2245c05180a1012e237429b854d0e3625bc4b388b5117622cc1fc83bf159222445af850b0a1e139c0788187015603140958a9f0c4e340c18a895a815301a4013898705c602a42a7854d1306259c38d88b316be13bc4bd858717311c2630a861b046a19aa277c027130e021404180870dba13bc3bb46fd8c7a1cb22c3c5ad0df901a623d898b00d2009c4c385870dfb1dec361c38d0899161e23d898b004e300a277c5c10e7220da23dc02717f1114626d871687731e8c43d85ba873b03d42db850c85ff12746ab41f789ba2992034c06912ae009c4c380850106021c08788370e6e1cec4c589630b821e244c1871f1d3222ec4af8891057e0e3428380830efe1ae436e897b0c4a07d4186810b17ca005445b410f804e3052034c027130e25bc03489831872043a034cbf712de255c0138987010a020c0438739106e16f426a856f08ca22dc74c8d6a80c70ac466a4061892a127437a4027814e028c37e80630f1e1e443c2898300c2262c2d685f7004e25bc29b852b12ae25ac034897703ee35c2034c0630f221e3c4c187851316028c37e80a700c216b42fb802712de14dc4ab871f116a220429989670a5625ac03487d903ef0d1c6f381f680d31a045cd402781461bf405380630f1e)) (q (ReplayFast.packedGroup 6 0x3d0e05c810a9e83003400c4f3f89b613740464f3d82ce2f52793c0b31e4d3cee26d84dd01153cc621d848307d93c6e037807106ed3c5678d8f151e5632bc0074f2b833a06545c74f159e36005c78a8f310c223cac79c800f029606742b9845d04ae0f9433c863f0ca21baa79cc2cb053a09440e14f2b871e0e440074f159e363cac21d843d195e3c540074f3792963cd639f89c89e67271c4dd8de713193cc678d83751e5a003c797c2a10ced3cae00b83e907ca1844037847d1e563cb60ce81950ae53cae009800f12de053c14c85750e2a070a794c3950726003a78dcf1b099e118c33b8ebb0add3c9e0b2814e9db312a476c4f2593f2285459f89dc9e37118c78d499b9336270c6c589ae9e470ba4177831119993c86097813102d603ba78dcf1b0122024c1cb8f1b0122005c00985d31e3e053c03783e5086610ec37184b29e3f174c2b94f1d936e287c4d08a0f03a62aea78dc46318e13c6617482ef063603aa78bc36b00e53c562e1818f0bed3c4e24183e49e2305140b88342991f319c6474f0f8332064c1a24f0d942615f44fe4f0b91161892784c2cd06890a9e26d82a69d8f003c7634f07890612242ff4f058d062f0a358c36d0d621d6275ec2bf1d793c0e2a189949e03367c2814eff8b2a34aa77ec6cf0da22f3277ac71705820b0c01e4ed3840e3b4a775c64d1dc31b7459b4eb98a42148c209810117993a9e4118386827319043194137826e04e266dc0fb06452c7602f889d0d291b9e16482c705bd1b4e1ca85cd0efd18be31785d90bae1b4c3b9876f12ee17642eb86e7042a2c741638ee30c712c7610a830d1dc2147c66746e78592003410a8d468da718bc2eb85d90dba1de41c989768c5f18bc37387770da62c72317c0131d7218bc1c983951d4d18be75c82c90efe18bc6a346e78dce1dfc6848e9518f23b8c2948cdb0e2a00ec18646e787260e543b886e71d4e25dc0468eeb181b0c0c31c4b1d96721dec77a837b071a0e4c1ca8c0d1afe1b9c006886f00322c746c54efb858e022277cc1030a6e149c6538777072a29ea77bc20906193bd61c98395002103a6280893b01d13bce104830a9ddf178c7774ef18c9a10145114ee5862a3b92777c5df09f53bb62e58e789dd700442068cda9dcf0e54082830c9dcb0e5407f830a9dc7104401e4e9582123a52770c4a3061a351c74a8ecd0071128e1ca84a29dbf0d6c1d14ec99d763b2276ecab70c6d3b4e32086369d9b104431c4ecb8bfe17142654ec9833a12c41508ec7801a00444584ebf83363ac275dc4b1033a0a840074d51834a354275cc10709b214a275ac3090c723ac637086df17991c46388870d04ee0ada3fac7f50f753abe2328d9a9d570af41878c7a9d4f1044209800d00791b9e109800f0dce32f2752c16d035d231e008800d001e231a751c215148e14a2750c5d71d410ae6120823f04e60ae2750c6e30efd3a7615e830f175d3a6e03983e309f52c7e0208723163e046274cc1e305d93a5637386e91799336e66d84d70a513a4e20385269a93170c6a44c6185860b044584c1f9cee307a36ccc610ef21b645e64e8d841a0c22742ce850ae13a2e2678b8f1d0b15bc0a2845d00e53a0e33f88db13053a061d08b2b96560b4a73fc52f05b932a61b48ca88c3b167c30e4e718f0a329a737c6610a8a0c5c3984e6d861e0af462f490596da081401d46af920a1abc735c7590eae169c5914e6983be1862730c63d0c29397623e867c9cb71d6c3ab86af8d5e2c8a678c63319e218da72cc1e30c35394e129800e9ca3167c10e4e4f94de2e8a3c1c6990f0539361a38ae89c9318e4319863f0829335e2668cd7137a133c3a089ee9c87084c102866a99a7390c1b6836f19a5390e38a82ef1c8613cc57c875e9c8f06dc186470b8e1617e2722c389001d390e38a80e705dd13c630d83e309e238fe3af8e3d86d638e61b480729c6b1d6c3ab836b15f1334e0398af919a5335e26684cf13de335c39e89f899af133471a87151c7227dc26784d3071a0cf41a2836b19ae127a71cc4cd099e1ce44f74e35899a134c2688257118d2f5e3c88bd69c67095c0e14c3384d230ca717c2651d6138ae472875e97bb1b3c368800c804f009c5ee4c5f804e317a634c02718d12f5e0138bd697a3009c5e84007804e001a5aec02716b92d5e0138b569647009c5914b0f804e2c3a580c02716012be60138af895ef009c57b4af5804e2bd256cc02715b12b4e0138ad294c3009c5304a53804e294a527c027149d314e0138c52948f009c52346ab804e1aaa521c027148528ee0138a3a801f009c007400d804e0032008c0270021336e0138cda946f009c51b4973804e25ca4a9c02712a524560138914920b009c4824901804e240247cc02711f1012e013804a809b009c0264a7b804e29ea039c02700e523a601388e891cb009c47248e3804e238a2f4c343067a06542f44e2985a60b5c304815d08ee1eea713c1d50c0e09a4169463594061cf45104597804e25ac0068011001e00f431a4593804e165c2c980729be313341628aed0b8e14ac08381090efe14842578bcd1be20a6c1a2816702a1389618a8cf884bb009c008825c9c471de455b830c9c43009c0f48e090c32122c62f4e058bf217f424284ca98cf009c6334e03804e239433c4dfd804e0dac1b4832d00e623e422e85729acb009c0088d6495ab) (ReplayFast.packedGroup 6 0x3d0e38a8cd11e753cbe0688ae09c173d347aa8fc5001d02fe7df8f2f017e133c26e83eb07d23cc41ba806f087a3d0c70547f59e66268a0ebc7f503ad3d7e570815f0ea9382e05f84cf07d601c4037837509ba3efc79786770cfa3f1c6cd42b592ee333c49140bf9f7e3cbc05f8d7d1b5610f421d85c31c1615c205fcfbf1e5e3f0405f875f0eae3d841a385e31ba203147cd845d16463d447ae871d116a1cfc5948f5e817f3efc79782b5010e0fac1ba8fa900de15bc2ba8665017e16fc2de8b009f9b02c401c4fbf9f7e133c26e8b8307d60fa4798837500de01c421e86770cfa366c7e5cfc71e87170c7a14fc99f3e15ca7e3c14f1ca612c42b94fbf856a3f041de8fbf1eb53e767e2845d10de19e41248f9c9f8b19dc14d867c9f8735fc39f8ec69f830ce42e08f850ade15c421e843b06ea17dc0c58f609f7f1c7445a88811e6e3c527decb2f1f771cdc7634fb997e6022a603ca71180d3ede3728cdc8407080c0e14c07801a301a7dac86f0115301e597800f10f2301c00c4f95811e1bac7ca4fb3811e1baa7d8c6e5049219e27d7c14901113eb64e38fab8e76287277dc2c91df53ea665c8b8307d60dd4038867d1afa394c6cd4f438ae617dc0c5814e96032c041048305061a0c547a14fa783ca0ba27d2c5bd05b93e8e3ca85fb031606ba7d0c0bf0e2d2f763e88326856b0ad47978ba6856b0ad42678b8307d60fa41ba80710cee19f44a78d9b0d9e394c2e18f8a952314940588a3890df394c33c42b586720ad2194c24d0cf90ad643783290cbe01bc038847d07d23e142ba8f9b1afa2a440098bdd0cf6096427f82b50bc13e560a081491f2a01ca7cfc19302920c340de808899b70c341828cdb00713e76039825901ba022a7cdc56f1f1a15d27cccdab0cd21b2c33b4f97810e3b127cacd290111345679382ee90df1c5c15e82c70592228c461886f10f221b41a78d1511813e4e4fb8a131732276a7c8c715061a0c1418889469f1f0c1c1828039041e2f327c6c1971e4d2c060068b0112d60c327c5c43d087617d27c4c52b164d3e166d583e7091215ba7bec38113913cbe2ca8b828eeb00340a743398b162e0a043c775010e0ec426d867d195e28b419c8577033a3cba795c24f0cf93c565078a1b180e2882194c6530cbe0f9a043c775010e0ca265bc5d30dc632da6cbc6cd0cf129562e88cb4866f0afc6cb4329866e1dd45c18b850c7e19441948a549a0732bc1278cbf8cf219f461bc4630dd5295652a84dd0ac232bc6388677011a1baa52accaf1efa29542318d0294ab32bc52a4a4583322f3219ac8f906d2293a194c33717062e1432886590c221dd4244838f05761644039824f065230dc33e4329866a0ca413f4775866e122478a8611195e1dd45228f851b2a13e42c984cf195e3cac38b8cbf1a7e3e1e164873f10d9291600b8773148a06740084f85866e162c19b87750af20ef47ba87551ea13d1e7a389f89efb157433b84b10dd51dd678a8caf0c220cdc24487750ee63df46ca84cf0b2a1c5c1ca8ce31f0735fc39d8b2e8eeb15743ba86769efb0cdc2448579077a1dcc2c8858b00e63df426e85610cfa0934462875511813e0639d89c69efb32bc7be4f7f899e22123b9c4db0ee53df61ca871719c60b1c164825d1ef71d544624773802a11943b94f79972a26527bbc59100e53dd64dd8f738e7e27b27b8c2ef05d20c440754f6f82e605d41774f6d861e2eea7b5c2a10eed3da605f85769ec71d544dd4f5786222eea797c4b100213c5619b8f150aba3cbc0ce858b1706005c5228010997f093465f800e9e572fcc0cc819501120b240614f15866e162c1ba8b83002a136c3b94ec98e762702671c2c7059202323b9c57702d206540a743379e2a1dcc6718caf1cba3b241ed8f2b1eae0cdc7a98dbe94ab1bac52a4f57899e0cdc3ba8a5594aa19e272ecd7106d20dac1958e5d00e53b266718caf0ee63c547ab8f63033a3d4c76483d51b7d3b267b1819d195e3d5c7a6867709623b247b3c737165d3d8e7ab87731e2a0a9c0fb8dbe9eaf0e343b94d9798ce0bba671c7731eae133c671875f06d20dac1968d9700e5338e7b38f571e561dcc7b18caf1ea63c5467183d31b7d338e2678dab19c615d27b3c5c11ec73d5c3b98337971e0cdc43b4f578ee63c541ba8f2d055a3d5c7b186770eea3b242588011193619f4195875e9ec70a84516808a9eaf338c2b947738ee63cac65783970ee63cac7ab8f1507c20f8c2e084cf195e2e3c660814f00da058c6b48679072e15bc23187710d9a132c2fd4773995e3c547b1819d148a3d9c59787730ead3d9e0ce8f658e7635fa7b1cf57195e3c541bd82a71eaa10f421d86590caa19447b28cc110de230400c8f631ae20d1c3918b1319e5330626e8cc100193d960ca808909ba15c27b1c37b118621b4460871b117e1eb42fb81a1069e0e8a7aacf4d1eaa0f923b9c773072d3d5e6578f151eae3cac1cb8f151eae3cac2e08f61899e15bc2b88dab1e4e10f427f4f5f85aa268a7aecd67136d3d6e50f8f598e6e28727abc3751e5a3cbc7ab8f3f148a15ba7abc37500220fac7aac0711b353d4e00684a9055b13741564f51938e3d3e39f8a1e9e9b11f41d883e49e9727247a4c73f14413d1e39f89bc97232e444da4be597ca268a206c52b0a460b745e68107081a00f22f0c5e10bc61c3a7a2c3af0829))) (q (q (ReplayFast.packedGroup 6 0x3f2e1f28fc989b615dc0b48fc79e5601ca7e0c58b1ea93ede0a7809119653e7e19b82bf04da3e7a7ccc9f713b62d44509432f9e56093c2b284630496384c19783409ea700f401c852699b718f432483ec9337193c32d83ec8ab7286439d89c486730ce42ea85d31eaa1574244899b0ab63e641f5455b9eaa12242ad8339133617542e9855d0c223e646ca499b86723d542c985d50ba61574795899b1f6e004219cccdb1eaa15747a9833899b7156c31e8fc11eaa157466d4fc19eaa156c32784890cb6162c1f6455b8ab63d542ae8f539f8a3452159c2b31439092e165824b0689156e7aa8087015215742bc83bd1ea6156c166867d1182093c2c98f7a8ab7156c38b4d158b7e170c008485190a23452385c70b0bed3d567aa83b11f3938e63af83d71c713ec64598b5f1f253e7e633833c9f3b136c6be89271f333f140084f5398e215ac6044c8b8596322a199c3330ad63024493832f068a093c12a807302e236fc7cc8f52865f0b341978085811602127c3ccb30ad63e1c19f4333866615d2604c2cb18113e660cd80c29f2b0814182823503853cf63228f3c9f170da43af4f559eaa2fd40544f87859a36fa7b4c4ad096218e27b1c24b03853d5626e8715010e3d5401d803906193d56054808718e21c542b68c089e7b191c7cc4c079182022c0468089180d39d60a585c30ae534fe638808d1965336e2df8cb38cee3f143754333866619f25ffc28f02152e0e2678f9b09fd0fa610a83048153266c65980a9170a0fa4324865b087a0fac038806f06ea3cc45c1899b17fe19dc6cd867d09ba3f2a5c2cb85133632ce2678d3e97ff3f144938bfe970b02a432a863d0c9e266c5c28f94933702a404380be84930bbc174831f01d502fe3c48e74815302a42c780a9017e092431f858b1709092612485e592963d2a15dc73b1ec5092605480bf0c22021c2c58b850cb21944124427f81fe2f32124c4890b2201cc124858b0b22170413f42b38eaa27aa13fcfb1057609fc1268ead05661dfc66d86750e2a3bec7b442b3857a221426e8f70849312242c8807304de0dcc33e85611109071e26a85bd0add02a615980bf015209243af81c7010e179426786e78dce1c5a159c0bf015209243af81c7077a0acc3298f9507c63d44267875f124e105c79e8b23068e266c39f89b9138627144de8b158d763e824cdca1b142a27744fc89b707f21c7458a8d67117620ac06288411122366421484270a86265408a83a90de6188a159c7570ebe071c3c8866a838f0d1c3a283bd0aaa10f4219843b07c218fc32c83df0ca22c8c7c58f511eea1c7445f87ad038e17843e286bb0566266a3e2c5e10e3a22fc3d688b3119a22ec45688b515921cfc4cb89bd13461d545d28f5f0562088461d83a91cee069c3e28588838f1c7445f87ad11662d7c45a8b291eea262448989cb143628544d089f9136e362c57082d305620dfc1be80cb038e0ea451881a11966142a090c30502420c32651c54319453d1e4b58bcd06153d0e25684168d57031417745e18e7e271205cc0b900710ace1c089c2851f066c0c98572849302fc7a180a9056618447a384cf124e3d5479b84cf124e21bc33c8ec711623e74147824909fe17843558143171d3d563688fc29e8f3d0c2678f969e8702fc15986511e9a0f947aa86770cfa253c24186cf1c16394a76dc17700e5382e2e18573031617ea6aec0e309fd249e2318eda8bcb32e47a68f551c1619f41638c791f3e066c2b942f785ee1c5a159c0a90f2a357405f80870566190465c85e5099e0f8c442871709963bec16382c9124e3d1c2a183228bcb32e41f28f551c16120c63c85c3031a17ea159c0a90f2a35747a180bf0c22021c3358f95099e0f8c7c18f8709963d1c27b85431f8217947de8fc50ad605dc0398249056609fa7e0c795171e17ec0b18fa29e8f13fc2ff8ccd024a036c08f830b1c8600ea791c2bd061e0ba26aecf43015202fc30883bd087a10ec1f0863f0cb21e542ff85f50b8616f47918f751e963d1c7a887550b0216b438d88b511662b245948b5f15e214346dc850b15c23d7c0558f3713960d3c4c489cb142a26dc4d083fb1ab93c8e15e8f229e7b16f42958f3c9f2b3d341f28f550cee19f47e2806f00263f1c04886ea9f1716f479ec4d50ae23cf42934d3f9a7e1c5a7c3cf830b863e542b84d3f9a7e0b1c7c34f8388c616fc2b74f43817e3c6c1b98f430c7e221426783e49e870dcc78d80a90f2a02fc3088f4307ca19ac2678f6d09ee3e6c0b880e508c6132c0c84f4386e61844043843d08763e2c2ff85c30b7e05b41bb819104de3d5c1888679023e2adc18542db8e2a0c344b58fa9007502a610e80a881ab358c06a42638df2098c37a40a9817e18440438f43011e17547c18fc10e2a133c26e877f01123f2421e843b0cb20f7c2fb82bb1f9e06840d4807304fe0d1c16d8a1d1432267c38d82b1015222fa16dcf810e3622fc3d6873b132e0b6c4e24fc9810e3d347e4867c9f9f19d41268573028201ca7e0cf431f2f3bec38b4f838baa3e5a7a1c0871e8617047c14fbf801a050c7d880729f07133c51a877f0dca3e0a7d0c71b157f0fe455f4f43817e184404385c11f421c5426e877f1e863efc2b984ab156e2f341864fbf829e01bc0b183e5087a10ec2fb4fa18b8215bc2b88f4d087a10ec2fb81631f413ea638a820f0619) (ReplayFast.packedGroup 6 0x3e8e23c86049f030af404e809b1f020e9a7ccc24f00e53e1e34d845d0b1a123a7c0c09d01360dec1c083a912c20d1c19e8c8b067e093c0a6894f054e212a7bdc8bb11223dd445a8881168a2bf43768e4f0e6e26d403589ea9eeb00d401986269eab0fbc65a4e4f9b862572714c12b174e293a6f1c8f91d092e9e2c78ba6986311742474a4f8e6e28321f5c4cf0a7e0faa467c3bd17d6092a40fc26d103d225e61988ce8d1b0f3434686048d27163c3c88e5a80d7074c38e88b51102182473384771176224457e806b117e1eb45948a4f0d8a225c1c28c330d26226c69287be912f1f0c44b8e270d25293e0e9871d116a220430483c5117622445948e671b5a31147148de305ad1f160c58163035d194e2c58b8c866b253c2fa432f9cda3c6c791412b8256287c19a85dd0d3e0cbc30d89cb038a08dc72789b6846f3dec618412b949e3c942ee83350d3e186c3298f55149e1f140f481df03ce08dc11a8d9b11f211746b88073068e05c40b68e870e7e21b43fa80fb02551f162ee83350d3e186c3298a4f0f8a19aa618c1eb11f235c23e2c1c50d3e1d142aa8e45068e09e46d98f7b11ae07b42f08f750cf219f40d882c70e461ae42318c31116a22ec45986eb0f8a2ca44568891119a0a040118dc70e7e270c4d189bd05b208840658a310c453dee13c869f03c62c8c22e8d9a9eef1cfc4dd4f718e7e268a722c58f0ebd293e19a869f065d194e19a85dd0d520cbc329861b03d6078c47c8d9b1ae211745914653866a1774354861b0ca61d5c527827911f10cd67228a21066a3cf639d89ca9e4b1cfc4e34ed981e628c261bcc370cf132fe07d803898bf183c3508c5e99473ab4651820f197d391619a8f36897b1e8c42a84bc962b061c58a4ca3837a3ab258ac181023512f6214842b08de12f253cc4cf0b16328a2eec60d04950cd619786810c1e0cd43508af70d4605540a28ed9058a29e432c894f1c8a0d1c7ad8723116a22ec45f88c9165222b43d68b151312244c4a88a15144226844db8a1b0e9e30f41588cf308e21bdc1d48c45051a1af42ee4b15917622b439b8a13133e286415886bb0ded29e6087894f1eb6051458a8a1513ba27e438e88bb116622445af8a790b5a2e6258ac7371426276c50c8b1513ed3b660a282bf18ce3dbc722c3430ce615d438a834304ae3702650ce850ae61c54339834294f33a142b9871509aa37043398a791e4922de2b987950bea15347d143358d2e0cba199c593171d0cbe04383330c361c1c19a86531eaa0cbc47c8d7106d601cc22e82ad1a7d0cbe13c8d03065e35c2329c6530dfe22da19ac3350ead31461c58e44955f0b345574707969207ac47c4333810e314479e8f710e0e3d5445884dd19423b641998caf033a3b1a7aac4db1ea93dc67b88ed9066632bc0ce825c9e7b0b2c63882571e7a1174231867903c201cc3758145195e30227b8cf7109b613744604f719eaa3284460470798a21c1c76c8333195e06747b343339db232cc232856b0ace157422e8c0906663e1a383cc51010e1c8445d88911b3a1cdc50986bb0c4a07d438384db09ba370469f825708c615b47b847079eaa328469f88c308ba118c16582570e0e070a7b8cc090cf232bc375470783c219e474280730dd632bc3834ca1859a053466d81f70aee340c657845d08c601cc650800c9eab11941dd8677095e32ca79ecc7104ae070c2318679053e1baa798c4030775116626d85710ade051422c807299b705340fb8e13129d32de4a784418bf611042fc4c51810e194c628843d100a3b1c66d843d100a3b1c0a5838b1812186c054c8d7015207b2628c805087a194c0438c5104ba32dc66dc2bf0c36078c66d4ca18332328265bc43d100a097430d814b11ae28f465b81ed0716302265bc27903c20d0c16688c084bb003412e4c51810e314430d81e3057e32dc66dc71709b613740444cb7900a10f47b34ca182e6030a628c6510ca6021c087871b0c36235c5c2c6790d7222ec44887371f3120163688804933732bc650494f8b1a3dda21ec4630d9e19da1f5c58b09f50ce67b78f70815309e41a040878496021c7aa84890b16336a043c24b0672021c64980a88577136c008814b0aed02a67aa858f04960ce47aa848905760fac054801509b60ec42bb8169029e062c79e858b1e620fb421e87950bf90fae7aa858b05763d54244899a85773d542c5824b0c7e0ce47aa84890af20ef47a683e509b615dc0b48fc70575092e7aa858f010e0fac05f824a87d73f047aa8579077a2e1415d424b9eaa12247e0824b07d6136c19c859106ea15dc00a83ed087a3cc45c2814f0122062c2fe894f19652e167aa84891f82092c4cdc59100e60dd4795424b98a2021c05f8f5509120ce47e0824b170a136c1d88c51133600542bb81691f6d31467aa858f04963d547e08579077a0aee15982bb1f01092e0438fc9017e092a219c7150ac6384a125cfc91f820ce47aa8489010e0ef47e5843308760f5465b8c510af216440398f2b0aca092c70982cd1ef53f2e7e083391eaa12247a68fca9f9318447e083391eaa12247e886551b2a3d347e44fd19f820ce47aa84890af2021c1de8fd100e605140ba8707067e1c5416582cd0aee119423182551ef702247bd4fd19fa23d540438fd307aa0cba7bdc25d001e3dea7e9cfc11e9a3caa7e8cfc11eaa12243288f4d0672)) (q (ReplayFast.packedGroup 6 0x76c52783310e350ace29f858b099e29e46e884fb01ce10ec0c841db805604ac7ad8665086a16b42de85bf0b863bf43488a4f112e076c38d88b5117622cc4408b29115a22444668b451eea1b146ce87370d76371c15989b5165e08841408e271a4a1ee2348cf5b03b61c6c45d88b311222d7c286830f01e2367479b8737167a2cbc0fa8389061510d677e812b149e3cdc348802b02563d6c33188970d2607dc21a81db0e3622d445d8881165222b44488b451eea367439b86bb1b8e2d0459e82a7056626d41fd81f51b7e06c416582570386389c69281c5147d10d6095802b0cc61a4c3ca84348d273d6c2bc894f04b61a4c0ed871b0eaa22d445d88b300460f341e28ac9115a224446684e71eea1b146ce87370d76371c59e89b50442294406987b70f2e07f43e146939eb61c6c29988bb112236747aa8b408d231a4479b44358a6613542fa84350a411a46095802b1eb61994331871b116a2b2444b86910d26319c1b284c508ba22da349c1f7057e0a9c6df81dd04ae3c6478882ee8d230afc2bc858d129e139c63381e50d5519a62c684c50be9076e39b89f680d7135478b806b03ee11042b88e851f0636fc0c5836303ca3ef479c8c8a80d70afc2c8858d129e319c0f2824f155e3c62015c06b142a00ac32f89dd143e076c2d685bd155627e2015c06b0256287c01589a1141e1c8445a8693136e1e44594891117a2272a015c02b00d6076c32f89dd142a16f44fc8a1f0b5a2aaa198c8b51102233c1f5402b80d63df4095866900d6076c5078a1f0e3a22d444088cf143e1c7445a8a2107d616fc2e18ec70dda27b47bd802b18ce0cc2015ca0f1652268450f8951122626244db8f1d0d22138c0154331857e3dec12a8343170a15ac0a28cdc83b72e9c035812b141e288464d894b06623a2c34e88050b1607dc5c781db116110f61658f628663287c4f68b4f06621c0c382827d1fa90cc615381f71162095c198843d0cf2052c37f8701068a3ec60c785fa969f0d1c2bc8175122a20147d88c6708fe31c46e08b4f11613ec64db871d116a2b245948a5d05a627740e9865f1341326e0358a2119363cf27becf3d1441326e0358c9b03ee0a9c45882570596322c1a18195028a245421e4c9b94421cec4e58591129e245464d824f100a1b3c3688aaf1d8e22c40a58d2985960d0a64dc24f100a34a455788b097a3163c5e849018e0a326c4804f5985320cfa5e4c56f179215ca66ec9150da23372700c7b31f91157647c855d1e5501ae5d3806a8f4b0d241d0424b858e1e92035cf5900d63cda0edc14b087901ae7be81db025601ac32f84cf0b16092c70087371f621c6a700c58b099e380270fc09f013225b41fc842a8497092c6d58e1f12293df67be8f58892f126c24b8caa9efb04ac035865f0dda1cdc4878985141a276c4f58f7d0796348c38d8267116a2b2452e8f5f08f234327bdc69b010e3dea0edc1db1eb13f5666d89149fa7133c27d4fd19d8607fa7beca711ef9316e4a785f50bf606b40b18c5b0aa50cce2c983330ade11745468e86887b10f47e8800e909307144244eaf802e3aba7e8c6d110dd3f2e39f89c09e6b1cdc79a4fc9808610b27e3c46511b5076e0ed8f369f831cec4e14f878e7621b20edc5ad025601ac32f81db0d021a74745871b116a220439b8a0d1efb276c5cd89ea99b705144a78ca1193705b42fd41db8256076c5274c8f88ba31c20edc1db099e16b4402858b15c63e0c0fb814b1f0e326a5fec2cd19b62ff4006480588ca10f440282ba970b0afc647807283b73bf42d6806b0cbe076c4a78e8509aa1c6c6e082571709076e2d6824f147a3df40fb8c9b03b60b2c69481c31f6f1ae40fa8f0a9f0f20140074f7d8af21cdc7be4f818ac23caa7bec9db15be27aa7bdc4c71f0d3d4e591875a80d72e9c0354a3b859628ea798c2cd19b51b1636283fd0c4501ae0358f589d17164c7454f1788ca3cc2035c12b0cd201ac78b869d0e061c1448a85930a7e17fc0b58dd09e2f3c5c0354045808a08aa78bc08702560fac3344e29813602741d3406b80d62e9c77e406b974e01aa6b2c00d1ac935b624986228807393c6548f16866b2c8c3af406b8256293c201812b0cd2132471483350b8616fc0358cb58e6e2612035c6ed112e1c7445d88911eea22d44408b451e6e1cdc0358b2f136a095463382bf07120cf219ac12b0e3a22fc3d688bb15fa19a465a8d6d0669393e19f833d028a3e626b6cf811c9d0cd619a88978e6e27aa19ac71d117622447ba88b511022d142648e290dda0cd46b68f53112d0cd638e88b3119a1cfc45d88911f823dd445a8881168a22fc3d68b5f1592132471486ed0e6e01ac4da8f7d0eda1b1419a89f70566143473983610f3a0e8c0be8a2e9ea73df403589b4996b2e9c65a8efd8e6e284a714c69b010e3e1a65ace2908071cdc4cf4335899214cc59381091dfa100c34e87030669045e07881168807135465a8523080e100c083886f1ea538a638d812b0cd2132471485ad116a22ec45f888111221eb44678f7b1f0e3e0439b8fc11efa3eda7e0c1fb0d8e18927bec37b1efa0afc633833d19160cfc12781ef151a0bba7dbc8bb11223dd445a8881168a22fc3d68ac9112e3f044fb85b51f6d3f062d68533196a0fbc3b286229f6f27ac4fb82b30b6e39cc3dc4897917e1eb445a8881112d0ace4f583cd0566) (q (ReplayFast.packedGroup 6 0xe4c597428f9f82002458589050cca295c3b8828f0e352d167a380ff057a2eca147c8b5117622044488ec90dca1ae431288cf0c4607d41f785851eca3bec1828bb31dce08d401c81c30cea09344a7828e86ef23a4137837694af00245858a568263063c0cc813094af1dfc39d86d3072635fa3e4c45d14ad10ee48286630b162b8c29f87c9031610ea3e4c58b0f91058e25f809109663c7c5e4843702c617da27ecf2709f92c2e00484630dc624140488b0b123e2c56037848d17912c2e23180090dc619da555c3911e6202223bac18b02c61dd253ccb8f1d0e06547934a4f995e28fe33c868f0c3501ae231806a920b0a0c00448fd8726097236cc2c50db1239e4bc8e1f12c91b661c686d91c4522de007801110f1222e4e189bd173226e243ec3930ef121d61ca8b2e900b0e3c51d808a8f933d843ccc4cf0ae23c9c281470588ca3e72381c1e51e45161626d88fc81fb03f401c42838f161b342e087768397224445686bf0c4a0a0c37b412b85ae035e30184e88057032c0e8400981ae04ac507802b143e2544489898900121d14331855503961a0447281550b0a26dc38d8bc3116a075444088cf0c0a0fac4f6843f079a032c02f8d6706921f222c2c009025600ac33180d7143e072c4728681141e1614332431b93960d247ae41cb9436163c04381cb066a26dc38d88b5165222041f589ed141e254448989890e8a155418d89cb06922e8c6938e271eba032c21f81d10d0a017c43a85890ea90b9e7cd8e8681af035c095802b0cc600241738a0a8d27131422242e785ce26b438e88bb116622b4466858f140e282435d873f13820c6c34088e50d4e238c33486f7028a32842d685eb0eda05dc1cc8d9e8637163c04381cb1c7d0b9e18d82e71f9519a6472859b11c61d6a21fc60703a2181206bc705142200ac50b86bb0cd226cc06b80090256198c349868111ca1a9c40287990a7e37441f58d7301ba10fc1e98ae311821c0c2d6873f0eda271c1bd8c088f3327d447281550d0226444c0894912161d142aa89e901a21e641e686bb10fa219444688a9073a2cf437b8283055e1edc36287c290fb03445648b29173a087c348480589aa16f46f18f248e0b0024382802b0d2604ac331866911ca05544d78903128225e434087450aaa10d44f284cf0a7e37441f580dd07a6214c4af887c886b1c7445a8ac911022f0c30281d508691c16015812b0cc6002433486930d0223940aa8705083e222c38d86bb116a22ec44088ad11222d1430386051b8e1bd45a081d508de2012445c7450aaa25f448389450e3a22d44408ac9119e181c30283eb03aa279c21ac3cd03a2017c21a8a508e0b26c46a988e712ba107c44589a70a7e0fac21f870491171c6c5e188b51176220445688910c0a1bdc37a8b41079a097c402c4931b6d1a4e095802b0cc6002433480d7010e1a4c0e583eb0ebe0d1c71e8f710e7e3cca355c24f155d16662cc8e3d0eb104ce0a6808c81af0024095802b0cca198c35580d700921534402813311c920162c78087039638f479240d78d5600242c7880511ca1a9c06b8f248e0723444698883111e22b438140d7835a051465081770b7e170c06b825d04aa0d0c38a82cb0aea119404548059c8a002237fc27904ea08e2355c6ff0d560024445868111c62012445c12b0056198c2a686ff0d561a4c33280490cd2002404381cb1c7a214c4458371026706b40b883150265222e38d827504f222ec4488b3d03ea0c5411c46ff8d561a4c004812b0056198c38e88b51102233c37f88e30bc11bfe0e58e3d0bc11aae3498669001204ac01586630cca1aac715875f0d021bfc402c80510a71cfc4e14805825600ac331854d0cca0124382c71b0d7622d445d8881115a2244381c6f5096a1c0a37fc1ad00da01bc2a68049028a32842df85c3062a1bfa381c6bb119e214a37fc131179a0b141c48e4e8d571d144d8871d116a22045648e2b0ebe1a04303860503aa17840d68155120e25f42aa814502ee031407189e7079a1a4427346938b1e0022346c88b167919a6334802b001204ac331831b05ce3c92334c12b0056199433180090b1e0c6c03783350d0216162c285bb838a2f0a2c2c36f1e450b9e2c7806f066a0dbc03682bf028a100c5c28ca10532095c2df85c305cd0c6e2c788e5010e076e0ed875e8567153418d80e1035a2b020edc58f176a2c8c3a981cb898a30c2067cd4f176901ae46d8e8a80133d6c38d802b03b6286c0958a0f14421a0c7ad8555116a22044648f15161616140ed806b13f228840958a0f142a00ac50d88b511022c2c0e288cf117e1eb445e87e311662d7c45d8891115a1a0c4a8891313123d6c331841f0cca08643ca873b0566272c4f6868d153e00244ca80cf0b76143428580f501e619a417e81cb182919a63db879d0f86213c35f84bb1c1d16ee20f85550b5a16ec12d8ba9034232da067c583019d16ee3db879d0f9a1ecc2dd80471629002618d854d009219a42d6850d0a1603c41f78009026119a62a6831b0cd231a2035c12b03b6283c45a8881144200ac50d8b0b1e2a23243418f5b0aaa01ac2c2c9b703aa26dc489898906b6392c6b3847502be138c2c2406b825600ac33185bd03b6283c44088cf144219943ca873b056601ac4e5443b8bee10ec1f5469180be10d643a85888663136c26e890483b700ac0958f5b0cc6) (ReplayFast.packedGroup 6 0x23c2013c27d004d07f63ce87b7145e07f43cb4cbb8e7e304450f4cb7813602741d441fd8d7e07f43124c9b8d7e30143124c5b8d7a28ba363c3830d8e1db2339c0a10ce6326c3c7858f18b62ef43ab8c6d11ca059c0b6872b0ae617ec2a584630995240634f86151202185a64dc673187f1e347604c39879626e25b6c79310e919ce3398f4b0f122e1239ac54f0e692b1e2a58ac68ce719cc4a540978a9e025a339c7890e7619ca484c6970c2a185c7a68d848e6b0c8439a49019e9a0cc67e2833090eb0c4c396475d831a06ba24fc69d0e25110615e84dd09b62db42b0890881d702cc0b280ea86631a3c33e40a1814221d419887811936163c5de821d04fa0dc40b38781187e1d5c33785728663028443a83310f1e163c6954331814221d4198849f0dda326c05088750cce1e3c2c78bbd0882375c3ab449f814221d43ae83318cc20c5c3c7858f093e0cc23aec0a10eba196c61c475d90ea0284333878d0eba163c48087569937028443a8c5b8f1e163c5de8757164612042438e0b1629294e3c780ce86632a1c1988a52986330c419a4b0b8f1e2412429c853142919ce3bd877716e20e5433948758bca02843c48777161621d261cc5e1143530564878985143228344ed89f702c6286435d8a2097bb02447d94bd5891a1ada5e8c1eb1a3d2f26267858b0a8213ea5c7c00f1e81258e1608962969f0f2c4ee416387962d445ad888d0d0e1a140b149058a962cb245bc06f00e211742c6870917911dd600688b68ce71b8c6bf4663838a183e0628bba8bbb2cb418988850a9e137426d88d916da15860db803a82c72b24272816309d1127e29a80ef89aa2c9c290808301dd1156048806f0b1a11545e44439899e1654529416382be1a42077c56f1be615da050c0ef0bba02840048b4f0d3e04d430d823702c6235c33c86e504ba0e5424f41638d3e186c46781df11f23abc4608d9b09ba117451f40ef8142058c482866500121b8c3728b4f01de1c5426d84d509ba230421b86730c1d10de47c85610d4e0ca2077cb4f08722d3c05081630012284448286650cc603bc37286e3086e0972077c8f90d4e021c077459b854e3ebc2b8443980121e140674437854e15c461c81931df62eca077c59513d2166c2bc89b30dca1b8c12e86b90e2e0b2477d80ef08ca16142bb83ef086e10e45ea87750c4604b4446899115922e725a7c0a11f5900ae069802a82c7028448286630012058c47ec6d311fa1dfa5a2c6b503c2186a580caf90ebe186c13c8370949f07a47b6488b87261dfa050c0a1120a002444586650d3e163c10e4a3f9ae215c413c816700e5228e6b58ba31afd222e050888b0bba1a7c467861b11f23abc0e281e903be35c438d8371116a059c594857109ba21b45d188a29117028448280090cc61e142c784411cf21b8c37287750ae61dc6337821c8ce7033c3b884d5061e2d14198460f8dc6183c472866f0ae605040b38b010ee21d6a307c6e50dc61d5c3af877118da2ecc5e680391f9e3e52199c10917990a3e23a8fa281db1fc40d340a1851e183c0048905014219ac0b186e50ce62cbc44585dd0c361a3c51e83331f2e137407681e3118519ce004860f0dca0a3c48280a10cd6058c19985dd1eca19cc26d84dd0112222c30d81e301d9222e57b866f0b22222a076c4db09ba022438a86e50c361a3c0f081b70cfa253c22e856d00e606a465b877106e605dc09080ec8ce71c5c38486a31a3e09b451e8efa8c1f002448280a10cd6058c3698b4f00120a3c48280a10cd6058c2ee877f06f6293c5c7896f0c1e16441538a3f110a1c5426e88510ae619cc0e18f86947f1c8c45f87ad0e76271420cc99713460d6c67941638dc6118c5c8894f02c504d63718cba81430a3c32c89050666177400488cf129e0a9c09a84170832028450989db13ee1c6c1fc88bb11222d3c35c86e50c522cbc0fa87090e2a137446181df038619c430d4709929e35242b740a180120a3c2ee88cf0cb2253c1538905066604d438484dd01421b947b2808903be186c57b866f111705042b940a180120a3c2ee88cf0cb2253c1538905066604d420b84190efe1b4c5c7815501411c26004828f0bba233c32c894f054e24141998135082e10642b7845d1a92132c039815518b6222c372866f156e1dc45e687090615222e32c877f01431c6c45d884111ce22fc3d688b316be22b445a8ac906f6293c340873b11d624a44e189c5137226ec4de8d7f111602844318281030e018460187b88833253c15384d50a521c5c05d82c7007104d615385dd0122024c24886e31f06118c51f8cc10e2a135433f857317921dfc340860f0832091409a815506f6214425984b517a2272438d89b5116a0d245ee4bd18e3622d445d88b3117e2b244568b5f0f5a1cec4758929138627144b089b9137626f444586fb10c602840c38c0305521ee2199c5dd1b660ccc3354ba784da28f2199c4cf119e0cca52ac40714a921be4378fbf01152e4623188da971f2bdc52748cf83ce347a147c009051e233c5c2c77710eb1b8c43a48cf80120a3c4678b0b8dc61dec15083951ec9233e004828f0eed21d63bd82a110e910ee231891e851f1c6c1478a0d001210ec4f589051616199445a88bb110222444678a1313922d3c35c87710c4618941f781f50dca16145978ee51df6264c182830f17212d3e3bf8a578da6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x320402580fb07120e2c32a8ac505f20b1438b84511b06144c38787110d46253c7dd85bf08c63052388c6171a7e235c61b470f965e230c23182570386184c6384551810a152c64080fb07120e2c2a88a8706321e3c7de85bf0d373c942318f3f15023b9435c86810d361cdc50d8a0f136e2f844d0469b941a28644da8be1133d03ee04280fb0867023c04982c504aa11441a2814d1a06257c04543bf8a961e3c2c7875b06d638f4262819081f7152c64082c501f60cec20d8fbd0b7e12fc798810b1a020c340a287c5042e325c1bc85f70866257a07dc54b19020b1454383190f1e0c14183841b042e325c07d83bf028a3b04651441b8b86294a196c2cd168d021638c808503550ade633832d004e12042b9426b857e2c3419e8145029a207c124408584d60214368826b07120ada1f6c25512a50ade13580930836021442982550cf21a6c48a83ed028a3c2415b45dd8bda1caa15bca3b0b0a022a135cc7d010a1e4c2ee808517ae214c63e8e7904d61e4c5438a530d9e389a135c08517ae214c63e8e790e221e4c1628a8714a6389c2618cdb0e1e0adc13a806d04d63cca66dc4c30f26336a799c1af0686395c2b18bf499b7336c48a4e798b7e339e2e18fbc8e2302143c98875010a214c63e8ce70f26294c71384c30d9e1c42713c8991aca1dd44578cbb001635aa673c0850f26339a63ec0850f2631f222cc94f08b1242600b8cfc90a702143278793190621d448440858e3202140d5c1ab10a5386615f8efe9b7f093c57b867c810b021419dc78f1c31021604285c30b7e0b145fa8d8308a215a419d4c15854e07dc69f8e790ae52e4e4a78e84912f1a0c5c943bf858a0d1412881bd1a020efc7134085858a15542cc8085112e30542288f2509ba36fc12b8f331de6118c69f867f0d021ae439b8a1513f227745f48a0e9e6713746df8c09191605142b68d3f1d820e9418982050882199c04b4f25858a11444af8dbf029a3cc42bb84631de5340e38a8f8f05b60c640fc4085810a16444a78af71f023cac1278d0312be118c23286791e62022c375408583ee0a9c0428f25028a15b457b8d3e9e4b021415381f714a616642b9846306770cec6288dbe8677302401c82da810b0a9c0fb8f830ae23a144af871706761a8c0424f1d8c3209ec30a4c15982a284a78cc2bb02963cc460480888577023c04882ba97ff0c846644a538296023c162838b1a020d147098f3101fe253c5298bfe8b331e3c2c78bbd0b320dac71e848714ea17ec2fa8e750a9e06ba78bc8ff127a25d43dc4f15807a00e42944e9982060c6474c8cf89e230e5c7a34eff9eb20d0a386c7130e1a0a5415b4b61863e2d8277eca9912de2bfa640c3171901320e18b8c82975f0b141c48bae9df31d7c2478e3c9de70e241c58fbc9dcf09e40f94ee584ae328c63886791c4e118c15086ea9db309ec0f94ec989aa1484041856e9d8309f41bc4a7784fa29da5bcc10316f13aa613c899a9c8b14e47224e9992de0c22745c03900760c22743c4631e7e15d273cc14515ed1f263e4807294ef1adc5ea8a769943051465042ad855a22c2383c69f0e0e397630d80870c2d31064b58bcd058a310272dc2b11341389e16283049c3f0fec3114e078baa0e443bd4dc39b8625625f0ce0717c1386633485989aab0aa437b45998b321d5a555c3911555201640282cd029a3aa2555c14b1812023c2ea8aab0577119415d48058dca095440284650cfd340660482c5060e0c3418b821696d300ac1694a5388ca095c044485390a6268c33985c114a63cd44e54ac58a962382429c85314a61cfc33985c1114f1cec5104897912e27b2429c6730b821cfc4db481187263402140c3151de506ae0d585c110a606ac2e085bf0b8616b440889bd1afe0a044e589bb059e3cd42c7878f0eae1d6c13e837102aa05b445389b9173221a4448869916d22712453c6810f1e272c4b088eb1252152c70c85ff138a12d435d869f13821bd445588a71106223c46686051c161b141108d54902306ac2e085bf0b5a387c3c7858f0eae1d6c13e8347059e31b41b8816d187e3dcc56284cb0bfe153c713873f13ba20447bc4ac58f1e152c340873f0d3e283c56289a11c8b19843954e198a96386270fc1ab0b82387a713c73f13f1387e39d8f48997700340088cba9a031e1c36d8778915f0034008800f115d33665b888989977003c4624bab97562162408ccd910212eae2bc8b5290330a8c680459b94a210fa0d5ce1f0b1e19cc4e381ab14161a7c10e8f4e8357387c2c787450ce6271c1a489f513d228444c0890b0aaa32ec50b8f25143e347c3c286b90dca1b8c0b1825d13b205e42cd81b1035626440688b95102e20645948d4114be22443f18829051e382c3118c9b0d223b645d541ab8a9a06ac2fc459b854e230426e859a9c3f19cc7d64e0b8d0e07543034df38d3e3972530c78f14c1110626a84409be30b247734d478592351a521ceff14851ac63c886b112e6396a6f1c6dd0f121ddc2e085cb0ef206744b7863912ee0a6433f8caf0902352a2a4c0230a912ff60a68bfc99b701b466d4a618a82298219cc2bd0671375e1638f94881b13342064dc580e23e7a6cfc38d1be1201637288049b0b14ac7d247738ee60a9a6a7c5c71df134ae2678dc4948f08545234d1f8b8239e266ec5951fa533061608e98928f146c4a348f18762) (ReplayFast.packedGroup 6 0x11dc23c875495e319047044a55871a1dea077c5c114aa03ba573c091110a0af46c18f3f03c6129c42843398b821dfc1bd86d3139201ac09c899f0e3a22fc3d68d8b19e626d41a382bd110a137479f84a703c60ce442844359a4a10d2571c5c11a3e0a843bd4ad79ed6329a563c6e90eed17562ea8c5c8db71b6c43e459799262aac1ca846319722c542cb42499ede0922562c63b0c6115460068550955f2b245948b6909c921464288f1e9557324c36e839512ed2a0e1538c1b0b0929e61c68ed71e32310253bc8850c32078c79f4a6b8b0e0e82529cdc715e21bdc37a8e770b0d204615e88108273083409c481181fe204251ac0350062143c49a497b806a00c474789349247031475e491f87962b82134c9d90796282a132c71b116a2b2457881610f6e09a41328bc291171b9444548fd9c52161c3ce834b074123061a5879c808b1ed4158804490df18f421948539ad62b5c6b2465380621f7221cc69f1a86021c30d40a393ae2e6c504406b80d6028c2e0878b0ca50fae08d8954847b012411e414f8726083c163830c8167370c4ae40a38b8201ac571853f014602cc6e840a38b822b8c0358db30872133c2c58a35054e053c05183eb077a214c04484cf17e5214e0078c0687d70fac035414f811e1b94429808f100a053a429c06f00da247c35b84651f691c2632c8e688ba70e4c77b45d19df60c32223c63f1e390a0e20283ba82931994025844680d70a0c2c5806b0b82174c05087090146133c2e8814910a517462e084cf0b1628d4051870904ba1b9447e4149854e15bc2b8845d028205240398af70ba223022e9c709014620142e9881395560972384c5c115ce3dfc42985c10b160a9c571806b099e248c05088130e12052435185d10111204e03585c11246028442984cf0b1615bc51a843910de1b943378b2f1afe35ac30b871f038a204c45a486f899e17042c5856f12462b8c4298439146a1174153897b1eca21bc57b81431f7125ee597886f15ee050c5f988c2924717042c584cf146a2b8c402814b1881214e267858b0b820a9c5718853029202244a185c1099e162c51a856f08ba132c5718853031617dc2a182a71f0a248a429c5c1099e162c4bd858b099e28d4429497b854e3e143cc4923899e36a2470c5950d4e3e2a438c1f50c4d214e4028c4090230c44183478182e213f239aca0713a62d444f845d183c2185a27ecaf900e61d7c13c8616882b0d24780438f96ae1d6a035c41500d617441c7858b1926133c51a857114f206540438562871f10542e88c9300d61dcc2678f850b163e24571852b033213f2035c6dd0ba20e3c0358a6b12ed1056267858b0b822b8c51a82a71926065420a896f1da9164e50c8bd3133d021e306808688731e1421c440f881e0042105c20b02710b9e39a8a18817f0ed431840a3817e133c5f986dd1b062fd449184651996236c5b888110b261e0405182e6817f1e2405f4735933e28344e48b7d136907e60fc830c8ba7174c371806a85e700340088036817f2dc405f8e07071a3b5c62040bf899e02fc2e080a10e5a0bcc38b46ab9b5619fa34ecb5d19b919ce3708b7e8b2f1b7c21d4569882a10ca1f2ca8319fa07b403883e488b3083418b8ad518f51146370867e871f0e3c684432d81f60aee6f1826a81f703ec13582bb0c860cec1968b890ce6003a196c26b01f60aec321833b0d962dec2e18563065a165a19dc4ad096218c215dc33b057603ec13584510e2a136c26a85690d3a11640078251068a158c1508649082a333a34ec451057603ec79d8ce688a3257c2284673829611660ce8c0888a309ac228863d057603ec67382ab0dc2095433f856b08ca29dc17c445184d60aec07d85c30866158c228832d8dc2095433f832d08ca00f2228c5c31a2a003401d4297852e0a6c31942bb81f609ac7b48bf504263cfa07dc26b01f61c3c23186df17223cfc4a7856e81f709ac07d87930c861b2c5bd84511726116426a82ba88a3093c34e867885771cac2a5841481f709ac07d8c510575110621785f685773c6422840fb8b32370413584410c7a166407d8b93057619cc0fb86ab001a009c15546738ce61b847de46739246119448f44418b3209ac33980fb17261cd42b18f31088200ec351846500221b8448f473584d619cc15dc2bb10e20222388c06f19851c3e23186df1501129e25584a717811a6e67989a08ce7136c26e803a8ac710cc4b78a7b0c65117e77f8bfc807700ec01e8636881f103c22f45518022003c78a451393da27744db89a1132a002c50744419e623c641558011001e00f4220445194761b8400744419dba0ad2219c637156e18c220dc6df12f50efe25584a70c610b8e31984af0c6d0ade1ef8e3c84d702142e08673071a02fa0d5c7930cba1cd207dc0710b1a3a12042c0850b7a043c33940858e3206ac042854b01f6196c54940fb877e03ec042854b1616106c1358ef3097e16fc18982bf110a114423184dd08823cfc69f8257056e0ba41a182eb036e158c54c811f0bed09ae042854b06261cc44708b0b057e0c14183826b18ce0d8c2c684c505c6311c176811f1cae16fc2198fbc877f03ec563808485f33bfc55782cb011503ee07d80850a960e2c1c48c810aa20efc2898fbd0b7e0e2c1c48fbd058a114479284630d36137479f82f91a7e095c76c81c28a2702142a883bf0a96)) (q (ReplayFast.packedGroup 6 0x1a426f886d0b5a1cf41dc8879058a21ac186858f1bfa2fd43af84cf0d0210d446247af8022003c006873f163101a63b18bcd12d63f0c034876c8f0f00dc38f825c8b33238c4094557849e25ca01bcbcd0f0e1b6476380370f1e3d9a01bc6d91d8e003c0068011006e00645e6896b0f5e35945b48557063222643f0873f10da0b14186837b0e7a1db443587370b5a166446147e18632006415888d111aa216c3d68d8d10da0b14186837b1ab60e8446183470eb629842bc8b9d11891ebe36c831716d11e1e77e8d6a8db301ac41b800f001a0044620878685bf133c2ca88e11d0900de01b87930db23b1c16f8bd71ecd0b7e7638011001e00345e6896b072e0c3416f8f668db30044007800d00d61b6441b87878e8221b201bc793001e004400688c50f0e2da418b8bcd12d62a646b58a891132034401b88c71636003c008800d118a35945e6896b153235ac45787e10eea193c1f24037801e004400688c50f0e2da418b8a8911322f344b58a991ad600f401b87af10de2d7471347af9d8e003c008800d118a25fc13588370b622dec068800f0022003401e80370f5e0fe45ae88ae96f709ac41b800f0022003446285790afa3ba25aec54b16b91e1e5e6896b153235ac54488990022003c006806b0f0e1b6441b886d1bfe0d245d588c295130c645448b6896db167c5a94b698022003c0068e8b058a3c425aec65b1c352d3e07181ad02592d1e2cf84fe967f14fc2cf8d5e965f01b41278e0296332f5c4364a578eee1de42e58a56962b16b42e38f92961714cc58c4b039196029411c4ae78b3a3232571c2bd1c412b5e28f819b086529de3258a768077137c208820d0c820b8c09c8d4700760b1c63c8d3d06652b162fa85fd105f05bc0d743b1804e05d430d8489076220bc0394a9d89a20f6c28180270c350ab638282ac950725c40358988810f021c5e44a798a823742460c34d118102fe05f83bf1a1d29de15e845894d7276c1e58a0c927f190c5b6486f958a1b5443748b18b8e17d2451ce13170e0cfa1c7c59f071d21667d3807281d314bc2668def150902c6266850101d202c400a8a851e8614922c2c585179e3f1a429c7590eb61a9c51b40a78d0a029a428c78f150d204e3ad86a712e520160818f208437083454e41d78c0e1bdc361825f0436075a3fac5c51d251ea63ac875706d225ca3b9c0271cd51cb6325872c8cc7198c274477189d227b23a4c07315f231fa369c06b001119a60ee8205047d184631f86148bff1d5c24385fe8bab129425885fc8b83134426988b08b2f165c2a080e706262d2c5dd82eb0c2205d4282459781ce01b438a8c6107b63734281455b8f1e35ea22ac5a3164510ee18b8e9f04d5106615f82eb18d2039c13d8072867318f41718e4885e70d6c2be8858837f06fc38a82e30c661b843378d7d001d0aee29085250bae176405d8039179a1b9449f42a58dc61b7420b423b95ee186c0f581e31b3611fc039419589ee05946b988e5186104ce3c88b8c81df2e9c75740cf82c20b52050c9ed169e283a035c06b057602840678133138e1b8c68f8faa819f028406785c10eee1dec372839504b9033e05087851f5a02844028812814317040778b0301de02842e08b710baa1ddc36685d0814303bc2e08c13019e028209ac1eb0c2d033e2e084d5194e2b5c2a88199032a033a050c0a114f204d42e0806b0e760a9209ac5c11709033e59387a90aee14cc04140a18b823044571877b047617442e0806b1a3e163c0678ae30dba1dec1bd8135014208ec6bf8cbb001e35ac179871b069222d445f8de716521eb466c88a319e60e840e28d650546092e18a82428477163c68f87711e5904d63348dfd0ec103be3c58785049604cc2ad824b01de1cec12581330b821e2c3c280ef0672028438d88b5117e2ca43d6813500d6092c07781330dc63b5c1bd846313460d6c1698cf307421fd40e2899705460c54741823a8673024c09985c10dc63b5c1bd859702722e444a7871b15ce22fc3d6873b083103be09984630f0a1e2c19c843b01de17bc0e3443b80d61e143c581330b823b5c19c8a130e3622fc3d688bb112222d459489f7014227244f5837b0da626d409ac43b026617043718ed70ee6338c2318091110a04d45c88a7709ba184c4a7885088771e142e0813308aa1b8c3c5843a8da70d245ca82d31b161e944c981c5133e0a8c18a8243047601240fa8b3f13b50ce609986e30126170419c85968267118c37185c115023cfc5c985771f8e04ca125c7850f1629e4125855a8ba300445c7424b849617044458aab09aa2c540848550849717043c28a7900d60a9439d824a87732f344b58852849701ac2e0878514f20a944458aab142627dc597871b117622cc45f889116be1eb436986b9072a01ac3c289eb129a26142e086250f4e0ee40fa83ef06fa0aa40fd8df115061e944cf88c3136a0c3c12543b98da61ae41ca81790b821d8c2aa8a9f0c4a1e9c1dc81f507de143454180f10ba11a2673b8b0b1c1d0a964458aab137627244de89c31afe0a9436986b90e3622ec44888ad117e1eb44598b5f116a2b246bf817912c224a44758e73153e294c344874914d50a9638d88b316be22ec448896112521d8c1bd877f0d721b946bf8179153e189414482a49557324c1c98aaa94f317044028a78962b170459387a90a6617bc15384169617) (ReplayFast.packedGroup 6 0x1e34005873d136e283c4d085130142074c042400b93f626644d5800b150e263a12ec53504b9204e3a089e08e2733944e542758d3209d22f6c381137d030e0618088820b1de40ce87768073041401c42758f1a1d5c3ac81750e56168c03982750bda1c4a1dcc64f0f1a0ee23f0c5390c92102c6c784b10fc11e1e7838dd482df3814037816f17f1156e3c7855b0f0e09f415a448996662dc462b800c85231e3c13bc4891025090e18e81e915e2090c13b8290826314f418f86570c7a0af408189190d96317c53481bd0262230c4b7429183d20a42576c4111de9250e584894295cb195c5e242c385820b0c04446518ca2350a56cc69f145a344256bcad706da0dbc57c8ad895af1e1455040e181c22b5a56cc97304392b5e18882ea800f2fb434f8bb51542001c0ba823a8d6b1a7c57841358d6a04d2217c42f1e2528e62e58a3890271a7c550875702ea01cc13c83b11b291226352875714ea12244094a398b9a003217cc2f91dfe0704166c2cd0111257e0cd800c914f15045494781939618043c08d19114d1e0651c82cf0c2a0f8c79e8a2112be16546cc87811ae12a26169881715fa1e4c0318a1a94730c5c2a08cc892bf185430b833111ae1b4647884ab0cf117061678a0f062e1b4426785c11212257c68c8a2092bf0b3c36884cf1b5d242612b8615118623c463846d192be1c5c67e82cd07b6022231bc2e30c6e33c47a289088ac3005c00985610c56185a367c6cf0da200324bfcd491af902163048a5f117613845688721143e0214502857d10a228824bbc7bb1a8a38ea0c6c18f031a0c32470c64d062e152c39848c78d7a35b437a479b8f360f0c3ce48c5857e0d0a461c679095619f245cc6df197922c626b84d5090319e433f848108cd22be38b889989b2135c0444879833a0032437c3891d2d19860488093072d00661588c3d0d020062227c661089d075e705868703ad11fe23f8d4a8b372204564859a90db0b2c69745d98bb20032435c5410f6213fc6ac80dd81ba02220fbc2a703ee022242dc26b1b75212e26d8ae4905f095c694470989a6134404483e10e11101620283d30885209e20888218a4217143f0c52515ae14823d8cdcd1d351ebe30b861503d60f8c03947a981ce168427f478792e62ed23bac6e11af107be13d81ee88670cec219470d8e2a2daa380c7b111fd1b66370800c81173b8c31c808b12dd023626e84db0111022e0ce8c5481130224046808b00191b5e0a085748c8f08343238ab08dab27b42be8a0488031b5c36a800c80fb143428580f900fa1002365c31119f11a264588aed0b8e16840848d2c8bd314fc6af45dd905e17d22e8c0e50ad7150c5a34139827200ec10684df14f6066418484111df51576035855d0cf219dc6b480711a95157603586a10d46352c6b4867e8aa32c14006449f8f522be42d2836b0eb5097612e872e88332bf44208a5b117210a21dcc69f0eae18542448ad8860314d460e42df872a003215ac75b0b4a2bd212ec78f0d322d4c2d2858f0eb225cc13a826f11d209742cf86b10b320ad424f865b0cba193c18c8cdf0a250ad63c787010bb909763c7824996a625cc34c875904de365a093c1270ed906e618982ea81f71e3c07d41278e7a1aec4ff40fb86ce1d6c0dc812700d6165407d41b986ce1d6c5f682bf00262bd403681730601049e1b387590eb612345f682bf0bd209c451b8073049205cc0dc830080d30afc26b8716807b1a9420c402d99e20edc31b401999aa368468e400d8fc200267b380090eea00b4008800f001a1cfc39e886d10d61c1c21c81ed0b1e0da46b84009801a25ac0078011179a00244bf87af006e09740168d650f0e22fc3d688b3119a22ec45688b51592212c41383b9115e0b7c462803d00d216b458588c71ce616d409386cb00322f4c61d8689186636da01ec00f00220034004897f007a1ae415a42df801225fc006896b001e004401e82de877300244bf800d12d6003c008803d0772231416fc8210f0e22cc4668011001e003439f80690e7a21b42d682df10d50ee601b825d005a35943c388bb115a22d45648745001225fc008800f001a212c41383cb024e1ae436580190e7a29745e986850d0e3d7c3484127801225dc4bf40098022003c0068bcd12d61b6476387af00220034007803704ba00b436c8ec70e4622cc466861f179a1cdc39e873f118621ac43682c50012231c26a8a690aa228e42d6876d0d721aec2e886990aba19dc5a4845d0ad60c8c71e83430252049c1278eda801300dc12e86d91d8e1c8c4598b5f117622440048b990eca2d42004c8af0c3e1b6401b800d001e0044763873d10d6002439f886d0e6e230c016858f07721a643c884c90ec20da438643b9801e004400686d91d8e1cdc461873d10d61cfc43682c5006e097439188b3119a187c5e6896b00321bac1dc830c88ab1e1410e84550eb1204e34f8d868f571eac431402d805a1f8636c8ec68b3316643d4402d805a3d9a3d7c37b070230d4436402d801e003400887af00321e1c45988cd007a2f344b5802d0c7225fc35d80690e7e16b439e886d10d60b141dc8ca905b62e4a1dcc58f0ec60e5c0078011001a00f44b5863912fe1aec03485ad1bfa1d7c47286a7194100b6007800d00221ebc3a287871166233445a8b29006e09743b18219007a212c413802d179a25ac35c86eb0e7e))) (q (q (ReplayFast.packedGroup 6 0x53c0b585c7027505ae35c86e50dc61bd437b800d096e05e42c3413b8d3e28740a18a030d2e28644ed814f0e3622f43f188bb115a26144a6890f15ee055435086810efe14dc4c9813b0aa2383c37b84b70b0e068c0b589b501a20fc4797416b83d239b209dc69f13261a5c1bd88bf0f5a28640b581a3074e0e8c158813a82d71a7c34b8a190d7a1afc4c9837b117e1eb445d8afd130a25344878af702aa28bc2c3879d074238bc031813b8276267a0a7c57b078e1d5209dc69f071a27241a489b503d20cba074c0f30a5603cc26684c702862bdc350869f0d2e24ec1f083db01d2256c15d845f082e0a9409d40e98f2a16846de816b01d104ee75081430d42352c2ae81c10cfd03ce34f84c71b6222cc5af869f0d2e286450981431406131c4fb8af7035a36c439e8a21117622b445a8ac9129a05543408a9b01e61434431850f0b5a16cc4ed83ef027614f44f5413b8b4217a41f087090a7e267c0258c85187903ce34f8143140603cc31a838d0a2903ce34f84c7143a1c6c34f89f7035a264c07980f501e2050c5018a1315361a5c50c8985129a2bdc0aa8681116a22ec3f288ad11221cf4510814f0dea1bdc1548b510c46142451787a30fd2215409d414f94262a6c4c2894d0d721afc6488a57145e1e8c2d68a39162a178c2f387e910aa2e64285814f07de04ec61e899f0cb2174c22182c9090904ee25d846b08e215643a0813a8aa338342c941ad8d3e050c50184c7143a1a5c57b81ad13ee284c0aa86810aa2038c2d085430a0a0f844ed83f90ad203c43d5456981c6150c2d08505077a2d3c01f8aa68aa304344fb8a19142626144a6890f0c0227ac38d88b5117622cc45f8ac9115a2d7c3d68a9b0e7a28842a8850d17323e4c28580f10a9a0fec2e0899f0b2630f435f8e77097615a4427818502fa16aa2e0c049145516ae3ce82af074d15a62868a2f0fba20d46b18ae109ce15ec1e7455195362b244a685ad0b6614f6529851d8d72312428ac741139113762e084c289b31cfc4df44c78d3e050c19c8dba87cb0f941d98cfc86731e2419c844196e20e542a8441b8b4221aa1b9c1e303850ce63c482a78ef61de414bc6e51471084649b8bfb0111080e78689e4837f19cc20d41a9929e25fa0a1c06b0d3e05a42f2414183be080a05fc5230a5214cc20b400f8672003a05ac6a3129e05a457b869f017e004c00a84dd028615c47c1886b0b7a170c135863d145215a438b801b016a17ac1b98176817f1a8c4a780bf0112136c15384651a2a21ac135863d052e114205fc0bf0d46253c0b48af70d422a340a08a7904d618f40df87170ada131c36f8e8305c502fe351894f15ee2fcc26784d504d618f426c857308c619bc05f8c2519de08442a581b7001e18640d4844089b3170c2df8567098f00dc19cce5308a1084600b82110671130e3c089b682d305a457b81450d46253c2e185bf001a130c23282cd10dd130e2528f3b0ae912966048ebb1501117e166871682d32bdc0a28169181220bc0ba857302e7118c628416995ee051442582cd0d4607dc0b48089004e05cc26e845e82d307dc79f84630aee05a40a6807308a60222166c2cb0599106e20d800c891314cc3fa448587aa0222194c4d10b4e28dc3538329049a230c23343b994321ce46ce806b13fd0cee0728f5686332e840e1430390a60da44718a370ead0b9631e809681170c64081808b0e2a2dd444c408b863214f46828a25011624cc172408b8a7a28942098d05033a3a6453d82c70592022a180c56305c60cec1818ea285cb3b8c28f8c7885b7102c5df889905b506be3258317035d0b6e3f08b368523192c18b8be717e601340d7cdfb171609cc0f8418f862e3a7a0b7c17104f20b941b840bb8f1e127a048c09111321c5405d832116f102ee02780910632024429e84cd09b22012048c0910b8a1724006894709b2135c16d82a1052102461dc88990122084c05d816f031e22e4628416f8c86226410985350e2a31e4182851d02121c9c5e0816f0baa12942ee418f8c86226410985350e2a19840c78727061214740848bc1054200320c7c16f031e381205dc3b909aa0c046dd409181221e3c26a83b91b75024629a84d70e5e0c5c0488527021202ec0b7800b099a14d439783170e56135c0488527021202ec0b7864f001a135444c8715035e01b40f98cd1052106be0d7870b0bfa131c2d5416f9c0a05bc0d740bb8a6a0ee426a80bb0bf23a943ad8dba817714d439583b9099a135424481af0bfa130c2428667017616aa244c5a51b75024620b84a101222b121dcc78909110a4644c8e53116109d637186e5001909767948413178108ee44c864b0a2a29fa074cecb0bf102ee12e80bb052202ec18080070e4e258c44c888481770c0431e852f099a1c5c05d8c2b016224ec07d823a817718f41ed80e901760b1c46f425d8cae0c02042ca6100171e3412e8bd7001630fc13a86430cba0ee43c680850db6265c4df89c3137626f4675898d0d5e2f943ff82490e251ffe02083f90b6230bc62786b90ffe20f434c8cd5103210aa357c78d00161abc4dd46db801630fc409878d16d9048e091830a8017002c13a878d0db62bd47628a7305bd2bd6005878d0db628e2534cb5113f9021613a865b187e27443a089b8801709d432d800b187e274439e89dc80171ac42708c3f04ea196c321865d0772) (ReplayFast.packedGroup 6 0x199a149c4ef122e0dca098c5350e5e342c04184cd009e04c418b85930cce333420984110c5a381400680df0a3e0c341bd838900360a4c3c38c2a8527167c39d82e68263133429a8c58810714d45968535099a1ea4027804d01062fdc29285c50b923bbc0068313057a2d2c0988667042a0fa42ea86388263082474e8293047207940ee807307ae041a041c535169614d4266804f009a1c9c0418eef09f637342c9831f0262199a18fc2bd1f4e1bfc1048205081904c62668aec8107013c6ea859d0906020c2e285c90a3e3bf2041c535099a1ea4542875d1cad013e0418535063e2ffc027813116c10c7e0418b61063e022c333835587e21422190c78f0b3108ce29a83390bce36ea041c0970bba192c19085351cbe02442c9810308b2110c2ec80830b8a08cc006830b14f60d522eec0970bba022c33345dd8bba025a2f3c5bd1d92162c13545dd8a6a2ffc0278091150e1c9c08185d996e6148a2ebc6bf18b517561508a4484ef1ddc43e8a38820b3bb4082887d0019049609285fe800f001c13b45d3931e03444f045c18e7e006a2d5c64b1675164e2e48aac8af7189c14586228ad30c4471644338bae176205cc315017104062ae85250a420404219455d944e226205cc10314463a3420880de802b00540c98012802b02e40c980148ab314ac20985208aa31edc05381d50c1514f656a830488d7017423c847108d631dc70044598a6e2892148ca77052104e618b8138835f192c22c88e1012e0b1c15e804d035d12f62a08a94887307d455844359b9a1412207c6170f5e07ac0f1840e8833066407943c1836e07b2157c2c30e2d0a3e0208afd083233d4031426589d2218408c41db881613542de852083a319545a141b18c9e2a4a0d4c8530ee62ed207ac3f9107e21942878a9b01ea12f2095ccdf139500a6005802880fb1e3c641401b803600a64e485e500d624ba00dc01b054e272a00dc01b19be163c5b189c700fa06543af812b134600a44e08237087100a666f858f00362d8c4e3807d032a1d7c09589a3066a11744dd80290eaa0ef41e5848f098a26e2095c2cf18da06a203ec01b0782337a00dc69f13820a9c4e58cdf00fa271c3c7885118a60ad46ab898d137609ac1a389a3003630e470e407d854e272c66f869f13821a943408195137600a403e89a316460af45e18a7d17dd00a60148a71051d00a62bc874511d6258438d88b5110200a47af86090c0a1a0413386910e7a08744e540298e3622ec45683bd0796138c014812b134500a64dc85790e8a23ac4b08bb50d621e144e289cb19be1cf4014815511ca076a014c6910b121a1c15788730df61bdc423802882571d140958d670e7a0d1c4e58785056904ae4e4871f116a2b2459480cf110223ac4b089bf0b1e10d44e0844d00fa1a440ea8e63157501f638f88b5110201ac594858f086a270422689cb1592033c47589611252139c69b8755155e0f140e8834704ca2f0c3cb868103621d84046807d116e04aa226c28f089910d621c8c871ae1033e06980ce83531cfc4dd812b9e6a337c2c7873f16c6271c19a89a3035227043c889c50e3a22d45948d251102382c56488eb12c224a439e8737086a1a140958691178e2aba03ec73f1e6a1e444e2871d116a2ca469288811c1622cc5af88bb15fa2b24475896112521cf466f87370b5a17ac2de85e3137a2f6421a80f10d0a04ac3488d6301a229744c6807d137217044cb41a98b1e10e46b881c51c99065639f8cdf1e6a133c2ca81a90ebe1d5c0ca853d08720f8c51f816f0bc62d1a29ec5950ebe0d1c3ab8705099e14f42ca84cf1bb22d1c2f188b68a7b03147cd8d6708ba0cd44d141958b2a133c7448cdd1dde150c2f881950ae106a62ca84cf0d02050c35388e5138206a438e88b5110218141de8e8919ba1e640b885e31779147610681510619145616182ee8a13226448c844304122c3a269c1e712e5128666981e3027512162e481011615110606280c280fb36d40e98e671a46182434380a7078a25dc3eb883900f90a9e3c28441054d11ae3038605039a1e6a16ec4cb0942171416e44438a6e3412210c42109c910de09d871683fb3dd40fe41d780ba075a1f2c13b07c906562ca8194855b01ac156441b81be1c5a20bc13b10d5103e09d841a87e30b1c5bc437391322a42197cc0b05990ca6160837282a7054c19440e1857a0382164c4d7104d04ce2cf81328577136c20741c180d6367a0d6c2c510dd05ae15e86ca82a710dc04641519de2037a09dc4d102a1037e163813a8113037c044413f827e02220a3c1470111041e083808881b7036c04440d981b202220a6c14d011102de05b808882a3134c044413b8592022205ec0bd0111005600a8150821700540a9401380260542079c013021503a634f86971432131c50e8a1301d21c6c45d88ad01e604ec0a186811b7605ac37b81ad06f6171c64841ad8d3e1a5c50c84c7142622ec45686810df612d437b86b9117e1eb407980e902761a7c57b83a70342171c2fb8c4913921e944da8885057a3dbc0f1889882d71a7c0a18dbb02d61a7c0a18a030b8e14720b5c69f0d2e2864158899f0286287438d88bb1b76224450187410f4e18944e483ef03ea171c29087151132077c719413b8d3e050c6dd85330d3e1a5c50c8a1d13d61c6c45d88ad0286280c4c2894d121e2bdc0aa868113b6)) (q (ReplayFast.packedGroup 6 0x22f456488410fc637b408e864512aa25f4072868312d2261464c84ea810b18f431f89650c7625f44c0809d0132027c39088bb115a2bf44208d3b085a07141de86ad0c3501f60e28f04806f11943828f2b129d001e01b854b00fa001c2278a21087636ba03ec0071cde00de042807d144200dc2d08f3c80fb01f40034085800e06bc05a89f90a6a02140e340b5806e09ac5028a0f142a277405089ed000e0fe40f3800b0f2606ac32e8c651442265402689b70afa02d45d28ad110ae07145478871047d079e4ee803713da09ac5028a0f1436079c51083210e25079e2be8896810b00dc135878f1b7500de01b8084838f1cbc05ac317000d00de01b8a0f016a001c2c58e5d03be079c20b40379792133c2c585410c0236ac7c18b831afa071c01b89f90b3a1a0463882ac848b0c0c62941db8a66076a07ac24501e90c7e39b82f586722622179c68302610b9e55a88e6858322ec4208dec855f0fbc74740b180d6163c2f282c50b22253c6df824f0aca118c058834482631c6c55c86fa808b074c09880450f7509fe046817502e21b5c23280c28467040c1868c79042a08cc006425387d209fc18342338a6e22642c941d1802e14220decdbb065a17920d8cd430d3e235c30a80f58da219f2077cd430d3e0cc430a88f107be0f54049868f0a1102c60d6808787160032014c4d109fe13ec07188e51c71001e0038a1b0f26021c2a08b2d03a227744d080071436021c3c989b7005202c454389948163286c25e8a1513f20fe4453864f141e074c0058a2113122544020835b01620ef45e48a0505a60fe440b8b29112215ec07a40b1964a1822014c9a1136e001c50d8087114e193c50781d30016288425e854103a2133407780b1077a1824444881b12362fd401440ef800e286c3c98a86810f03bc0038a1b010e1e4c0e881b1150e144a077c0071436021c3c98b2c810f27b40038a1b001628843c981d10a9e2654043826b140a15f407789b710ea0c4c32788d9141e02840e28ad081df286c00582f31441021e0e8854f0a6a001c50d87930c8624fc28986fd0c6e084c17a83e50e2d001e0e889dd13420c7c50780071442021c07785350a82153c39485e30bde1c944f6899510b60a3c42e81bd0baa258c30a83bd1e9a13942be8a05011a15ba0dec9b70c6e2e941de8cfa81df0c7c50784c7037a0abc07780170dda0c7c507800703a208cc19682cb04ae31c433c85091e9a12ac3888e6113361baa0dec6ed063e283c0038a21010e0abc4db835b134203bc1588253098e06f40e288d7036e06ec16084c31d021c9c61342c1837631c433c84ab0dd60a844cd8e171811094e4db8a0f0c7a13746c841bd81de005c18f8a0f1cba186c1f181bd04ae14220dec31f141e186c1f180870c2e1c9c72e80ef002e0b1c2848253037a0c141848199072d0abe0778087063e283c00381d113ba26842ea81e30582185c30d872719820ba4062834702e20abc27a80e50f6226541268041065207d452d880715fa1f8c416869b06f635dc57f42af8c36005c6ca8f4d18e23c6a077c087063e283c2d485d505ce17641968e5d011a03bc15742e78276165c20787b10e4e07ac173861b07b602222ecc31f141e001c6dd45d5863e131c50745a9863e283c263831f141e001c2d485e50baa36ec196858b0e0a036a2eacdbb1ba20cb22d4c31f141e001c5108087136e0d6c4d081d113ba26542d4861b038a2a222d4c31f141e001c51082330b4204ec1ed845e8b430cb46d74233863e283c00385e4810f0c7c50780070466150439580871b7508ce18f8a0f000e07442d08535155208ca2d0c1d1150e0c7c507800713ba27b44ca89a110b618f443a8637051e26dc67d885d077a2e92003c78f1486001a18fc1d113ba268418f8a210f1e0c846ab801b136e074c488881715fa018c4288994863f07443768683063d16761de860113ba095435586b90dc22d6c50a431f8e8a18044ee894b1b760cb4267858b1f062f2402783bd1b5627e43028e7510fe003454782550d561ae4370828596a228520e8c31f03a20a143c787930b3a26dc6dd8f7f04d50a161428905136d103612b88e9105d0a1618f81d1050a196c2ce83210a961034389459d9342286c5078e111441074632a8285063e1e3c26381d110b50c7e2a58649183a28844a58dbb058a0c7a284c6790cfa12ac2334085867233946dd8085003513e666886ea881b1a741354125867a0e2c1c4800c810b15043c7872f0b3e0e3c42980850a0a049471e429191022b243318608827304e414843d787ae3bfc2b88575095200321ebc14b14cd0bc638a84fa85db19345c542e785ce07ac569850105d60f6c16142e785da0b9c17843738c9a2cea18fc87706590bde6048a3b0e1e052c36c41b9857a06e2173ca9d05850b6651b836d0b5228dc57c81eb05b20bbc16183db0c350b6651b81eb0b522be427c861a83e329bc16c41318d0e181a041c0710d66259a027c4cd009e14d4041813103e2177c2ce85a1150a39fc6f58dd30a0107c661581f1075e36f4027808307ce01bc48b8fcd02621e3c19c8535164e36ea0f8c04f010636f46158dab02621e3c266853517ee149414985c50b9201bc036800d0d6e0f9c00b81f105ce0bdc39842e7809a1c9c173820904722c0c14a867a826313340988bf70b92171400685351a161cbc18b82e78eea) (q (ReplayFast.packedGroup 6 0x6bc0878135126a00bc0188b671bca247211bc809035e043c09a8935006600bc685864f0cae2514114ca5b1241088e2e2844284231cf449c41e7862a0fc2087c10f12a201ac49c87390f0a2532087c1e7128a1e4408741e783ba252401980350d7635bc38d410f826a24d44a6873b1252043c39c893883bb0ce44a887370f1e25320e3c8e904ae0dda0d7c949006600d455e41998e6e253209ac033006a189c44987cb1b7103ee6e4892081df1c8456e8db881b30af410680bb9d560c3c56a40b3803624bc3a08a02813f1ce431189fc813b10cc75c409b8b02338200ec00b003a368c02340518016007401787b88017002c4c2823700a20ce44c0400b80a2260404d897100161e3c122409b80a2026c4c0400b80a22604005826b12e2026e19c873d1311002e005895900a226043258317031e0834396854f0a961e4c0268bcb05720a542d5409981ce0cda04bc899036e185a03cc2d90a060f8c1ed8b230a2901d63c8824880a71c246af405180a2014c4be405180a2257438f88bf0f5a32dc1a4896103ce2f5c4c2405380a2257438f88bf0f5a079c4c288bb00a602ea028c00b12b20c3c028807480ef101c623852103ba226203ac955057a002c4ac830f0132026c38d88bd0fc6047406281c705d5015618780fa80a722b44208dc70d72002c4ac8099013e1aec4bc820d0c722cec1f7864d08562592028c00b12b20d5415e871900f201dc03a805500a2014c44280ef013a02cc2a680fb1e2e036432f864d12fa1b4c04b8971130a1cf405d40d9809219a406c83b3076e112207dc65915c502ce00580b312b103be44381dd027502ce059897515c6002c4ac864105ce1c6a05dc2a713110276005895906aa25b403c807700ea01540288053149e3c5c059809d1ead02ce4b489650e360f2c160409d83ca07742a68049056604bc03980f1197e13141e882af0889021606f83d305e1002e04e800b016632d2005c09d00ea01dc029807900a201540428a59001626044be86bb1c1a371a059c00b13022a940058981016625740e380990016260415e8d3b038a026c17482ef0622031459089548167086416780bb11762bf44208d3b0166071435486511a6a37b205dc00b0e3a260204ec00b13021c740778989017625f404e8985043222ec45f8afd0f5a02cc3548199177103be05d897d013a1ac44c2409d8016260438d80ef12ba22fc3d688bd0fc622ec57e809d0132026c11481f5057a0e9c1bd8305061a0c4407883ea81df084445f40bb9312002c4c0809d013e02ec4c282230e761c6c0fa896111760e3416288ad0df21bec18686b90d0219e433b8c4904aa12a44af40bb8e8a02ec077800b154a2602077c95d1a76071415e800b1302026404d871d035e22f41a387e305de0ba4062831101dd02ee005898100ea01dc0298055013a026c04f871b117622fc09a88ad0f5a074c61e8cb7074e0d2434a8387104a2272005c2f5063e261400589750e7e02ec4b0400b80ea01dc029807900a201540428a59063e2614005897d0d76371c45588030432180405980fb0e7e258211bc737131108463d681e786b632da0dcc3d309f506661a38cb681df04744aa4097813a027c1794085810a025c4c080ef12ea06644be86971a36071409a4199813a027c09a871d038a22ec30b88ad0d5903be04b898101de261404e809f0e3a22ec45681991bc225f20ccc09d012e260404c80850331025e0f3893f12fa02140778985055a32dc7148347069e0dec4b08c8b057a08440dc809701d62c32111c09d013237720f3c1e712fa25740778985013a026c1ad82ad0751079e0f382231a4225d2111c95d01de26140428ab103ea088c1ad8afd105a32da111c1d3013a026411141e7838a03bc4c2895d013a026c1ad8b2b075104d638e8ab31a7503be0f38975010a1a7c196813501de25cc5a440ef9a8608dc09a869f0c2a0cc4077847d1e9a28dc19a42378e0e08da196c219010a079c4ba869f0c2a350c0d888d70aaa32e433c867d15061b8423e873f001a25842c785c3065e37cc20141e7865a26042ad81e6855b021404e8099105620b440188ad0559079e04281e712fa180410c809d013e2574059880115fa200c594882d1156244465b86fb1b8e25841a386810d722cbc3af86310cee23e423f432d83ce25f4042809d01321c7445d88ad15fa0ab66e384c10451079e0058981010a027404c81998e3a22ec57e8439045102d61378972810b02d44c0864312fa014c02a807500ee01e402880851e2e08640cc895d016620044018b291156079c4c28911064225820ccc0b5130219244b2864312fa014c02a807500ee01e402880851e2e027404c809f033207d411488071006210c4558ded079625a41568de113090ab63c781a8833302d44c0864912ca190c4be8099013e06644038803108622ac21583ef0c721ae46e34199816a260432489651a7607140cc41e7813a027c6f04199813a026404d809f057a2edc1d2831315320d1c1bd81991d6a0fbc21588450f5a0e7a05ac05300aa01d403b807900a2021478b82190e3a22ec57e80b31a76071415e81c7016a0bba0e3c347035f1c745898cb68357104431c85211d7e149205ac0b5018a026404d809f0e4222d445d88bd110222b43f1811d12aa03944b48b9b12ca191461e897c816b031404c809b0d02180c39088b51176) (ReplayFast.packedGroup 6 0xbc005846a84ef002c2a8426b805e002c2eb41d78016075a132c00b1181029e00580a684a700bc005859a839f002c01781ce8493002c017868a848f00bc0058e3a848b00bc47e4243801600bc557423b805e294a11bc00b0ca507f600581fc800b00bc002422980163432113c00b16390846017800b0b0d058e00581628057002c017802a840f002c34841dd801600bc21f4137805e002c09b41db80160d82033c02f0016019a0dfc00b005e15220d7c00b14610666017879e831f00bc3cb413f805e002c5174139805e002c3e34135801600bc3e1411f805e002c3d1411b805e002c3de4081805e002c040411980161e82086c00b0f7d017e005805e8203002c3dd40fb80161e72077c00b0f6d02e60058a64813b0c2420c830481231b3413b408b9b9a36f2027c64d037d013645c86d8806b005429240338b8a1724006403181ba04fc0bb402f806600bc026894901de335a017c04f005e254407d89410066171c2ac8aaa805f00cc0268949005e00c401a80911242022c49a8cd70a56027448e80b9125a2c7c39180c5117621045f88428817303ec4a081db04210276019852b0b2603ec4a08aef0446040c2088a47001a037c1868389021902460198091011624d46c28210812303ec4a0809d0122247418a8e8d058a0432048c04d12920244496871d117a1f8c4598b5f117621043b1803301f625040178031006a10a4215811902360ef425a80c5034202e449a8511194a16b449c858b1d1217ec3238794817300cc4c58198813b01344a48091125a1d8c07d8941006600bc0188035013a247439188bb117a21043f1842b023212d4062804f0826042428f851913162b140068a410f290276019804d129200bc0188035020624d438d88bb116621045af84290856144465283bd096a16b449c85430b1617dc08f8504812303ec4a0820d0c9a0544048809d081202e448e831515aa094a05cc935009a2524019802f006200d438f853f116622f45af87e3194a04646ef8938813b03ec4a0864d1445024607d821b128100ce026894901f625040178031126200cc4908091123a1c7c45d88b3117a21045af87e3146a046404e80c5124a0834527830f057a2cd449e8109026a24b42058eb4812302440198921126203ec4a088bb116621045af8a35020224b409a893d0c8202e209ac02f006a3532048c04d048d00ce026894912f601344a4871d126203ec4a08033005e22ec45e8afd0fc6089c0e28091124a372c04e891d14b625146c0894d0e72390449c409d805e00c46f240918122254404e810d8e7e24a204ec02f006622ec57e8227038a22f43f1809112a200c404e816b123a04640628ebd0331027607d8941006600bc1c4838b001a296c209894508022f0460688990a52173c1084091809a252438e803301222484017808b126a03ec4a0809d125a22ec57e810d0c8a296c4a2410d81f63b844a0409d813a249415e8931011624d40868091124201344a48033005e1c8445a8aeb159223240e284e509ce0ef41e580c5127a186c56b82ef0d0221ec4a6409d8122022c49a804d129203ec4a082cf0c5d02460458935126201344a480fb128200bc01a85c7021e24b40488641127a0f2c5534091926203ec4a0808b126a171c0878091124a04d4208809d1132081c1528632813b03ec4a085c7021e24b404e81391239027629b809d0dd22dfa09cc0fb128200bc01880d104ca0f2c49e803b072a0c0209ac0fb1282171c087892d005e00c42ae85210a6e247406882650796137c49e410f881619342ae8a3282031934205853b02010246045893501f625047758931011624d4086802f006a24b40488acb09c90436035893901f625042bc857d129a171c3c28e710eae2b1c59c8f53001a121c7d8409181f625041de83cb10be24f2045c507009f01344bd8948809b03ec4a0804d125a192419c854b183a043a026c04f009a214448e404f8672043a026c33912a201340278935005e00c401a808b0b6224e45e48a79077a031421488450f9e0462045c035009e24d4018851110d22bf4045804d01f62504019802f0a82063c114408b809a03ec4a084bd128901360278935005e00d4498804d012224f2026c0fb12820134172891c809b107c086804d009e24d449880fb128204d449e863d0116249449f8243128a248414788691b71022e017803101a2046404587de826b013c49a8931005e00d4048c3cb085220f4045cb5f1b71013e07d8941006600bc01a8091127a0774698892d011624840278931079610a4422880914b62a5c4a2404f81f625040ee8d31012214bc598804e8117022c07d894103ba08ec09c408b81f6022c4a0410f83322542048c0fb128218f408782db0626024409a87290b260b244108301148e037c3198eb1061904d607d89410a6a2aa2087c0fb128214d46c840fb806600bc7ba8895101208dc49e824501f63dd411b893d1126210c0d7810f026a24d418b8733125a04d449a81af021e00bc01a8248848b3dd411b893d1126210c09a8935035e043c0178035124a0914722831d125a09265798d4d126109160d789251eea08dc49e888d1102043c09a89350c3e0c4c596824515e614e40e28931151624b211bc895101204d449a81af021e187c019802f046e24945728921044e0714122cb6506262bcc46c4237912a224c3f182371262))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec2f185eb18462f641f780f10c7207d452d8225060e00fc0e2821513560c8c0e9812d13f62b6405b421586222c1c0758ebc824f0b14092832f068904362e38a051b4a043409389ab015a065e5eb89be824f1ac4086c5c7140a13644ff85c7140a00cc07a82c5021a0c3412a8014821b0c4c50081f5042a1a344fe40f5801216b41898a0106f6067407a8093053a0a640868197140a176c5618127064227f20cbc39301e9043607a8393140a13640868a0481eb06741bd8a39106e31ac50284a9095a03d44ff810d97ae369207ac325001216b437683131402281447d871d116a22ec45988bf110222b457e88cd0f5a049c6dd873713fa18e40fa820d0cee266434088e50d3e30f4679815513f609843028e6708de076a004c4b105aa002414b8a04815326ac05689be8013337c6d285990ede36ec3c889ff140a04ac258831d116a2ca4162810d01ea1bac0048999032e066c6588b07181202a418683470ea626ac31582d30c2e074c4fd42d5854221e214fcf990a110a6e09d8afb0111010e0218a5f027906d6019844282f70d7c1cc80fb08de1bea09ec31315462802063c2c51332174c18a8e25198a27bc4fe86bb0c4a1b140634015867a0d141b58014821b0b1414d829f035a0cf4197830c81eb1bb416284b101ea1bac14d81ad1dee0cbc19e40f589620834370895f0619031e0d982c6815b0c9405685ed140a1cec1538a02815b0c7445a8b291746071439d8a0306920b5445f87ad117622443e88881062e3acc1d183a11b16266415480c713f6350c34f8d110c8219644fe89d1015a03d419340ad82ae05ec056813d0fda1fa408d826b07ed031e0d08157069223ec0e680c7036a0c9c0bd80ad027a1fac3f687e70332046405383c30c09031e06288fb101e2034405810d014e18141e683c3079227840cc89d1018e263c2a3831e87a301640d34317862e27fa1c3c6f90dee099c23980fa862f1cec50180758e7e01d45024161862e24ba066c5810eaa1c7c23b88a481371a0c06640438626280434189ef0e3622d4464873b137e2b240b0809b11662d7c45d88ad0e8a1384021838717a62fbc2728bc30d7236ec1e28067189216b46b1404386262804341871b116a2b244cc8043068e0d6c4d5830f0e96139c4248bc2808726641898a010e3622d4464873b137e22ec44884e10e9e1cdc30386d50782010c4d541618b060584748406191662d7c45d88ad05fe01846378e0e87830afc3b1838d061e2ebc1828c7b147207d41b0877f0d7218921b0ca1500d627f217ec9fb00d6283a14ac2cb1c6506ee0dd829502a21c5a0ddc295110a18fc1f0861919fa06ec38b82958e2a0bf41b0863f0e120a541e083d10a8a0c8a1e8c3e1088e10d21e0c36107c2111c2a3843486c318fc5a183d10e2a18fc384829505fa133c189832285fb18fc29e83e1088e18fc30c820d04260f04178c13b11090a561f0813b03c6186212fc67d0cf22f742558ab681bb04ec27d84ff07ba0374039408982760222125c4a100f213dc30d420b81023a9a101c4ff09f6038c1f184fc83b3266403589a0813f187c135813f0dea124c04f40438e8a27842c085830e8e36ec39d89bf062e0ee41898a010e3e22ec456889116520f942e983f109c6379c4cc88810c0a27ec021820304160bc417340438626280438f88bf0f5a22ec44888ad13c2160c2c088fb052a076435e804304be2ea40bf8360808723ec1898a0113c216042c1871f117622b444881d90d7a27ec45f87ad108207144cc80fb0f6604fc021817f05461bcc21689d10cb20124125417f874205fc1d441d985fa189408081b303b10fc647d86b90dba1b943718203001a188c0bc86f50dee124c10843178e8a36ec3c586cd062d0fae4f080d11592139c59483e58e960b521c3c71d056222fc3d683870e960e821c3c71d117622b41c3874717a50e1e38e82b1117e1eb41c3817f0e960ea21c3c28d06f61ce41f2808110461cec39b838687cb1d1424e86bd0d82126c10186d51846324c2e389ee81db03ec07642f3834e0ea20dec2f303790f6e146824887a3038c57b43b79c7a35c42698d42874b079c44c439f986638bc5e14395872a19ea1cbc3b50cfd0ce639f8bf500350c86766848084bb1b7438b8c9304ba22620dec1bd00360ce439f8006837b0c840de4205840a38ca1b0c361034d0e56231800c86ef047c42a436182361fca1aac15900bf12ec02f8854869f06744b741bd86723d2c1628717067206f419c84cf0c690cde1c68a3a865f059c00a41638196034c0b1432d835a003218cccab0dde2e6a139c71516a20fe435c86270cf207d418c412b99ca04aa0f8c2c9018a13cc30d875f038a0d1c0f841d18b4e28dc2ca824d03a109060e98ada847f08fc1398240863f0c54560431d862633a218bcc011b750c4e19c80071b760c8466f43019842117a17acbf509b10bce19c8737000d0bc66dd838d01650b1e09c87fb03fd0276163809c83531e140d442e794721dfa172c4cd0a610b7e340867c83f30e340fc8a628113022427f42db8dbe19fa167c7511aba2392164c5050a0228dc5a2813a858304ec266821300590ae61c982de856714ac34442af81ce2bda156c5470a0909fe0a58e13067e09fc1bc42a5943e3c2c50a42958d7e3552147c08d029a15d20b1c18f01dd011647d816313f5002e0058044805f) (ReplayFast.packedGroup 6 0x36410c82b11b5a30ec1d484b5034217dc002841f0cd606c2002cb291592002447d89d10a9a263c5d28df9000903661898a0100621c7c4cc80bb13a20f7c32c861481771aec55f402d8c2e1d240f6820d005902e63af86811ae200f602289ab01521e1450285ed070a0e0c1bd803d13f502de73b8130808b02a43c28a050bda0e141c1800906262804018871f117622b445a8ac906f60d9c58380b70ebe1a0402289fd1d5626645e986b914761a7c71581ef02ca3af2022c6810e8a00241898a01006227bc38f88bb115a22d456486bb00c2383c09a823b1cee21340aa84bb15f2011205bc57912e6139c0628dc4815302dc50180bb017225cc1b4836d015102e61bd800101721dec50240b9817602e405b8a0300120c4c500871f116a2ca4564888106f623ec1c183850bda38d41b38e3d13f626ac234803d018200fc02980c78486139a060cf5f01a6180c16b403d86262804004803113de1c7c45a8b291176224456484e111f601843a6813503a6031c01e40bb816e0ad450140b9816e280c1898a0100621c7c45d88ad06f600041a38399017225cc05d877d0eb21ae465640bb86f628142f682c5195102e61a380b70eb6280a05bc745000224bc52a8dba81330e94221403193fe05840188a0281232ca46928ac91102113401f805309ce06fc1218bc306ae08a2029c4e3043e081a01fc7550c120754103403d89ce087c27484751a4a03ba018c03f13fd002600489ab13c20c4c500803113a21c7445d8891015a26fc01e8a050002070462489ef0d721b74534400993c200f4502831314021c7445d8891035200c44e889e1007a281400080b30382312400489ef0d7229a201ec9e1007a27ec3b1812b1b76167c18e869f1ae222d45a483471c7a2ca402989aa80eb129c16d403d8e6e1cfc4df8031062618044f08a0317ae01d471e803d13fa022616286a50e2e04ec1608c7104ae19b42538c511bad00f6501873f137e01d41b58313140200c44e8803d0e3a22ec44889e117ae27fc6f480010d762d045a883ef13de14ac68382931b7901d61898a010e7e26fc50189e11bd200f44d58089038a00c44e88bd713fe1c7445a8881117622b457e875f0d0201d44cc82c5040a10da044c75f0d020c4c5e18a0080eb0ac463b81d3170230f201ec73f137e27845018bd713fe37a4162803113a20c4c500836716921c742b488bb131e2bf401e8999056233540e28e2b0d4a026201ec367061e00f2038c06f0a86038c282802907cd014e16983e314d900fe5eb8075137d00c601889e1007e014c1898a0113f627f44ff800100e2280c341813d0e6e297c456889103962814463873b137e312435c82751da23c2c0bc86c3058d01c629f89fd011201c46e680851ca20294502875f0e7e26fc5a48e3d06d6095c63883dd11d2097c255850503863144375891703e6049c140407180e201b40488a031bd238ac19a8369015102461898a0100021cdc502873b137e0b14624838d049e1ae437181271499022604486a704fa09c45018737012102264fd853f00023734042808914061adc39b8ae7140a1cec4df8c49071a09d4338818b068902266e686810a7e1a944728089014b04ec0dc80dc81130c4c500808911ea1412044ca8d02e2039c41780a880a7278404486a300a50246502873b130e26fa029c9e1006200fc4ff80890d020f844fe853f1b9a014c2f48505133204ec04882af135502461898a01015a1c6c4df88bb115a2f4c35c86bb066e2812044c3e10626280429f80911b9a17a4282813b018a186c0e281e313561c6c0f888b50112280a048c3e10c3614fc1898a01038a07840f5813b13562cfc6c9871b1406031445a808986b611ea01fc00113c204cc0b08a02806300c400089e10266280c322853f09921014558821302761cec22f89be806327840dd853f062628044ff80091b4a167c042803113321c7415888bb115a022404884d9007e005c04289ff16921a0437b86b9025a18e42048c508123136438b813b052a095c77381f300da0302044c313140206ec4fd871d11762bf40fa82131caa00fc0e989aa806314fc2cf80850c9a083401889bf015a02ec4d54031841a193429f859f010a00040188e3d15ce0f74262818d192a3a92018c64d01b2167c04480310ebd0226106864d05c500c6106864d0a7e02140dd8001024a029413888cb047a02245738073009e2fec12b8030811306343e28eff106d00260008a050012280c39d8c4b137d00263c28c12800300040b08008807f04ec0dc80888013280c0048a0500021cfc0cb400980021e2c04840018002281451c80f5001200fc3c28a030e7626fc16283ec807f2dc45024001816e0c4c500803f13fa04344f785ad13fe1aec7d089d10e6e03d410a89e10e3622d445d88b3189a2f6c5648b29115a22444668b5f07fa03c431286c70442047c0fa8855061602e40008d63058e2fbc2748c3b08ea12ea05cc3fd07f623ec11b81af017206cc4cc8be304c30c3c4d54215940603d40048de90a7e021427d83d319be04b651d8ca901b902de01f89fd021a27bc2d680f50e2a27fc1898a010d761c6c45d8bdb112203c4525403f8e6e280c1898a0113fe04344f780f5001216b417a8715007e308c5ec83ef01e22ecc318403f8e2a03d41898a01021a27bc00485ad13320ac438e88bb15fa1cfc4df8a3b0b32)) (q (ReplayFast.packedGroup 6 0x2645014009862628040188009005a26ac38e88bd0fc622ec44880ad137e00142708001140a005402989fd0d7602fc04f80a90342263c2e9811680a7026c00a8a050e6e0c4c5008009005a26ac38e88b51652001400088fb161628cc20581031132263c5cb8f2f177e11d4029863f13f502fe04d8005002a14cc5028737062628040188009005a26ac38e88bb112222b405689bf000223ec35d809f131e2e5c797857908ea17dc10384b504c502a629982c50912149c29183ef113218a46288a48813f14cc162844302062264244852718a20fbc5aa830c81370c4c500802d1356025c0044015940a1cdc01689ab00120c4c5008015012f1c7445a8b291a4900565018009062628044e88031005a26ac05689bf058a23ec01789fb012e027c186809b0029027e1bd8014805f1c7445d8841116a2204705802e81370c4c5008009005a26ac38e88bd0fc6001427080f10206263c2e9839b1bcd025e1898031005a26ac05689bf058a0014376869f0e2e025c7218898802b280c4e88313140200c401689ab015a26fc162800500121c7445f87ad1176210445a8b2911021bb447d8eb3005e27ec34f87171132095c48488c31c86314400a830c805f0f2c7978ae10eaa032c0178206805b001400082bd005a280c04c82bd04ba36ea04cc31314021c7439d89bf11762244002800113fa1cdc5028c490d7209d425181f50c49019e1b38066805b0a9c0958367000a00b44fe8067857a2ddc44c821304ae22e4092402d805a2664153812b06ce281415e8313140200c438e88bb115a1aec5e9868100ce010e4618124805b001400484e1000200b4021809b03d22b5c15e830f149e02647918c470e1a05c41b3830718e6198405f409b808627ec04d82a70255026e0218367063a22d44408045808a3c8a033c6810aae2d22022c1c503ca181c4b98bb0808700b44fe831314020004501873b0e6e26fc502830f18923edc495402d800a000408789d1005a280c02189fb03d2217c578848b1cd9010e01883131402002438e809b116900b61898a0100120014000810f13a21ad44fd83cb193a2ed43c2809f00120c4c500871d116a220434086a51a6607147364005808626ac0168a03008a27ec002846916460c4c50080650011011602189ab005a280c002846916460c4c500800900621a141e6871b0eaa22d445d8471110222b461e860b13320714791400580ce1a041898a010012011438d88bf0f5a22d4564888113f600b402189ab000a23ec73980c1133202a430381c51c5e081c30784e681830c4c500800913de00c4022871b00ce1a0403088bf0f5a001445a8ac91ce622ec456888113f623ec61e80b98c0e2e6c717805e8153010c13040678626280400489ef0062011438d88bf0f5a22cc5af88bb15fa22d456489fb008600b4501800511f639cc054857912e61d54273825b078a03ec08087f10faa02e44cc82b1074e1dac064811500ce08aa05cc02d1406010c4d5897306da1c0a054c02d1406010c4d5821d013f2d240954045808626ac0168a0315ae28140028313140200244f7803111f61c7c45a88b3117e2b2446687ad1cf639cc34f804504220e841a380659ae215e44b98755077a2f42022c22102561ae45a48b2f12e5010e0168a03000a0c4c500800913de00c447d80ad0e3e26fc45a88b3117e2b244668b5f0f5a39cc022806513f6010c24f85a30d661e143af8a05068e39ec71b83a1042216dc0be850c80cb01141898a010012001401889ef0e3e22d456488bf0f5a39cc4598b5f119a22ec57e8881015a00b427088fb1c1603bc103875509ce2e741e580c50ba6274400587430a9a266473d8315063e012409781a101e20e9c28685b7042101161898a0100121c7c45a888108d2010c22689fa808702b44df802d140638f41628d710d3e16944b9829f049e36fc2308124805b00b43a28dba805b00c400283131402002438f88bf0f5a300c45a8ac91ce6138400088fb0e7626fc624827502f200b44d580cd07d603b476f402d800200c439d89bf189209d41c68c93058a222c1898a0100121c7c45f87ad1176224400284e10782250c4088999042e23740fc4005806200240028a03005a010c4fd402d8c020c4c500800913de00c4054871f11662d7c01e86ed000a1e5450188bb112222b445a8ac900021cec01689bf00fe0aa414682890df21bdc6248e770e8e1b743aa89fd1c3e18a421083cf193e12ea01ec18503121432016c02d000a280c01880a90dda0c4c3ca873b0ec628044f7871f0e8e0184105402d815200c43768313000a1e54501800914021c7c45d8891115a22d4464837b000223ec3aa8c9313fa00b4340874f013e0d740bd402d800a280c01880a90dda0c4c3ca873b137e280400489ef0e3e22d44648755077a00b44d582bf00020dec649876311662d7c30d81e903c63ab410583ad012900b6725806512ad0016054837b0f0a28142f682c5000a32a44b94005808a26ac0548785140a17b41c283830e8a00241898a0100621c7c45a8b291592220447d80b9068e1d4c1b48e3d06d611a400289fb007a382c0608207018d0016234874500120c4c50089ef0e3e22cc270800510da2fd401686410c7e020c4e883bd18521d547af813f10621622002c60108d226ac1898a0100621c7c45f87ad1176224445688b50dda00044fe86bb1c3e) (q (ReplayFast.packedGroup 6 0x4ae15c8e2280f30b6403c401f803e058a093c4d70355049601081ce8047008c12340538622014a08fc2c50249045e2d38df4820b1e14082411582a604ea087cb6f016504361d7842e81eb012432680f481bb38941a780dc81ff15cc00040f5841a0544176823f1d9e31ea074c10303ce226422184590066082414080dd05320a841cb80de81bb040c18a8308811306f404440d9837a0a92066c1bd04d103260de8148818f06f47a840c3837a3062060c1bd064502fe0de899c816706f448540b1837a285a056c1bd13b102a60de89f4814b06f42a9409f837a27a2043c1bd136501f60de899080d706f43354069837a284201cc1bd141500de0de866c804f06f43324011837a00440008dbb01661ce450e80270d7209d436e839114260b1452681bd0022000439c8dbb0166009c13a86dd072200dc5068039143a0b1450980f10326042419f89f700d21eac1ea89da80d3004400087391b76009c36e8037141a03a430d801100021ce46dd80b3004e09d436e8037141a03a401c8069002e09e40f68615045e08d44954069858a005c1c88069110a20441d9861b03d23ab449582e103f100e600880010e7236ec01386dd016609d41c88037141a03a4372806b181200e4166830d060e085c118822d0c2d00e600880b31b76009c13a839100d6302401c406b802202cc1668dbb004e09d40c98147002236ec01386e30166000439c86dd04ea0e4401b8a0d01d231c44788e470c3500de03580870022000439c8dbb004e1b7450980b304ea0e4403e81bd002236ec0008739068e009c36e8a13143a1b341dc827502f21ae448787411b4a03fc084899313ee00dc78588b5117622cc45f888111222d7c3d68a9f193604d4040820b0ffa38dc67981ff034a029c36140878022000439c8dbb004e1b7450980b304ea0e4419f819300fb06f435c8a4d143901ae00882c5016500de0de80010e7236c2013c011016636ec162838d07da0b9a008c06b0bca009c00882cd029a095c01b867f02e6254a01bc06b0bca009c008814d04ae01f42b280370cf901f603585e5004e052c36783b9015a155400882cd029a02a4043809f014a3e0c006807d19a102a60a58145016202a2056c02700d61794008814d059a052c0a280ad017e02a60b48c710ada02a205fc027015a01ac2f2814b0d9e0294008814d059a05142aa8087013e02a4340866f0ade3aec25882f70b7613e2054cc8f124e01cc0068ea919a1027e03585e5004e0294008814d04ae15b416f809e814b06f47ad409f8aaa021c03585e5004e052c36783b900220534166809f0e6e1c6c45d8bc31122071414a8cd103ea25ac59e870f1425027e2aa808700d61794013814b0d9e0ee435c8011029a0b345108ed11e0a07640e28204806f06f40a1806b0bca009c0a586cf0d7200440a680ad17aa1cdc13d829503ea084c152401180d61794013814b028a155423284db0152021c0088007144202942b7871b116a220405f86b90d9e0ee401b8683013e18141b083bd0dc20aea05fcfc70f9102960358011000e15542f280270152021c23281450abe1c1468a825508a219fc50a86b90e36027e34084db08ca22ec060889100e6188c2458d888023155403585e5004e02a404384db08ca005c0a581450e6e02b40fb87050d0224541dc809f116a22ec44088910c0a0ef41dd8cc707de00445a0825508a2284a04fc1bd1b61021e506873705f9009e03585e5004e021c4258465017d021e01384db08ca253c2ba402780d6179416680270686093c417808d129e0f5a013c08700d61794013836318ce0d9422e81c70191009e03585e5010e031c03585e5059a009c0fb8e87035a00340ce819b04fd009e046806b014a1cdc2f28087068e0b3404f8027019a093c062867b0186118c787832c814b06f40358a1d010e179416680d918ce0d9422e8d2b038e0a3c4f5808d0af215dc0528bef0336110206cc08700d6179416681ad018e023406c80c302e2228c760832b07160e5206cc06b0bca021c06381ad007200340528e86818f2a040b98c08810f01ac2f282cd018e118c33a866f068a32bc04340cd80d63d7400340c780d6179406385770ae6023412b867d004e20ba063c06b0bca0b3406384a50193253c14740c7849e0d0c13e867c817f3f1c258824f1e5609f41a08e6505420042056c06b0bca02fc056814c818322d445d8881112218141de8584817f06f42b2806b0bca052c0a28a21143a0b2c12b8a810cfa1b3c2468027143201cc727827b087a07d44b7870f0d1a284a052c0ad00d61794052814d0aca2a02052c59100d61794206808d014a02b403585e5001a095447482f8815b06f403585e5015a02a426d84650af2287438d88bb1122253c2c589eb0eaa0ef453585850506284a056c84b00d617940568fc7129d02b64a78d15006e093c13e82a1068102a60a5814509b611940b48dbf1f8a01cc229800c814b118c2df8576806b093c19e8341059a3cac51e83b50069027e0ba8378800f001c50f409b946e029204cc1d31cce0904169815d014d01e6281807907c6184c19a4053857a2c8c07088588063311c5d9402d9132095c461401581e231e2004c25718e9001634f81d103c60cd41f18d1080030c4c5008001000a00b44d580ad137e002400a82c518920e343178e95173d0056004802d135602b44df82c5054e) (ReplayFast.packedGroup 6 0x286a042c31501e901e603681310b3e000429f80050e7a26dc50d809b031901b6000859f0a7e021438b40298b3e14fc5a380bd01350006000800702de000419c8006800301e40ca807900da150c0148001000a26dc50d89cb0692359c062811480f301b42a18029027600042cf800502de26dc34f8d7118e207c423e8e3c80db00a4098800100da1c54002869f013900a6014806d0002167c0148a43023e050c37340718e7e076405d89bc805300042cf80290a860642014c0010b3e001434f8d7106d238f41b583e30f6204142814001800200a4098871b116a22ec440889100da335c09d81310b3e095c03a807102d238f447489dd01121ae414240298002150c2cf80050ad613ec071802911ca38ac1b8826f036100a62cf80010a8613ec6d5856b071e0b3c01481928003039c000806f826201b60ca81ba8003039c002871b116a2ca42cf800100da0d1c636806f0a0637641d580790d7206544db891314362774507899513960b4c6218df9039a0d4c0cc818f014e04ac0804079802e36ac3558a2d11b6260c6b482590ea6024c04784cb0312048a037c00501ce01b4636817109de0f9c03c406d81ce000438d88bb115a22d4440859f10a638ac3af806f02aa01b4340870102ca031428184ff1bb217cc00b81770216023c0bc82590d561ae40ca8a1b13ba075470786f7097208420b2c0e7000a0654079c31b136d01e6073859f000a01e44db8415139501e607381948003167c00280f300020dc4472826f0eae06c42818eef00f100060b881670a0636ac00040f38b3e214c08f8dab02ca03ca08fc19d02f6178c27f40e7800a1c6c45d8891116a220419280e717ea04ec66b8075068e38f423480890e7a067a03ac257023e01d439e89dd141e09cc50a41058606167c2f985f10bc604120cfc71b116a22045ac88bf0f5a22cc5af88bb1122286c4fc8995142a07542368c9b04160692082c75f06d638f46b984f71bd606b477c8457001a0e2c0cf40e78606167c07381051c5506960e881a503ad045e2cf82e50a5a0f4c06d80e3022e01cc2668543017a2394126867d0cf2230c0c2815d181e05d45ee8f26837306e40de8e2b077a33b205ec303017a0b3c71f41b19b5619f208ac2c9077a04520b4c5430b3e01c401483031c56239471e873d027a05a40c9cc7101b5064627d820307c6183471f418d8a0a0ef40de409b9ae606340b88369122e026a0c6ce2b105e01b404d412b8972383a082c131031a05146d580f39dde05d2073c1310b3e38f40d88a7516ae369c00040e58262167c4c5815d00f335cc0ba400581ce2c8c2d380f3037e039400283670a8601e42828dab06620cea079c0e703820af459185a706de1e1422a81050916121c0c981911c6217ec2e585cd057204ac55b8f911a2e03cc7e685028383039c1b381c103cb1cf40dd41d994360e044e241c18382039a0d2c3a1034a0e8a0ebc73d132906960d181a483ab1c8c4598b5f0e7a27744fc83f50b5e142a0e8c73d1435070659185a706ce04c409e819d0262169c2818169091639aa073c0e7146e1a9c0e882f081cf18746b8875f0d0238ac073806f03820af417782eb038a0c3c0f780171bb204c45e1873d141d073e24182dc80f303942a185d100f214120e3c8ed141d06fe07281be83830a9c003888502df1cf4098407987662432002c69f00f200141b38b2302de092c14d41bf87ba0ab20dec53f0b3e001c08a8a0f0e3a22d444081b917d61d7a0dcc131068e06e4062850507ba38f40dd41b99ace001a08ac0070d3e04544ee853f07c207c208ac1151ae20d1c34f80070e3a22fc3d688b316be22ec420813b19ae04c438a81b9084e10a4285850f096a16b407881bd07460ea41bd82b113422ecc63141bd8342044c78185f68373001c38e88bf0f5a22ec57e83ef07f20fd450a8ed313420ac4679817f0372108c52d822b03ea071414a81bb8e82272a0dcc0070e3a22ec45683db0df106de4d088d7159a30ea0d2c1a5042106c609881691ae600040ba847d1ddd05a609884ff0a06178c23e817a82cb05a40988e2b1ae205946d585028317046443941499f8a31c4006808d02c605ea0a3c147031631c40a441a98dbe06a20d7c677027a01ca0d4c1470ced05260a4808d028e05840bd408b8f62038c045418d828a00020afc1510351054e1f48333060d05360a68174814b1c540c6830d0bee042427680a482831c5444c82511f52083c6ba8103028104a60af8206824717ec2fa8ea50252048a0a0c329028203020a4c14902a601ca0d5c151169106a6046817a813b04ec2788017036e077c060809c81d70d9c63a8b0701d60bac177830f103d035e06880d717c506760bd8f8d000102f62a38b16813b027405e83088337185430d865911ad065e37b84730df101de299803300ee003202cc54d009211146fb84c5097e2c0c71e811e80af016402b41939a9e0aca03cc4a100f1062e0368dbe831315542ed40138aaa004a085c555021506162aa8466800315d4000417b8ade00020bac571000105360a68000828b0514000414b829600020b9c567000105a62ca800082c7170c00041618b7e00020aec5bd0001054e2c8800082a3163c00041498b1a00020a3c4630001050e2328000827b1174000408d811a0002099c4d5000104c6267800080af015c0eb412f84863502096c021070d)))) (q (q (ReplayFast.packedGroup 6 0x3740a780790eaa3d7c2bc8d7116920d1c4db8ba503aa08441d481a70fde1fc409a828d025a0b4a03cc9f913ba1c744598b5f007a187c34f88bb15fa22b41de8d11182e07144d081d5056208941158289084a092437c4065800227b438e88bf0f5a01e448089cb0c8226846798d8b068e01944db407993f200044f689dd0e3a22fc3d688bb15fa22b445a8ac9122603740a7802f0eaa3d7c2bc8d71068e38dc1d081d501260842017c69f000227b41de8d11182e07144d082b119e608ac1a384251ae201e40db4021801200bc4e58001141e27b450d89dd0e821c7445a8ac911021d14010407582a2023c09e833480630754108402f8002002405089ed143600c4051808106f600bc1628067018226dc4a98a3b1e5e095444c81b5132900be04080010142283c4f689dd0e3a22fc3d688b316be22ec44888b51592220448989f90ee22b7c7af803d018a15e40178d1300ea26dc7058ba503aa046410887f31a46069c16883a8810300040508a0f13ba027404040a3941e286c4ee871d1176224450a81c70c46189434386851a460fcc0e281b3123e031400f8ebd136d027600089ed00ce26dc79789951a4603a470a4081806200040508a0f13da277438e88bb112222d45648881122627e43b88adf1ebe2d440628579142a00bc6898075136e382c5d281190fe6348c1688e370126069a017c0bb005d00c600080a1141e27b44ee871d11662d7c45d8841116a220435c849700620dec51d804111320c641f782c508b2265407580519e5e26da020c28d13da244c4fc8f5f007a04d4085403193ba00044f68a0f0e3a22ec42084970d72028445f87ad116a22040188041142a071c35f86810d0e1a1437886ef06321f6421683ef113211644ca8159074e068c0284041800227b438e88bf0f5a22d4440891f00ce26dc0908d2305a20e82018c0010142283c4f689dd0e3a22ec42089f900622774507800113da2b7c2bc871d116a2b240508771018a3d7c4fc88bb1082125c35c88bf0f5a22cc5af88911102244c30f802f1a26010403d82a900ea26dc7058ba501da0e9a03ac2c506ce2d244428ebd05d601d418781ee80831b2412488a1113e11b42d987d304ee0352018ca15038e0fe43778caa805f2cbc4898745024600bc07a816302c226dc1b581451c320032004c0090b81006e15e830f03d200c2004c041013a1a7c00d837b058a2fd401688990282003451d800901822f72038c0791691010604e869f00360e0c1c08385014600043a2871f117622cc45f88ad15fa1eb40728901137a26e4614811b027202043f987fb1136038439e809b068e01c430089c30c82265c1588bd30402065c1d4869500820f42070c69f0d721aec33b867913863d346e786391a2209b44c1409d8036028c079809c81831b8436f8153001a08cc0608109173d02761c18381070a0dec38d88b5117622cc56488ad11222d7c3b3809d01c227044de88eb01c626e2070c8b316be22ec44888ad116a2ca456488810002041407f88ef13a6273c39e81510176275454f80e1134a3494226813a81c30b141b380eb01c238aa07fc8b511022b2445d810511220b146548973022a1cf439a80bb8dc21b7c05d80fe81c70f2c07141158e8a1cf401040e398523d7c09a80c3814e08ea04ec001139a277c7bb8b510e7a02744f281230dc21b7c05dc163001902764ef89bb13ca0b140718ca51ac20fbc07880c3060d006e00d80e50b81006e08a801b0e3a22ec4598891119a1cfc3b689c10e7a16b40a88123013a1cd200dc0a3022a04ac0a3871b1166233439f876d0e7a02ec00d41478e8a1c6c45a88bb116622fc4408ac9115a23343d6873d089a008447789cf1cf60884739813b84760844343813180be1be2010c44d079629745cd8d231ebe16243438021031504ae0958ac300023ddc3b6873d017716b405d412b800227344ef871d117622cc44888cd16a23ddc3b6873d13ca16b4091c15101fe2cbc03640ff8dc21b7c006814b01fe04f43378e3e82431bc45cd411f814e045e25d82110df5045635c81050b81042e0538604820b1cf407140f591ca06ba071cb2f058a01b40b18161001a09541c4895280db0544071813d028638f4039806d028a20ba051c0a30bc103ce39e80e78266023c0a1841a8147000438f88b511022b2407289d713ce241c3a28a0907961cf452e844d1a46028c7af8267040d039639e80dc81c72a040af40dd8d3e051c0a8809b029204f471e40db8e7a02f60ae80bb82a20276099808f02ea04f40a28e3d1c55026e0a8875e812716cc044c17d17b1005e0468884802b005c1098bc11c920fbc33080151d1d00ee457803b0426022463c408f82ba0544099817a811705ac0754089860a040c060407d873a01f203cc9731cfa07ac491406d811a053201bc37d1bb500a61ac80a6800b116c33b4001854e1e0c2cf8001099a262c295859309f600145128223075e003406f80db041e048414c8029011607840e14029800200142cf852b099a13ec51283af01be164c111800d1316036c10781211a0a037408b8b4d006e158a002c0050002262c29584cd0b26333401480e5018a01e4002873d01e500a64c58d730b3e14ac26684fb0052073c2fb81ad006500060368131000201e639e800680df07146444001800201bc036400180da000429f859f000a01e40b789b70372) (ReplayFast.packedGroup 6 0x39cc05380510489000e2e08009000600e4054803f0076008446888d311aa22b43d68015016602a44478069010e1b140588b3d03ea188c1f788831c16219c40a8001013e107c0398d2500c6019415182b1017e01d418a804900b201bc11c407580fa02a2039c3830552056437b805b8d0e0192010c0870002027c01c80b100121cf40078069004216d41fe8c2c804302cc39e800f00d2107c3a28075105222344548b3d058a00841c182a9180a05641ab80648043088439e841f026a01e43b6837b1952016c444881b1a4a029c5e986f700420b1a02dc135109a054420f8e0b00c6016c0aa84bb11ca01cc37c84c5027a123c15883bd058e06cc3044079826a1da403c801b0186017442e8a5f00c501e66928acf1ce501d6110873d11022b245948e0b1a4a018c15480651156223c70f8075079a1a143024075840e29440fe4065832e04c2031c13f026a03ec0538051879a181201fc00301621aec00a806880071d14028803f00c600ec00188ff13e226b438f88b5117622cc5648b29115a2244466873d0442003c50380cf0d8a08ec014822706ae099c574402988ee3ada001c03b00c600fc0288009083e1c7445a88bb116622fc4408b29115a224446687ad00ca23dc4d4873d1a4a003c4f986231e16000c03f88c70932124c053876d18761be43fb83991fa1000e78588910c461eb4014807b070a1db40c18187030202bc1d381dd0562029c3fb883903fe000c1ff40299e1600a436381cb0b721f34053406596be23345948ac911021cf4110844d001e0544000810f0012107c3a28065135e1b1409d81551ce63d7c472837b077a0b14654807300db1314035c13d091d01967058d25020204ec10387db012a2e5c52880f880c700fc0288009083e000447989e313be00ec4d3871d116a22ec45988bf110222b444888cd0f5a382c39e8221001e279478586c500520e0c15486f9032e0d52014c71d116a2ca4440813501320b1c36180291d8500fe02880090d7600ec031803f002a281a01fc6c10d76107c3a2871d116a22fc4408ac90f5a1cf43b28767001e27cc4818d531ce6382c611844d007e04041e2883a80c7000400a89e480a300043a2890713ce282401d89b10e3e22d439e809080771cf4018c36702a206ac0188e2b0ce20514462403186ce0afc0a881ab1c561a9c0a2806d1dfe32c40b0800c805f0afc045402187323b0a00fc03d1ce5006e426811e80330afc1b3801a80130064004800701ca031a00cc019001203cc003401b969225cc127804280330004004809f015a02a401c80cd0162001c0598745003201a435d873d16a22fa444686870d0a2b24272812909d100660048007002a170200bc01f040e350200ac73d001f054409180bb02c6058459780f5001a0dac0a282551dfe19fc0a182cc8013000400489ed14360084007801506f6005c01780190062240403580e9132a006c02840318d3e27b41b38e3d136e3cbc4ca80310c2a03a403540318a6e3d341ec86771f8a32cc63880fd006612bc2934019800227b44ee802f068e0dec38e88bf0f5a22ec4208afd115a22d459480311202272c0328641029e26843aa8ae11ebe0ac42bc83a9034200644db803b1746032c06f83ab024900660b58885132a226400c8c79096a146c28b85f6806300044f6802f0d3e0aac1b38033136e3cbc4ca853706021c5401d4017801e008434f80091436277438e88bb15fa22b445a8b29077a344430a81c5002e07141de86150c8226841588063044a08ac4ca81f5084a14dc09381b7058639644574015801e0084000800913da286c00a802f0062272c3a080658d3e00040a88133011e057403a81751e9a059c5804031800227b438e88bf0f5a00bc1a38cf313420d9c4db8f2f01d22652017cc9d1ae1005600780210d3e002450d89dd0e3a22d459483bd1a2218540e28015002f01ac0f481df136e22645d18bf5139500561de8d11038a00044f683c70d3e180438e88bf0f5a22ec57e88ad116a2b244898745005e305c4e589a1056233cc11581590696109411386fa801f0084000800913da286c4ee871d117e1eb44598b5f1176210445a8ac9122627e40078a151732218c1fc8187183e00543b887551ebe109c21480ab022215e425b8d7104220d1c00b87ef05e5005e3eb80f8802b00541bd800913f2277450d871d11662d7c010800f142a218c078869f077a344430a806b046a08bc1854015801227e40008a1b13ba1c7445d8021001e285434f8891002a3d3433b86b916a1005600489f9000227b450d89dd0e3a22d456488bb108200840078a1507f2307c4598b5f10c62e640c3869f117e1eb459489131a2218540e2806b03d2233c4db8973012e2e8c6b889cb068e037401883a0801f27e400089ed13ba1c7445f87ad11662d7c45d8afd115a22d45948ac90c3e01941bd803d010224044e5864106fa268415880790ee21d547af80c50af235c41a383a9002a003c0ea8135027e09243f7812d00c6069a007c5790002240432089a1139627e44898745001e081c1a889b6802b12e423c86fa801f1a7c0d48335110a005c09e801503c6158472c800f1eae3e4424180a480f302044e580650d3e1c7445a8b29077a01e46888151038a0cc45d1813d066a26da040c9f9000227b44ee871d11662d7c032803d0d3e22fc3d688bb115a22d45948ac91226)) (q (ReplayFast.packedGroup 6 0x2c5ee800f195e2fd401686ea801f008c06e869f0a66003c6b88c8b12e6169444c8034801f38f41b583df0106004c604400d801a001c2e0800d001e001a006c0030012107c000801d122627b450d89f90e3e22d445d88b3117e2ca44568b5f0f5a00944e58015142a003454d801f13420ac400b801b00722f4c61d819700ca30cc25d837d06ed007e32c80551a8633fc4db40178d7e1c7c4598b5f153622fc3d688bb15fa22b445a8ac90562006c01c81350fde213400b805d0696045c1d48267034e08ac72a81130c423a3a00bc0ef003e00a461e400d8d3e272c38f88bb115a22d45948ac912261d140a8809b001a0d1c59189b71a4a0b4c0e28d431a2219641de89a109ca0d4410380290041005600b8014804b000400e89ed13f21c7c4598b5f117622b445a8b291592286c00186010012107c3a280dd0d3e00140388a15001626dc54d86b9004626841588bd31876065c25d884f1066311434a40238d3e196463f83b6803f39dc02f401d801e170200bc69f0c7e18446a183df07aa0cc41df8184802b054434f800d013618fc3088d4309fa0f54198816d01be1c5c0468173177e10c408685f6801f0394001400d898a0f7c035400b8d3e2cbc33c897303360adc6b8400580061a7c00c80090c7e18446a183df07aa38f41db82cd11ae010a001c003001e001a001c00b0012000c00289cb0a661d04099815d011e148c0a18bf3020d002e2e080058012000c000871d117e1eb445d8891115a22d45948ac91102005c05e8005122627b4507801f142a002c06c862303ea0fbc00689b7002a265406b8b970046344c46386f50dee15fc6fc839901710056162810308b212241868c5111310036299802f007a003448c8389004e012c37584bf0895002e50a8a0f13da244c05e871d117a1f8c45d8afd115a22d45948ac91102107c35c86bd0d7e00344db8e0b1a4a005400e89a1162236d4068800a803b086407489950346034408e8d130039008e5948ac91102035c5cb857f03b90036017800d071200ca00fc005141e00044f6800900061c7445d8afd115a22d45948ac9002e102c033821b136e26840e98e5503ea18e435c804d17a6121406b8994801b0b14017838b0712003424484bf080e040c17d84b300ee0dd406440179436003e2e0800581b6000e0078003000e00045078a1b13f227b438d88b316be22ec44888ad116a2ca45648009000a005c030809501e2008c61d89a1003e2a7c50a402389261254611401f810a2cd44ca80d7136d005e0018a0f001e00144e580070002286c4fc89ed0e3622fc3d688bd0fc622ec44888ad116a2ca456488811226002420f8745003e05e403d837f1ce6008c4d0804f142a036470f839f004a26dc1a487411d86113400b402591020c3c14883bd079a03ec3fc81ff0e821b0c0a8868100da0cd2011ced10562016a00fc0071226107c00f8d271ebe39cc00d89b7077a0dec1be82b1027226843da8eab008e28546a88623132a0fbc2a6805300921a4a00fc13b0d0a08ea002c9cb000e000450d89f913da1c6c45f87ad11662d7c45d88ad116a22044898009083e0bfc00f8a150d7e00144d082b1003600541bf83a70302022200dc34d0752055c0ad8bee802b04d4031805d003500164e5800713da1c6c45f87ad116a2b2444089130e8a00141bf8e73073e00544db83490e821134103812e802b2b244408745061e0a441e6874102a2081c5ef84e70c0e03140e28f6c800b086400f8a150d7e001c4fc89ed0e3622cc5af82ff0d7222fc3d688bd0fc622ec45688b516522b244408913083e09ac09c81350f6a00540238041077a0f3400d81551a4e354447289b7132a153402980490b461314002848f088a115c20e401f800e27e44f6871b11662d7c17f86b9117e1eb445a8ac912261d1430f837313420ac400f82490d920dfc0bf88a1113e39cc13280a7016d007e00389ed0e3622d45948911136e0af415888bf0f5a22ec57e8ac91166244c1be828b050e00dc69c8e73074e20741a381c503920ba41778311018a26543b88bef02260f141e68023040e04dc3e0400f864a000c0038001141e286c4fc89ed0e3622fc3d688b316be22ec44888ad116a2b2444089130012107c018800f142a036454f8057004a268415881fb00ca007c01d4025800e27e44f6871b117622b445a888100ae22cc5af8891153e0c9445f87ad16522b24489841f0e8a086401e89b7007e00ec22680cf01f603bc3fc874303fe16cc236802517b2265406280f10a9a0c545d6403f855230141ac80648077082c7398062801f001c0008a1b13da1c6c45f87ad11662d7c45d88ad116a2b244898009083e003c01d8d13007e04ec24885af00c20254611868101e2124c1558c3b001a26841c5851c807f001c0bc8039009e396a01dc00f000227b40aa857f11ca139c00c80d3136d00c6192800713f227b438d88bf0f5a22cc5af88bb15fa22b445a8ac91102244c20f874505fe00ec50a86bf007e26dc018803d1a2626841588039026a082c739801a807f1afc00389f913da1c6c4598b5f05fe22fc3d688b516522b2444089131c16033c226806301de1d0c2d9803917b21bc407b81dc807b0d9c022403b8d720c9400389130e8a187c00783731a262684158803904920a341458d391ce633cc40e81d303b500e601e8093074d008673b8c3c802b) (q (ReplayFast.packedGroup 2 0x1c8445a8ac9165200144e58d27188600340148228801b2ca444086070c0a094c015857919ed002e0018bd70b81002634c87910eae054435886990f222f5c5508757001631b4004897280171e445a980b50569002613c88c30cfa0ec40c2400597ae000e006800303ca039a001c00d0006002434f80050032) (ReplayFast.packedGroup 1 0x882a70002002c00340018016000c0048a0f0d6226dc00089ed12261a643c886ed0e8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h52 h58 h59 h61 h64 h91 h112 h113 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z924 u27 27),Z4137,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1769,Z2541⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3776,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R u70 Z1941 70),Z2753⟩,⟨⟨Z507,Z3926,Z507,Z507⟩,(R u91 Z1360 91),(R Z2167 u122 122),Z2891⟩,⟨⟨(R u7 Z695 7),Z4009,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1538 32),Z2346,Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3610,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,Z4167,Z963,Z963⟩,Z1800,Z2613⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3820,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1156 71),(R u71 Z1991 71),(R u117 Z2785 117)⟩,⟨⟨Z556,Z3945,Z556,Z556⟩,Z1421,(R Z2217 u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z739,Z4047,Z739,Z739⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 Z2368 112),Z3327⟩⟩,⟨⟨⟨Z161,Z3656,Z161,Z161⟩,Z1002,Z1842,Z2677⟩,⟨⟨(R u65 Z412 65),Z3865,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1251 121),Z2043,Z2814⟩,⟨⟨Z610,Z3967,Z610,Z610⟩,(R Z1478 u125 125),(R u112 Z2261 112),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u65 Z835 65),Z4083,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1698,(R u112 Z2411 112),Z3380⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3715,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1071 6),(R u117 Z1890 117),Z2693⟩,⟨⟨Z459,Z3902,Z459,Z459⟩,Z1306,Z2117,(R u117 Z2845 117)⟩,⟨⟨(R u6 Z653 6),Z3987,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1506,Z2307,(R Z3210 u122 122)⟩,⟨⟨Z878,Z4114,Z878,Z878⟩,Z1733,(R u112 Z2466 112),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z929 91),Z4149,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1778,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z308 71),Z3783,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u70 Z1949 70),Z2767⟩,⟨⟨(R u91 Z519 91),Z3932,(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R u91 Z1372 91) u123 123),Z2188,Z2900⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1571 91),(R Z2353 u48 48),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3615,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z976 u28 28) u52 52),(R (R Z1823 u44 44) u52 52),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z368,Z3827,Z368,Z368⟩,(R u32 Z1172 32),(R u71 Z1999 71),Z2790⟩,⟨⟨Z572,Z3951,Z572,Z572⟩,Z1455,(R Z2222 u123 123),Z3097⟩,⟨⟨(R u112 Z769 112),Z4053,(R u112 Z769 112),(R u112 Z769 112)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2374,Z3335⟩⟩,⟨⟨⟨Z187,Z3665,Z187,Z187⟩,(R u117 Z1034 117),Z1849,Z2681⟩,⟨⟨Z425,Z3874,Z425,Z425⟩,(R u121 (R u91 Z1258 91) 121),(R u112 Z2054 112),(R Z2832 u53 53)⟩,⟨⟨Z619,Z3973,Z619,Z619⟩,(R u32 Z1482 32),Z2265,(R u61 Z3167 61)⟩,⟨⟨Z849,Z4088,Z849,Z849⟩,Z1705,(R u112 Z2415 112),Z3386⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3721,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1077 6),Z1905,Z2697⟩,⟨⟨Z468,Z3908,Z468,Z468⟩,(R Z1317 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2850⟩,⟨⟨(R u70 Z668 70),Z3993,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1516,Z2315,(R u61 Z3227 61)⟩,⟨⟨Z886,Z4120,Z886,Z886⟩,Z1743,(R u112 Z2470 112),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4155,Z937,Z937⟩,Z1786,Z2583⟩,⟨⟨(R u71 Z312 71),Z3789,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1142 71),Z1958,(R Z2776 u53 53)⟩,⟨⟨Z529,Z3936,Z529,Z529⟩,(R u91 Z1404 91),(R (R Z2195 u44 44) u59 59),Z2910⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1576,(R u112 Z2359 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3620,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z986,Z1827,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u65 Z396 65),Z3854,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1181 32),(R u71 Z2004 71),Z2794⟩,⟨⟨Z578,Z3957,Z578,Z578⟩,Z1460,Z2253,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z792,Z4059,Z792,Z792⟩,(R u65 Z1673 65),Z2394,Z3351⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3691,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1041,(R (R Z1878 u5 5) u53 53),Z2685⟩,⟨⟨Z437,Z3883,Z437,Z437⟩,Z1286,(R u121 Z2098 121),(R u117 Z2836 117)⟩,⟨⟨(R Z628 u69 69),Z3977,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1486,Z2269,Z3198⟩,⟨⟨Z858,Z4104,Z858,Z858⟩,Z1720,Z2420,Z3410⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3745,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u6 Z1920 6),(R u117 Z2730 117)⟩,⟨⟨Z474,Z3916,Z474,Z474⟩,(R Z1321 u122 122),Z2148,Z2863⟩,⟨⟨(R u70 Z676 70),Z3997,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1528 u96 96),(R Z2325 u125 125),Z3246⟩,⟨⟨Z896,Z4125,Z896,Z896⟩,Z1748,(R u112 Z2478 112),Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z4163,Z951,Z951⟩,Z1796,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3811,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1150 71),(R u7 Z1976 7),(R u117 Z2781 117)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3941,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u91 Z1411 91),Z2205,Z3052⟩,⟨⟨(R u71 Z729 71),Z4039,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1589 32),Z2363,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3642,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z998,Z1835,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z405 65),Z3861,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1213 u96 96),Z2023,Z2806⟩,⟨⟨Z599,Z3961,Z599,Z599⟩,Z1468,Z2257,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u65 Z824 65),Z4078,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1684 65),(R Z2404 u48 48),Z3373⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3708,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1051 u69 69),Z1883,Z2689⟩,⟨⟨Z450,Z3897,Z450,Z450⟩,(R (R Z1295 u28 28) u58 58),(R u121 Z2106 121),Z2840⟩,⟨⟨(R u6 Z647 6),Z3981,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1493 32),(R Z2298 u41 41),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z868,Z4110,Z868,Z868⟩,Z1725,Z2427,Z3424⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3756,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),(R u6 Z1925 6),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨(R Z495 u27 27),Z3920,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u91 Z1353 91),Z2161,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z686,Z4003,Z686,Z686⟩,(R Z1533 u96 96),Z2329,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z902,Z4131,Z902,Z902⟩,Z1754,(R u112 Z2484 112),Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3510,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z4138,Z925,Z925⟩,Z1774,Z2560⟩,⟨⟨(R u71 Z301 71),Z3778,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2764⟩,⟨⟨(R u91 Z510 91),Z3927,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u91 Z1365 91),(R Z2168 u122 122),Z2896⟩,⟨⟨(R u7 Z701 7),Z4010,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1543 32),Z2348,Z3292⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3611,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z972 u28 28),Z1806,(R (R (R Z2615 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1163,(R u71 Z1993 71),(R u117 Z2786 117)⟩,⟨⟨Z560,Z3946,Z560,Z560⟩,(R Z1427 u96 96),(R Z2219 u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u32 Z745 32),Z4049,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 Z2369 112),Z3328⟩⟩,⟨⟨⟨Z162,Z3658,Z162,Z162⟩,Z1003,Z1846,Z2678⟩,⟨⟨Z417,Z3866,Z417,Z417⟩,(R u121 Z1252 121),(R u112 Z2045 112),Z2815⟩,⟨⟨Z613,Z3968,Z613,Z613⟩,(R Z1479 u125 125),(R u112 Z2262 112),(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R Z840 u113 113),Z4084,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1699,(R u112 Z2412 112),Z3382⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3716,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1073 6),(R u117 Z1892 117),Z2694⟩,⟨⟨Z460,Z3904,Z460,Z460⟩,Z1307,Z2135,(R u117 Z2846 117)⟩,⟨⟨(R u70 Z661 70),Z3988,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1512,Z2309,Z3211⟩,⟨⟨Z880,Z4116,Z880,Z880⟩,Z1736,(R u112 Z2467 112),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4150,Z931,Z931⟩,Z1780,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z309 71),Z3784,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u70 Z1950 70),Z2768⟩,⟨⟨Z522,Z3933,Z522,Z522⟩,(R (R u91 Z1373 91) u123 123),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2902⟩,⟨⟨(R u71 Z714 71),Z4014,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1572 91),(R u112 Z2356 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3616,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z977 u28 28) u52 52),(R (R Z1824 u44 44) u52 52),Z2627⟩,⟨⟨(R u1 Z370 1),Z3828,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1174 32),(R u71 Z2000 71),Z2791⟩,⟨⟨Z574,Z3952,Z574,Z574⟩,Z1456,(R u112 Z2250 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u112 Z772 112),Z4054,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1640,Z2380,Z3337⟩⟩,⟨⟨⟨Z188,Z3675,Z188,Z188⟩,Z1035,Z1850,Z2682⟩,⟨⟨Z431,Z3875,Z431,Z431⟩,(R u121 Z1260 121),Z2060,(R u117 Z2833 117)⟩,⟨⟨Z622,Z3974,Z622,Z622⟩,(R u32 Z1483 32),(R u112 Z2266 112),(R u61 Z3168 61)⟩,⟨⟨Z852,Z4089,Z852,Z852⟩,Z1707,(R u112 Z2416 112),Z3388⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3722,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1086 70),(R u6 Z1909 6),Z2698⟩,⟨⟨Z469,Z3911,Z469,Z469⟩,(R Z1318 u122 122),(R (R Z2143 u44 44) u58 58),Z2857⟩,⟨⟨(R u70 Z670 70),Z3994,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,Z2317,Z3231⟩,⟨⟨Z889,Z4121,Z889,Z889⟩,Z1744,(R u112 Z2471 112),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z939 91),Z4156,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1789,Z2586⟩,⟨⟨(R u71 Z313 71),Z3791,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1144 71),(R u7 Z1965 7),(R Z2777 u53 53)⟩,⟨⟨Z532,Z3937,Z532,Z532⟩,(R u91 Z1405 91),Z2197,Z2911⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1578 91),Z2360,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3629,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z987,Z1828,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3858,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,Z2005,Z2796⟩,⟨⟨Z579,Z3958,Z579,Z579⟩,Z1462,(R u112 Z2254 112),(R Z3103 u123 123)⟩,⟨⟨(R u1 Z795 1),Z4060,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1675 65),Z2395,Z3352⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3692,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u117 Z1043 117),Z1879,Z2686⟩,⟨⟨Z440,Z3884,Z440,Z440⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u121 Z2100 121),Z2837⟩,⟨⟨(R Z632 u69 69),Z3978,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1487,Z2273,Z3199⟩,⟨⟨Z860,Z4106,Z860,Z860⟩,Z1721,Z2422,Z3413⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3746,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),(R u6 Z1921 6),(R u117 Z2736 117)⟩,⟨⟨Z478,Z3917,Z478,Z478⟩,(R u91 Z1349 91),Z2150,Z2869⟩,⟨⟨(R u70 Z677 70),Z3998,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1529 u96 96),(R Z2326 u125 125),Z3247⟩,⟨⟨Z897,Z4126,Z897,Z897⟩,Z1749,(R u112 Z2480 112),Z3472⟩⟩⟩,⟨⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z952,Z4164,Z952,Z952⟩,Z1797,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3816,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1152 71),(R u7 Z1977 7),(R u117 Z2782 117)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3942,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1415,Z2209,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4042,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1590 32),Z2365,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3645,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,Z1837,Z2674⟩,⟨⟨(R u65 Z408 65),Z3862,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1214 u96 96),(R Z2033 u48 48),Z2811⟩,⟨⟨(R Z601 u5 5),Z3962,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1471,Z2258,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R u65 Z826 65),Z4079,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1687 u113 113),(R Z2406 u48 48),Z3375⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3710,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,(R u117 Z1884 117),Z2690⟩,⟨⟨Z451,Z3898,Z451,Z451⟩,Z1296,(R u121 Z2107 121),Z2841⟩,⟨⟨(R u6 Z648 6),Z3982,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1494 32),Z2303,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z872,Z4111,Z872,Z872⟩,Z1727,Z2434,Z3425⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3757,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),Z1926,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u91 Z503 91),Z3921,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1354 91),(R Z2164 u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4004,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,Z2334,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z905,Z4133,Z905,Z905⟩,Z1760,(R u112 Z2485 112),Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z926 91),Z4139,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1775,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z302 71),Z3780,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2765⟩,⟨⟨(R u91 Z512 91),Z3928,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u91 Z1370 91) u123 123),(R Z2169 u122 122),Z2897⟩,⟨⟨(R u7 Z703 7),Z4011,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1544 32),(R Z2351 u48 48),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3612,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z973 u28 28) u52 52),Z1812,(R (R (R Z2616 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3825,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1168 32),(R u71 Z1994 71),(R u117 Z2787 117)⟩,⟨⟨Z565,Z3947,Z565,Z565⟩,Z1428,(R Z2220 u123 123),Z3095⟩,⟨⟨(R u32 Z751 32),Z4051,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 Z1611 32) u64 64),(R u112 Z2371 112),Z3331⟩⟩,⟨⟨⟨Z163,Z3660,Z163,Z163⟩,Z1004,Z1847,Z2679⟩,⟨⟨Z421,Z3868,Z421,Z421⟩,(R u121 (R u91 Z1255 91) 121),(R u112 Z2048 112),Z2823⟩,⟨⟨Z616,Z3971,Z616,Z616⟩,(R Z1480 u125 125),Z2263,Z3158⟩,⟨⟨Z845,Z4086,Z845,Z845⟩,Z1701,(R u112 Z2413 112),Z3384⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3718,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),(R u117 Z1895 117),Z2695⟩,⟨⟨Z463,Z3906,Z463,Z463⟩,Z1312,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u117 Z2847 117)⟩,⟨⟨(R u70 Z664 70),Z3991,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1513,Z2311,(R u61 Z3225 61)⟩,⟨⟨Z882,Z4117,Z882,Z882⟩,Z1741,(R u112 Z2468 112),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z933 91),Z4151,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1783,Z2579⟩,⟨⟨(R u71 Z310 71),Z3786,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),(R u70 Z1951 70),Z2770⟩,⟨⟨Z527,Z3934,Z527,Z527⟩,(R (R u91 Z1374 91) u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2906⟩,⟨⟨(R u71 Z717 71),Z4018,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1573 91),(R u112 Z2357 112),Z3301⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,Z979,(R (R Z1825 u44 44) u52 52),Z2630⟩,⟨⟨(R u1 Z373 1),Z3829,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,(R u71 Z2002 71),Z2792⟩,⟨⟨Z575,Z3955,Z575,Z575⟩,Z1457,Z2251,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u112 Z778 112),Z4056,(R u112 Z778 112),(R u112 Z778 112)⟩,(R (R Z1661 u41 41) u49 49),Z2382,Z3339⟩⟩,⟨⟨⟨Z189,Z3689,Z189,Z189⟩,(R u117 Z1037 117),Z1851,Z2683⟩,⟨⟨Z433,Z3880,Z433,Z433⟩,(R u121 Z1261 121),(R u121 Z2093 121),(R u117 Z2834 117)⟩,⟨⟨Z625,Z3975,Z625,Z625⟩,(R u32 Z1484 32),(R u112 Z2267 112),Z3178⟩,⟨⟨Z854,Z4102,Z854,Z854⟩,Z1710,(R u112 Z2418 112),Z3390⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R u6 Z1915 6),Z2699⟩,⟨⟨Z471,Z3912,Z471,Z471⟩,(R Z1319 u122 122),Z2145,Z2859⟩,⟨⟨(R u70 Z673 70),Z3995,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1525,Z2320,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z892,Z4122,Z892,Z892⟩,Z1745,(R u112 Z2472 112),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z942 91),Z4157,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1794,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3792,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1146 71),(R u7 Z1967 7),(R Z2778 u53 53)⟩,⟨⟨Z538,Z3938,Z538,Z538⟩,(R u91 Z1409 91),Z2198,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1579 91),Z2361,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3633,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z992,Z1831,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z402 65),Z3859,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1196,Z2011,Z2797⟩,⟨⟨Z580,Z3959,Z580,Z580⟩,Z1465,(R u112 Z2255 112),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z798 1),Z4061,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1679 65),Z2399,Z3353⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3696,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u117 Z1045 117),Z1880,Z2687⟩,⟨⟨Z442,Z3886,Z442,Z442⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u121 Z2102 121),Z2838⟩,⟨⟨Z633,Z3979,Z633,Z633⟩,Z1488,Z2276,Z3204⟩,⟨⟨Z863,Z4107,Z863,Z863⟩,Z1722,Z2424,Z3415⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3749,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),(R u6 Z1923 6),(R u117 Z2742 117)⟩,⟨⟨Z481,Z3918,Z481,Z481⟩,(R u91 Z1350 91),Z2152,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4001,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1530 u96 96),(R Z2327 u125 125),Z3257⟩,⟨⟨Z898,Z4129,Z898,Z898⟩,Z1751,(R u112 Z2482 112),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3591,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z954,Z4165,Z954,Z954⟩,Z1798,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3817,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1153 71),(R u7 Z1978 7),(R u117 Z2783 117)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3943,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1416,Z2211,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4045,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1595 32),(R u112 Z2366 112),Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3652,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,Z1839,Z2675⟩,⟨⟨(R u65 Z409 65),Z3863,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 (R u91 Z1246 91) 121),(R Z2035 u48 48),Z2812⟩,⟨⟨(R Z602 u5 5),Z3965,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1476 u125 125),Z2259,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u65 Z830 65),Z4080,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,(R u112 Z2409 112),Z3376⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3712,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1063 6),(R u117 Z1886 117),Z2691⟩,⟨⟨Z454,Z3900,Z454,Z454⟩,Z1300,(R u121 Z2109 121),(R u117 Z2843 117)⟩,⟨⟨(R u6 Z650 6),Z3983,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1496 32),Z2304,(R Z3208 u125 125)⟩,⟨⟨Z873,Z4112,Z873,Z873⟩,Z1730,(R u112 Z2462 112),Z3427⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3763,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z504,Z3922,Z504,Z504⟩,(R u91 Z1356 91),Z2165,Z2886⟩,⟨⟨(R u7 Z691 7),Z4007,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1536 32),Z2335,(R Z3262 u123 123)⟩,⟨⟨Z911,Z4134,Z911,Z911⟩,Z1763,(R u112 Z2486 112),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3514,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4147,Z928,Z928⟩,Z1777,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3782,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2766⟩,⟨⟨(R u91 Z516 91),Z3931,(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R u91 Z1371 91) u123 123),Z2170,Z2899⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1560 u27 27),(R Z2352 u48 48),Z3295⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3613,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z975 u28 28) u52 52),(R (R Z1820 u44 44) u52 52),(R (R (R Z2618 u49 49) u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3826,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1170,(R u71 Z1997 71),(R u117 Z2788 117)⟩,⟨⟨Z569,Z3948,Z569,Z569⟩,(R Z1449 u25 25),(R Z2221 u123 123),Z3096⟩,⟨⟨(R Z761 u48 48),Z4052,(R Z761 u48 48),(R Z761 u48 48)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2372,Z3333⟩⟩,⟨⟨⟨Z164,Z3663,Z164,Z164⟩,(R (R Z1027 u5 5) u53 53),Z1848,Z2680⟩,⟨⟨Z424,Z3872,Z424,Z424⟩,(R u121 (R u91 Z1257 91) 121),(R u112 Z2051 112),Z2824⟩,⟨⟨Z618,Z3972,Z618,Z618⟩,Z1481,Z2264,(R u61 Z3166 61)⟩,⟨⟨Z847,Z4087,Z847,Z847⟩,Z1704,(R u112 Z2414 112),Z3385⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3719,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1076 6),(R Z1900 u69 69),Z2696⟩,⟨⟨Z466,Z3907,Z466,Z466⟩,Z1316,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2849⟩,⟨⟨(R u70 Z667 70),Z3992,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1514,Z2313,(R u61 Z3226 61)⟩,⟨⟨Z884,Z4119,Z884,Z884⟩,Z1742,(R u112 Z2469 112),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z935 91),Z4152,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1784,Z2580⟩,⟨⟨(R u71 Z311 71),Z3787,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1139 71),Z1952,Z2771⟩,⟨⟨Z528,Z3935,Z528,Z528⟩,(R u91 Z1403 91),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2909⟩,⟨⟨(R u71 Z720 71),Z4023,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1575,(R u112 Z2358 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3619,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z981,Z1826,Z2639⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3830,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u32 Z1178 32),(R u71 Z2003 71),Z2793⟩,⟨⟨Z577,Z3956,Z577,Z577⟩,Z1459,Z2252,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z786 u96 96),Z4057,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u65 Z1670 65),Z2393,Z3341⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,(R u117 Z1039 117),(R (R Z1876 u5 5) u53 53),Z2684⟩,⟨⟨Z434,Z3881,Z434,Z434⟩,Z1269,(R u121 Z2096 121),(R u117 Z2835 117)⟩,⟨⟨(R Z627 u69 69),Z3976,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1485 32),(R u112 Z2268 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z856,Z4103,Z856,Z856⟩,Z1716,Z2419,Z3401⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3743,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u6 Z1918 6),(R u117 Z2729 117)⟩,⟨⟨Z472,Z3915,Z472,Z472⟩,(R Z1320 u122 122),Z2147,Z2862⟩,⟨⟨(R u70 Z674 70),Z3996,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1526,(R Z2323 u125 125),Z3245⟩,⟨⟨Z894,Z4123,Z894,Z894⟩,Z1746,(R u112 Z2473 112),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z4162,Z947,Z947⟩,Z1795,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z315,Z3810,Z315,Z315⟩,(R u71 Z1148 71),(R u7 Z1968 7),(R u117 Z2780 117)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3940,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u91 Z1410 91),Z2200,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4034,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1584 u96 96),Z2362,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z993,Z1833,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u65 Z403 65),Z3860,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1210 u96 96),Z2017,Z2805⟩,⟨⟨Z590,Z3960,Z590,Z590⟩,Z1466,(R u112 Z2256 112),(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u65 Z821 65),Z4062,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1681 65),Z2401,Z3372⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3707,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u117 Z1048 117),(R u117 Z1881 117),Z2688⟩,⟨⟨Z448,Z3896,Z448,Z448⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R u121 Z2104 121),Z2839⟩,⟨⟨(R u6 Z644 6),Z3980,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1492 32),(R u61 Z2286 61),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z866,Z4109,Z866,Z866⟩,Z1724,Z2425,Z3422⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3750,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),(R u6 Z1924 6),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z487,Z3919,Z487,Z487⟩,(R u91 Z1351 91),Z2158,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z682,Z4002,Z682,Z682⟩,(R Z1531 u96 96),(R Z2328 u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z899,Z4130,Z899,Z899⟩,Z1752,(R u112 Z2483 112),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3602,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z4166,Z957,Z957⟩,Z1799,Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3818,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1155 71),(R u71 Z1988 71),(R u117 Z2784 117)⟩,⟨⟨Z554,Z3944,Z554,Z554⟩,Z1417,Z2214,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z735,Z4046,Z735,Z735⟩,(R u32 (R Z1608 u28 28) 32),(R u112 Z2367 112),Z3321⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,Z1001,Z1841,Z2676⟩,⟨⟨(R u65 Z411 65),Z3864,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1249 121),(R u112 Z2042 112),Z2813⟩,⟨⟨Z607,Z3966,Z607,Z607⟩,(R Z1477 u125 125),(R u112 Z2260 112),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u65 Z832 65),Z4081,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1695,(R u112 Z2410 112),Z3378⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3713,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1069 6),Z1889,Z2692⟩,⟨⟨Z457,Z3901,Z457,Z457⟩,Z1301,Z2112,(R u117 Z2844 117)⟩,⟨⟨(R u6 Z651 6),Z3984,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1497 32),Z2306,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z875,Z4113,Z875,Z875⟩,Z1731,(R u112 Z2464 112),Z3432⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3775,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,(R u70 Z1940 70),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u91 Z506 91),Z3925,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1359 91),(R Z2166 u122 122),Z2890⟩,⟨⟨(R u7 Z694 7),Z4008,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1537 32),Z2336,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z919 u27 27),Z4136,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1768,(R u112 Z2487 112),Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)

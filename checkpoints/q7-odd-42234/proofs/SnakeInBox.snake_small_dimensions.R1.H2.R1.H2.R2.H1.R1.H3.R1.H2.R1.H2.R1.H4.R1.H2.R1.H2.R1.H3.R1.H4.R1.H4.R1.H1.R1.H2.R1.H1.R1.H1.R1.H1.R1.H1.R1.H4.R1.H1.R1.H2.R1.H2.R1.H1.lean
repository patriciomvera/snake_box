import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2447683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15906709713) (lf 155653) (lf 155653)) (node (lf 6644080675) (lf 3162479) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 1117015867454554264)) (node (node (lf 647175) (lf 140204310388927) (lf 647175) (lf 647175)) (node (lf 92919941079177) (lf 16912449541) (lf 92919941079177) (lf 92919941079177)) (lf 855787295642878112) (lf 9298167940976811344076)) (node (node (lf 6641530511650192507012) (lf 3277089) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 116558433779736) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 1013430876934635680)) (node (node (lf 1286173) (lf 3408201) (lf 1286173) (lf 1286173)) (node (lf 828761849185206420) (lf 128658162139236) (lf 828761849185206420) (lf 828761849185206420)) (lf 1712209) (lf 13355929156955920744490))) (node (node (node (lf 873787397950718084) (lf 2023603) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 3506553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 11658617006051033448476) (lf 121510733439179)) (node (node (lf 270353) (lf 3227907) (lf 270353) (lf 270353)) (node (lf 58827831894059) (lf 589831) (lf 58827831894059) (lf 58827831894059)) (lf 13356277955) (lf 6376087583)) (node (node (lf 13745439023113) (lf 3162411) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879702701) (lf 136350717116456) (lf 11879702701) (lf 11879702701)) (lf 129207314800843) (lf 1053967672365564066)) (node (node (lf 12684894365) (lf 3342673) (lf 12684894365) (lf 12684894365)) (lf 1107989974287171734) (lf 679955) (lf 59930565189709))) (node (node (node (lf 1237127) (lf 136904835801273) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 3506559) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 51133398294605)) (node (node (lf 5570256915) (lf 3244301) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 17046683655) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926090784102505085681668) (lf 1144037465621381278)) (node (node (lf 119307817394327) (lf 3506485) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 123157785346106) (lf 12550840499) (lf 12550840499)) (lf 100344827939109294114947140) (lf 130307766132933)) (node (node (lf 6375858207) (lf 3178845) (lf 6375858207) (lf 6375858207)) (lf 2039993) (lf 1531270608053633044) (lf 139104127639757))) (node (node (node (lf 630829) (lf 16980476124) (lf 630829) (lf 630829)) (node (lf 96218610196643) (lf 12482723845) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 123709890978005)) (node (node (lf 29139004497941) (lf 3211543) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686309) (lf 15033171985) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 12987084341976316379168)) (node (node (lf 50031738707987) (lf 3244351) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286613) (lf 125358553464916) (lf 33538930286613) (lf 33538930286613)) (lf 7449747535) (lf 1612349146315407398)) (node (node (lf 10625473221738958618640) (lf 3539301) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 34638710399019) (lf 6376022087) (lf 8523735119)))) (node (node (node (node (lf 548883) (lf 130857723298000) (lf 548883) (lf 548883)) (node (lf 3422904355) (lf 3359091) (lf 3422904355) (lf 3422904355)) (lf 855787295844221082) (lf 52233044189211)) (node (node (lf 1302673) (lf 140204243271870) (lf 1302673) (lf 1302673)) (node (lf 128104984289445) (lf 139271) (lf 128104984289445) (lf 128104984289445)) (lf 104465954111648) (lf 9298154428528259072156)) (node (node (lf 1237015) (lf 3457315) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 128653061865496) (lf 11879702695) (lf 11879702695)) (lf 58829979607107) (lf 6778806339)) (node (node (lf 6241361947) (lf 3539273) (lf 6241361947) (lf 6241361947)) (node (lf 16577454265) (lf 136355146301546) (lf 16577454265) (lf 16577454265)) (lf 12396644407632502292496) (lf 130307900334251))) (node (node (node (lf 303109) (lf 135255098540210) (lf 303109) (lf 303109)) (node (lf 55528894275619) (lf 3375485) (lf 55528894275619) (lf 55528894275619)) (lf 12685107357) (lf 120410684874907)) (node (node (lf 1319057) (lf 3326211) (lf 1319057) (lf 1319057)) (node (lf 10994736881380318609451) (lf 14630469639) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15235375299) (lf 8523603999)) (node (node (lf 31337759301641) (lf 3309867) (lf 31337759301641) (lf 31337759301641)) (node (lf 1450159) (lf 12080185396) (lf 1450159) (lf 1450159)) (lf 1053962173398212802) (lf 55531981545509)) (node (node (lf 14832607389) (lf 3473749) (lf 14832607389) (lf 14832607389)) (lf 66524279119913) (lf 14295916739) (lf 68726792429645))) (node (node (node (lf 40134926082057) (lf 1121531562716496056) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 1089543) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 68725718605853)) (node (node (lf 12013707411) (lf 3162383) (lf 12013707411) (lf 12013707411)) (node (lf 4094009387) (lf 11274616849) (lf 4094009387) (lf 4094009387)) (lf 117111747289283) (lf 53332690051105)) (node (node (lf 119309428007061) (lf 3227961) (lf 119309428007061) (lf 119309428007061)) (node (lf 1466531) (lf 138550948364346) (lf 1466531) (lf 1466531)) (lf 15906480331) (lf 1062977070778040516)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (lf 12416622761) (lf 119311307530437) (lf 15906676909))) (node (node (node (lf 1679505) (lf 139104060407996) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 14227767301) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 83417800140907063963435012) (lf 3375385) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906218149) (lf 15704342545) (lf 15906218149) (lf 15906218149)) (lf 581699) (lf 123710025179345)) (node (node (lf 102815008792731) (lf 3547567) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608782356) (lf 139652204838996) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6375989319) (lf 16712016041)) (node (node (lf 10805829785) (lf 3457383) (lf 10805829785) (lf 10805829785)) (lf 34638576115755) (lf 188022797254726) (lf 16040943823)))) (node (node (node (node (lf 1335429) (lf 130857454665904) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3506547) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 12765570287955625001034)) (node (node (lf 1433735) (lf 70927023841401) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 10200743943) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033730115) (lf 69825498701915)) (node (node (lf 2080563219) (lf 3309861) (lf 2080563219) (lf 2080563219)) (node (lf 16040452267) (lf 98967321215016) (lf 16040452267) (lf 16040452267)) (lf 113813212455107) (lf 811043)) (node (node (lf 4093878293) (lf 3260747) (lf 4093878293) (lf 4093878293)) (node (lf 12819259543) (lf 139654620758136) (lf 12819259543) (lf 12819259543)) (lf 1008921229322190992) (lf 129207851638955))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 3473789) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 999920078253801626)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 15301640199) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 123710025195679)) (node (node (lf 10330428900450345598996) (lf 3178801) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1450153) (lf 125356405981236) (lf 1450153) (lf 1450153)) (lf 6241755211) (lf 1603336999258325028)) (node (node (lf 2214846487) (lf 3408215) (lf 2214846487) (lf 2214846487)) (lf 1405189058262892568) (lf 981901281160872082) (lf 13429788191944845393964))) (node (node (node (lf 756683911430455428) (lf 70926889492541) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526040113556504708) (lf 1089553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564859) (lf 68725987057741)) (node (node (lf 12013756563) (lf 3293455) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 12482723857) (lf 4094009381) (lf 4094009381)) (lf 954875284410613892) (lf 70925010313297)) (node (node (lf 7969822186296669536392) (lf 3391803) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 15033172040) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 1062977070777794724)) (node (node (lf 14966579355) (lf 3440993) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 121510599237781) (lf 139104127590573))) (node (node (node (lf 1417373) (lf 70927023726655) (lf 1417373) (lf 1417373)) (node (lf 31338833158153) (lf 15033171973) (lf 31338833158153) (lf 31338833158153)) (lf 12819341497) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 3522841) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 16912449553) (lf 3288719403) (lf 3288719403)) (lf 44535120453701) (lf 123709890961569)) (node (node (lf 120409073885339) (lf 3457347) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447603) (lf 136354072559706) (lf 103916265447603) (lf 103916265447603)) (lf 14027448523) (lf 61030211084331)) (node (node (lf 123705863938201) (lf 3391851) (lf 123705863938201) (lf 123705863938201)) (lf 11584834534455803985946) (lf 188022797156374) (lf 140203773485231)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 3408249) (lf 12013854883) (lf 12013854883)) (lf 68723570860077) (lf 12765570287405265141786)) (node (node (lf 1695919) (lf 3162371) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 12080021511) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 69825498701903)) (node (node (lf 10671546515) (lf 3424553) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 119858042454056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129206375243971) (lf 15369789635)) (node (node (lf 10537361557) (lf 3359055) (lf 10537361557) (lf 10537361557)) (lf 855785096216887446) (lf 5704933443) (lf 1062978719843958954))) (node (node (node (lf 188423) (lf 25233924152) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 3383707) (lf 99517145063587) (lf 99517145063587)) (lf 12685058205) (lf 53332555817045)) (node (node (lf 1812127763) (lf 3178761) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 16643981319) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 140202699612319)) (node (node (lf 88520954929301) (lf 3375413) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 7315529805) (lf 128108474425541)) (node (node (lf 4228112411) (lf 3359067) (lf 4228112411) (lf 4228112411)) (lf 12416622745) (lf 46734814781461) (lf 15906726061))) (node (node (node (lf 237573) (lf 1711438235534327868) (lf 237573) (lf 237573)) (node (lf 2751782947) (lf 11274616837) (lf 2751782947) (lf 2751782947)) (lf 1564847) (lf 105180088500219139439820828)) (node (node (lf 29138736029715) (lf 3195157) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686315) (lf 14227767313) (lf 11879686315) (lf 11879686315)) (lf 1026937276964839556) (lf 12986944728738600452128)) (node (node (lf 32437673631771) (lf 3178813) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 16912449608) (lf 33538661834789) (lf 33538661834789)) (lf 1695823) (lf 196819964149830)) (node (node (lf 8191210140627843104918) (lf 3391845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16711622809) (lf 990910679573217428) (lf 7449960527))) (node (node (node (lf 253969) (lf 1720445434923434046) (lf 253969) (lf 253969)) (node (lf 10920724715757726105608) (lf 15704342533) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12819243169) (lf 139103322218701)) (node (node (lf 99516339658901) (lf 3277083) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 92369177608216) (lf 3154468903) (lf 3154468903)) (lf 12101424440460528091144) (lf 8302034753247350751392)) (node (node (lf 120409073868947) (lf 3227973) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 128657893703776) (lf 103915996881045) (lf 103915996881045)) (lf 16040714443) (lf 61030076801099)) (node (node (lf 1335331) (lf 3195245) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 136903762026649) (lf 16040960177))))) (node (node (node (node (node (lf 155655) (lf 15906709681) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 3285391) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 136354006204568)) (node (node (lf 385055) (lf 140204310257855) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 16912523388) (lf 128104447402149) (lf 128104447402149)) (lf 104466222612656) (lf 8265136760400524181660)) (node (node (lf 7822122132367603810436) (lf 3293473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 119856968712216) (lf 7449600047) (lf 7449600047)) (lf 58829040083011) (lf 1859683)) (node (node (lf 2214830107) (lf 3424585) (lf 2214830107) (lf 2214830107)) (node (lf 846776247694688404) (lf 136354743648356) (lf 846776247694688404) (lf 846776247694688404)) (lf 53331750412361) (lf 13355938164155175485482))) (node (node (node (lf 1089541) (lf 1859795) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 3539321) (lf 1351717) (lf 1351717)) (lf 11658900734477227884572) (lf 121510733373595)) (node (node (lf 401425) (lf 3252619) (lf 401425) (lf 401425)) (node (lf 58827831861283) (lf 1105992) (lf 58827831861283) (lf 58827831861283)) (lf 13624713411) (lf 69825364451407)) (node (node (lf 31337759301653) (lf 3195179) (lf 31337759301653) (lf 31337759301653)) (node (lf 11879702701) (lf 138549740404776) (lf 11879702701) (lf 11879702701)) (lf 129207314768067) (lf 1876069)) (node (node (lf 14832378013) (lf 3375445) (lf 14832378013) (lf 14832378013)) (lf 1107989973884518550) (lf 6107586627) (lf 59930565189677))) (node (node (node (lf 1368199) (lf 136905708339416) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 3539327) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 68725718605909)) (node (node (lf 82814444134824463330082835) (lf 3260685) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944579064422562) (lf 17046757502) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 1144036915530023070)) (node (node (lf 119307280507017) (lf 3522869) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170915) (lf 125356808634426) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 130307766132901)) (node (node (lf 86441664369572614550798358) (lf 3195229) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12416524441) (lf 12544200348022960848916) (lf 139104127639725))) (node (node (node (lf 9887797121271134814212) (lf 16980476092) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11342766243) (lf 12483338298) (lf 11342766243) (lf 11342766243)) (lf 12819325103) (lf 123709890977997)) (node (node (lf 46731190542357) (lf 3227927) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685025453) (lf 15033573472) (lf 12685025453) (lf 12685025453)) (lf 5302198343) (lf 123710025212121)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638464533) (lf 128657088397396) (lf 31339638464533) (lf 31339638464533)) (lf 5302214727) (lf 16712016101)) (node (node (lf 10625756950164884652048) (lf 3359079) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 34638710399003) (lf 6376022039) (lf 8523735087)))) (node (node (node (node (lf 548899) (lf 130857723297968) (lf 548899) (lf 548899)) (node (lf 6644129827) (lf 3391859) (lf 6644129827) (lf 6644129827)) (lf 855787295844155546) (lf 51133398278219)) (node (node (lf 1433745) (lf 140204243140798) (lf 1433745) (lf 1433745)) (node (lf 128105521160357) (lf 1187847) (lf 128105521160357) (lf 128105521160357)) (lf 103366442483872) (lf 9298167940976408625308)) (node (node (lf 17044108140563) (lf 3522851) (lf 17044108140563) (lf 17044108140563)) (node (lf 12819243183) (lf 136349643374616) (lf 12819243183) (lf 12819243183)) (lf 12175256455500821782594) (lf 6778806307)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 12416508055) (lf 138554169589866) (lf 12416508055) (lf 12416508055)) (lf 14027448525) (lf 130307900137643))) (node (node (node (lf 565253) (lf 17114800375) (lf 565253) (lf 565253)) (node (lf 29140078370853) (lf 3391869) (lf 29140078370853) (lf 29140078370853)) (lf 16980091067) (lf 999920078253867210)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 8338874188302428700867) (lf 105785658228184424664121374)) (node (node (lf 18143619751945) (lf 3457325) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879686313) (lf 116560312827956) (lf 11879686313) (lf 11879686313)) (lf 1679437) (lf 59930162274341)) (node (node (lf 8117414157133615939732) (lf 3490133) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279119897) (lf 14295916691) (lf 68726792429613))) (node (node (node (lf 79790579942186610048679940) (lf 136904768684216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 1106053) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 53332555767885)) (node (node (lf 14161191059) (lf 3211535) (lf 14161191059) (lf 14161191059)) (node (lf 7315234859) (lf 11275477032) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 70925010329681)) (node (node (lf 6789122479188201341064) (lf 3277113) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466515) (lf 139650460008506) (lf 1466515) (lf 1466515)) (lf 14027432133) (lf 1062977070778040484)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (lf 12416622745) (lf 119311307530389) (lf 16980484301))) (node (node (node (lf 1286277) (lf 139104060407996) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 14228168788) (lf 1384489) (lf 1384489)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 83418980732527781374738436) (lf 3408153) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906349229) (lf 15704662122) (lf 15906349229) (lf 15906349229)) (lf 647239) (lf 123710025179297)) (node (node (lf 120407194837147) (lf 3359043) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 123159932829786) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7449731143) (lf 136355080077480)) (node (node (lf 123705863954585) (lf 3506535) (lf 123705863954585) (lf 123705863954585)) (lf 34638576115739) (lf 1540282755110715414) (lf 16040943791)))) (node (node (node (node (lf 1597573) (lf 129757943038128) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 3539315) (lf 12013838499) (lf 12013838499)) (lf 33539064504365) (lf 12765570287955625000986)) (node (node (lf 1695879) (lf 70927023841377) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 10201653272) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570601027) (lf 6510338127)) (node (node (lf 10256524826167014998022) (lf 3227943) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 102265856147496) (lf 12819226791) (lf 12819226791)) (lf 120410416455883) (lf 7181459523)) (node (node (lf 6241361941) (lf 3293515) (lf 6241361941) (lf 6241361941)) (node (lf 12819161239) (lf 139654889193596) (lf 12819161239) (lf 12819161239)) (lf 1728595) (lf 1071986469458690250))) (node (node (node (lf 1613957) (lf 25233981561) (lf 1613957) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 3506557) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021037) (lf 990912328639266970)) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 15301927012) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 140202833862863)) (node (node (lf 10330428896601853558792) (lf 3211569) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466419) (lf 128654940913716) (lf 1466419) (lf 1466419)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (lf 1405189058262794264) (lf 1744981) (lf 15906726117))) (node (node (node (lf 237585) (lf 68726792364093) (lf 237585) (lf 237585)) (node (lf 8412526040113757855876) (lf 1187973) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819325103) (lf 68725987057693)) (node (node (lf 14161240211) (lf 3326223) (lf 14161240211) (lf 14161240211)) (node (lf 7315234853) (lf 12483436602) (lf 7315234853) (lf 7315234853)) (lf 1026932878448541828) (lf 53332555735073)) (node (node (lf 7969822190145161576584) (lf 3440955) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286643) (lf 15301640264) (lf 33538930286643) (lf 33538930286643)) (lf 15906480325) (lf 7449894983)) (node (node (lf 12819095703) (lf 3490145) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 119311307415701) (lf 9298226494919463764140))) (node (node (node (lf 1679517) (lf 70927023595583) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 15033475168) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 12819341489) (lf 123709890928845)) (node (node (lf 99516339626131) (lf 3162395) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 16912621692) (lf 3288719399) (lf 3288719399)) (lf 40136939708425) (lf 123709890896033)) (node (node (lf 102815008776339) (lf 3490115) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995733) (lf 138553095848026) (lf 103915996995733) (lf 103915996995733)) (lf 14966989007) (lf 59930565173323)) (node (node (lf 15100813469) (lf 3441003) (lf 15100813469) (lf 15100813469)) (lf 11584825526706189451290) (lf 1540282755110715414) (lf 1144045712696787118)))) (node (node (node (node (lf 1335443) (lf 203416228479026) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 3424633) (lf 15235080355) (lf 15235080355)) (lf 68723570860061) (lf 122610379350227)) (node (node (lf 927837191354318982) (lf 3187075) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438747504683) (lf 12080701492) (lf 32438747504683) (lf 32438747504683)) (lf 6644359235) (lf 69825498701855)) (node (node (lf 711652314142883974) (lf 3457321) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 123156577386536) (lf 1450033) (lf 1450033)) (lf 129207314784459) (lf 15369789603)) (node (node (lf 12684861595) (lf 3178833) (lf 12684861595) (lf 12684861595)) (lf 1107989974287270054) (lf 5704933395) (lf 1071985919098699946))) (node (node (node (lf 319495) (lf 206716776947768) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 3408255) (lf 125905424130211) (lf 125905424130211)) (lf 16980091061) (lf 53332555817037)) (node (node (lf 3422740499) (lf 3211529) (lf 3422740499) (lf 3422740499)) (node (lf 129205167022243) (lf 16644104312) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 1144037465621479630)) (node (node (lf 101715094462613) (lf 3391797) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840803) (lf 12482838586) (lf 3959840803) (lf 3959840803)) (lf 6241755205) (lf 128108474425509)) (node (node (lf 6375596059) (lf 3391835) (lf 6375596059) (lf 6375596059)) (lf 16711622837) (lf 51132995510293) (lf 139104127639781))) (node (node (node (lf 368645) (lf 1711436585126035516) (lf 368645) (lf 368645)) (node (lf 3154452519) (lf 11275378728) (lf 3154452519) (lf 3154452519)) (lf 1564831) (lf 105181121531399715726983196)) (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (node (lf 11611234469) (lf 14228267092) (lf 11611234469) (lf 11611234469)) (lf 1630279) (lf 12987084341976450695200)) (node (node (lf 32437539397651) (lf 3195197) (lf 32437539397651) (lf 32437539397651)) (node (lf 33538661834773) (lf 17046683720) (lf 33538661834773) (lf 33538661834773)) (lf 5436465227) (lf 196819964149798)) (node (node (lf 1318945) (lf 3424613) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 972894631594852500) (lf 7449960495))) (node (node (node (lf 385041) (lf 1720445434923302974) (lf 385041) (lf 385041)) (node (lf 10920724719606218145800) (lf 15704563818) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 12685090993) (lf 139103322218653)) (node (node (lf 117108525703317) (lf 3522847) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 98966247473176) (lf 4228243499) (lf 4228243499)) (lf 1477220814650114056) (lf 1013431976714764448)) (node (node (lf 837756402579759250) (lf 3293509) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6936804533563976614036) (lf 136354475212896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16040714439) (lf 61030076801067)) (node (node (lf 2617548835) (lf 3244397) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 136904298930329) (lf 16040927441))))) (node (node (node (node (node (lf 286727) (lf 15906513073) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 3309935) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 136354476007576)) (node (node (lf 647199) (lf 140203773386943) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 17046683653) (lf 128105521160359) (lf 128105521160359)) (lf 104466222612640) (lf 9298167940976811344028)) (node (node (lf 7822230220957683957892) (lf 3359011) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91277957943850287122169894) (lf 123155503644696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 58829979623499) (lf 827491)) (node (node (lf 1946378261) (lf 3457353) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750395977) (lf 131407546245347))) (node (node (node (lf 73733) (lf 1859763) (lf 73733) (lf 73733)) (node (lf 29139809902627) (lf 3187075) (lf 29139809902627) (lf 29139809902627)) (lf 12685107381) (lf 122610245066955)) (node (node (lf 663569) (lf 3260675) (lf 663569) (lf 663569)) (node (lf 10994520702001000833058) (lf 14227767303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235326147) (lf 69825364451359)) (node (node (lf 18143619768329) (lf 3244331) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702697) (lf 139649252048936) (lf 11879702697) (lf 11879702697)) (lf 981897982156300482) (lf 59930162520133)) (node (node (lf 12684861589) (lf 3391829) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 6107586579) (lf 68726792478797))) (node (node (node (lf 1630343) (lf 136905708339384) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 57349) (lf 125905692598437) (lf 125905692598437)) (lf 9298010295745849426076) (lf 51133398294557)) (node (node (lf 10134659219) (lf 3293453) (lf 10134659219) (lf 10134659219)) (node (lf 1417261) (lf 10200743953) (lf 1417261) (lf 1417261)) (lf 97926681115941660810297348) (lf 1843297)) (node (node (lf 119309428007063) (lf 3178809) (lf 119309428007063) (lf 119309428007063)) (node (lf 12148170899) (lf 128655343566906) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3277149) (lf 10805829787) (lf 10805829787)) (lf 16711622825) (lf 1531274456545656852) (lf 16980484325))) (node (node (node (lf 1286289) (lf 16980345020) (lf 1286289) (lf 1286289)) (node (lf 11745435815) (lf 589829) (lf 11745435815) (lf 11745435815)) (lf 12819325087) (lf 139103322218715)) (node (node (lf 46732801155093) (lf 3277079) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906250925) (lf 15301640209) (lf 15906250925) (lf 15906250925)) (lf 5302198343) (lf 123710025212113)) (node (node (lf 10404368998033204142098) (lf 3309887) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661720085) (lf 136353669906516) (lf 33538661720085) (lf 33538661720085)) (lf 6375989323) (lf 15638241449)) (node (node (lf 10805829789) (lf 3408231) (lf 10805829789) (lf 10805829789)) (lf 33539064487979) (lf 5570617367) (lf 13503584176538449985582)))) (node (node (node (node (lf 9518817198302440767492) (lf 1071986469257216176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 87650737709102135901454371) (lf 3424627) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 846779546229620890) (lf 51133398278171)) (node (node (lf 1695889) (lf 140203706269886) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 1105937) (lf 128105521225897) (lf 128105521225897)) (lf 1597507) (lf 1826911)) (node (node (lf 1677910035) (lf 3178789) (lf 1677910035) (lf 1677910035)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 876643)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 16577405079) (lf 139653681234026) (lf 16577405079) (lf 16577405079)) (lf 15101206735) (lf 131407411962059))) (node (node (node (lf 1122437) (lf 2040055) (lf 1122437) (lf 1122437)) (node (lf 55528357437477) (lf 3416479) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 8191345281055680184474)) (node (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (node (lf 129204361732267) (lf 15033171975) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 123710025195727)) (node (node (lf 31338296188949) (lf 3506477) (lf 31338296188949) (lf 31338296188949)) (node (lf 11879686313) (lf 119858847760436) (lf 11879686313) (lf 11879686313)) (lf 5436448843) (lf 1603340847750594628)) (node (node (lf 1302559) (lf 3539285) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 14698569923) (lf 13429788191944845590572))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 139269) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1432179320012783646) (lf 68725987057749)) (node (node (lf 10403111059) (lf 3244303) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 12080021521) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 53332689952801)) (node (node (lf 7969714099905612644488) (lf 3309881) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550824099) (lf 14227767368) (lf 12550824099) (lf 12550824099)) (lf 14832771277) (lf 1044961022799544484)) (node (node (lf 10671579287) (lf 3375457) (lf 10671579287) (lf 10671579287)) (lf 16711622837) (lf 121510330785989) (lf 16980484269))) (node (node (node (lf 1417349) (lf 2089087) (lf 1417349) (lf 1417349)) (node (lf 31338833174565) (lf 14630469637) (lf 31338833174565) (lf 31338833174565)) (lf 17114325167) (lf 121510733455517)) (node (node (lf 83418980840616371454885892) (lf 3424537) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8707709976289488486564) (lf 16643981329) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13356253318) (lf 123710025113761)) (node (node (lf 102814874558611) (lf 3391811) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464594523139899412) (lf 125358956118106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 1925227)) (node (node (lf 15100813471) (lf 3539303) (lf 15100813471) (lf 15100813471)) (lf 11584834534455804051498) (lf 188022797254678) (lf 17114718415)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 3252619) (lf 15235063971) (lf 15235063971)) (lf 33539064504349) (lf 12765570287955624935450)) (node (node (lf 1433759) (lf 70927023808609) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 11274616839) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 8523620447)) (node (node (lf 10268893331) (lf 3375401) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 11274879016) (lf 16040452263) (lf 16040452263)) (lf 129206509478091) (lf 7181459491)) (node (node (lf 6241624093) (lf 3342667) (lf 6241624093) (lf 6241624093)) (lf 16577454247) (lf 696403) (lf 1071986469458690218))) (node (node (node (lf 1105927) (lf 206716776947768) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 3539325) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 999919527894007962)) (node (node (lf 3422724115) (lf 3547567) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 15704342535) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 140202833862815)) (node (node (lf 10330428900450345598984) (lf 3244337) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 5436448837) (lf 1603340847750348836)) (node (node (lf 6375612447) (lf 3473751) (lf 6375612447) (lf 6375612447)) (lf 1515701) (lf 51132995625029) (lf 16980484331))) (node (node (node (lf 368657) (lf 1711438235534458972) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 10200743941) (lf 1368103) (lf 1368103)) (lf 12819325087) (lf 68725718556749)) (node (node (lf 7748434236364146507923) (lf 3490067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315365933) (lf 589841) (lf 7315365933) (lf 7315365933)) (lf 1026937276495052932) (lf 70925010214945)) (node (node (lf 7969822190145161560200) (lf 3506491) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579237) (lf 15704342600) (lf 31339638579237) (lf 31339638579237)) (lf 15906611405) (lf 7449894951)) (node (node (lf 14966579351) (lf 3514795) (lf 14966579351) (lf 14966579351)) (lf 12416524441) (lf 121510330671253) (lf 1957999))) (node (node (node (lf 1679533) (lf 69826438225983) (lf 1679533) (lf 1679533)) (node (lf 10920724719606218145828) (lf 15301640197) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819341473) (lf 139103322218709)) (node (node (lf 117108525670547) (lf 3195163) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 17046683665) (lf 4228259887) (lf 4228259887)) (lf 1477224663142154308) (lf 123709622460577)) (node (node (lf 120407194820755) (lf 3178821) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 139652607492186) (lf 103916265447589) (lf 103916265447589)) (lf 16040730831) (lf 59930565173291)) (node (node (lf 15100813465) (lf 3457387) (lf 15100813465) (lf 15100813465)) (lf 11584834533905444192282) (lf 136904298930389) (lf 16040960233)))) (node (node (node (node (lf 1597587) (lf 2023651) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 3449251) (lf 12013887651) (lf 12013887651)) (lf 68723570810925) (lf 122610379350219)) (node (node (lf 1187857) (lf 3195139) (lf 1187857) (lf 1187857)) (node (lf 32438613270563) (lf 12482723847) (lf 32438613270563) (lf 32438613270563)) (lf 6644392003) (lf 6376087631)) (node (node (lf 1253401) (lf 3506473) (lf 1253401) (lf 1253401)) (node (lf 26941189365801) (lf 125355600674856) (lf 26941189365801) (lf 26941189365801)) (lf 120410416439491) (lf 15772442819)) (node (node (lf 14832345243) (lf 3211601) (lf 14832345243) (lf 14832345243)) (lf 1107989974287270038) (lf 745555) (lf 1941613))) (node (node (node (lf 581639) (lf 136905775456473) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 3441023) (lf 99517413499043) (lf 99517413499043)) (lf 16980091053) (lf 68725987057755)) (node (node (lf 5570224147) (lf 3178765) (lf 5570224147) (lf 5570224147)) (node (lf 837765199746654370) (lf 16912449543) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 1008928926708908190)) (node (node (lf 119307280507029) (lf 3424565) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 116560715481146) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 130307497681093)) (node (node (lf 4228112407) (lf 3440987) (lf 4228112407) (lf 4228112407)) (lf 1515689) (lf 1531274456545771588) (lf 130307900350669))) (node (node (node (lf 368669) (lf 14020102025498287898684) (lf 368669) (lf 368669)) (node (lf 3154436131) (lf 12080021509) (lf 3154436131) (lf 3154436131)) (lf 2089151) (lf 105181121531399715726917660)) (node (node (lf 46731190509587) (lf 3277077) (lf 46731190509587) (lf 46731190509587)) (node (lf 12684992683) (lf 14630469649) (lf 12684992683) (lf 12684992683)) (lf 43435608825923) (lf 106390194929471084095471648)) (node (node (lf 50031738724379) (lf 3277117) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 119860995244116) (lf 29140480991253) (lf 29140480991253)) (lf 5436465223) (lf 196819158614054)) (node (node (lf 53328528793625) (lf 3457381) (lf 53328528793625) (lf 53328528793625)) (lf 1531963) (lf 990909030104334484) (lf 69826438324303))) (node (node (node (lf 647185) (lf 1720444884026638398) (lf 647185) (lf 647185)) (node (lf 10920724719606218129416) (lf 16643981317) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12685090977) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 102264782405656) (lf 7449468971) (lf 7449468971)) (lf 1477224663142154248) (lf 1013431976714698912)) (node (node (lf 981871590655615122) (lf 3342661) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571364) (lf 138553498501216) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040845519) (lf 13355938164705535475786)) (node (node (lf 2885984291) (lf 3309933) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 136354476007636) (lf 16040927409))))) (node (node (node (node (node (lf 286739) (lf 15638077617) (lf 286739) (lf 286739)) (node (lf 6644097059) (lf 3482023) (lf 6644097059) (lf 6644097059)) (lf 855787295844221098) (lf 1794139)) (node (node (lf 9961593105864873607174) (lf 140204243271902) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447402121) (lf 17046741118) (lf 128104447402121) (lf 128104447402121)) (lf 104466222547104) (lf 9298167940976811278492)) (node (node (lf 7822230220957885309060) (lf 3391779) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 58829979639883) (lf 7181475939)) (node (node (lf 4093878299) (lf 3490121) (lf 4093878299) (lf 4093878299)) (node (lf 12819308723) (lf 139653278580836) (lf 12819308723) (lf 12819308723)) (lf 12396576851988690042896) (lf 130307900334283))) (node (node (node (lf 172037) (lf 1728691) (lf 172037) (lf 172037)) (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (lf 12685107373) (lf 122610245001371)) (node (node (lf 1187977) (lf 3293443) (lf 1187977) (lf 1187977)) (node (lf 10994736874783114616866) (lf 14228185172) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161633475) (lf 8523604047)) (node (node (lf 31338296188951) (lf 3260715) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879702697) (lf 102266661453876) (lf 11879702697) (lf 11879702697)) (lf 1053955576194228418) (lf 59930162520101)) (node (node (lf 14832345237) (lf 3424597) (lf 14832345237) (lf 14832345237)) (lf 31339638497305) (lf 14698586323) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 136905708208312) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 1105925) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 68725718605901)) (node (node (lf 10403094675) (lf 3326221) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 10201735192) (lf 3020251173) (lf 3020251173)) (lf 97926681115943859833552900) (lf 53332690051153)) (node (node (lf 119307817394325) (lf 3211577) (lf 119307817394325) (lf 119307817394325)) (node (lf 1532083) (lf 136351925076026) (lf 1532083) (lf 1532083)) (lf 14832738507) (lf 130307497435301)) (node (node (lf 10805829783) (lf 3342685) (lf 10805829783) (lf 10805829783)) (lf 16711622809) (lf 121510599237843) (lf 15906676941))) (node (node (node (lf 1417361) (lf 139104060407996) (lf 1417361) (lf 1417361)) (node (lf 11745419427) (lf 1089608) (lf 11745419427) (lf 11745419427)) (lf 17114325179) (lf 123709890977949)) (node (node (lf 46732801187861) (lf 3293463) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992677) (lf 15302008932) (lf 12684992677) (lf 12684992677)) (lf 598087) (lf 123710025212065)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464596172608782372) (lf 138552693194836) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731147) (lf 136904835899561)) (node (node (lf 123705863954589) (lf 3424615) (lf 123705863954589) (lf 123705863954589)) (lf 33539064487963) (lf 6375923735) (lf 17114718443)))) (node (node (node (node (lf 1204357) (lf 130857723101360) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3473779) (lf 11208532131) (lf 11208532131)) (lf 855786745484361882) (lf 52232909905947)) (node (node (lf 1302663) (lf 1148553160883421374) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 1187975) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4765294659) (lf 6510338139)) (node (node (lf 2080579607) (lf 3227941) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 139648178307096) (lf 12819226795) (lf 12819226795)) (lf 12175328519692063703115) (lf 811075)) (node (node (lf 6241394717) (lf 3244363) (lf 6241394717) (lf 6241394717)) (node (lf 12819259559) (lf 138555109113976) (lf 12819259559) (lf 12819259559)) (lf 15101206733) (lf 131407411765419))) (node (node (node (lf 1220741) (lf 2089207) (lf 1220741) (lf 1220741)) (node (lf 55528894308389) (lf 3441021) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 999920078253867162)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 15033491552) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 140202833862875)) (node (node (lf 10330320810210796666888) (lf 3457327) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1450157) (lf 123157382692916) (lf 1450157) (lf 1450157)) (lf 5167996997) (lf 1603340847750594596)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (lf 1405154423310975000) (lf 14698569875) (lf 13429720636300764741676))) (node (node (node (lf 684626317392527492) (lf 70926889492573) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526037914533249156) (lf 1187845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1432213954964602910) (lf 53332555767837)) (node (node (lf 14161207443) (lf 3260687) (lf 14161207443) (lf 14161207443)) (node (lf 7315267629) (lf 12080783412) (lf 7315267629) (lf 7315267629)) (lf 125908377247941) (lf 70925010329633)) (node (node (lf 7969822190145161576596) (lf 3359035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824083) (lf 14630469704) (lf 12550824083) (lf 12550824083)) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 12819095707) (lf 3408225) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 121510599237829) (lf 139104127590605))) (node (node (node (lf 1679493) (lf 70927023726687) (lf 1679493) (lf 1679493)) (node (lf 31338833174537) (lf 14630821978) (lf 31338833174537) (lf 31338833174537)) (lf 17114325151) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 3490073) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 16644186232) (lf 1433647) (lf 1433647)) (lf 13826056326) (lf 123709890961617)) (node (node (lf 120407060603027) (lf 3424579) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464596172608667668) (lf 128657491050586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 100949364644900102929465414) (lf 61030211084363)) (node (node (lf 10805813401) (lf 3359083) (lf 10805813401) (lf 10805813401)) (lf 11584834534455804051482) (lf 188021991850006) (lf 17114718383)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 3375481) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 12765561280206010400794)) (node (node (lf 1695903) (lf 70926889590881) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 11275395112) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 6510338079)) (node (node (lf 10671562903) (lf 3408169) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 116559507521576) (lf 16040583343) (lf 16040583343)) (lf 120410282221763) (lf 15772459235)) (node (node (lf 10805813403) (lf 3457357) (lf 10805813403) (lf 10805813403)) (lf 16577454231) (lf 6107603027) (lf 1071986469458493610))) (node (node (node (lf 73735) (lf 206716776947768) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (lf 12685058221) (lf 1810525)) (node (node (lf 5570207763) (lf 3383707) (lf 5570207763) (lf 5570207763)) (node (lf 129204361715875) (lf 15704580202) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 140202699612367)) (node (node (lf 10330428900450345582600) (lf 3309873) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 6241787981) (lf 130307766132963)) (node (node (lf 2080595991) (lf 3490135) (lf 2080595991) (lf 2080595991)) (lf 12416622761) (lf 51132995624981) (lf 15906726093))) (node (node (node (lf 630801) (lf 1711438235534458940) (lf 630801) (lf 630801)) (node (lf 25841275035683) (lf 10201636888) (lf 25841275035683) (lf 25841275035683)) (lf 17114325179) (lf 68725718556701)) (node (node (lf 1220629) (lf 3178773) (lf 1220629) (lf 1220629)) (node (lf 90673421238059478307651620) (lf 1187912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8412670172895966150788) (lf 12987084341976450695248)) (node (node (lf 1269787) (lf 3522875) (lf 1269787) (lf 1269787)) (node (lf 31339638579221) (lf 16643981384) (lf 31339638579221) (lf 31339638579221)) (lf 8707854109071898132676) (lf 6644359207)) (node (node (lf 14966841503) (lf 3375461) (lf 14966841503) (lf 14966841503)) (lf 16711622825) (lf 990910679573217476) (lf 8523735147))) (node (node (node (lf 918828892453732484) (lf 1720445434923434078) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920688686960707141640) (lf 15301910628) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12819308721) (lf 123709890928797)) (node (node (lf 117110136283283) (lf 3244315) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 17046839422) (lf 7449485359) (lf 7449485359)) (lf 12101424440460528091144) (lf 1013431976714764496)) (node (node (lf 120409073901723) (lf 3195205) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (lf 14966972619) (lf 59930564976683)) (node (node (lf 8264866511433774596240) (lf 3178861) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559979) (lf 123709622493337) (lf 16040960209)))) (node (node (node (node (lf 1597603) (lf 2023635) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 3473785) (lf 15235113123) (lf 15235113123)) (lf 68723570810909) (lf 122610379350171)) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (node (lf 58827831877675) (lf 12483354682) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 8523604059)) (node (node (lf 18143619768341) (lf 3522857) (lf 18143619768341) (lf 18143619768341)) (node (lf 1369121227842879504) (lf 128654135607336) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 129206509461699) (lf 15772442787)) (node (node (lf 10805813397) (lf 3293521) (lf 10805813397) (lf 10805813397)) (lf 1107986675349635222) (lf 680003) (lf 68726792478821))) (node (node (node (lf 1122439) (lf 136905775456441) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 3473791) (lf 125905692565667) (lf 125905692565667)) (lf 16980091037) (lf 53332555816989)) (node (node (lf 3422773267) (lf 3195149) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 16912539772) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 1144037465621479582)) (node (node (lf 88520954929289) (lf 3473717) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 119859250413626) (lf 1482931) (lf 1482931)) (lf 7315628109) (lf 125909316706469)) (node (node (lf 6375596055) (lf 3490139) (lf 6375596055) (lf 6375596055)) (lf 1515673) (lf 1531274456545771540) (lf 130307900350637))) (node (node (node (lf 630813) (lf 139104127525053) (lf 630813) (lf 630813)) (node (lf 10846892702916925472774) (lf 12080685108) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325167) (lf 105181121517887267174711324)) (node (node (lf 46732801122323) (lf 3162391) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906218155) (lf 14630920282) (lf 15906218155) (lf 15906218155)) (lf 4899528771) (lf 12987084341976450596896)) (node (node (lf 50031738740763) (lf 3162431) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286629) (lf 123159530176596) (lf 33538930286629) (lf 33538930286629)) (lf 6376005711) (lf 196819963920422)) (node (node (lf 53328528777241) (lf 3506533) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399027) (lf 990910679573102740) (lf 69826438324271))) (node (node (node (lf 253959) (lf 140204310388959) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 16644087928) (lf 97318121824421) (lf 97318121824421)) (lf 12685025441) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 10201137176) (lf 4228243495) (lf 4228243495)) (lf 1477224663142137864) (lf 1013431976446263456)) (node (node (lf 981886983952629915) (lf 3375433) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571348) (lf 139653010145376) (lf 846777897163571348) (lf 846777897163571348)) (lf 8781650092566125297862) (lf 13355938164705535475754)) (node (node (lf 3422855203) (lf 3342701) (lf 3422855203) (lf 3422855203)) (lf 105015911276715) (lf 123159866671256) (lf 16040730801))))))
set_option maxRecDepth 524288 in
private def p2447683 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c45588d2930f20b44c383a519de29741d38a59005600a44228c350ece260453a88ad0e0a27643984cef8212261c1d28d1f116e358408e8a3719de29c42fa8a6919be356c4d24cef99ae1174542845b088e0cfc52786c51a36224c540843b19de0dfc0cf81f69ac320b44234d5f882e0fba6aec9e3147225fa4c3c109130e357452e4c818b2a32026aec3c1105a338453083350052009c1b5893b1ab722b44c08c34930f04241e0882d004a00a461082551a06296413c891d1166261c61a4bfb94c2293c015802900462fec4318865033a1e742aa80770e661f4453a4d598b3a1a3c3094c4b905a312a6abc8250f2935560bc86349aa7343c4c14d51916227743994d4f903217026a6c4510909352e3f088769a931a3443d4d4782f2103a6a2c7c700ed247e21d8864916b22d448f4919943a24626a1cc7513ad350669588589a7f32146094d3d874a20cc50c88ad134a27645158a4f0046337c5348d3914ea091c1be8437087201dc21d84cf15021d3c69dc79d10ad34e6015802918c934d60148025067e0ed469a83989a6f1f1c4094d3584aa09e2699c8b3144220e2698c451081134be3e58bb09a5b20bc22e8cae9a572e7c49e4c47988e27aa694cb9f134d349e38287589a4b139c691c7050eb9348666f8a689a3f25fc61a4ce188a2338268ec34708ce102268dc69510f5346651b88b7142e20ca68bc8771a2b31d44e64d139a0a23aa688c3130135343e45789d09a1b26ac42c88b314652f2e5e58a369a17225434c8d098dbe341e2b088769a0b28b449d4d038ed22112680c98119ff28b44ec4cfd826e33ee5108cf993aa23ba67bc7d70ec133d64578a1a91e728944794cf390f615b443c4cf1810e059446588f5944e23d261ac02b004a30d2677c82d07822114011843b067e30841be848b041e0a0c1708763049933b61da8489194e33ae1988a58979f293c5238029004e0dac49c893b116e22b45048a19106e2254542882f1112222c3f387ef179e29e4536870d0b3a206a674cc7710f5339e2f4856b10ed33964568ce3943220e2670c3470739337e015802719b12fee527802317f533763598bf099b7133c03b4cd98b2a170266bc82d067e0eec1ce4cd59162246a669c81b127228e45044c959116222435986b5192933462158ccf868e1022666c4c90bad332e3e88076999319342e24cc787ae2112662c67d10c1330e19884809983216465fca19197b28b45154cbb915a28ac42c4cb998ea24e265bc3bb108d30be0158027185d32d622b8ba8996722b44f24cb1912a1a4443d4caf867e0ed41ce4cad994e2962655c45d19530cc42444ca780520094616cc2d04f1325e5268a45106e285c45b8a3710f621e42b68c96994b29d4651c24706f93286198848a9933169c64c4c9f84aa327c2238821077a0e6264fc447077a0e8264ec8ad1937286441b4c998cc218ba64bc7e3010d250e45a894298d70f5c6354c958fde026a649c7c51025324621e8076991f1da462b4c8d867e0edc1cf4c8b8b82322645989aa990f1cc4642c5c11907277450389a8990317041b58c7f935631f64ea894098f728b44d24c7997be24fa63bca1718eb28e451b4c718e0a31c2639cc17142d31c601580290e6231be5f7883898db18f442c4c6b86620a52634ca1f1075319e272875898cb1c143984c63930a281c50f4bfb90ca1034431867b0aaa2fea62bc82d18ad318643c8c5f946e22dc50b883698bb291c0118c5b86960d240104c59942a244a62bc3c1108931563b1884498a70fb44a7c8b7129d31463e28862989f0cd4626c029004e0daa625c3c1108d30b6616891a98932884623c4fb188b22cc4c34c438f76218a620c45d150930fe27585e90ada1d6261ec9b31877287451e4c39879a211261bc70d103530d653284e709f530ce2ce869d09d617a2618c3b5184530be2cb85c0985b22c450f883898571f144354c29916e309e50b8838984b20e45f6cbed1275308e21d848a98430cfc41683bb073d307e21d8862924f280c4934c1d866a105c1b34c1b912220d260cc939182f28e44f14c158aa201da609c4bd0e613046382872e981f03dc2ec4c0d899e174c1c18439181710dc03b4c098b2e206a5fbc54717ed301e3a6874b0aa61f2403b4c0585761e6a601c89110f13006383879f0ef92ffe51489ef947227ba5fec82b110d2fee16f807697f31f2c4304bf78a9221825fac5bd09b612b42554bf38f9a218a5f8c7ed110d2fbe4ec8bed945a28625f5cb0501ca2cba5f4ca0713d12e965d2800c97cf035c2df4be584461d3a5f1c1790c5d2f8625b872c97bf22c44ee4bdd845e2c6a5edc4bd0b792f662f685bf17af2f2c4d74bd589ce2d425e9c7b50f252f46204882111112f3e35c86b701352f362de8bcb916e268a5dac00d04622ed25e4c66f00ed2f1e3ca879b05d6152403b4bc58f82218a5e1ca2711fd2f064658bbf80c6227e44f88be977b22640064bbb8e3a148c3cc4bb981ce2ede0068bb580c6226451288bc976700344cd8a2511311f0e3e188c897631f3403b4baf8f9601da5d6c98b0f8728944cd47c18f861f0403b4bab8a421adc3154ba9868210942044ba7897a2d425d2c087113a289c4654ba39196021a5d0c855173f22bc5174b9d941228e450b4b9b894a128c3c94b9981fa176a5cbc17b001e01da5cac02f018e06640bd808900ed) (ReplayFast.packedGroup 6 0x269411184a907762f026d7c5990b952f065758daf15b62bac383872d0f3a1e7c57988610cd6174456f83810b3a2f026d7c7070b2a2f042e080d7070112a62548ad691370eec1c045cb9516293c04e80db01c62eda254c72b095a3784565822f159e089c1168a2b1416088c25e84bb09622b6c1e685f515c61c8c046808900d2019c03285cb0b26167444d8adf0fa619ac43285dd08620dcc07b817b0c66365429386c1095220ac41445cb8bf22bac383808b01122a3c5e083810b9603dc08d882d073e20a410d826891372a2c527809d0b4216740068adf1132226c45e80631b5e2bcc33588609b5f02ac05486531b5e216a5e0c33310352276513889c92272f0404348a3810e2334451891304bd37ce3c1877f0a66142a6f6c3d1052d378657580ad015602340458de10f3a203c40987d50fe61da46f68dee9be310ec5674def815602a46d14ded95de2b5c38383a51bd720e46f4ca17116e278c6b34de781c20da26f2c0e519b137864ec822315d61c1c05580a9014e1cb456b84bd15b637645778de1074a0a3c12a8de50eb6278c4f388b7115e285c51e88331bce2b3c1d58ac70bee1224571845d112a2bda6f3c3a5015602a419f837d091210ec223845d15e6300c57b4de595d61f543eb8af71bc720bc6ed4de195d61c1c1118ad71bb22bbc05580a71072285c45b89e3077a377e14782551bbb139c3ae4ddb88ba22226ecc0ab014e1da41e282969baf0cd45694dd589ce2b5a6e9c7f3101d374645e80629b9f1a3437e4dcd845e304a6e5c7070eb136d634686911b69372605580a9074a371e22884809b8b0eac41b4dc39742286a6e0c457090d36fe2ca8dbd81ca16fa6ddc4bd0e5936e625e8d6d0e5936de50c88329b6b18ac56f4db3990a1cb25dec89b177936c627385e89b4b02ac0548833107222441d28da49b5f10442454dab9b5628826d6c0ab1b0136ae64485be9b5328bc6d3c8af143620da6d2caf71b4711742444da181ca0da26cfc839074a122a6cec4bd0e5a320c2de46219052129c6c3862110c1366e14f82a30c2618440ae81610a1214145db4d9998f21cba4c5ca251315365e251854509ad0e2e107838b070136562d3862e998b364c64887cb1989364e43288630cfe34ba69bc58f1a6d324621f8c909b23153c2a587489b1f0ef41cd4d899b12363633c87cf10c136266658d889b1707cc33d86fa9b132184431867b1921361e5fb85249b0b15442684d838aa2135a6c0c06700d202b43e988129afb35e43e787d11af935fe6bc87cd0f9635f65e480771af710fc4324d7990c2218c21e8bc89aef0e9c6bac049026d2f263388bc89ae711744454c6988760dfa620cc411275246e48d88b118d135c66178a689763068c2aa8bb09adf0cc42414d6d97de20ca6b5ccf5106526165038984993b327449d4d638f3a1d226b0ca790f3e29d26a8cc7b143134f6173807687a70f4c4234c47988e1d6269acc7b0b8928de45b8a3710f933b645b89af0bd133ae42a8cb998ea28a24c3c98714f9329e45b89e30eb9261e416805914aa0f644228847130e17e46904ca58fce2ff264bccb910ed3106516891697f730f42f449b3943a26ca5d7cbd70bd1291651c89ae930f26a445889dd00b523be60b89d680b71d8c2f340598212261c53e8059075a0eac52c8a5d1a5a2a145d788ef195e016c62048ef867e0e9440e8d3d1066104465245e79a7229d202dccaf088e358202cc98714fa00a4013805b104220bc5428ca714ba016444a889114e22a046a88a6919be26a44d588b1116627744a0836b06de313c40b841117f501664c38a7d194e2974087805b105e2a1402c8a4d0052009c0128837142e286451088b7115a22cc4f18a37127623bc1b58c4f026e205c52281e311fa226c464895f192e113417f83030ec2179c43b4a45949a291434a8d1b10ee352c3f18cad810e11344678a0312c5329e4c3805b105e2a1453e8ca7175f22544488a71175e2a02653c987021e016c4178a85104229f40848027004a20dc51088b311de04dc0ed8837143e22c448d83b500b2293465381e311fa226c4648c97088e34d46758488994f20dc50b88b7146e0ed468d8447073209546764c9584aa1d7a5e7c5810df9256e12387650e95016e4c38a7d021e04245278a4700b62a1422e895b192a29c24adc45d195e29745e78333194e0e7202dc05b00b229340148027004a32b444a889114e22a045d78a5d1aa229a466f89a5135622b445988eb128204dc1b78c4f03c6108c47f8a2712b535465408d5114e12f0e5e189c2995b00a40138025106e286451088ad116624ec4778137195a358c52e4cad906e285c45b8a3700b2293465784471a36078c47e889b119232b26a8cbaf14ba00ac01480270cea219443084110f3a1f143da836f14ea29e449f87071aa12ebe5278023175e19e433d80771ad31f342208862975f293c011886510c2110c2208bae9acf139c3ac4d658e2e20a2433c7b50cca219a6b1cc4f06d629841998ce108a2329e1de83a314b209546534d619066285c50c88b7115a28dc4ec88791a721f5c53a8a79048e1d946adc7170f661d2a652ca19115a276469c8ca49a3f237c51288fc9a0f157c6834cad867e325c22383a3073a09541db8cac99df0f246544ca187923282664c58109ed330e0158027199130d61a0842506f9234e1e48cc29157)) (q (ReplayFast.packedGroup 6 0x394472383b902aa035c5ec4e4795b6165405480a71c96393c0aa4bc1948a285a1e9cadb103e2f041d280a9014e391c563814d01ae392c71b83d3134a33945774e4795b6209c5e08e471c6e035c0728acf0706218c0338a53076e1f141264e47934622dc4d7868d1c07395456d4bc1815602a424546218c3601a403286830dc61a24044808d0d86391456f88271046207c56d868d0c6e02ac054885f1c06391c563848911121f5404686211caa26bc45b89a3178236fc5674bc1936222b44dd85951516293c04e808b00ce10c41ba8ad3057a1e645758d9b136222b450589f1135e22dc4eb89a30b7a12b43a78ae70e0e30243bf833b0f462f0272ac5951ca737542f44e5181122a3c067811a9c8f2b6c2ca80a9014e391c725814d02aa0424727c3a5078e2bbc2f68d339a6626da723c0a9014e391c726c3b902a9391e2ca80a9014e035c7234e03815a02ac7014e479c6e0ddc4d18153116e04247234e4b80ca294c06581049c9322dc723c9af0bd9391600f801b0c3616c2721c0ad01561f9c3da880e9c7b37543ac4dcb8faa2032458c41106cd171e2548aeb0e0e171c57b8dcb15ae1cbc4eb88b713c6388a2e3c4a915d61c1c2e38af30f3e1cbc4eb88b713c622c271ac6af0df922c671a8ad68b8f12a457587071c861cbc3ce886115ae304c56d88b10b8e38f42ce8ade9c87275c45b8ad71c76164c2ca859d15b638f456f4e418b2a16f271fc7d50eb138f641585f9158e2b5c08384a90e462bac044806900ce01945298e3d0fa619ac2ee886509a6128c252801d0c6620a41fd817a9c7b1c1c05680ab1026203c3b487d515960124273875913c622dc4bf89d709f61cbc256879f0bba19ac57948b18bea2b8c2548aeb0e0e22c457b86951b961cbc4eb8dd3916e26bc6d84dcb815a02ac046808b0f3a374a458c5f515c612a457580ad0156139c71d88b713ae30443ce879f101e2bcc3ea88611b9619ac4f48adf11621a3c4da85e89c77139c4158aeb0e0e26bc4f185e90eb21a343ea888686e722c44ee8c12820f2bac2548107158e0dcc56d80d70e0e2b5c2ca84bd1a7d38e639788af8c6e38ba1b9c0d706e62bcc0a487070bf217dc2e88aef15c622bc50c88ad13b21cbc717c79d10c136063ea880e915f20cc44a8def15ed0dce383879f06e62b6c2fc85f715de2b8c44b8e2c86e72b5c2ca8e1a820f12a43918373115e041c7178d8115dd0f461e888449c6f16542df4e3580d2019c39187d315d61c1c05680ab1c67203c718c7d51acd360605580a9091621046c04e2f95d61c1c05580a90e5e122c4ec83a519c922f6031850b131622f2716cd6d0e5d38165f7872e820f1c8c08e83731c0a019452988650ba2041c081801b003a032c1a287211c5720bc4144b9d90362e7441c4e0595d612a4457870706e6381471588651c4f01a40328e269c572bac38384a9023a0dcc4578e05011a0224034806514a621942e88103003a032c06385270d8218d2702ce0515be38a633288649c0b02b4054808d0112181c70285d10d861bf2702c60701ae02b4054808d01122b6c2cb86c30dfa18dc2df8e051351389e2e886829c3b1c1c3974d998a4e18d2457c3730f3a2bac3cf886315e50dce57588af0f3e2bcc21d837315de104406b84a9159e0eac612836e915f0dcc577841101ae12a45758707115e2b3c1d58d9906dd381645889dd0e5d22be2088aeb0e0e0ddc39789db115e28bc21d8e0515e618dc42d4e1b9b7612f464243738822047439180ad015601945298e1b1c3a1e744098861107a1744083810306e6006c00e80cb1c4b1c844144e1d8822035c2548aeb0e0e387441e872f13ae277445b88b1135e278c49f8ad709ce1d743ac82550faa1f5c57b88870d1a17a42f8881902120db46108ace9c3b2b5c2548aeb0e0e1cbc4eb89dd116e22c44f1893f1c3a21144158af71c47139c70fc7d70eb1387620880d7074a0ddc1b78ace9c37035c2548aeb0e0e1c8c034806715e61f4c3cf8e1b15c6387456d8e1f145e22bc4ed872e9c431a5443b4e1f8ba21e7c05680ab015201a40338dfd10b6224c31e8af715be203c40988410912115c4428b951b2938762ca864d1c2a16fa70dc5f515ae2b6c2ca84bd190a1cca70acd2910b512a62548aef1c2a0f5c1e68acb045e2b3a70cc82d1089385611184a915de3854565822f159e1c8c05580a900d2019c245848908761f4c05680ab011a022c407845d0fe5385605580a70ed20a5a5cfcb9f13b537e62088d9f877637e2254c4a9115a28644f2822315d636946cf8acb0e0e0ef470a4e1788562b4a70ac0ab014e0a3c12a8def15ee384e3eb875a9b3f02ac054822f159e10ec6cf4dfb876a122a6d2cda515e5378631b85dc8953378456584a9045e37ea708c4bb0e59383e2588e0d89be13ea704c59f177912a66f08acb045e2b3c1118df91bc22b2c5158aeb082212a47048af31c171e7c42d4e09845e37c2254c4111bc22b2c1178acf09522bbc515863708763812703c33f070138163918aeb015a02ac054806900ce2bcc3e98dfd112e22445718af70dfa1224701c885101d2f066d78bc10b7e12dc2e54e0188762bca6ffc79d10d537f63cf88569bf70ed45674df9867e0df26fbc5990b362eda6fac343068a00826d7c7070f4212fc3964bc18e0e1cb42e285bd0f4236ba254cde1159608bc5678a0b13b2) (ReplayFast.packedGroup 6 0x2b8c7718adf0d223ab443e8c3b1c793ab605580a91d5938f64f38ec515ce1c1471e4ee3815a02ac3ea880f0f6a3b863eb8aea9dbf398c43b4edb828a388c03280691db53b76223839a9d8b388c762806900ca051476dc0ad01521bfc3434ed98b3a36c276bc0d7074a0552762cec51ca53b564198ed39aa216f2762c7d51c462b7c0a280ad01523b143f38af71da22bbc37f8ecd15c53b463e28ecf815a02ac3b188129d9b1a4444a8ecb9a3221da762c7c5015a02ac045808d0fe6204c3b1876515de2b5c5658c7d159e0ea47624c7d8f8a307a4d5c9ab18fa0da2764c4ad0b79394e3e280ad0156203a726c4e71a4d388e7298aef00d2019471185f50d1217ec5638adb15be18dc7648af70d3e39346118ace9c9b03947264ec99ca63b1e7338aee984702ac05483cd184516c600d801f0b613b1641c8ec3943e281c4f48ebe919b23340434ec187a602ac0548621159e10ec22e84869ca72b7c729869f15ee051456b8e5b1072287c50389e908ba223475fc7d51d3a359a75ecdc310653aae27385ee9ccb32fc4194e5395be16747298eab15ee388c05680ab015218dc1d28ebd0cea2b6c56b848b10be10ec4098acf07522b2c3b28e6487a70eac1e94ebd874a18dc57988911d1d3aee084814a9d57396c56f859d1ca720e4713ca17147226bc7294e2395be02a4053806500d22b8c34186871c4e3aac711814b0bf20e9456b8aef0b3a1a3c41c8eb99ba6285a75bc7d51cb3317c43b4e2395c6051472c8aef15ae16743478eb715ee02b405584e70bd226d44db8a0713aa27a45208eb91cde203c3b187b515ce2bac3828e229d732bdc05680ab0152022c04687d50fe621f43da8447102621042444eb795ae20ac44387d51d3a3ad62738eb38bd226d4754ca0713d21d6272cce591d522bda72ccac715c61a4472c4eb18eca2b2a755c1091d522bdc75586911516027431b811d0bf22bbc2ce88950bda26c44d789b7145a28e44ea89bb139a290430986db0dae346c43b8183035e341c1818eaf810e233c501890103c13aae7548af70d22042405680ab01522b1c2ce85ed135e26dc51c89d5142e29047558aef07821224245844710be360443e4ead888e3a62755c0ab0152225468d8dc5088e2b3c21d83b50901396672c83d387a62b3a72cc895015a02ac0548dc51436287451e887710f61f542238e59101d3aa60a28ea7905e35ca752c82f1115274e4ea89d29b3300740bc8d9897ff2ffc3bf485d997e2172202c8270a462eec20286349d473a7c36d4e998782122274bc41110b137be20b8858828b051474c8e970c6e37ba750c46711113a7e52289cc9d372bac3f3880e9bdf2bcc05580a908ba122424383a50782104457788b7998220da0a2ce9915e63a5c0a2868d0c6e02ac054806700ca3a6c577889715c6198456f859d1bde3a7c45b89af1372184c0ab845d090e17b40848ea1076a1112750c82f0116019c1a38889081e1f9c1d18217057d3a7e1d28c269d3b1f9c3868aea9d37399c74b4e99828a0234044866b0cea1af274bc145011a022436086610d853a2e05680ab1d153a561a084089d2710442404e9181fa0552747c0ab015212242458447082221ec746ccb910b13a2e40988110f3a1f54744c8551d0f32e443b4e858f3a203a741c45115a53a0636d8859197a273a73fc70d0eb139f668788329cf70d1c2034e79888e222271fc4db1c7d39de07b83829b4b36944144e75845e3042739c0ad0156204a738c7d710ed39be05680ab102139b63ea88769cd71e743964e6981ca0daa659ccb31415398e51e8c31943a279a5fac22f06ce31e460948ad877e054a310c0e51b5620e21e9c0ab015230c20a2c08d0112051431086c0828b20bc044808d0c421af430e8adb07a61a340a28e6306922bbc412868d0c6e2a3c529834b004239842ca8a17143222dc45689af134a2fd42f44e6395b60f0442286370ec6398a732c6e315cd39760338a530426092a0a2c3d31052022404686210d7a187c72e80ab01522a3c5298e650e321c6c0108e670c02368c0a4814501a9399e1e08dee9ccb2b6c34686371cc72b9c72fc6e315ad395e1df814a9b4b006c00e872097af26c45168a0a8dc7165427384bd0bd22f5c2de46218dc6397456d8c4b15de188431b8e57158e397c6d28e619cb620e26d2c08d01121b0c3328da49cbf02ac0548a19115a26945158e3701ca2b3c1da8d2d09162bdc208843b15e6224442c4e5d95b6312c57786210c6e023404486c11cae2b1c72d8839143222b44d28e3701ca34b45674e5b815602a41d28da29cb3217c2434e578152029c0a9814d074a395606b8e519c6e339667289a49a1f343c50d48b386d6250445989ab1c6d39362ca8ad709ce2ebe5d78e369c9708bc1b74e47845e31925ecc3cd159d18860848adb0b2a1a3431b80a9014e391c5678bd915de17b431089af01ae039445b8ac7142e39340aa4bd995b618dc3468e47159e04242ca8e4b158e03945ec4e4b8152029c0328a53022a0f1c08281549c8f391c7258e4515dd392e08485950bda26bc45b89a3142e16f47258345022a2b1c7268ad7097a2b9c1c082471596393e1d688389c9b0e9441c4e4b8152029c0448a8f1c9a046a723c10901ae1882722c82d196d18862ca8bd887a72b6c2ca868d0c6e02a4053806900ca186c34486831c8a1b8c31083d30212))) (q (q (ReplayFast.packedGroup 6 0x27d650389f49eff3dfc41b4f8583461a0a7c1c245052d3e0662f8e20927b287449e49f1945a27c27b4c1970909232e4158888917f3db43ee80871196289c45f8f690f4e1e940314f7f945628627bec1d108113dee2c786fc9763218c5d888649ef31edc3dc80769eef0acc2034f7583262162464c8c9010d3dce28a87929ee30b7c15f4d0389ce340a73fc4e71cfd3dbe27e84ff091e131a7b6c6531ed7107c42c4f6990ae215420f841d0ca2018a7b3c69b10f53d96070841f06d13d8e0c98368918b018c4e488c49ec31a7c7afc59d0bd13d7640a872c9eb718f45ae4f598dea204a2a7c80b0a9e20427abc4ad09e9395e3b48e569eab20ac4224f53839612227a8ccbd13613d3e0f984869e9b1c145b0489d913a00324bdc9c912f5227e031889f1265355e6ab84069e97018c26088c112f328544bc4f4981ae0da24bbca2712ed3d1e21588629e8b031c0cc81049e87086410b84069e8318f442a4a2b945a28ac42b4f3f85b6101a79dc5870f871f0c0434f318576101a797c68d10ed27a60e2819703ed26be1de8f3b073209544d7882d16ca20bc5b48f2f1e622d845a684e71066287c50389e90eba1d7c38687d516c61ecc79ec3310eca202a798c3bd1e760e6412a89af105a2d944178b691e5e1c145a684e71e621d7279dc9af02120ef44168b65105e2da47978adb14d60cc424484830342109c03b8b4d1e4a1a3434a869f16be2d742c781f50cc6180c37b4f3198e620ca681cf310eb126be1de89af1a062d9279cc41110ad26be1de8347073609946708aa715b626bc5b48889111615f40ea809a9e6f07544454f358e1a2d8a799c59d16b926be1de8f2f068e0e6c12a8ce1021220cc50f8a17140e28e44f489af169a139c3ae8f31902a17ba797c89116ce0cc4215848299470ef41a3842519453cb612a810907312f1e207840703362f1a795c425090135163e48d449b4b034c6d24f298b4e19ac4328d95074318ac175819b17ee01da1ccc3a110420e62792c4e71e4a20ca793c8371e4b2f042f84eef945e27443298eef10b13c8e33f867d00ed3c8633c867b00ed3c7e34986df0aba17a278ec83518e61d7278dc38106fa06940814f1988b6045c1ce4f1780661d3278ac54f0b2136763828d9c87a31da41e84f139416206a788c4bd169d3c3e11d874a988f01246234d019a0213ea688c0431a213c363f78f0b88d22222784c7ef08da2222782c02f0066176a77fcb3d16762cfc5edc59717b53bde1178ed7897a279a760c7630ea130263b48cc693bb12f44ee8c089d7f15344074e8f8856219263cc22f18f239d2745cabb0135129e3178631094e149a72fc19b0c6532ce273881b19661d62464ca25119127765078a0713ba1cb272bc82b198d31e663c83669c77128c2934bd78eb223bc3964a01805e069469749d990362f5c2f449a5805e00cc2ee493b944a2802456c0870226233c50188e48c0330ec33582c90cca18dc5778ae3115a18044d78a39142e20cc44a893b15ed180661d866b0592199431b8aef15c622b43008adb0b2a02a4053893b15ee225434a88330bda28640848a2d134a16fc06b8e5692772b9c3828aef1cb620e450c8a2d13b224ec72184a90e5e1e744318411087610ac5678ad3179b0cd41b349e78b7a320c39848ad95b6165405480a713ce2bdc7608ac7179a37544568e27821217ba5e6c9b1135e28b451c89a5142e16fc76b8838915b02a405388ac9743119c1d149e78b2a225434a8e2710650b261648ba11c86279a5d0cc3b059219ac56d8ed115ce1994571863715ee1a5472f49e798760b243358adb1da22b9c2ca863715ae12f45e68e3a859330ec57982c90cc22b8c77b8c3b059219845718af3028a18dc77f8ad713ce21043b18ae70b8e329457b86951d1d279e57989e715ee1a5474549e795e602b40558bfd10261e745d089e71d7d3bfe61d82c90cc22b8c0a286371dfe1d8c7828af71e0f20ac4214f058c6e051461d82c90cc22b8c77f876315e602b405588130f3a1ecc57587d719d6388277fcaf315ce1c1456b84e71dfe1d644f289e7145a28745158a3d1c422bdc5fe87e71e072bac780c79f10a93bfe3ea8bfd15ee1a541e08e8e9dfb09543ae42c995e6051405680a900ca01a431b8adb0d161bfc2fd8ac705922b5a4f1c41110b50b262ca84e713c62b9c05680ab0ec6204c408879d0f661f54575870d059228b44f287588593269451589f1141616f42df885b0efe206c25c84af04120b242e549e3815a02ac38284bd0b7a268c4d28a39145a278c4c0875909f61f540248acb0ed2204277dc347074537d65298a8f1be9269e50e89a69df30d1c41449db943a276a476ca1d11d93aa67548a3e9def224c77ace6715ed3bce3b18848930728744c14a1b9432286c5168a1d145628f442a88590f3a104440787d51806111c2434ef19b522152777c18d0db53bb61c18ace9dd7316c41447918f22103a774c3bd0915316e5298a8f18b53b9e1a5817a9dcb0cfc4144edb8f3a3b163ea87949c47294c5478df5105130ee0a280ad015201940348e2318761bfc3414e3d97d226d2614cc2913c530ee61d8aef1db619d45718adf1d8a38f44178af69d8b30ec5778edb0cea2b8c56f81451c7a35cc57b4e3d912a1a447718eca98773b6c711814518762bdc415888b108e210c44387f508e2218a61dcedb0cea) (ReplayFast.packedGroup 6 0x25bc5228c7513a6184c43d815f08923f427e6c8371432285c5108c7b1a0a25bc5228c7513a621ec43b844b08923f4419a8c4f1f9a2c6c58e8b1715922a5458c859d0bd218e430885ed12e215ac2de85bf092202c47e9c70b17493f465958b2f15322b3459686390b2e17a42df86db0c2617b42b5818b0166047c5d188d901d13f3641b8a1718ea21ec224844b10ee28844e98a45143225bc19a8fcd16c22ac45728b7716da16742f4863912e218442b586d7093a1de42968ba312e614327e6c837143234146278335142e31d443d8449089628844e98a45143e335411783670822105420984850906076c18d827504fa095401d809f073204247e68b5d1f9f16742f64fcd9f962dac2cb85ec9f971b6c685864b12253f261f186129f8f3f1c34a869f16d53f1e5bf868f16e93f1615687969f872dec31e8b709f830aec5e34fbf81fe3ef621c837e9f770eb4024827c9f732dfc31e8b749f6f072c0fb4fb59a8a01dc267874e9f670c4418a82209f630aec7bc87949f5f3de43c94fad813215dc3cd8a2705793eae037806b0d0e2692709c70d1c253ea65bc863d16dd3e8e7d18fa7971a1e7c5c34fa583a205ea7d1cb8d1f322e1a7d0c08d01121b027cfc10715cd3e76382879f0e593e6e50189c31f331c1c3964f1780623c5a789c0950d813886018802f07011afe38f834310511aee35f80970d753346049808f0d812b0e2d4871d10512afe0ea811a95770dfc1c28343049901460538050956f01440aa4ab38b4e1c5c26685230bba1e4c51386330f7a2e52553cb770c7a2db250eca1d154e2152557c5db034e175a555c3450b5620a2547c1450cd22a3a553c857082e2cbc31e8b2c95470b643ca4a8d80360d145464a9f8082010c1cc4a9b80e605ea54bc74f144b08445124a93845e3072547c61d0cda289c03b4a8d81ee292e1c0837f05ce0932523c1b1119128e62d385230a36187426985d6943b287442a4a2d86920d2c4fc4a278f260b7c3cd4a2585b6092a50ecb410c7a2cfa50ac22d1821284e4498e20804329ac0104a0f9506283a506ca731419282653f8a08940f2a1c5034a0394f6280a4fcca6713f1275652f89d49393295c4e449c394ee270a4dfca5b137d26ee53189ba937329bc4dc4a1188a2334204dca53013526de52989b6933f29444cf403f805a00fa01aca490069259e011896680a300b4028404f805a013a026c09f0099012e04f804a809b00dc026404b806e012a04dca4b0135006600c809a802f005c04d4015802a026a010caa70041283e55f8020941b2abc0104a0995760082503cac30041280e55b802093f32a8c01049d5953600824e4ca930041270e5598020937f2a5c01049bb953e00824dccaab004126de5478020933f2a34010409181220082047c08f0041010e0218020807f00fc0104035806a00824b3ca470041024e049802080830104010406392ce018a006c9670019021e4e48086914f272445349999392267a4c9c9c91325240e4e4890291cf272447348c39406230a454ca031151229650188a49323280c4c848a1942a22824a4ca151291243e50a890e91c7285447148db942a236a4cbca2713f1263651389c292e7289c4c64923944e248a46cca2711b1257e512895e9243289449048df944a237a496ca1d1259241e50e890692e328b47894909945a2422468ca2d11a125be51689ba92a328b44a8492b947224aa2b7ca390add23ee51c88fa918f28e44634969947226e2467c969119d070e4b481c292af25a44ab48f192d223c2482c9d51209030e4ea80c292db27544df496b93aa26da2a0ca070a81127e503849e860b281c18248d5940e2352106ca070419206e509881a925f284440d492d941a206a495ca091035242e507881a8adf26642b74541932e150224fc971093d24264b6849e920f25bc24f490592e6127a47dc96b093d0c16497830485af24b416b48d592560b5a106c90904192346483820c919f242c10648c7920a08320e1c8fb0385030e46a80c2810f234404348c3919e021a031c8c700c5230646080629153230c031400d91520032453c8a700192296452800c914322840064c058e3e30127cbc70713b930360198c0c97af1c145eb4f95906e2dea5d8c0a9176136960688da48c430eac3104d998b5e366244cc02911313c763828f1c87170d241c54cf78e1a33da663c767198d3c661df8f18863f028c18f41e1814207820f1c0a103c503ae01380ea81db009c0764233805208ca11ac0290469044e01c811284bf00ec12f44c38056130a260c02b0981131e01584c6898b00ac262404d804a0132025c0250095162605285888b0f02942c340e9804e03a278ac3cd186936160568f149b0700cc6c244ed8066360a022c04509d913be02284ee89ab00cc26a4051807e01422c8c0ad0b2104060178100820700bc0814105805e0412027c03f009d07de05481f68237010408d44d180661342129c03104a509a6021826889af00cc26b44d38066134a26cc03309b109460188250849b00c4126424f8062093a125c031049527a605489e89e8b00bc7a24e3b8a8a38ea6cbc0331b2d2266382870f0e22003411a8899144a24324d7c451135d3e4e290862a9f2307d43804c378dfa1bdc0fa8602941728b45058c369f1f1ed44314f8d8a421e4a7c5c57d0ae620427c4c80b0aea204a7c3cc5f1a35)) (q (ReplayFast.packedGroup 6 0x130c006897c9a3f126c2df85bd01be13c429a8ffc91673f1c68f88b31fc621ec51e8a3b1482269c4d98cf513a63bfc7f490050b3a17a42f68ff9162e3f545b24ff992de30bc31c85bf0c2216f436b86db031602c424b852f014a3fe2802cb831faa2c727fcc03d1ff21c145889003866a25c27f4cb1916e23f567ea88369dff2c6c5bd8fd51f29347e7e38b41167a2d2c5308a9d16862c9c59f863910f6347c2cb8a3d18f625bc4d98e411c6e184c25b80e701be3bfa459cfc71fd22da45b08b5d165621ec2ce88b2a0033fc451e4fe99f8e3fa27f5c3d9108d3fa62ca8fe916ea2db45378adf165a2dcc43d8335147a269c496870716de2a7c31b8f110b793fa62ca8fe914ea2ac45bb8b31170e18e419a887b147a28ec52089a7136624b44b789d30b7a38dc2f4849b0c221b5c29784f101be3ff27f4c5951fd22ce45888b2f14ba2a64566887b0c7228f451d8a41134e26cc4b789d30b7a38dc2f485ed0c221b6c25f84b7031602c47fc4fe990623fa443d8b7f1fd62c927f4c59511673fa451d4125916604947ffc82b11153fee4b489ef1b361dfa092cfc7024a2d0459e8b4b14c22a745688b43164e2cfc31c85971a3e31ec4b785bd1c6e184c30884b701ce037c77f896b148a29044e6887b10ee1b6c0d9856706063f667ec81629dff17b438281b712e2058c19b88a111ed347e59e8b41167e165c31c8ad1153a26c44e78a3b0bd217b436b86db10f621dc2ae81b10606230c47c81830c2626f44d38efe830706c405c818302c517ae0ae815f1362273c36b86db03b614b42ad81e11a3e23f447f85eb090a12244c588c9177e125c208831b0a1a0a843d188d4915f0f1c42241259f8e049459c8b2b16222cbc5988a5d15322b3459686390b2e22bc63d896f0b7a184c30884bf096e057c0ae81611ff217a44b58a4110f621dc22483eb0ace2e8c4b8870b11393fe667f85630e0a25c419d88a1131e23042868ff58f462852457cb2b1fea2cba092c3351f8e04945b08b6716ba16747e888ae953f2184432843f0f8122be5ae859d14d62b6c54f4125866a3f1c4578a75163a2ac45728b77170e2db431c859d024a31ec4b789710b7a38dc3098611092a039406f815f0a5e3fec7fc8ffd898625d43888bbc9ff725ac5228a41139a21ec2248fdc9ff317a42f6856309e21b5c4e68c7510f63fde22488ac9f0b238c46641258b3a18e45728ab1122e26c44e78a3b0bda1b6c43d810903b606c42248fdd078212241d3812507320c6c12a827a915f0cd47e388af0b2e3e147e88b1b1feb18e42cb89b1139e17b436d810903b620b41e0848907320e741848ff3869209a27f7c97114753e162cb8fc710623fac5be8a7315c63fa454fc9b10bd217b426d8109105a0f041ce8825104e0d241a58a9f1fde32444328f8509093fbe5fb84ab0aa615444304feb8b2e0cd431c8feb1362273c2f686d70db6261c0d88fef074e347c30989bd1fe31c144964d1f836205740b081e11a3e044a7f7c705014a08bc2cb8335125a24bc40d89bd1912250c30986111c6e2f340ae852d01ca104c7f6c1e1115224027f5c5971fd126460f0850d132224027f4c3351fa122be7e38b1916e608bc2ca8b4f097a22bc7f3c9b11b6122be67f8c7b0e6a22bc2de4fe5866a31ec682897106d62f34384870b01ce037c2098bbd1ba23f863258fdb897e16f27ebc8a1131d3f46382897091673a944594fcd8d1e2cb27e4cb5f0d1e2d72459cfc71fc63f345b28a7d16f62c8455c8b8316e22d1c5c78b350c72165c19a8fe1168e0cd431c822f15da2ae45778a7f14fa3f241d283bf161603944594fcd9fc63f1c7e68b41167a2a745688b27167e18e42cb88331d9a286450b8a2118f625bc5228c7513a638dc30986110bda21ec36b80e701be3f6a7e6cfe31f8e3f341d283bf106e286450b8a2118f634144b78a4518ea274c43d8877089611247e88335189e3f9458d8b1d162e2b2454a8b190b3a3f5a7f2c8771a0a31ec7f28b6115b22a945ae8b01045e16742f4836b12e215ac06c8fd38e123f4a7f2cfe501ca0dac1178b7716da18e471b4fe595222b145828fdd16053f8e7e38b91170e2dfc5428ac115ea2c945a58b6916ea2ce4117859d106618e41d4833514323b5463d8d0512de25c425f84b70b7e0d9c309870b016606142098bb69f9b3f345b28a7d14fe2bbc5bd8b2115722bb45c18b71168e2e3c59a86390b2e0cd47e48fe1947a28ec52089a7125a25bc4e985bf0e121c2c30986db016606140728bbd02be3f7e47e81e09f930cd42cb8639045e21ec43b844b08923f241d38fdd13a2273c4d389b3125a25bc2df85e90e121c2c30980b30ad62e927eec5970c721b5c36d8d07118624040f081830316184c2df89a713793f2643d8fdd13a2273c49e896f1f922f327eec87b0892112c19a86d70db6341c0ed8ba3090a25cc2088c91179a14ac49c89691256184438487070a193f367e68b41167a2a745688b3f0c72165c4198ecd1432285c5108c7b12de291463a89d30b7e184c30885ed10f61b5c36d818b01663f6e0db81630ab60c0c7ecc8f517453f367e68fd516362c7458b8b1116320cd42ce8d19152a2964564887b089611244198fd78c7228645108c7b12de25c44e985bf0c261844384870b0dae02cc2ad8ba49fab0ea45958b2f165a18e42cb88331d9a286450b8a2118f6) (q (ReplayFast.packedGroup 6 0x407458f5063a0a225c4830c5a51141417e3988ba30a7a2efa82ec79d10c5416e67f822f0e0a39d4398853d201641663d8806313fd234615188d0a0af112c43d502b845e1c1c1d488351432285c67f8d0518ea1cbc8158bcca0ab0cbc407505389e21b5a825c8371432412c50f50518e26413e2d18970a09b0784370504b97d20cd438689710b4a168c824875b0fb6233445082a3044a0832824c25b04b22e92823c7d71cb141163e888629fd3161436b4fdd895a1d343a482e90495361e209822b06cd261e3dd89871e4621824c3c7d10e2e218c17382dd0e9e1e543cc84cd0af2361a182c98b1ba104967e381250e460c144c38b6716e62df459b8abd15e22a045918b930b2a18e419a8fe310f6112c2249033171e0ea441b8a19144231ec4e985bf01ca3f727f1c595147a29044d389b31fc624b24c3c7231f8e40cc4c38b9116fe2a145608b2516d22dd47f48b38930f3f1c819898695bf165480e4987930e2cbc59a8b2d15be3b3459987d5208d261e19a90490b3a261c8228b7aa0932d745b88595208b20cc50c8a1712e2291463a8fd58bd21d4c43b4987866a1c8c2ce898710f621dc22584490faa40748239045156a2ba48248b88930f167451e8a41134e26cc67a892d13a617a42f68833007a261c5b286391fa941264198639144218844e98fdca08f1c5c3dd879310c2218c5fb903ea08b2d745b190438b3a4072820c7170f76218443187490aa240fe0d48682a07b30f443b503b81ca40e631c85be860b04948198304a06f1d8c3a5503587b2212a819c76318ad40c61e0884aa03b1c343eb8971147621da182cfc7060a2dcc59b8b8f16462e4c2ce8335075220dc50c8a1712e231d480e4305860a297c5678cc495bf1f5c7664305860a2bdc5438cc4860b3f1c56f830514b62b2c459870d163d0c167e38adf060a28f467a9023205940be4908bbd0e260a9a816caef14fe3312182c305203b0ea443b8815106e285c52287530bd12b7e19a8adf16422c642ce900792e236da56fc335200e25c42ce8a6f15be2dc41d48837142e31d443b88b30fae2dba803ca191476408c182c8770fae4032092cfc70d760f740928305170a2cc45c38b6d066a16748038a3d125a29dc57388b3201f1c345c0500794ee2b9c43b88b320031f5c5c043058d760f7409285b31f8e0c148008b7316fa2cdc5c78a8116462e4c2ce9023045e403a800cfc720022ce45978a5d15322b3459a8b2d0b3a40744198ecd1432285c4b78971148a31d419d833d0bd217b443d856b037a11241f588cd0c32125c45050019f8e0cd48008705200e2dd45368aa915ba29bc58c8adf16e208bc1d490231432285c4598cff1a0a31d45b7872f06ce40ae43d88770fba1e843d184152053112c813c4491225401e19a859d1256285c8038b9120462c92803c3350b3a24ac50b900710662c82812c8250739401e19a859d1256285c2d9822f204629f419a859d12e228ec43d892f12da25ac4958939139a401c4ec5023875220da807ca19142e2884682896f148a31d44e985e90bda403c43d500d94fe2bbc4598b88a00f403c2f65001866a29cc5718b1b16d62dec2ce83a9106e22cc50c8b790c771c1c4b843059f8e0c145ba8a6f16322b7c5968b7311662dbc7388a3d13b6246449e863a9fd703ac45288dc8c771c1c1178add14da20b480b8b03169e0e9c024872f179a09e413e87a10f46105417985eb913e0c7a18ec82d1fd50c162ce90070bd6111c1828b3717260cd48004305888e16748068b391622346c80e8a3d147628fc52089b3125a25bc4e985e90bda0ccc19d833d063a184436b86130a5a0574182431d8c7e18ec182c82d02122b3454c8acf14ba297c45983c1202e2ccc1cf8afb04aa043c59484df09c6228446688c1063a1f7c1508304a01b111c2ce8831066a1c14495892f12e2242c4ec89d7139a25ac4b68a3b007a402c2f6887b130e2a1c57b8b25045e403481186371e46184436d86131b360b1428384970a0a06c40ae8161177e23044508ba304ae0832811c8610f3a39d2810c82d202d17ae2ce85eb16722cdc80e8acf14be20b41e088b3166639c451e89b3125a17b480fc33302120e7280ecacf14be1c1c4598b329c7305845db45eb8bd62c8c5658a5b198917ae19a859d0bd638e480e8b932003400468d501d866a16744188705125624bc4b8892d13b227344b5896d1476254c01e900b0db617b443d81db130e40346cd83ed0822406e1e084849c730cd42ce8705125625c44eb8a3b10f638e280cc89d11c2044a80bc5f91fd517ae11783350b3a20c42d98705125624bc4b8890b13b2275c4e6893912d625b451d803d0bda261c80785eb1c7338e45c945eba01608bc19a859d0c26184436d83e306da2f3408f83a50bd538e61178e38a02b236c460500f837a402c01e844910ee15ac46188c911ba240480a86130db605748075015866a18fc31d8dd108260db45e680b1074e03aa809c917139e09f436f90118636076c244500f87c607841d38bcca01b2a1c57b88b31719402e05280a10dbd40263da8860a00f2df45398ae3165e0cd44598b790e0e40165ea89d891672a7c33f867d0f8232444314125824a111c22e88b29ffb2ddc3478b6c9ff32b7c00c8015002e26e27f4c3a9066a165431c88371432285c5108c7b12e229147f1c9d30bd23f5668f86d69dff) (ReplayFast.packedGroup 6 0x3f92858c59b01be420a259c599096616f2856c4ad0e9d40be47e88ff119241dc760cd070dad13c67608695066a397c278902f05923ab4430887b0f3a42c451e8ad7045e276c859502f866a397c278902f215a42c485b89d7148a16542f490bb8ea624aa857c0df0b8142b64318861087a18dc5e48a6718ae1b8c856502f844608bc1b190b110c621842ca843d0c6e2f2471b803314ee268c3a78703125513c634a83a7074a21dc51e8a41127a26cc4e9902f10ca1044278836d01ae42bc05380a9158e42d40a550af8b2a17a46bf90a789ce299a278c3a7005208bc112822b06c626cc4d3900b1c6e16542f4864f0c9641dc49685ed0b8200f424d8dd100c623fc5de897d0222130c0f084f10dbd40be43b8a3d1366269c4ed902f0c6e429c85b859519be42ba85bc79d182140be4318861087a18dc1648bc900462924533869510ee28f47f189a7097a3902760ce5f205e3b0434a90b6a17340cc53b50b79cbe42dc85890b905923ab4432887b082228f449e8bcca173397c85b879d066a42e4432841118f142e672f90b7217221ec223863710be16541e084850906076c17286db1792273c0118a4914a241e285cc79d21520cd451e8a3b1482276c49e89d3189a1cbc40a870720163f9452487c1156942de4318861082218dc5e6893f1272250466a8a4518ea274c43d844707821b6c0ed8489063609d412a8399216b042483f50b3897a1cd2760c223045e3b04858d0a51dc635fa857c5e9007a3f8a817c695205d42b63b18a76a15712f42e250a98ce235ea817ce5f066a21dc51e8a3b13b624f46268d87215201e403f902f179a104443288630c6e1e747f1872f102a3f92817c44b10ee020c03f8079147a24f46c38f29066a313452089d314762544111822f044a3b04853886508220da41f783ed01be06bc36d864b0b6e3744817892ca14f08bc16490a69d8321841648ec0a153397c43b8a3d127a3ca419a8c4d21523ab48568bcd06d6104443288630c6e19c485550ad844608bc76090a7a15a219421f90a6a15b19c48534ec190c6218421e8bc900663b0453b50a98c0e397c43b8a3d1476254449e8f29066a31348568411179a0da41f7822f044a037c0b288f7087a10fc8548a8b05922b9c450886121461eec57550a9a15e08941178223147a24f419a8c4d0066292453b88a10b3224b485487030e9d42be6978bc910c142b672f8877147a24f47948335189a21944318637059219c4854836b215703943ce8a4113a628f44ed90a70e6a12fc8058fed0db542a611790a79a5e42963e28a76a1471664389892ca1431c7c1588794a0ff16542f64f29866a105407383689cbf296c794465f824a397c83f865f1725427e0e58486a12f006400a80428cbf1a5432f502b86d206141f7412b825609ea3a3c77f0a661e0a32fcb23171e40ac5c28b6716460ea441b8a1718ea21ec224844b10ee286468290751442274c50f898512a2181c5788abd066a1d1c32f836706d2089484b87d7213642766a58ba2a13723d449182a707e642660598164a12f21ec224844b10ee2bc455e8193030a062c3eb83f30dba0a9c68389231745197e43d84490896105432f47478faa169c5798a8304460dac06b87d717161c5c512879b0f2a146c3df874700ee19b42ee465f90ee352c5408af1157a181c5d188c9177e23f43eb8b8b0e2e197c849c7b30e9d423638b87bf0e9d197e256865f16b207842c2905b809213fa815cb8f075220dc50c8d0520ea28844e98a8115e22af484a902b082a416a83fd08d20fd424638387a10efd417e11787051cea1f8c82f508d8b4e19ac4d2908d21260ea48485093a11a19ac432841110c2424c84a87c50b4e19ac4d28ae71afd42561178c9d1799424e2d3866b134a42465778d7ea11f08bc39a5087887e32445fb85530c66421c2ee508d8cd6169c4d28f29959635fa72fc1250c0e397c5c986951e52422e8198b849e532d9c5918f29074e404e8108b0c9e532c8c5b3822f066a3ca468d8447105a0f0480b8b0d16b20124809836b127e250466a8cf904f23cb4099501396ce20b480b8b0d07822d640248d1b0896111c1178a8115e22af407080d9211610445e6893f1a0a33544c2901304f2383c6839048a117121424181db063609f448b891d1a0a274c5e684130cbd3ca65918b67045e0cd451e8a41123224f44e98bcd06d6104420a84130cbe035c5918af303b63ca458685f907b22ada32fca8115e21b6c36f853700c6271c32f4f2983b604ac1e0848b063609f272fc3dd1e522bdc72f8b689e533ca483f4cf185fa33c21d0c86510c20e84317507f94d62b6c6bf4f29866a0f7483f8e5f8cd6219443082eb0b4e26947948e5f0f761f3c03b819b034a18cc2ee90898aee38ea83fc66b10ca10447d08d951d5a055c68d907f07dd397e335886510c20bac2d389a51e52397c0d2807717ee18cc843c0c71f49397e17585a70cd626942ee855309a601dc2518e5ea10b266c2c350839b5620da813c597106e286450b8c7b12de31d42de86130c2221ec43b815f0a5e159c81350818c823f6a83fc957148541f68198b76a0f712b42e05079845e3f9283bc64f0c962efa83ac3a91b0f0cd46c3507386d641c640a85b90e6141be112822b1bed41b6382892aa0d7025413450698b32166c5de50678c963fa2820c763208141963b18b06a03b))))) (q (q (q (ReplayFast.packedGroup 6 0x253c1f783ed04161dec153805d04560594876c0df06d9435e51e8a3b127a32f44a88f291b0e37bc1f7865521ae23cc6e84fcb866a105c46188c911f23f2c6f788570caa195c6e88c539b0e0b2c62989389f970cd45178a29127a253c86b83ee9f2b2c6c19a841716f60ea484a8b771f2a286450b8cbd12a231d442b83ed10f21e743b882990faa3f2c3ca8b78a1d719346f790e99452439e63a8d1aa1c3039c1b650d7866a3ca41b480df02c93fde2cd80df0b7d3fc6092844b0892435c7fb8b1b21c20e9c7f850e597d2242a7f8c59515c229c45568335082e40cc5bb822f1fe2195432b90e5145e24f44d9892d06da1c2c38480df113a23845d181130d4e17b2872cae114e22ab442b87ab1ba223245a890e389c62fea7f8c3351bde3fc45174bf58e0a2fd2870cb1b15c229c4556841720662ddc54989391286291463a8a351bde215c32a86570f563744464859519cf1a9c67350df8ad617a25fdc6a717f6352a7fbc4490896105c3268def145e28a451989a7127a26cc63a89d31fee437c54a8ac910623b0446489451b7e0eca86fca9514b22b24224844b066a2f34794836901be31d486f82290462421a86ec7a9176d3fde86e83a70c9a37bc51789a7082e330c5148c751466274c7608a2f136624f44d3833521be08bc1b680df0d2a16542f6900b00723fda86fc6950b2a17b436b85e9125600e468f50dd8c9a37bc51989d3145231d451789b3127a269c224844b066a105c6268bcd1e52361c1b4822501be1a542ca85ed201600e484350d7a1ae2c6c59090db8c9a39946f750d78892112c30390d7155a29c45708b7b075220dc86cc3a9066a105c50c8a17197a34144a88def10ae41d45e68f2906d214fc11280df0b6e374446088a1125623cc490871302ca0a9c1f950d78892112c223884d07ba19346f78a29146631d44e990bb074a0ea41d38ab915da435634a90bd8db621dc36b81db0ac2121424488c905c623f4222818103c142ee3268def1466274c5148c75145e33d449e89a70892112c19a8417179a3ca46c38c4d06d2089406f883715722bb4843c2071d831a647604207919242f45d14125824a081c85d43a18cd6218443285a7210e0e82865c86510c61f445e440dd91922e8c83b9079210616f425f84b71ba2037444e50c98e0a304a85dd0bb166d43064648ba320ee430483c9082a183038c06d90bd9ba212cc44e50bb959e297c6bf50b785960fca808c70b0e122272278c69520fd081e092820709e22df27e5c7171cbf1f5c5bc48af905a22ba32fc53b0b8113c65718a731afd081e092865f09e22c8c5c98207161a397c5c78fcb202141e62cc859b113940460728335074e397c5c7907906d2250467c893918ea24fc66a8d1b088e0f041d38b59009235dc808827ca0f33f2c83c50a98e2e1d2a83cc3a701ca0cd41b5894119f224e463a893f19aa104468d84470782120c242831b03b609d479681309cbf03941d38a8115e22af419a86071b8a286450b8d0518ea3ca46c3836b044a432a139c2170579081e591820707522e3c139811d15e22af419a8e5f18ae1a542ca8b590ec62e14117836d01be3f444d88a3b0bd217b42718d1b1fef112c7fb42739646081c1d48b8f06c20cd462b859516b21d8c5c284bd0b8241b44d142078c0e2c8c1038b8f04e63f2e117908a84e7397c1398bcc9cbf24e463a8a45066a1a542ca85e9217621da139c6071646081c5c7841115022bc455e86950b2a09cc43d8a3b20f2422a139c59507b22a045788abd088e120c242831b1896315c0a0876307322e1412a9079122e09d2103c8371432341408e8a8115e22af472f8bcd15022bc441b8a191a0a361c55e811d1cbe4354224844b142e31d451089d31e523f2c34c8ba320ee23246e888b9216e0efc2238a1f19aa31ec19a84110b2a25c42418207063609cc2de84b90099397e41b8a191a0a361c7948a2113a6285c63a8225218242f4225844910ea3f2a278c65f09e204926bcd0a90f8235e2278c4f11cbd431e1b5870719a5430e4d58e369fcb24ac4eb872e9cbf2bdc5438d7e89e3397c7f284f107524342817c4bd0b813f9627883350c0e397c86190d1106e286450f8a171442341466a8c7513a631347948d8706d603947f290c72192435422584491f961a644648ba3117223f44988dd120ee07843708585009a0c7c13e4fcba05e07847e550d5866a20dc50c8d0506d6039406f8d871e52313451089d3142e31d450f8cd512a221e443d869b0d32433485b88c9174622e447e89311ba223d483b81e102ca1b841fa85850406013418f82729fcb0cd46828c4d21a63f9401b803b04f1434e04f80a304f943465778a7f1afd433e25e85bd102a304a866c2f7060209d2861c607005208bc112822b218620dc50c8a171a0a31d479490c72192432e85e90c110ea112c2248d4b216f20dc50c8c7b216d43265248a8b1afa2ac2860c837142e31d443d86990d3621e450c8d051e52254463d822500520cd4860822b005241dc3f18ba2a18f294404e8d7d15c9430685890c10b3216f4862c49512e1430645288a111f223340b290c0a18729fc5778d7d1705430617e83f4a17f20dc50c8c7b2106171483484bf1ba142f641b8a191a0a3ca450b8c7518f621dc43c869b0d32112485bc8c9119a2e8c6e89077096642c44504fe59a0a33fc19a822f20e6) (ReplayFast.packedGroup 6 0x194488889cf139a254463a8ab310ed44461d383a915da2ae453e910f96ae3fc446c8bbf221208ac1b64ff191fe2e8c0f085830dbd2ace1ee841710ae1e746f786510c6e3db45b28955136624f4585869515da2ae453e844908960cd43ea88bf17123c9c5c18ab30e2e1e543c980510532289429083f30e9e055c2e98d950d8207540f4814a9e4f08bc3d5836d177e22a45d188dd0ad603ac05885f095672d942d38aef14fe2e0c8868717156603ec07885d70f2a282426782b100ed255658586950b4e2bb455c8aef14fa112422584470c0e0cd420b83dd12a628bc51e8eef1a3e37bc42b88771fe218dc328879d0faa22fc5df8b8905961eac1f98b8302ae059438b8ab31b2a18cc05787950aee282410b82b70732045c00b47559e4e111c3aa80a1013e028c56c83c1105a405c5628695201627444768919026a3cb413d4755888e181c3aa88ed123225542818039006e00ec09a83c103b6122418d827a8a07105c19a893d06d203647b28bcd044a361c62684490896443c5188a29146627d44a78c7513a6140c43b911721de37441f989212222232288bc8770892112c19a84170ca23b045d187d72135140e224844b066a105c34c8875119a2e8c4508bbf2136140c3d287130ef9443e20b8335127a0da406c8f651526361c5e68c4d0892112c6f788570ca243bc6e888c521f223244fe8699221e0fcc4ab8a4310ee22fc3d7510f927a31347b286511ba2248411290f51a13167c4964955927a105c19a83690c0e255451989d32226443c4aa8a3313a628a463a894f127a361c19a8c4d0892112c6848fed8d323b0468386511fda1b7a684c417127a2f34112833506d2361c4618ba311ba426c07580b70e1a24b24aac417127a2f34112833506d2361c6268449089637bc7b688570ca243bc6e88bbf1152248447f88dd03c203ac00180b7119224b434c90f507e625544ab89d31486342287ac775054d1d563038953145e28f46f7910b127e24e44a08cd5148a33e487a8755007a00e401b81350d9217c23aac0250d2a1d52012c027004a0164099475590ee181c6a58754a22b146c2c847558892112c4618ba311f21d5287ad0f522272a948108a90a1eb181c885893f19aa24e45178def0ca2105c42b8f6d147a254c224844b1fe21a5468f887721ea1d548108a548eab37bc328841710ae3db42258335177e08ac16582cf07e60594060892b0eaa09d287ac60714d243d2885ca2f1bde194420b88571eda28f44a9844908960cd46268bcd1b0e43bc1128dd107e62484153877114253c9e7938a2f19ea442c41b8aeca2173c9c517893d1466274c5148c75129e33d44d98983221544463ee82a6a217105c19a83692216443e329818b0d2a1b6a885c837082e2f34112833506d2361c303910f0c6e1944885510f957211242258335082e3b045d1909b220b1a547384f279bde3db431b8651220a3c9c49e8983136633d4885510d96ca169c2ec510ba20a0cd46268d871152237420b836901ae2efc224844b106e2d9455c85a717461a642ee84ad16ae160c88480d9009243e426e84f6a21303ac883c0b7016217b2882c335082e2bb456c85a72207027c05288371432287c682898506d2035c2ee84ad21ff13fc56a4f27866a3c9c87f8027004a01646269101928233e409950ff9e4e28f44a98def0ca2105c42b8f6d0892112c303833521fe00e40028037157220dc50c8a211a0a33e46c390ef026a23141f986c9125221dc3b882a6a1ff3c9c20b88571bde19447b6860721f624fc4a18cd5144620dc34a90ff04560b3c13e804916ad43fe51e8449089642765df909ca1f728f44a98def0ca23db4224844b066a105c5e68d8721de08945df88c507e62e8c4948699054e22fc43b4f27866a1a5479390fb14fa43f664e8c4c9e4f00f401c8f27157143ee6f78651082e215c7b6860721e943e65e68d8721ef08945db50f58d2a254c224844b066a3fc468f8bbf1b0e0b2c49c83f3148a0594879c5a1017217b2878c4cd0bad43be19a8d8706d222a405990eb91f205927a4cd051e92176268fca3d13a223fc68f8ba2a1af327483a4ff1947a274447c88f3118623f434c8d1f9a0e078436f429b8c0e0cd4092841705362dfc5428ac115ea2c943268def145e28a451989a71366253c4e9877b074e16547208e371fee24b424a80e71a3e0fbc1f6820b114223dc0b28697035e1b6a68fcd1f1f2b07040d986da9a3f38dc0738e41092a3fdc2ca83351f2a0bec1f9816511ee23cc47188a111fa044c38581e10bde347c3704f95889e2594481808703c23c7a3bdc64d1bde28bc49e89a715ea2b045428335082e2f347948d8706d2089406f85951c8224b424a8bbd1ba212e45ad429b866a049420b8ff121d629c4570829b0106165435490ef10f50a6e7ca8b1b15c62b845388607066a105c3bd82ef21ae0e9c582882d0b2a1f8c43c8a3d147624b465e89510e0637bc42b83ef07da195432b879d0eea0a6414d88a916f22eec47c879502ca1e640578579141a0d2478c8016a1af2b845388335082e1f8c86b88788ef73e5458d8ae114e2181c19a84170b2a1dec877ca3d147624b465e89511bde215c1f686550cae1dd410582cb118a24a4153477b955a29c4570841710f233cc4618087119223e4494877b1bde215c32a86571ba21eac83e477b866a28bc514893d125a)) (q (ReplayFast.packedGroup 6 0x1dde27384fc84272da459285a709322e4430384171bde3db442b86510f3a1ddc49f894119aa261467c9137058a1e9c3d58b8d170e1c5c3b1874b0496084c89cc82d105144de5b48af515822a145df9021161e2d6c024912f226644d617f82f504f544ce5d191318b06138c27e512f837a06cc09a512d83821a4c5d147778c6e2bd45608a85066a2f346c38369044a231406b89290bb217742fc84ad161e2d6c06c804921f2167c26f877722520fcc895c953130626cc27b86c70bd144a60dc90ee8eef0bec15390f50eee241449744999b52105c6f78f6d10ae18dc3288c9d082e2da419a8da712a62bd45608a85179a361c1b482251182231406b88db12521774256883716b6286450f8985224603ac87c804909f6126c24c8970a24702cc05b83f312e20bec87a47558536181c092875516362d7c89183a9074e2dec893d0211609448e5af8ae114e2448c5bd882d18ae405c5828b510092344c517893d15261d8c5bb4d13866a105c6f788570a7e3104892818f03263d946898136a24b196445489c4988308ac6c382cf188209f2891cda9082e2b8453883351bde215c88c91218326447e64e8368a23314fc32c89c700c6361c493c9431446306a3aac29b0c0e0cd409284170eaa249c5648a590d2a21ec51e8a3b136632f44a88def1eda215c1f783ed0ca20b2c45488f9162a43cc0b281b72239255600b89be924f0cd420b8955124e0ea41d3869510f628f451d8a41127a26cc4a889d307de0fb465e8607066a105c6f78f6d10ae1944165911f2226312c2fc900b14aa446288fc60714fa2ae45769118a0cb005c50449278c0e0cd420b902b18a628bc514893d129e31d45e68d8706d20fbc1f6887910f6089405982fd0d36059447c89270fae0a9a629d02b066a105c6f788570ca2314c34a887b147a28ec52088ed127a25444e98c4d06d20fbc059900b177e4194460502b866a105c8155065a1de267446d8085036e06bc07586df026a01242c349558c0e0cd420b8a6915b22a944aa9065074e1a5468d8a3d147624f44d98cbd12a237bc7b6885707de194488791199ba222a446088f311ba43cc075816506da06dc11285f10bda1264450502b9eda28bc514893d129e40aa832caa515b229a43038335082e419488d911910f628f451d88ed127a32f44a88def07de194487781b7035e04d40248b4ca2373db46958f64a2331a6434d8335082e44645178a29127a253c63a836907de0fb443c80d919e1446634c869b066a105c6f788570ca2314c5df88c5174627f488c8879147a28ec49e895121de0fba88cc335082e1f7c17e83ed0f5e254c49e8a9298a70cd4629506595b229a419a84170d2a346c51e8a3b127a26cc65e8d8706d237bc7b691070ca23c7e80a80ea92ab2b64534860716ca0ea441b8335082e286450b8cbd1a0a254463a8def1eda0fbc43d86510d3643ba3aac29b0c0e049422584490eaa2c5c4aa8b21105a315c80b8af9162a1a5488c8f1f0ca63db40ef8a3313a61b6a78fca951592446c5d1869514b20cd420b9065145e28cc49e89b313a63fa45df911f06da08c478f511f8246447627385f09fd319447f4511b8d2a138c2c187e110ee28f44c189b309fa04a42f851198d2a2a545648335082e44644618087174623e4488892922363d9449e8eeea23729645648335082e41945178a2913b624f44a78bcd06d203640b283f303fa0b1c11a82a7177e12ec7ce506594b22b2420b8def10ae19448328bbea2331a5427185830fc221dc51e893d130626cc1b484fd024217c2832c7ab1e3f1d8c58e49558c0e25541d283ab0892112c7328b170d2a2a5452c8ac9066a105c6f78f6d10ae194488c8877147a290449e89b313a63c7c46c8bbf05a6419278fc8e111fe2e8c0f08f1ea2331e747b68af90d2a2a5452d8a5915962b243ea88bf163e347c5df82c50f562c7438b87930a3601dc0f780fb00a22c5488bcebb1e49347e4708d1f174626cc2b591098be217a405e811292ab2a5452c8ac90892112c19a841712aa20dc50c8a17197a34144a88c751bde3db442b8bcd06d2194416980d90d2a22a46e888c510ee23e449089fd117e05943d783f304520a9a4aaca9514b22b2420b88371432285c5108cbd1a0a31d44e98def1eda215c5e6865105a63fb23aac29b024a1d544aa9117074e0e947934ff181ae0db2793d1130892112c2238335082e21341ee882d189621142fc8ac514aa2bfc34a8f27145e28a4519893d136631d44e990bd0ca2194c7f68ff104562364832d10906d93c9e34a8a55158a11242258335082e37bc7b688570ca241945df8d1f127a26cc7938d171fe13c9e46289fd0d2a22fc79387aea0cb1eac83251178eaa0e9c1d2869515b229a488984490896111c19a8417109a0f7488b8a2f145228cc49e89b318ea274c43b90bd0ca2194c7f6822b06da441c07588d711be2324089856b0be13fb65df8fed1745445e34a8ad914d2444c224844b082e37bc7b688570ca2443c5df88e111fe347c5d181e11366352c52089d31e3f1b7c78f855d0b42044c2f8510f8f562ace8198b6092ab04941ee829b0eaa0ea45b283a70d2a2bb455c8a7d074a11242258447066a105c4268955127a26cc5598a29146631d44e990bd0ca2194c887511181ae1762559c3a507520e9c5b28955136624f434a844908960cd420b8def1eda) (q (ReplayFast.packedGroup 6 0x314c0d78061045a433c2c34c538c9a1b6c0ef8a99159a3b045d18a5d177e3fa45944991845a1eac608477b87822b3454c90d48ef30f04224844b088e19345668a9914ba216442a84110832106c24281db0c122efc5d186990db6273463a8d4a8c131ea40d7d033166104ae597864d159a2a6452e88371432287c50b8a2118f632f45f48c7513a6216442a8ec10832106c0d7887910f61a6c30487e3106e28844e98a1f19aa286463d864d174623248608bbf1262001c00585390a7a0c7c37085c5209204aa304c837142e31d450c8c7b143e2fa451089d30c9a32f442a8ec110b2106420d81af10f61a6c43c8acd15322974259c7e3093b3b044648fed11fa14e48264213a19e12f43d482271bee16f20d7c64d159a2a6452e844b08922e8c5df84b30a7214f436b85bd10ea20542cd90490eb5049e09281af024e2c9424e8b6904262c947dc8def145e33d449e8a93170e20dc8198b90893b3ee46f78a3313a628a44b48a2f134e2dd45608a8516fe0cd43bd8597074e24b47e386110c2605740b0815f093a1b6c36b81e10ab623f44c887151779049e0d783dd024a21340c5860916362b2454a8b190c7a1a448438def088e112c2248a2f145228cc4d389b318ea274c3bc8b1718a62c848108af90db6049c7e74c5396362c643488a9515920e941d590bc8ef31a441d285971b7a42f2304c18b035e04941d483a70c12314c5b58b7b160a40847e38b5f10f6190c3bc4c53a10e2dc46298fc7053634223bcccb91bdd18260c583a7075206bc19a8125089611243048aad14e22b845b58b7b160a40847e38b5f0c86165c6f78a2f145224b44b48c750c22184c43b856702c22e8c808907c8c13062c1d383a5035e049430487790b663c9a629d02116051de60c583a507520e9c09281af0d2a1124225844707ba21347e18ab915da37bc5148a3318ea274c85e46098892112c22383dd109a0a6c6f78a2f145228cc4b48c7513a6182434888770ef22b6455290bc8ef31a444d3844b066a165c49686110c26159c3bc849d02ba26462de86db0dae14d44c8460995522b747e390bc853719347ad418b835e0cd4092841703162c6c5648a59152a2c6431e8691210e37bc2258449145e28a4519893d136633d44b48c7513a62f341b48877106e2c8414d8b1720422be417ec6db023e3f3a14dc59701be24b430882010535062e0d78335024a105c0c58b6b05fa314c49c8943129e31d451a83ef10f618246f74c5385fa105c5e68d87044a314c5b58ae114e22ab419a841707ba28746f7853f0c9223047e3887b0b3a28f451d892d12a20fbc0b08ced8e1e2282629ca2918ea3f1c43d4bd59432285c4a88c7507de182443d42fd96d60bf47e3859d20662ddc549893917aa33b217ecb7b124e2dec17e8755945e33d460d42fd882e2f34112833506d2361c5bd909516d62b845388aad07ba28746f7853f0c92231449489fd0a060bf487c90510f5d140e50c8c1a85fb2544891418b835e04940c582fd21d2421c2d98c5283170bf41ee844b08921d540c5893f1286261451a8a1d1bde3db429f863d14da2aa456e902116062d3c0248c41177e44ca0c5c2fd0eaa11242258335082e31345e68d8706d20894281863d0d2237bc5178a29146626cc4b48c7513a6062c88d80d90d22402c36d8fcb023e00f42f8418b9bde28cc4e98a2918ea16cc889900b1d821b6c464818b1fbd140e5548add221640842818b028eab11242258447066a105c42683dd0eaa18f46f78a2f145228cc49e8cf512d231d44e98c4d179a361c1b48225106e2ae45768da7223603647e5c6911d821b5c5d18bbf113a14b42d186109b4f2bb455c8691161632761df90bc8eab2dc46d48add155229b464e8da721f50bf619a84170eaa421c5368aa915ba2d743268def1452253c63a83ed10f221ec67982fd0d363f2a843c63d0d2234266f78cb910f51d563aa8d0916ba18f46f78a2f127a2a4c5594d09866a105c3268def145e28a4519893d12d231d44e98c4d179a3ca46c38369044a037c68486910b2e21dc308892d0ace1de424e902b0a1a26540318a89001940ae29686d69a13037c3268def1466274c5148c75145e269c224844b15522b748434755a1762d745b2863d09310a6e2b3849d174906be14d8755164a2da40d7821387520e9c89d8b90835f0a6c3aa8b690b4e2c9457a8a8516fe181c19a8125082e084c81581af1722342449c89411286253c67c8a3507de0fb46f788570596194445488f9225640845878b5b009204d409981dd213144ae0db80b902c934265b481af172240ac57a8ac1150a0cd420b8bcd1b0e0da4112912b145e28a44c1894f07de0fb4059913d226e231487790f91252020c684513d96d244ee8108b0ea257105c19a836901ae40ac57a8ac1150a37bc42b86370ca217642ee85f9095a2c3c5ad80d9009243e42cf84df2256361c4628929179a089419a83ef07da43bc04181bb21ea27620d7cc9d035e12666d48dee835f105c19a83691b0e40ac57a8a850ca2369c460895311b60fbc41b8b5b21de02cc51081b7035e03ac67c80490269084e14d875516d2169c5928b7f0c0e0cd4092841709322e441098a2f1452260c4a79021161e44dc88d8335127a0da458780d9164a2f341128d8715ea2b045429129118a43e41f9892905f6342615387131a1144de5ad80490b0a) (ReplayFast.packedGroup 6 0x43da8b8cc3113664512640c3a701ca12f4640516f98fe17028aeca9f0cf645728b6cbdf121545ae0728d76a2d3035c2fb85d899971f3c6655167a1a608bc57251659602458e0fa83bf0909457e25c84f4a29b453438b87bb006200cc3a7515ba2be456a8b0c02f006629ac33a85dea2bf02a405681450e01457654f8bc5087a3c82061c597066a037c0b080c2a2b702a405686fea2b319d44325157807a00e42f751558a6a40a28a9c27d04f20bcc18f515180c626828a7c5810e01438619a841521c14536621914b887e36220d7c929017206ba8a4cd070ad213f28a3c203054d451627391438eb220542f451418ca644fe20d8858943b0d2450e513d92f2230289dc9d11dde3fa46e842f785ee0c0413d513798be300a899c2d310ad44a618f82cf0832215a891c7a710ad446e38882590eb5445e25191138a8a134a885c6090bb943ee4e986dca1eb0dac2e290ad844642b2876c713114143a626f909c91bf237c5de84df22113fae8838feaa1af082c87a50d5845e43b4808507d918a24a420b833520f94306268874e9a5734ac6f74da1874e368285ecd2b06d141f660e912920f942ee2d38fc69d531f842728ea91a9542762cf85e8a133009c014836ca10f29144bf507d87e60894153504d8b2a17a27efc3a70256361c5df4fd39f4a18ca629cc530c553f2e3d987489f73227446a44998c9a12627b1c74f1a3f28943cc463f8c7e347a7adcb890e0e2e0a793ccf52045379e1a48da78e3e20a268fc15d0c2533c630985310c31327602484fa98a707443194a438dbe14dc36d477980921de224dc10d113a167c4b8849b0bd12876133839a8c13066406381008967089424ec0eb06d5070e19a81c287630cd41b483ef07da037c0dd8cf084271eec43441c3882a3d8a0d7c2a707e904b6112836a82570cd420a8de6824f0ea441b8bed1e5104961d490d680c304940938b3916222cbc0308b2b035e2cb431e812d025628f451d8a411862274c1d8412b965e2cb4348863d159a2a6452e83dd10f621dc225844920662cc42ce812b143a2164304841b096504b65888b351a322cd45978b2d0d2218f442683dd10f6112c224812d145e28cc67a89d3093a21ec2238acd15322cbc64e8afa825b2cbc596869110f611242258b350c7a2b3454c8a5d07ba287442c82d5083604b41d68c1b1a1e0a72096cb35159a2a6452e812d165d06be0938125167201845958b2f1622084c0d78a3d1476290452188ed130626cc6188cbd13a60ec432886530d2a070a3bdc41910ae0b2c1f641c396562b3454c8a5d105a408457d83c1108a2ca402491310ef62efc46088db11aa314c5d1810f03ba070c09790f301d9314e3b18b3109ce1f8c69348d5889611245d1477b8832215c3d5876316610ec665e8acd14ba216442a841908361a541d886db0dae077429c8bbf159a2a6462b8b290b062e8c3b18b310e0a139c12d875c8763408457d41af824e049459c80611656084c5668a9914ba2cbc58881af0c6e1944329869510f621dc223844b0892408457d83c120662cc45948049076212cc42b8a2f13b6260c3bc8ba3142a2efa3bccd070ad613f2259cacd153229743d5909c8763104420c8485177e27a45d18d950ab2072c36041af959a2a6452e8b2f16220ec457d81af145e28cc4ed89d30d2a21ec225844920662cc476086db0dae2ca45d181df0b0a26445df41af959a2a6452e885910aa106420d81af10f6112c224860921390ec603090211655084e0938213147a33d41d8449d875a20da1d8c8331669084e0938b35024a2ce45668a9914ba2cbc5888213075a20dc50c8a1f144233d465e8cd513a61a5443d8eef0896112414e865107622e8c5df841910ae0b3c1698fbb16510ec66a58b38853b21ec224844b10b2215436b8ec1083214e44894213966a399457d8b3500c22cac5668a99159e297452f8b2f04261944329869510f621dc22584490faa0efc68f8bbf058a106442b879d0f561e9c5988b330e2e1e545128fb503de03ec02891171651084e59a8acd15322974597885910aa106420d869510f6112c224812d9cfa1272095ca2f145225a4309861102c20fac2b38fd312590186597864d162204ac59a8061147a28ec52089db134e32f44e9885910aa06bc20884190836084a030c12b166a2c4403083b1165e12cc5178a311466274c68d864d1d82269c1d28acd15322974223844b08922e8c34a8c5320661b6c20c8b3103b604b411687ab091216fc18d9079053a2352259cb2f02562cd43bc81af10f50ec60958061165e2cd43268acd14ba12cc68d8a3b197a216442a841908360ec43048bbf128d12ce326884d07ba111c22584490ef228a45198c7513a61dea095c061165e2c441d6812b1a322cbc3268acd1532297443c887b0d3620cc50c8a21197a274c42c88550832106c2594d098a861642095ce650892112c3268acd1532297442c88550832106c6b589d1147a1272030cb2f162204ac59a806121d22cbc588812b166a0184326885910aa104420c841b035e21ec51e8a4113b6269c4e9821394ba2b3432686d70a722efc4ce86db03b62a641e0848508b2116c65c855920662cc4109858699732b3c00a8019002e27520d7c695165d01863268acd15322c4442683dd088e112c2248779145e28a451989db134e31d44e9877b1d8223244cd86950dae)))) (q (q (ReplayFast.packedGroup 6 0x431c5864207866a081c21f902d16ca0e845378b829b13368449c859520d929be1178aef14fe35fc8ae8b711712165c383892b13ae237e6098b5687432bbc53f8d88840f104422583350752408c09290951432285c6828a45189a0d9c1b482250742049c07280df040e2ac453b8ae515ce2c1c21e8c9103ea3c84295858f16a61bf46e8868d11bd081e1d087c507520cd42089023143234141b480df024e0d9c1128c4d18f60494224844b087a218431b866518763c845248a5114de409c3518206a1ff029404f90fe874310441d48335204628646828367044a313450b8c75148a42541ee915516c22ac453b8ae515ce17dc1d08b0716da197c24d8876a2ab3c9c8a5c6750cf2199461d8a6b1921394e046808b0fe6394a6c5c4471b162e3c87e83a92046049450c8a1f142e34144c28c75218f04ac86351118d4e352a863ca8115e22af45ac8049201b139c27e84fb1a0e45526c5c447066a0f746c5900d218e2d92806caef14fe19d480683a110d62dc42ce879d0f8a2e0c11787071fc9362e8888d8b088e219437886651876121c1978f2118a229da64bc6f1192d444622388650cea1bc43328c3b14d6325e243832f1e41197e34f8b6c8967111c19a80610966197c53f8aef171e431c2088c910cf2163c3e586f70e021a3423f81f5101e2c2c3ea8c971b41431e8b18b0b01ca0e9c5778a7f1afe45745b88b890b2e31445c1822f218d197e223833507ba0ea432f8411233644445798b0d156f07d41df848905c611140d28ab6a2230cd41d48411233642548a5915b14ee2c1c21e911103ea3c848acc58f0e01452e8ad8335075210448cd8f270cf24446648802d005e295c87ac1f5077e0552793c7c510c1197e1d48447066a197c84a919b21fa3144433d163160d197e1d48447082a104c6c58867170a43f48118a19142e288463d8d0518ea33e46df8637088e43f4072833506d608945798a83098a197c43b868d0df6076c6bb8b588cbf2a045788abd066a1f5c3f08b8b2052235438b90790cbe43d2262c4c51a89219e6c58866898b07cc2624d8b87520cd41178835143233fc682836b20e23f42433d15b07c6104c20a88670d1a314453a8ab114ee2b948b98d7f1b1634bc5b6886b0b2e1a8c31b90290a0a185c79389bca1230cbc24348678752408c1f18447143225bc43286370cca3adc5b687c510cd3ade2cb861290cf29bc75b44b3896629fc5778b8f198a2d922a0c0c5020112ce03083a909661a342a08b6715b629ac6c58867212a36245b0504b8b1e1bda433cb670752105420983e110ce2d8441a8a1913e229ac56d8a69154a2b6443a8d7f22ba2d745b186a3212240a2433ca6b15b629a45528ad90752112c8a68d7d16c62d74351904a8a830ea42a08867106a0ea419a8a191a0a44441b445418892112c223841508261502888c0d722f2196e34f8b728a83104432d83a90d8a456457890fd16b2012441a8a1f142e288466a898518ea33e48a488c3010e240449b81e3063e04dc1b28fba896712cc528809d15e2331456c44b38752111c03084b3212a15045b38adb14d62d843e2914b1d6f21ac790832f090e1bcc75b880e8a83111c03083dd0a82219c8888b0d03ea0efc24482e3088a19dc07d87010df645e40a7858d022e1b0a888c3a915022af419a88351432285c6828a4518ea0da41b3887701ae08948bc849b16e5219e8b0915b1989150622383350cb6219c2a0915921fb458c5864541a0460ea419a8a19142e34145228c7506d20d9c43b80d7044a150424dc59d0bda17a424d856b11a912ce19a84110cb6219c79384b290cf0ea487e465b957a456455244c5890e201438044b3a046131451e8877137a0f8c209841507520cd450c8d0509661f8446a902911b233c42d285a301d604b444e44b3898a28f425984490896104432d8a3d1ce1196e46188e5142e291432d8b5909ce4422259c877089615ac20a83a9066a285c5228a191a0a44242f488e111ca16842cf88d909662292262d023147a26f41f083e3082610542258335142e131443388d5205233c440a85a50b4622741129049118d219e51e8d4a8f5b0c7c13a465ba2b645d2262c413082a10441d4844908960cd436284c511aa230c48081e30cb6035c2a08b6715b629ac6bf8b5c8a8315048bc886516e5196e5108cf9142e291450c8d0506d604c4112849a898b285c5228a1f130a21dc3ee85610ace15ac3bc85f10bd204342c9859f098a2d9c5ae886716c5131650c8d05143e0ea4362865b098a0dac06b85d90a8319d43308b72898b089411788a1177a27ec46089750f5a13142a0465b9432341431b865b13822ef4112911106d5466e0728dc517da0da28ccc1fd058e0a9a8cbc201046946562ca85ed178220da86ad0d51745464e89286a32051463e4a98a3d231d46461018274a31f0fb43b88878a1b3286465e8def082e215c29f8d050752070c225844920521a8c86c9118a31b112422583a9024a408c09390d90c86409a8c5c6470c9240a28c4ca2912d218428c3c957146946162ce83a91d72306a8c1c5c123033224497517f8e0e24b28bec1f50df545ee2ca8b16a2f3169c33085d8a05f0394817517788222f328bad1751c522dba8bad15d10ca1994537517394ee45745c048ed8092165407283a7066a269c476893d125a1704099836b0256361c25c8495021a) (ReplayFast.packedGroup 6 0x2d3447691188eab408c50c8cbd1bde105c42b853f1a0a0ea40e18335213204943628a91158a2bfc8c98f6e8bcb105c19a83a90d8a466c2f244c58eaa01841ee83a1109a126c8ad8417088e131455b901a898b1d541d084c5192d1d5603083dd0742213424d915b088e24c43aa8ab716151d561d08127075224c403083dd0742213424d844700a2249c3aa8866988307d40aa492796020efc0fa848902aa0b8c4bd48678752249c433497b834a1112433cdef082e215c29f83a9066a1b1484c8d8706d2070c06b91791836285c63a886721ea3ab2498c0610742105c224844b066a1b141d38931233603946d08ab915da24e44a08943148a33e451a8def0c6e195c5ab8d7703b6078c37d88fd0d1a2324271904c926301841d083a7082e0cd44988b6516ae25ec517893d13660da406b8c4099031a8c6a54c41a2f22dc454fc59d1b1525ee5768ab914fa1b144bd8939148a105c42b8b5700922bb455c8a7d074e1b146208d1292f737bc20b88570a7e0e9c19a812b183a361c1b48dd1044a449406c8bbd0c0e168c640493180c20e8436285e592f604945348a9e898b105c22483351262368224dc49b088e018426290270742049e1d484170892112c19a8c1b1432287c0928127197a34144a889851bde215c84c83690c8619542db85bb12e243fc877907d0eea0fca262c49b0742105c225833500c21b141d3919b01ca36844a18a351bde215c6648b5689370e8420b8061098a126c541901b0bee2d941d485e4a0372c2c583900d87524252541c41708920cd436283a712622a4c84c8d8717062ac45728a8316a5126e20b84470d8a126c8b2901b204e17dc8118125152229545628aff1432436465e8d051bde215c0e18f6fa30a446224dc417066a1b141d38f6f16ca2b645528a692046049486c8a19142e32f46828a4518ea37bc42b812b183a21dc88c822509353dbe1d384170d8a25ec5ab80491ede250c51a88571882250c51a8939148a2bb455c8a7d1a2737bc02483a71a253dbe0248aed157229f41d38417066a04ac6c3836901b240347b78deea01b105c6c38aed157229f436284dd10ae3dbe5178a29130631d480644dd9b0e2bb455c8a7d0a7e449487c90290b3a13745fd497b874e1c8c20b83352046049450c8a1f142e32f4682898518ea37bc42b9099025630741b4853f044a0364433804912f621dc8a48f6f0b26169c6404f6f866a105c8118a191a0a0da406b8cbd1bde215c29f86372132287c4c281250bba440c2569029007a13ea4bdc0490ef21f5c3d789fd12f626642c48f6e90cf2b5455090292326352a262c0610742105c22384c5192e219c80d9095204d325e03083a10892325c498c3a7082e0cd449f8939128633544a78a35144637bc42b853f183629f45768b57170601241178dfd0f5609e413e9129126224cc4908bbf0312451c1f94c97882e0e9c2f283350d8a2a4c84c8d8706d22e0c5588ae516a6035c60d804922f2325c476d0d9230917965b2909516c1131603083a1088e17948b288ed2036409c60d8a19197a34146f786370989409e8b18b0aa0370e941d4848503ea2c2a262c335082e111c2ef84c5183a0da411180d722f21764411874b1d5a07d424388070e013ab65858b030d3e4612476d16315fd177e01780330bbd17961d083a70bca00bc0198a7f14d6177c31b87551bdd17961d388ed1286288c2f2883716c9179603083a111da250c51183a70bca3ab420b8943146a215c80d8dee9a27344c619918aa037250c51190231272291422586c51992035c8bc8d8b16e133264a18a2320462bb41d3894119f20094024853f1aee063c0f188ff18822efa2f2c3a1128628d46f786370b2617642eb84ad01ae0e844a18a351bde18dc511894119f224fc4c283a700c23ab402483a71aee04cc0ed85e519921c02756c83716ad23b603083a70742105c22383350d8a3d9460e90991b0e0da4111822501ae036454f917911da32061d38417190228a450b8def10ae306c29f8ab915da2d5c871902899030cd4522892b1902012464b8d8b8d3e36c264bc3a716e22b743aa8d1299032d3c56a8aa10e1e30cc7dc44c5a2b6351433b84c4953f0e9c5b28ad9154a2d34541c049106e286450f8a1721b232f44c28c7510ee37bc6898779231523b62c9915b082e0cd48bc85d90c6e19dc3398def1a8a01dc5178a29065e33d44a78c75090e0bb43798299101e0fcc3ea8c1b10ee183c5b843a1866a018410383a109662d9c4768411189617ec5868b5901ca36842ca89411912170425e908a91db0e842598b6707822bcc5408a8315e22af422390fd090a120c0ed81f3065e01dc29580e516b223b46bb8a3d11d634147ef911111a912ce2fa8c4a87430cd425983a1189617ec2088ead153e295c62b8da10b2a1d8c49c892b0e0a29da54fc43f087a3c846978860874312cc19a914b189617d456d8a6b1afe2a7c1d04a6f895a175a259c3350966312c2fd84471d5a31445378a7714ae299c1178c8094df29bc64b886a94df34bc0f9901a8967312c2fa8adb14d635fc8ae83a196ba2d8c34f9042840f0cd403084b31b1610441038abd15e22a045c783a92046286450b8d05148a0d9c1b4822501ae0e845b3919b01be2c340fa83bf00a22d640a58595021241fc2f786a709be3ee21d0d023142e31d450f89851432341409283a90bee)) (q (ReplayFast.packedGroup 6 0x1d3c53b822f06ce0dac13e841101ca037c073907110c6283c4988971120e1c248088bbd117637440268655219d0e46008800f00260cfc4ea9173143234141998825005e00b478b8a7714a626fc117836706d610440728a5722ea07d42428391029545d60098011001e21b48ba89d4a30b07d48bac18b21a9294e016803114a545ce0098011001e1a1c4198a089c0b08bc7028834a2df075c0e8840aa2cb01ac0378bf119ba1adc34151559042222444587ef0fda452635a809aa28f466c4e45129904e00cc01780130022003c2ee866b0cea26e43488a72a1371fbc84d5119a0d224341195103863616046c051018e121c2c5de50c1845e430287ecd3513c943be2cd85991305438e34690d99d4e2a1a860c4bd18260dac40a916ea133004c008800f0ed2391c4df508b902a170283ec7090e162eda529c331052d1a1e410833300260044007868714a6422c5358595067e275484c89c901ca41f453b90d9108a299c25e85c1135a250c1eb90c106d5436607280130022003c3b48a67137e08bc863836aa1ab0d1c4dd50c789ce01240728595127e24e44a08985148a322467c84fd1b6216fc6bb85810d1a18dc0ed86fca17344041b5509987b21a1c2fd8821108d422e41385f51e09294e5298c95867e297a529c3a50d0e20845298a570bf6211a529c3a7191e296a343ca73001e00440098687141e294c31b9099217232545438a73001e00440098687141e422c5298637104219ac4dc8a670b3a139c6d889b1136a25bc5f486110a02211441280130022003c3b18a770e0a3acc70f87d517a6280a85cca73001e00440098687141e422c5298333104e209485c866b1e0a26e44208a670b3a3c5c53b8db11fa226c285cc6372171430611789bea17329cc84cca6b211620940098011001e426453b86e313f14266009806f00621c8c85290c0992b003c00880131042117444487d514a64264539908b104e01ac03790b90d7207544dc86830b3a3c145338db1136a2fa427390c7192a0e62863ca6709ce20944208f1714ee1c1475950b9a132208422e88890afa1fbc04d509997fa29cc84583330026004400790991372167453384e70fce29ec38689d8a1371fb404d508b80260044007868d0d2a1a3c543909913711a1e5398a530c6e01ac037884d0d0e209c3458f050026003c00885f91392422c83e876914ee004c00780110e0a299c2738333137e426c543869513b2167c2d088930d2a1c142738a511492008c75490b913a228bc51e8eef0db63fa442a887710f607743d58303122542e65288a49004626cc61885f1216f1d740879048a137208484c86b70d723c2404d50999042209c009806f17fa329444587ef0fda149c04d81cf0c69294e53988270026004400789a514d6294c50790b90022003c009833f13aa19342ca908b0ed226fc1178a67097a425638289e6a1170f044108844a0fb209401980310ec61d32836c4bf205b12dc5db4b97925628a2529c827134a312c2ff88610f3a0f048168347104e26945358011001e004c539859514a601b4035806f14ce40ec5cb906d0c5e26e431c8d9d214941b641386bb0d82410e2bb8632a07700bc01681e9022e052a816c82110c2117462b90278fea222270ec2311c391efe3df87bd00ed406e07e837e9f7317bc7b7ce3d0eb93ab627380490eba35766ae84fc9b1713a42758ba4888311042218076982b218c43084410886305269ec86310c21d2c0d48d3c9b13165c81d4d1382e218ca66dc40905ba103a664c2f904060a9264bc2470e9531fe4ed893d18171cbc5dac81706cd28e62d391790cc218243178a390c652ade2338406950714bc2604a35a2da1cb24c6cae3002e0054506498384522ed2498c41d124f1eac42b49078e160cdc4b848ed87760e6a433c03d177e13723aac4170c8617961b48c7f0b7d13de1e58c3489bb15a40e08ba2898b167c26f85ee8937036419c8368874317642ed81a919b5049e7df8c0a824b0e8420b884d0892112c223833500c20f7424d84c5024e049453e8a7f15de2ae45768b83045e137480d85f703ea0efc0288b5716ca122425e82e3065211140d2814b0212045c08a84f70a5a275c49c855921aa1cc226ec1251706105c19a8d891505049620b86c5201a408c0928a7515622b9486c918d15061d52093c3dd109a111c0938a7f15de137458585f703ea0efc0288b6509120b8c1948445035206940a58109022e045427b8a291bde190c5b8852d0b1a1ab461b452d802e006402044f796ca16545ab8a451d5513765768a7d082e112c19a86c5074e13740728da1127225044a1894f19f228d46f788570c86195432b8b57009235dc09981e311fa23fc4798bbf225642da26ec3a715da2ae453e84170892112c19a86c516ca2d5c02484dd145e28a449e89831366253c63a8c1d1b0e0da4095822501ae036454f8b710b4e19842ee84ad0bca13dc68388d52052426c44e852d0b3e1c4c48345e589be138c7dc44dd80920e9c5768ab914fa105c224844b066a37bc42b853f09ba24e44a0894f148a33e42f28d77026a038454f853f0cb244944e082cb11e644ac1f945e5831e078c47e88ff1192263435384e31ebe196226ec41710ae37bc1d3833506d204ac06c84dc824f17940938755a046286468283a9197a37bc0e18335082e426442b81250d8a1d542fb8ad9154a) (q (ReplayFast.packedGroup 6 0x1c9c3928dd106ce17045de8a5f01b60f2c52b4f9b997a3e3442a45b98026004400786871412224441b8a191a0a32f463d8cff0666455442a88590f561ea48a3872b0b723e6a8a3c81514a2292401185c50e6206448a35155902a294452480230caa195c2da872d0e621eac8a3c2271bed44a60098011001e1a1c5048a0f11220e9441b8a1718ea287c5f48a19066620945288a490066008c018912914ee1d343d9876514f626fc709870d0fae1d6412d825912e2300c43b907909b944a60098011001e1a1c5048a0f11220e943ce8f7f106e286465e8855032a195450b8d0518f633fc1998c950b4a26fa64ac3a514a2292400980110046003c1e483d513aa272449880e51ba20dac114906912561ca42e045a586663254847822f0b760daa1b8c06f0026004400786871412013448f886113aa1e743e287b514ee29ec1de9173137d01be0098011001e1a1c504804d074a0ccc31b806f112222545078a730cea199453589b90b2e169453d83710f8a29dc86ac70717390dc60098011001e1a1c1b88a088b4b01340098011001e1a1c50487b506e3218c1b889d5077e18844e4438f9376062e3da8f4680df18dc0098011001e01341d2833314a22924011818b1432285c67f8c7b197a34140378a6b071e29dc2d28a0f10aa216416a87a91f1a435439585c503220d946e88a5f20d20f2411389bea1ab01341d2833320e23e6e1b58c949f1b31ec4b887250b7916960098011001e1a1c504804d074a062c50b806f14d60ccc2d2886308220dc44ea83bf228d169631b83a500260044007818b143232f41c78a77142e0ccc3ce87b514f61c1c49585971372199453983a50026004400786871412062c50b8c751442274c7608333143232f41c78a7714f61c1c49585990b3633fc6dd8f9b0e5e36bc2dc85a5077a296a2d2c3a514a2292400980110046003c7028227045a297c85f889d079626744e4858703be1b821c7c8250066004c008800f00621d3c3ce87c510aa283a0c5c0130022003c3438837141101be31b80130022003c3438a09009a0e941998a511492008c63a806f071e283c33591290cea26e443d887714e60c0c0c5879d10be42943da8a7b106e1c1c3ee8a19144224ac67f905113a6169436d81db0366121c5d18331113a26fc113872e8317004c008800f10da0e944318f4706e2298c4ea83bd03150e3e63a8637002600440078687141201341d28825006600c441b8a19144233d465e89d310aa21643ce82d50e9e29dc3cf87a914063e3486a838f10ed43564b48c750c6e20945288a4900461f5443a83030f26140486a8a730db63b0477790dd8366244a86ac63700260044007866113723eae2ce86109f1b004c008800f10f60e3e1c786610d3e26e21c7c69514e501be4138f050c6e004c008800f0d0e282402683a5104a00cc0378031088e11dc43d887922521f545078837143232f442a879d0e9e203c53b86ef0f3e3eac2c88f8d140501360098011001e1a1c5048827006600bc19f89d5009a00842ee8637071e2a1c86e8a0f112220cc50c8cbd1bde435286ec0110026003c19f804d00420e3c5438687141200cc01788270bba18dc894867514e622544198a17144231d44e9887b0db6111c0ed8489090a0cc4215806114c50e3e22e802f001e004c008868714120cfc4ea8821066600b4444888b0fde1fb43f3809b14f61c340e586b903aa26e40a5859d139224ac1d58c26809b20840268a87071e1174444888b0fde1fb43fc8f5301350e3e0268a870b660e3c410806b00de21848b2845d1d4e22248aa87ef0d061ae404d438f871e209401980310e9e29dc0268a870022003c009833f13aa1a1c504806d00d6283c86e83a914b60cc41a3845d088a120a86ec0130022003c3438a0906662944524802d004600c441c8a19143e33fc6828be906ce0da411782290462037c0738a5b06620a3c5338255097a1c143ae872d09c243721c7c04d150e00440078013067e2754410841110c6283c20b89bb08ae3c34444888b090a1fb40e5809a809b004c008800f0d0e282419f89d5066620940198031009a2244507838f137e0ea48ba874f10c629dc208822f230b30941b3517580260044007868714121e743da8a7b214a45ce1d4822f1e2f1c1c76dcc6f0e5d0e3e0098011001e1a1c504804d112a29cc4488a0f067e2754412806d005a00c41988a53051e1d94533825514ee12f4382838f1072286450f8cff17d21cb4709875b0f3a280c3ea87951e8e0c3415e438f80260044007868714120eac52b838f072307d4244404d80260044007868714120cfc4ea882500da00b401891731432287c67f8be9009a0ea452d833114a60d1c147876514ce09541328a77097a1c14709875b057a1cb476d8a02809b0044007801322e6287c5f48a1919fe2094036802d00620e440268765066229dc1478a6704aa12f43828e130eb61cb450187d50f3a1e54186834705790136008800f00260cfc4ea91731432341465e8333104a00cc01889bf009a10441b3822f14ee1d3c3ce87c510ae283a026c011001e004c19f89d522e6286450f8cd5072226fc0268a2119f2122c0ed8f17139203946bb89f89e2f00440078013067e27548b98a19143e33541c889bf009a122c4369184809b341465e8c7b19fe004c008800f066620945288a490066008c018831b1006) (ReplayFast.packedGroup 6 0x29ec0198a77009a13cc12a839b088e117454391f98fae21e204dc03314ee299c135804d01360e6c12a84f39e3a13cc13c409b88a2116422d845d14c6026c03087e923f1480e0198e4714ed480625887090e6147fe12a8f1ca3fb199443051fb8d3e17b28fcc58d101147de6838588a3e3013423388890736222c18a9148a2971ea489250a58d3e21ea79bc59d0d1e17b252dc03314ee004c008800f1e6e00848528a091066287c5f483a522aa27541d48a5b0e0a00b40188331051e09543ae84e713f142961d280130022003c8aa89d52042429279bcf37145e28a467a8c75106629fc8a591f1236e47b28f8c82d074a47c4533514b8022003c00983a51e6e28bc67a883314fe455485289d49e6f0e940098011001e452c53f915513aa3cdc852c9c9074e473c52d4f37a14a2a1c79b8a3b1362452c53f91f7088e46dc68d8a72a3db47b453951f7874a20b4026839d021213c48db8a72a3e300cc53b8705009a0e741cd810904aa16542738fb8a14b3cdc4d883a5229629fc416804d08ba0e7408491f0a077071c08d4f378022003c00983a5229629fc8aa89d5105a01348528a8708ba0e7481d89c9074e296c79b91f6a07720b41d2804d08ba0e6c81d91f721372224008909aa3ef20b41d2804d08ba0e6c132888b111247d62be809aa3e7193472050a590da00440078013074a452c53f915513aa00cc53b91f3137e0e9c1178a57236e29cc03089bb23ea283c21590a514cd47d68db8a7318f633fc0198a770c9a433c53351f3a29629fc3b483a514a547c683f91ef8d1a222a8aac04d1c41452e4198a19229629cc50b8c7522aa0e94008800f002600c4026802f06f627541d48a5b1ade47b6223845d1a362a1a8aac0130022003c8aa89d5237e283c2158a63066a00cc53b870523cf16544b851558822004c008800f22ca455450751bf882245563268858a297285c52288310b660e94026802f0026004400780311d7627241d58a5f8702297a831c5950bdd3aee75d8c40a04f18ac298c57d0f2511c60d981b510f500ce0098011001e40cc504853108e2283c8f38891150e117441780330062418c3a790270e9911c60098011001e40cc5048531009a29445248033004600c48df87c5137e1d3c8aa8703103a21844318a67082247a48f6842b08e227545318839066a286450f8a171a0a25444b88be918ea0da405b875b0eb2095427084e507364124223845d07de2a1c0dd887c88e31044009800f002226fc8aa91e908560efc23889d514c627248318839066a2a1c50c88951a0a29cc6d0914a979f04dc27e81db179d429e18982688a6314c48198a7ea1370c54134489b809a00bc018889aa1270efc0fa8480a0c7207402680111112222c84d87ef03aa09a41d145318026004400791e7137e455441a8a1f17d247bc2988703214e1d62298c0130022003c8f389bf22aa47a44ea8835143e2fa48f7911b143227c465e803300621d3c849879d0f8a29ec5078a670e1a21547bf84170eb21d6c3be841d083e1384272853120c547be3ea91ed212629ec3eb8de3150d47b63ea881d0e2e29ec3eb8ddb150d47ae208842b179a298a8f4c04d005e00c41da8380a2ab01341d283a922a93aee5358a67005e00b430185fd0b2a139c0fa8ebb0bdd479e1de876514a546fe3e291bea3cb03944e4506393e22944524802311823744490898b19921e0c28588a10672418a8f1c20503f60d9a8f0c55d0b11157e370855f0b0d422e25e908b1b75424e0198031212545263599148a3bf190c42c5015a02a03a28eec5970c8616fa8edc2b9081d4766460890f0469475e2b48758a3ab0c343ca50f7845643da271c6a709c617a28e9ca17148a287c4c284e71b6213d434685810ded26ae07289ab1b7d46de2fd91b6a3a342f442b51cf8ed2294a8e6c7dd1191472e3d4908f239314ec42a51c78166058a8e2c4bb0a6e13d28e1c83723832f042f751bf806600c43b28750a37b00cc017866b2377169c2ee51b98d2221ec309844702ae102285fc42311522572714c0130022003c7148865137218dc33a90bf14d545860078013002200842fb9160a14b219443186370d2a1b8c85251b787b231028dac3b122493106017802d188146ce2fd8c40a363294c52d51af870211c41c151ad8ace46ae248850aa3533a5c20451a78652121a8c6c5972319469640f8886a347169c4d251a191522574210519f8d7218aa8cec6b91115464e35a888aa31b03943aa518b912e20da8bac92b142d45ce2158406a2cb0134017803108760e0a8aace2114bd451e21284069ecf112c7b351298a6a14dc72050dd832a064471b50bf8b2e188264ac4171efd1a1e1328459073116e65df81bf17451696760887710f62944524802310ea0c0c77790dd0db50dc615c879480df0ccc5ce404d809a0e940098011001e1a1c5048821066601bc54383710fde1fb43f3809b14f61c34230888b0d7226e41c3c59d17390dc64108387111101be02683a500260044007868714120ccc413882514a229240198023006201bc4d28a6b06e2283c44888371432285c63d8cbd1a0a44a43a78a770b4a296c1e483d513aa272449880e51eca0dac64a82290caa42fa2d2ca77002600440078687141222441d28837142e28646828c7b19fe0ccc2dc892b1f36169432b86550e161c241d2833314a2292401188530f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f42ca806b109a2924011822f0752423c9008c13190a20e440b870b01be039c50c8a17114a3e3452289c50a7e430432e489b8136225453f46cb806629dc25e85950136004c008800f113627545358a57115e0c742fd8a732132275c4ef8a45188a139c6d886cb09e929fe24e8a8694d700440078013113627540198a770b2a039464789bf074e3212036c0e5190901ae00780110026283c04d803314ee01ac5438891112629fc53984b30782473c8db8a6b22aa26fc4e4859513aa0e9c0728c8513f101ae84d8a7308ba20bc00780110026283c0198a7723d2275486c8a0900d60e941de89bf045e20e450c8d05183a26ec7869149111501ae84d8a7308ba20bc026806d00d6003c1ce91f1088a12148b1903aa1b301341e091b7239e0e6c835839ca1371174417800f0022004c507809b009a225c53f83c1239e426c1cd44f381ca13ca85ac769109534ae6958c1ca117073408d4ebb8fee1bf2642c4bd190a13ca710c4e71c1b167434785e89883139c25e8c9c94b7286467f8c1294a30124706437b8d4a21ea04dc0130022003c04d83c114120ed44ea83bd1066286450b8a45077e27241bd8a8714b629444dc4a5b88ba20bc8ce845d105e003c026811b21360e8a528c45d105e00cc53b87050b3a241c4b8833914a617b40878a5094a7117441791ee94a301345288a490022008c2f685e90212362c1d182ef04d10dee0198a7700260044007809b078228244198a17148a31d450c83b513aa0efc4e48a511492008c620887b10ee0c0c1bd89b90b3a430448385e9021e04346c5437b806629dc0098011001e026c1e08a091066285c63a83b513aa0efc4e483bd137e08bc3828a5b1c0a28648888c4119fe319429e8a2119f2291450f8be91a0a32f4528802314a60dec08784711e4a17c483f813109d21304070913c9883004c008800f01360f045048833142e31d450f8be91432341465e8cff076a296c1de83bf13921a9c34f86a91372294e0198a77002600440078a090e0a27544df8e05045e29445248a5306f631043ad887919b3096c656437b806629dc0098011001e0b54498836f141e03941bd4c4194a229243f18ba3132e1f5c0198a77045e319429e802320be1ec452fc41f01c20dba529c86d002600440078a09006629dc4df89d514a229240118125025641d482f8878813700cc53b804d00260044007809b105e20b47108a871412275441987051432285c65e8c75148a294c223845114c60cd443d892b0b2a178c8a5802094a7294c009800f0022026c4168a0914b6310452f89be988300cc53b802d00620cc4533828f09ce47fa52fc09b006620b4135876a94a7004c0078011013600cc53b882d141220cc50f8be9143233fc0268e2113aa20bc543881d14b62944524802314a626fc1178e750f3a297c1cc81091882299c2738f252402470c35386a90b424122620c03314ee08bc5f48cd50e0a1d6c13a87d50636202a52fc01104aa16947098a7a8b4b1694134449d809a1174753849d03aa0e722efc30909111276026845d1d4e0e6c444831523e90dee8de80208137296c017802d002600440078a670136282441d8a17148a127453585df14e617f41bd8a5702a2042485a84f121c5177e24e80130022003c04d8a0914b620ec50b8a451d761274535803314ee299c25e80130022003c04d8a0914b620ec50c8c7b0b2a1704026802f006227240728a5e86f700cc53b84bd14b620ec50c8c7b19fe294452480130022008c007837b141e45944ea80e5211617142e0853f0c9e20548778c1286f732f463d803314ee013401780130022003c018864d237e42ac1bd80e513a9169618a91d4893b296c0098011001e026c504883b142e31d40268cd90bbe127408491ed0739127666c80130022003c04d8a0922aa275452d883b1442274c50b8a4518ea28646828cbd19ea299c24e85a5150d177e2fb8c408b4b11740098011001e2824533888b0d1a3c9224ec4c5023a16cc52d803314ee294452480130022008c00790c1137246f450789310b4a177c2fb8a730d2a3db42f6913b1fd222a440c85a1177a2374114849c8b4b003c0088013237a283c0198a770c6e198442a8a730f521a542d24cd980260044007809b1412296c41d8a17148a286465e804d1392481466c810902362afc1c981cd21b22844507888b150e43044dc91a30c6e46a286cc011001e004c8aa89d514c643648a5c0130022003c86089b9237a468c50786371bdd43062ce91fa99b3004c008800f013628248aa89d50b66296c41d8a1718ea28646828cbd006629dc0268a51004633841ce8a63088e11740958a87214a26e468d91bd141e24c420b88592296325204dc09b14ce296c02680130022003c8aa8cd92182008481091cf240a41ac670839d14c61174030506b8022003c835811aa40b0134007920387360e7c8d8c45b02354306539803314ee0044007801322aa275425e91cf137e08bc2ca90c113be278464489430b7a18dc3268a0f23d6219266cc03314ee0044007801322aa275453391b7139212cc53584bd01ca46c44ef8c8919b146c6009800f002245544ea84b314d643060198a77097a4262279c22f2182205c609409b8136211453f409ba3620134017803114be296c0198a771076285c63a8a1f19aa286467f822f240630440198a77045e0d44533879d0136) (ReplayFast.packedGroup 6 0x3ac440641ffa37a2b9c0ff915b0c6e180457191d515e5380e8de883294df46f44198a17182e31d434a8ae30112022c046869f1ff202a434680ad0df2198456d85950cca2bcc31b86a70d5246f4545809d149e20cc76a8a1918f632f46ea85bf10aa21640c8853d05aa2efc5d187e30ebe0bfc60141ffa2b62b8c34a91bd15ce456c5718833142e291450f8be9143233fc0ff8ac71c0629bc6ea8c1494df1c14537873123a62b8c38282291baa291463a8a8b013a293c2f485f10eba450c2d0859f06021f8468d88a1172b06f446641ffa37a2b9c4198a17148a21b4044808d15c61b0470191e523d229bc08e88331442274c50b8c75143233fc67a8705151602740458089149e023439687310f3a0b4c0ff8ff9172a2bcc5098eef0f52444468d87e300c62efc4d08ba3037a11c479291ed8b0e1b7a5cac06700d221a46ca8b95086218220ffc833142e291463a8a190e0a2a2c04e8a4f0b3a42948608ecd12e217a4181810f021a07fc6c551eb8c563fe28f4d1bd0bb247964198a17148a31d4545809d01160224527808d0b2616ac2d385a9182a17b44db8ff9021e04340fc90a51d9a0c0c6c551d58d2a2a2c04e8a4f1066286450b8a2119ea32f463a89d31dde215450991111a361eac3d487e31f2a244a8e9cacf239f03f42ec51bf8e62205c1b551bd912a456c5714f2b9baa3c723dec0ab01523caa2bdc7bd09961e4c2bd84aaa36f11448d48199175146a61da837ea3470cc440551139736444a8cec859145e269c67a892d0b7e0d5c41b46cb8d960e7a8b2c2bb0f3145561c0837d034a45528b1c34106fa4586216842f00ed45761a1871b07020df43a5874d034a154c8aac2eb00ed452e447881d0f2945264108409081e06a416e8076a16f305c52291430bd217c43f088150b3e168485b5143982e29148a1513d85a60d740318dd112e227fc39382010f5e1c4c5de50ef92da2902871c71b0e9d43662aa81a900ed41862d190609e771a444198a19142e28847668ed512de31d44e984bf097a3adc43d8ec10dae06e41818f3aa197432c33d8d7f192210cc4314fd98c3218440dc81891fb1432e4328861086a3242853c59717391f063e0844310c942764ed893d176a1cc284dc2a10f0538463d48e1083cb426424281e500ed4266197848292bf105c20e844d12be374284bcfe90dae1b6c2c1818d122541ae1988812a08700ac0148734a077018c4ff87ae9f83169c8218d94819f033c55f4fb5958e005c00c801513913ec632786da9f5f209c40f92029ef3069408040cb8702032c6974f4b891e427260ac08b011202342c985a70bd21a3c7fc400f801e3052093c00f024d110600784408a5b003c2964ccb801e332a3dfc00f0f7d2f160078bc49167003c4594d3d801e34f21d0c00f07413c8e00790ca9af3003c6bc4f21801e425a78dc00f1f69261e00789869e0b003c7d84e35801e3f02048c00f012133460078cd09c53003c7d74a8f801e2a3a047c00f011d010600780408127003c0494043801e010a5d8c00f1761364e0078f229a8b003c6a24d7f801e3c825e3c00f178d35f60078f789a5f003c78d4cc5801e364a648c00f1a5d301e0078cc497e7003c6be4bc9801e3242543c00f1afd29fe0078bc894f7003c6034077801e01da3e0c00f0f8129de05680a91c6929ce0d4819d081529ae65e897110aa3db424986510c9a3d2a533c55309a5298e34f887694af15142924a49801e26dc66249c5833605ea4d2c67510c1260e16d82bc80df10ec5f9843b00de219244dc19f090d01be007889b079a28241e483a5136e35fc4dc843b1e4600842cb88630f6a34bc3e28a03034e270c126870700de0e0a457c1a303ed226e4db843b11360cc41978863001e34bc3e28abb034e219244dc00f08762ec4245463b801e457224ec6950dad08b625f84b71305026e12d90cd0eb501ae08785ed036a04c2026c22d044e2eda019c00f008601041998335137620bc5d0402384520cdc1b5401388ba00461de8398801f003c009801100d6008c01091bd1372299c0198a7722ca275431d83a507820efc1de8a09093a27244df8839103e08bc0248a19143e285c6828cd5148a09e412a804d14e647ac714404d8136013444a8f37150e042422e83a28c77003c009801100460084035809b0c7645848108a731412225444d882f150d18ee008800f002601ac8b289d5139222bc50483ab0c7522be0268011105a473c902906b0d97429c1ce463b8026003c00889c9006629dc035916513aa008c01091bd1372167441888391432127440f889b14e619d4714886108561ed45318a7b066a18ea24ec06b001e004c008802300423c144d286750c09008e533806b013600cc53b80130022003c2d98595097a1b2c504849d105e2a1c44a8a7322ca275445780231392180c1d58621107218dc8e948af8022003c009806b22ca27542ca803314ee0e941df83bd139201b44df449d806629dc0098011001e1b2c50484bd0b2a01ac24e83a51072286463d85c122ca0efc8f289d4893b004c008800f0d96282444d803314ee12f42ca806b22ca12744ea8a8700462724018c3ab01ca00be41c802d9aa21702011c011001e004c035916513aa29cc3658a09005e00b40fa814b021200c44df83a918de008a018c02d00620cc414783930911008e0198a770026004400786cb1412)) (q (ReplayFast.packedGroup 6 0x91c4068acb0faa446c3ac848f0b951e363c28aef1c06022c044808d15ce3b8438f871d136e20cc0578a19197a3dd41d2878d1972481c56d902d0caa1ea46ec502d8f0a2bbc7018833143231ec6828cbd126240b4073859515160274527913d045a485289ec0e719fe1c0c545809d149e1cb489e8730a05b1654545809d149e008c71b85c10cae19548165207811a022c044878d19723b8438f92070f0a2bbc70188331432285c5228a1f17d21c744db878910461c0c2ee80c7018a36547fc859d12e20cd45698825103a1c0c2ce8dd50eba17a412a869f0746119c57b520780d2394a3c6ce030f0a2bbc7708833143231ec38e871f136e208c0349213240e1e1e38e871f136e380c3c28aef1066286463d92131eea32f43c48825104602b4055808b0112019c0468adb079209341c1841123be3fe431587870f1a203a90ace030f0a2bbc4198a1919fe1c0c90a4f7595ce380c3c28aef1066286463d8cff0e3a1c7c4db882510461c0c7ba92130702088c39884ad0bba2b6c90acc1315ad484e3c488230116022404680d7018e03dc3178adb23ba3fe27bacae71c061e145778833143e2fa466a8a191a0a33fc511871d0e3e26dc057876d104a208c40e870301160224033808d1972094490987a90f564854565826907522a4c1178731013612b47ba82a9096e2b6c2ee80c5073d0aa6527809d11822a2c154921784b222827bacd05197a107c7ba836e85532a2c04e8a4f118237444508921066e0aa446752158e0602ac053828f04aa377456b52139c061e145778833143e2fa450c8cbd19fe1c7438f89b7015e1e244118703151602ac053809d01160224527808d1bb238b43968e75046208a4256853b15960a3c12a875d091e2ef46e886570c922b6c7fc91518bba031c3174ee195ce1e145778e030e062bac254879f1c591e263c28aef22a22bdc7708ae70d1a380c05680ab1066286450b8cff197a31d443b887b1a961f543eb8aeb0f12203a908c825103a0ef41ce4789888e380c412870315160274527879d0f12215442b872d0e5e10440ca82d10a76101c8148ad29dc31e145778af70d1a380c76587171dc1483605680ab00d2394c39c873d101947d656d88330c9a370a8a8cad722a21a343c28aef1c06022c044808d241a47d43578ff90b3a483e75c8832a41b02b4055873710221f543c28aef0d1a380c905c8332413287c50b8be9148a45128face030f0a2b8c8a8879d109a208c381806700d22b9c3e98e5323e21c7c38e8adb136e175c2ee80f10c09454656b868d1c061e145778833142e291450f8be9015a02ac6c091449ce745442c34e67933a161a706c08b01120234326864315c61abc7fc4dd99c0621523c2c78515ce1d8c05680ab10221e1457387170116023473387f28f0b47d41648825103a01a4391878524123e7c38f871d136e03146ec8e7310821da43654dd9811a022c044878500d20b248fa872324123e7c38f871d136e03dc65c80c715ae139c2fa8ae310461e1c6ec863313ae3fe45228e0c9b6b2fa451f8a128f0b2b6c56b91f50b8e1e143b48acb23ea12f47018703015a02ac6da880f0f3a1ed43968af313be47c46228ae30bf631045634db58f0a0b2438187d50fce1fd43c68af710c22bcc9058ae31b6a1934371520b859202b405486fd0d1a39be2ca8eb48f0b47d405680ab0b8e39bc3c288129bb31c7c03383510e4609443ce8e751bb22b2a904c823240f394c2ee5205894a135a6dac8231b69480e0bc8632a3eb2074421876315ce47d457b915b15c6207442188470592380c4118703015a02ac034876915962b5c72985d715b612f49018af323e21e7440787d5240a1cc41178bd8a40b275c63a8a12a40747d457b8ad705922184771879d23ff139c5eb51f5a2b62b8c40e88430592208c38180690ec62b9c56b8e530bae2b6c25e91f515e621843ce87f50e5a221c2ca89d723f71a346e951f59c061c0c74d91f18c9a47a274dc0ad01561e743cf8e9aa3d312f43968bdf14622152729c4a509a5370605580a91b81380e7018af31ca62bbc16488610f6a380c5798e5315de0b24430881d23d21fd48f88842a3d3380c5798e5315de47a457b8ed115ce0b24430879d1046207438188870d1a2b5c27391f514ce175c56d8595097a17a43968cff1361299e2528a66a3eb394c5778e0315e647c676891ef8b8e2b9a8f4ce0315e6394c5778ee31da22b9c56b84e71c062bcc7298aef059221843ce88230b8e2f5c25684bd0bae2b6a8dec335074e31e2729ce0315e647a48de87171ca546f68f48af7112a2b8c8de8e0315e61c0c0458089011a2b9c300886510c2247c208842b0f3a1ed465c8ad3095247bc381872ea3df0cd44eb89e11256250c2ca8bcd15b60eac2fb8ac6a3cb36ec56b4e039c062bdc8f28aef23d32b5c72d881d0e06139c41c8a1f17d21d643ea8ddaa3cb380c77a50878912115c2224e038e0602b405580a901160224046889111262bbc57182c922b61bf42fa85fb0d1a2b6c56b8ac70b2a380c65c84e713b23a64741c3351d05380e2ca881d079a0f444228acb0ec62b9c6d89087188104b619b812c9ac712b43a44a6f895a358c42a41ffa37a29bc7018a1f142e2fa40ff91d395ae3ac65228c75151602b4055809d149e139c6d885f1228620542d0859f0faa1f5c3f0887b0eba2bac0de87b32092) (ReplayFast.packedGroup 6 0x3ce651e89b320fd3bae2d785ad136d2f6605580a7052e083c14a45c9820e17242668eea94ef05e46ca4a1b951602746564743803605ea254ca7714361d0c56d84a915e602b405580a922b61bf42fa868d15de2f643578af71066286450b8cbd18ea21dc43d87d5088e203c243879d1e712f663a18adb22b60224045808d1ff2167405680a914361bf42fa8aef15ae1a349078a7794361d0c56d84a915e602b4054808b011202348ad85f515de2b5c4488af71cb620e450b8a4514ee1bf47fc868d1db1286e3a18adb0cc230ea3a1c4a915e62f643a18af70b2a286c448915b0bf62bba50dca1b0c6e481a906c87b037a17b23dec4510f79481e5ec915b0bf62bbc56b8833142e29142d980ad186e1a346d84a1b8e862bdc5ec915b0bf62bbc2548af3106602b405580a9143547ae3ea8447180546762ca8ed49fe7195c42c4eed8caa12e42de4e0d873a3fcc1cc4743a33a383456b84a915e647ac3a14e0d89522bcc05680a90c6e383437e4743815602b4407879d0b2a367457387b30e862bac77689b11b621a348f7c45d11193bb663d8cbd141616fc42d833301ae0d6c2088eeca3d72f648ad8ad709ce17ec5778595015a02a405387d51d3a3acc3ac868d13ca27ac5f486fd18f625ac50f86370bde20e42df8109074a035c0a5519d97b2456c2fd8aef15ae02b405588110faa3a74273875917d2287c7304bd997b216cc301915a97b3165456384a915e602b405580a90116023416486fd15ae1a345ec8af7233a204c408879d0fe636c43d989b115ce33fc8eac7051b752f663468e0d105616543718db115ce26c43b18c7b108a36fc5ec51c59f36130a8cecac71516027452787630ed22b5c5738acb188244f627390b712fd437e10b840e9eeb16b44144f039156272c3554ed1821e1aa42f64e498ada437a673ca4518ea339a5f1c5af17c5380e51e8a3b134e32f453785bc9be3040c1c147358a4618aa254ce03015a02a4053915b0dfa1a34781879d1da22bbc6f883a507a62b1c2fb8ad715b616543e287b515ce12a47cf84bd02961cd40848e4913ad37c67ba8e0310ca37c47688aef15ce380c43284111e061e748ad8839143233fc6828c0b0f6a12a27bac7c51e053b468ad8f031da21ed48f74f039c062182717cc7710f1380e3328c3a9bb312f42e54d999c5e36ea6a7c381018a34ba3c4c3ab233603946a7478583ba1b6a2dcc0af136d041e3c48ae70f0a2bbc0838adb1c061c0c545809d149e16544198a19143e285c67f8c7b130a2fa45228c3f15ae304c6dd84bd09ce36c41698e410b821d643ae85ef238a064c18085b89927180448f46f987460a141ce41078df2041a2e5c83317de1cc2083c78915ce172c5798601104617742eb9009020d1e363358c3a8f13172c5798789015a02ac64947898f0a2bbc7018703015a02ac39b8833143e2fa47198ad68b971e145778e031cca1e2438d8719136e172c0a28c3b104601a404687170a4e18d40638d9915a618dc7018825015a02ac42c88551bde10443ce8acf07061cec40947898f0a2bbc2e5878915b618dc2ca8ae71c063c0c76a47898b9630ec3308ae30f0a2bbc0a286371c062094411808d00d21e2457387170e321c6c29389b70c6a36640638ad31066286450f8cbd17d221646f78dd908222b3c2ed837f079618123c4c78515de172c31b8e0323aa20cc57b8a19197a3a6c42a478782f210322e5c78d0b962b6c41185d70df31e145778e031066287c5f48dd88b97172c06b87890f0a2bbc70188230116022404680690df21c5c38c85270c563fe46ea91dc8df31e2405480ad0f1a1be4571864d0b96035c3c28aef1c061e1c2df8dd598f636da3c3ce030f0a2bbc2e58789015202b43c686f915c619342d98ae71ad628bc411808b011202342cb88551ff21e7c3178aeb0f0e3d122e5c789015202b43c686f915c61e145778e03104a208c38185d915b619346ea8ac70b960e941d583ad159e2b2c1bf83810822088c1238ae710b21e1c5178aeb13b63b863cf872e8b9737545638789015202b43c686f915c6208c2ec8adb0c9a1e145778e030116022404680690b2a20dc8418a1901ca31ec65e8acf0b7a3b847ba913d0e2e172c29391eaa27b2b6c7ba87870e413dd638c8ae71e0712f456b4ee19c063b826eac0a90f1a208c2ec8adb014e05540a683a502123752770c71b0e3e3c0c5734dd58f0a2bbc70185951baa470a3c6c7890f0a2bbc70188230116022404680690f1a1c5c38c871b0a4e26dc3158ff91dc22b1c7ba8adb01e2177489e8dd9202b31cc41b4f75958e167438c871b136e02bc38b8aeb0f0a2bbc701809d149e190c7ba913d106e420c50c8c7b197a282c72091df10aa14f486e835b0f4e405289ec0a9014e0e94816c11502953dd6321878515de380c381808b0112023406b80ef23ba420c65c89a3233a0d4c4954ee18f1a1c6438d89b70f0a2bbc412811d1dc20e941d583ad159e2b2c123838101ee180a770c08901160234411878900d21e3438b87190a4e18ac7fc859d0f0a2bbc38d89b700ce0afc5758e03104a20dc2e58a19143e2b6c5058be91bb2177406380f719720cd45698451081d37663818ad709ce1d643ea920c8b97165c321878515de380c4128703015a02ac41b90831432287c06b80e518f632f45f48acf0b7a477c42a853d08220b543ce83830e76))) (q (q (ReplayFast.packedGroup 6 0xd1c19f8ad319720ea464a4e4389522b8c44b8aab1d79388e034903315cd212641688489c2f20ac80b4c238e0a47c2034cc2300d137fe108824c9bbf10c44344dad897a088c2e283d381ae0e12064c2bb0f2901a65778069158e12a457180ab01520f4c5798dad112e03241e5848b0822302e73288568193032457b808d0116022465c8e5b09522b8c579889700d22b1c6ef83d51596302c64d4ddf815602a40338065210e122a605cd05197a36b40648af71526377c42b43d387a62bba511cc7b19fe3d723dec2630735180667f8d0518150f4e56b80c915ee390c1e98a17148a286467f8aeb0e0e1c8c30088610f3a1cb46dd84ad15b6288c27387bc87a703247308af680d3032457b84a915c601a45ef8a1f07a62bcc6cc8ec69b5b032474d8af69b33225c41943d380d22f7c50f8c2315de0f4c41c4aab89522b8c0458089011a193431e921515b501a63828dff00d22bcc0648af71d361cba034cdff15e6032457b808b0112023474d8dad00d232e41178acb0ed22bbc1d58e1680d337fc57980c915ee01a46cc84a915c637045558aef112e3a0a555c7e70952041c0448065011a0b244158bfd15561af47d285a71c4618ca741cdff15e6032457b8e9b015602a46118aef1066286465e8857082237ea6e0c4251b81388e08385a70a46388a70bc4a915c6225c64a8ddf1efd01a66ff8af315d601a43cf84a915c618dc1648aef1b03225c75e406995ae37fc5798aeb0f3e1c8c03480670fa6366438284a915c602b4055808b0112023439684ad1446164c2d38ff90d1e360475a4dff9b321c140648af70e4612a4571808b011202343008e4310c21e7456b872d095a288c2c985a71ff21af434791a50faa3ad26ccc7231bfe180456b8adb1bfe1c146cc4dff95b61c140648af715e63a6c8f24dad81922bdc39180ad015620443f38dac9bbf2b4c2088dc09847032477a4c158036083c6974a238bae3e7c2ee47bd89523054571462d8e1607ec39742a988ba363a064c0c915de023404580890c5a32e42548ae3112a21b46ef806115a62b2c6118a1919fe1c8c73a879d05522bcc30085c7885621aa154c2a91846286467f808d011602243168cb91bbe2b2c73a822f01922bbc632853d0e0a1ef456384a915c628844e98a1f17d232f444a8a8b013a293c7b68931120e25c46e8806306722ef44d0848f24021d643f0905f0b0e077434d86de8553308c50c8cff011a022c044862d1972377c5658e75045e03245778c650a7a287c66a8be90f7a2b1c1d58705013612a4571889510da01846828a231032124c1b3836b08220b5407080d90552171c3cf8af29bbf308c50b8c7501922bbc2548ae3112a0ef405580a91bae21ec22384889baf12a434a8ae29b8f1a646a54b958fc6300c17f9218943702ac05483bd1b8d1ef63de8adb1846285c5228c75011a022c044862d1972032457784a915c6225434a859520fe346c43b8ce7172a06f4181833514352e562ca8c231fa228623decc23142e287c5f4808d011602243168cb901922bbc2548ae30e4602ac053806715ae1a543de83a507522b2c6eb8b9503f21c2c1288dde9baf29142d08db0972b0324577808d011602243168cb90f7a0ea41d284a915c61a546118a17148a2b5c874811d18ea287c4c288951516293c5de889d1172012c8988b9515e6346c54580ab0152027422388d51c2e12025cacc23143232f467a808d011602243168cb909522b8c0648aef112a0274527893122751ef62548ae301922bbc44a808d011602243168cb91846285c34a8a4515ae43a45ca85b3023a0efc3de4b9589522b8c34a8a4518ea2a2c04e8a4f10320ce419b8d1b10ee339c2f688a106062e523dec4a915c61a546118a17148a2864682808d011602243168cb901922bbc44a886d0e4602ac0548dd70f7a2b2c030822f15a60d9c2288e929baf0234045808919722a2c0338a4f044609441b3836b03f206447f547bd81922bbc2548ae3112a02ac053828f04aa3caa316c0c915de12a457188951b6e0324577862d15e612a45718895151602745278cbd1bae194432983b50f7a2b4c4198a1718ea444468d9029124f10644934dd7997a0324577862d15e612a4571889510b210446118a1718ea0ed405580a90902032457784a915c62254649c4471a35308e0648aef09522b8c44a8832980b088c716462d8e46324a2e3c7230c0237fa064cee315b60b24391810700d21c1462585c7105a18b400e85ab09a6177406488288c5b12a4571869515ae139c2fc808b01120234034811b184632e431685930b4e16a460a8eb3136e14944b587d5125e30146eb4c2389522b8c05580a918460f3457984891126111c68d8a3d184230c477e462d8bf2022408d84a915c61a5456b84e7105a21b404686c1059202ac054808b00ca01a465c81010bba134c25183c119c212240bd8e830c5a27642ce8ff89ebb3d742de4ee3811a022c0448ee315e6308c65c8705015602a41e084891d06323c5658ad7045e304c4eb859512553b8e77184a915c619341e084a915c6224c05580a90912122c223841124433a3443c4ee38e0a12a457180ad01561f547718af31126203c3ce91f115ad487e3268854a43b12fc76a521b849a0df290cc7050eb548562d38ff8a4270cfc476520f9a32300a903c79f0e0e37f4397841104460df28adc20f0499) (ReplayFast.packedGroup 6 0xcbc2c78d7f179221aa7aec1d301a93cae3ce8e738b02202224ec64d0d2a1b8c2ca8a3d147629044d389b3197a274c7208e370bd2215442c849d097e064427587ab1ce534262b88d089e43019437681f31afa203a6c7c2651b1d3bf605f81629deb0a643bf4eeb897a2f5a767c8931d0d3b0e4b88a3b10f93a1e7438f009d630b9c203420984120a9a757cdd112420a9274ec6a910f606f42f94e8389ce1f5c5eb4e5d87820e6a72dc4bd0b2a1c146d88e231361390e25e85950e0a139c71189b113ca36c443787589c4733fc63d872d109e16f270fc4bd23fd38762ca8d9c9c0b151c2934e018d1e1b5a6fac5951bdb2e5c42a4dd7968608bc5894dc980e21a2a6e0c0cd02f514b603280150a590a6e14d8b5f0c862daa5dcc59904522ee26c5c265073536061e28d73881e085c1344d1180ca005c00c8015141d2bde18a810780ca041a579c04300820e8a577c8931fd9081e1a88206824b0d4409247558b2e1d52575c3ab23352b4e1a88ad28af71c742bd4ae78f463872342c065033201da340c68100e61a12103c86d040d257e20f895e824b09ac0924ae38e0a47a2026c029009908b6014822c95b700f46c54755866a1d5256bc02920dd2b4e4368060959f00ec824457b8a2215ea565c33523192ade1d48e04951702847574499912e1262541c57d1f59299e3868e1e89bb00f426e4a4f8e3e4592343c3bd0d0d286e2488a8293070d1c55b48498596435a139c30d04e51cf639e8a668f1b08444c145b9819a422a254c0651a21041e00b8f20815b092c3a740ab91e226b204ec223095a1d42046c45d105e0e6a045c3b508ba0e6a044c41101ae0dfa032c06515ad01a600d82411a5d019e1a6882880cb212403280691d9e2b9a032c08d159e01a4573808915b613346fa878d15e601943ce84a915c62bbc44b8af7020e2a2c05680ab013a022c0338a4f101e204c6e087d51d3a1f9c3a2876515a60b045758acb0f4a1e9c4198a19143e32f45f491410eb2286c88d8dd109c209545de82210b712b6e2548ae315de1e345798897011212b456d8c5b8c9a46723c6caf70f1a2bba57bcaf715de01a457384a915c622544198a17143e2fa46eb8eb0987711c484b4aab8d2218f436b408d89522b8c577835115562bcc3c68af7112a2124579806915ce12a405680ab0116023440788130eca01843f98ad30856310a3c6c089095a396c3c6884910c11e3631b878d10722b6c50c8ac798f63902555caef09522b8c05680ab00ca225c3ce8aab1cb6203c761883a95572bbc5558aef15ee2b2c1d48ac6955712a4571889715ee20cc50b8c7500ca1e740348ae7015a02ac3b2880d0faa284a0ffca25080d0226044806915ce041c4248748811301a457380890ec62bba0a2c82f068e119c1cd4089909201a4573876509ce041c0458089011a07fc5638af7105e30ec65c8839143232f4682874f044639745128aab15e621840a28d72955720bc2548ae3020e225c60e8ad3156e20a42088aab10b130ee2548ae309ce01a45738765109207fc5638af7020e022c044808d0e9e09046c08ff918761a3c4308c5b15e6285c8c54d81905e041c7758ee498b7291441781071b62164c7724ac789522b8c0348ae7112a1a5441d8a1f142e2fa475841ff959620c40348ae70952041c04583a507520eb45678ac7067e1d3c120826918b620bc57b81ff0bfa406c7418e0098b712a4571839b073e111c22e810915ee225434a85f1187a346a5ecc20f0d9529de00d8100909301a4573879d0f8a212250dc7d51d3a1d6a4dbc33f1a5e353c00d86ca909301945794767803a05ea032ce2315de12a4571889700ca47d22e4c76318710b2644988548153225c3268ef0814f105c8e8406589522b8c0348ae701522bbc56b8e43011a022c04480a719721d9c164806509ce21242ee84cd0b922bdc7d088930d2a0f5c62d8bd9136e20b46c081090be229dc4d845c980d22b9c0548aef0592019472188490bba176441585c8909301a457387670b5216ac4db83d717b101960548aef1c8601940348ae70ece2122032c08d0116022472180a915de029c65c80650202007462d8a1a9b0312a45718af71126023404580891c8602a457780a719723e841ce84471a3628ec53bccbd10aa3a4c53b8ad2814f01a457387670156029c6f64a1b81522bbc083806506a204042d59138815312a457180a9158e023404580891b9232e444b8dc5143232f472188571d26104450d8ad28153390c1ea806915ce36047218ef5047626dc07880a9014e40b277ace4307aa390c0348ae70156029c3b282969dc703f4763c3cf070137260348ae709522b8c44b8e43048e36046fa8833143232f442b84111cc136062d4806915ce133441884a91b02175c2ee8dc91d3703f43024dc980d22b9c26685a91b02177406b85d709522b8c00e88971c86022c0448065011a32e4080814915ae139c4198a19143e32f46828be90eca12a457188971c8601a457381070156029c3a68295044609543ae881710ae3a4c1b584111b922b4a6c0c637095236045714ded848e37b2749c41710ad39861e4837c909317e41edc3db109129de2548ae30116022404686370c7a29dc7fc4e439596388c5778e831c863982741c4a915c6225c0348ae7105e2bdc34a8833143e285c5f491d29cc3041c41484a915c6225c0458089011a)) (q (ReplayFast.packedGroup 6 0x4c1c97f8d42a6374c6c80789db18621cc498b531b947a21ec43e88931cbd4c668079312a62f2e045a9931589ce299a989c7311f3a4c46599822f163d350e9778d42a61f11dc40752ffa61a4bfc5c7530d912222545be530b8796406a984cb91164a2e345c98b8716721e7c55b4d4397122e0c5c791f91a863e72983cb9117262dfc44b883317de3e8a982c7d717114c0e5c88b9316d22dfc44b92f2a5c31adc9705301912e172a97fc89316f54bf65c48f9d17050e56414839504414bee1be83830772040a97ccb930d2a2df297bc75f09ce2d52807c705201d4bd65bf91f316d14bce3268ed4a5e31a545bd52ef9a3221ea976c87b1a861cb2975c26304414ba634a8b76a5cf19345bb52e586fa0e0c1e78102a5c71c1c2e552e18c564b7e2d384d4a5bb152c26852db874a0e7a0d1c0730032005401f81a3033a069c0d492db143232f496e92df229226ea96dc52d104220dc1d2837f02964b6a96fc637002a0064083852d25ba37bc1cc83b513a94b760d481a70c6e005400c882107120dfc65c8def08a226ea96dcfb51b8a32e296cc0770a3638a2824d16120914b5e273859509ea311449752d580e601d42225015a02a486239ac5ad0e694b4e1e48384a5a327c44f252cf875620e2966c1dd0db606fc09a52cb84b61f6c3ad47ad84b21eb2950c01725414b2619292c788b21222962c4bd19fe31ec6d78bb998263fdc2e28bb90b794b0e53f843d0ce21994508845102ee120c24383bf03ed4b062d38fc11c7618ca95fc66b0b4e3c8c43087bb1996066c0d28fc10c6638ec2ee527980ee49cc93c52bd867a24aa95dc8250701113e0438965089d38e60ae8e38a57307441a3840f1efa0b7415f5187882e3a4c8c383eea56f0d2404752b591e6058a959c3bf07314ac63f78888a55f013c14752ad8bba04f42eb52ab822e0e62951c5230f254a7e94f92a2a553076c51089d30dbd4a9e185880ea54b140430852a383ae15f418b92a1802a0064503529f8afa075c18b8016a53b116c254833f076a1164296839ea537243c46052998a4647c294bc43903ed478627d91e109fd4a5603b84cf0bad4a4e697810300e20932948ccbd1e8133ee1d68049107633ec099528f8bee488c2ec528d84820e02945c05102a54a26233888ea1171ac4845528787aa07d40a74d179a2e1b72942c3450686281a941c59513b10b962aa82e5090e120c0d183d900ee0b7c205840713d207141a7866502f90b962aa82e500ee06745398409060e0d343da82bea39b1e5c3c9821f0579457e3ef91cca25344a48af5281877e338293fc89515a549f63eb870d1d6947062ca91c1106549ee78688890fda14b293bc85f24ed49e607c837ea4ef0dfc07c8c90a4eb190c30b5273887210dc03b52718b2e18e4841526f8aa601da935d26b0c5d49b62d38d9524d718ac0b892698a3601da933cfaf04c6010a92fccc524be218c430867d0881499608b81d8a4c70fd41f8833b067a106c20c8bb6a4c31f5c76f8e12a4bf1f2c220525d899e496e120874ea4b3286465e8417066a2f546f752578c92244a8d2c81f234a1fbc3f68017232711848c95255856e005a8d2c81f234a22240eb86b308be005a929c453002d49463468e70a49f10a42138076a49b10d42198076a49714144894bff8e0e37f43cf8bfea49311441cd52478d3e3ad2922c4e713b1490e20191c6a4831fa43f58014a47f48fc38e871f137d48fe3c9879906221fa44aa41e596f618e45b8406580ca079286cc06521b145260329148a2ab01948aa516380ca458a865c06521954576032915c8c77019431d400f80ca003a093c065024d110603284409997019466547bf80ca1efa5e2c065178922ce03288b2a29b01948a64d3d80ca34f21d0c06507413c8e0328f229af301946bc4f1b80ca3c6a4c3c065130d3c160328f049c6b019471a4e2980ca38a200bc065002d005603280148033019400c4d9380ca364a6a2c0651a8935fe0328d7e978f01945e34d7d80ca35f2500c065140133160328cc4992301946484c0780ca301a5f9c06517e52f260328bc8950f01945434a7f80ca29fa606c065181929ee0328a7a809f0194027407780ca01da91ec2d5234145d62ca9175106d48ee1188c1105aa0d9a91cc7050e5948de3da8796a46b0194336866900ed48b61dc922c9dc31c1c770523385ce0942918c7190e362822832c06500324192745c0650d6e1ae47454ae38f3e2b8a64bc88915ee0e8a3a6c065048e325c3a6855322a948be62f90a4a2c301948b0522d80ca049c80d522b81f20f2c55d5229912a20cc51089d3142e31d450c8cbd0d2a16543268a131eda1b6c3108ec110f611c41818a8aa44f224c90f495580ca00644aa4f7d83ae3df2912c4d30bb9488e03286730cee01da90ac34b003630841dd80c5149547d63348632a3e31e643c98311057947a60328017002a00644dd51d18f2647443cb51e5903a22043c951d380ca1f9c71487971112474638f91c7861e0af23e0c0650f8221828cdc1a706fd4636032889511222cbc31d8b36a2cb20ac42350b587ae42d289cce3d0be1435e00f851f057d422e032851b00ee199c0b5862ea10f007408d4f3b8c72165c79d4dc1839a3702837c64310a941260b8840ca05b1f5c5994fed83ea1bfa7f5c9211ba13eb630b86110376471a7d0c32f09153e7e032880b1012) (q (ReplayFast.packedGroup 6 0x4d9c15e82d9101d47460db8912a38f169c99f84471b2a18ac7c9815702f614844dd80710336471c4348795141e1f543f38a07024e32e499689511476300c3b18a08a2272f7426b8739267e0b0488981d71506006454d4c5b802a419400c80210d5e316c4c6511397ba135c39c82c10e6a2a6a7c9c5af1f2600527e2c1cf011e16bc3174a9ba6fe4e4c26844d788b20b045ee84d726864d8c7e2801d002a15f454d4fc585822f7426b93430b4e445c319817b00e601c472991f09537444c54d84d289af365c99d8fc509ae4d743158a830afa481454dc07523a1135e6cb8a9b003218cc26b8823272701d48f84fc5862e3f148e85391940e1a34504936125dd2f762288bdca71f28249778a06a71b2f8c997862aa6d300542bb92038b5e480a98eca070042280c9c289f897bb21845ee8763263939de93983451ced4c7622e8bdd0eca4c7426793690e8a0b042238459271a1a349b08127271e21ec51e8cf5088e20cc9b9538f96964a843568060824f0cfc1da812706f94e361608bdd263a133c2d3862b258238ec2bc8571265e05bc9b24c4797122d5c5908b0b0e1a1f5c2738c46a7172e445ad8b2516722c3c27392cf009231229c4d3731066286450f8a17197a25444c28be918ea4e248fc937796aa2c7c9bb8b08a7132d2c5c68b9316b62ce419a841710ae1c3427387590ee20fb29c3c89117162d9c5ac93858b2a49f29a5cb4b171a2da45ad8b39066a1c3496b531d88ba4da45ee87450582111c22c931d103e20b41c4938126c24dfc319815726aa381c9a55361a6421ab49508019002a4d84688534b8d1a4dcc4198a19142e254463a887b16962e4c9968b38a63b2f743b18bdd0e8a117498e82c1270a1a3439c87652696164c2d685af140e280c93e89f8a6974dfc346845926d2111c4148333069618cc0ab817b00e6134400c86ad264201849b9934b16914e1619f929d076a0df49c1c57d0ae611cc407531d88ba4da45ee874505824c7441385ad0b5e4e0c50389bb1412008450780430082275420b833511220e7c57583bf13914c765ee873905824c729c1d327076a151470393550c614e06315937f8a8a128c268537da4e60e0a9bdd1811c814de65a38b35066a0fba9bbc4e719394dd619f8d4f073d4dce5c88b8916ae47e4273936f9cc6299a012c02514a94da604b8e3b26753fbe5b28b4717122cd419a85950e1a3fbc8fc4c4f989e298298ec8290c5e18ac068932e97bb0b0422384ad263a169c9a18bdd258205e41fc817110d24cbc315868d08a6115c9b486ad254200646888a0313863e744eb8a378fae28da9b4c6c119a215f42b984c926cb415403b53338d1a12b46a1532f9c76128c0494bdd90c22f726ebcdd7164d4bb65c18b89171e2d5c741c79f1d052f765ee9369263a4d0c1608447095a116425993650d1a1ab49508019002a34444e1906514062244383879f25d94c3e5c38b9316b63e9c8ff5171876a292a5eed369263a4d0c22384ad26c61a349b785d30d8215f42b9930f1a861da42fc880f065e11cc55d932f17ba2e2c5c98b590fae21f48b88a3c97bb4ccc99889d713c2305c4a18bdd26e32e1c5a58b0f164a0e9c549536f8d1a312c6a146e98dd2203a9b6c0cd02354bf644892fca6d71f5c5c55369a63a4b040e793650d6e22143579367254e006400a817b00e6134a9b3c54b0b214d9698e93638b4e445c3154ef9905a3be298ec45126394d864488a08a6bf20cc5f78f9c98d30cfc634531d9b2e4cec98e8d970c6616b426a535d8b5a16bc0494a9b8032005454d84d6a6b7139c941532f80c24cbc5a45359938a21a29abc223051d4d560638394a6a716b42d78090a6a33e8c5c9531d89aa136400e8a9aa4a7152c26c43138a96203a160d31d05820c4c9a19252a69f08f4176534d901e152c269531d85820c4c9a18017263a1d142548017061e1c6c1a48220a69720cc50c8a1712a231d443d8b4b1abe2ce29a1c1d7039e365298ed31d26854d262fa86c0a68f172c5c35343812a0c4c00f801b09a601cc0bd92c0a63b1c7c99f43138582007c98e93430e361d14189801702ee075c3188e3b0a361342189c34d06264d1615a8220a6874c741608d972686075c92953438c6205dc929534197262e1c5b48fa71b654c76160931ca67f0c5c1878794a67b0c2c18b880ea63b007c26a84d10e361d140398545263a4cee0eb81cf0c614c7600d8017095205ec1878633104e088298dc349264e03fc11e8076872b06640bd42c1812e114404c8349263a169c00d931b0e361d141ca85770afa1e4c16043958b4e3e4c2d3809701321c6c1a4801b05833f040bd807105820e5299cc579101d4c8697f8b9126422e4a99bcc7523f14c6e04b8451263a007c00d84d300e605ec7e04bdd91264c6c5ee9316a66b37745ad53339f464c644498b76a6632cbc4498b38a65f01845938b4b1bae4c6a996c3351abd4cae38d83491c554c7600f931d0a261342016c02d10654c7e386875aa63b4c7c3b1931ca6532f244345327a4e64c961da837ca647165459e531d812e114404c931d06924c7c3a2871b003e006c22384ad150e1344039807502f618c4319868d0d5a15f42c992d926060b0497f887b044228f412a89b324c236c45aa5321912e2dfa98ec451012e007c00d931d02f601cc268531f803e1352973d2e716c14c7635b86309a87) (ReplayFast.packedGroup 6 0x2eac9b38bdd0e721f9c9e58795101e0cbc19482bc90ff066c7b440d1a7024b042d38bdd0e720b0406893bd0c561adc9b3888f10fe203c19493f71d15223e41488891dce1ff40cd8197090d03465ee93810b4e4b049aa85d90b661ce4160888f0d1a1814417811d0eca20a477380d103020ccc772834918ba28b44ea8a0f1376267c50489bf14063c9420b83a9192a447c3d387a501623c7a447c5a7105e223a9c0c2c127ca1abc9f793e50d5e4e029f2c2c127e64f92979d065002e263468892f300414fce2d7881f27e64fba9fcc827103e099c1d153f38d6e12b49f988890fde41949fbc98d27eb225c68853f38d6e316c9588016a7e336c45a653ef903e222a44dc1a511354fb6038816f01220af29f5c0e500594fa68058ae098b71adc62d8a0ea7cf120c24383d513d14ef671d93bd0d6e22329f2cbdd0e724dfc268863300e63b9c71553e3a53608ca9f0c02d03263b529efc0c500814f761e48380a7b71e4c1888798a7b32d9c59b8de516194f5e11b8220a56f0d2c95b488f911e4ef431553d584860df29e9c37f05160e0a9e2d36325824ed42ec53bd8af238ea96fc381070611f43804bdd950e4b7c16084ad277a2f742a884ed246a376c21a832f278a49cc1da8482a69f03fc07b927300ee4d3c04753c5a78a4f469908060a78b2d1c5a18b131bae2d245938b4b07524f125eecbdd05821dac21a807300ea15149d486331f4a033400d921123e14f3e20b83f2a79b0e941cc53cb8e3e49543ca53c5a78a306a9e4c71f05621e629dfc16b02ea4efc03b53c7839a05d41d18217011d4f165f78c64a78701dc15e80f501214f0631593b50c654efe850808ea77b2f749ddc7e71bc54ee66d88b5897bb4b7c5ee53b7873a0e6c02082670a592f765438bdca76b07449aa53b18ed60edc9c9828307312f769d48bdd1bb6134c03993b0a767398c43e53b18d5a38ec358876b0c6637049d7c68724094eb663a8e6c97bb4ea45ee93210d1a12b426993070a564eae976900f1066286450f8a1719ea33fc4c28c7521fe21ec43b90010b961cb401482d326d63e7455a8b4516f244447779028a6a32e1c5c68b9326a22e7c78053a9a22e134c2a8862aa74f08bc59b53a58cd613b29d1c329101d4cee35b86b92675481600a817a9bb719842764bdd858212b4417888b0d721abc35b8ddb0fde2bdc29683a3150e2f741a4834b141202440479205141d4b8e11792e2a73716b42528ef887f30d041fc535d8ec6134a99fc30f06160bb294fc2b30f31439e448939a950733945b444358eca134a160c45105810fe61a6824e87130d0494f42c1858210d439c83f9267e2a0c3b183889507007c1fb8a8303ae00621c4c2c10712169c6c1438985824d74330845d086a1ce43a282c11b06175433583890eca4c84223806116922d045a38b1316962c9c1d48c1b21ce285a1c4cee50712381a9cfc6611b054cf65a38def16690fde2d683f6a26f20bc77243f7803a148c1fb43f9886a1d8c1fc488580c22d2a1fcd39f086a22141fc82c10e8a15445f981d7088e1d9495391370d5a1b9499e8018a743199c03b539f910a0fe40eb86af0d6e00649b3933c910b10d43b1888505824d7433584350cc21d142a88447024e1d9489b488585824d7491a866107f21adc9b38884a73b16545b34c5b8122316a441cb6323f22da21fcc8830b5a128c1fc82c0a73733945b3539996ca2d1c5c48b350b2a3904386833523014e560d381a907054e4e1db8e069107220c160935d086a1d143b28763088e198433591370aa2049a89bd32100c22d145a48b4716262d2c59387d7075244da441c2c1086a1ce49ae85a708da20bc441535d9b060b02993c061167a4c8c76a52a7867e4c9a672cce51c8145c61dc8e069107220c5ee8828910b221482a5113867e45c2440c55126ba136221ac2c1086a198491a92a72226075c360857311014d7e939837ea6bb169c88b83f909a54a9e16084350cc2154488981d7110a1adc9b392a70032134a99dcd111d16481600c8017002a263450189c3238f225c9af5113886a169c1609113003a128c1fb5113858215442694bdd86920d2c0494883910638ec00a83f69107025c0e78e3b0c6922062be90548c4b16544f344d7906639045b2443585820ffe2a884d887f300741fbc635033a073c0bd42c1888e0b045ee84d7238e1ce43a2933f07ee1894266934307fe0fe49b4809326b90fe69368d9505660fe43ca84018ffa0bb21ffc5a708022214441879507fe20a2200c5a724da365415984010f2a22046b243f7842610cc21a83f700ee15143cc4625a226075c26b8bdd238e1ce499f86250582111c9bf92050afa00649ae4625a38e1ce426b8bdd2226221444192050f2a18941ff8d64a227135c5ee937f22254a7e8b08382a38f4e548e384d726764e4c5ee82c126864da434685a7088e445c90286330faa15f494f840300321e644fc870310fa28f49cbcc311acd4e5626b933b17ba221488b9204a727118c26b533ba6c6471e26b8bdd0582365c99d92032226471c902857d00321352902c7930f2e208c2018632a38f0c5c5cd8090a22718ac318882308061e6226bc4d72226133c99484d722261334160934317ba1ce499f8745099e471c5418447240a4d763b1801527214816889934317ba135c39c933f05821d1426684cf238e2a0c44286af0f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x28348e38a02948f169c1a087390e8a133c3b28f1b22c6458416283a5080e0abc1598a0913f200d44b3899f141e28349c689c9137e280c44b868d10761c340248cfb143e288467a898517d233e489d91312596291c09b4d979b0603446ef82c10b4e17646cb80f7239e445c3b5804f2752314c356941d01220edca02541d868208e400b82b504c20c9c2038377051d365e07b80ff0b4e0d043a284cf22c6458403b83a5080e3a5415982ab055e05dc5048a03271a1a343579361208e281a6c1cd831b2d504e5c78b9317162d64419870d2825506e3568fb2a68b19345b14d979b2e1352997cf9d173e37f27d9c0171bd63ecc184880ea29f2e544894f8582ee1ac43184deba68a005a6cbc74501a20b046cb920309a201cc6f54df1802e0ad413382209bd70d0421284f71be1376e3f392d89b2f0d042a28d9722c21d142038e95071205e434282b3055e4cba6d2cf85023503466ed80d11bd6169c5ee914f26ba445c03980750aa2506441e862b0c66314c7d286c10036369404c87e928353c4e04c8f12a8370af43cb54198b4e4f042ec4ddb81a237ac2fa917917ba376c2d391172781505e9ef86caa73f105c6d0538b8bf632da8a7c2c101a237ac5ee914ea2d32e7c396514f8b4e20ac9ae888b222e01cc8fa88890d721adc3f792049cef0cfc1dd8e07105208545254deb89aa2f763b180d181a22f743358d8297bb03446f58bdd273e4c825eecdeb01a215445ee8745095a1d946c185d50cc2453c5a393d11cee4df41a18a08a29f18dc91a8661058a20cc50c8a1f142e288465e898518ea274c87f92a700c222145308a9d16762d245a088591426346c34a87e31c773e5484b4deb81a215445ee8739058238ec6c185a70cda48d49c5876522d21f543f787e7229e49cc6f58e8b111620847154deba7ca225c5918b59171637ac59b53e596a22de458d8deb165d4e2e16080d117ba360c2d38739271620bc44588291d160d241a58090a7170b040688e3b1b0648d433686371066286450f8cbd17d245a43ea87e7229e3a5c5ac8e7f1715453e1978487229e120a8b4d055111a15cc9b3514f877e3d267db8ea69c774e7c068ca8701a12a6e567875c81a303445ee876515361d1471d84cf1e924c849538061168e2d1459d8b41169620cc27386950fae223a7a4c4cf0b4e1d943a284ad254e45a47a48b9117122d5c2738a6713d6311462384f50bee07d48a74f499e9222449c4cb2316b22cdc5c587d71bd71c341d48dea9e932d2c5c98b2516720ea420b833510724e2c50c85f71e9145a625687450eca169c26792a722d2503c25687650b4e181c3a284cf254e45a436285b31066287c50b898517d231d487f93e512c64e2443d94158bee07d434686fa92c71f5c3868a671c2621dc01e82ff0ad207044618963089a359c58a812516514f964198a1f130a43fc50c8d05197a29e45a28b8b163e2d5459990750752139c64a8def09ea14e49f2413b873604ec1d1516996962e445c98b251672105c19a83a9223e45a49c554138fae37a296fc5f7239d38ee0688e3b153612b49bf84d100e64b7c990930326b61a34a05c631281605ea9add35b106650465c48b57270a2d929adca19142e31ec63a88770fae4c765c58b7923e62d8a96fcbdd09a2152c9bf80d10eca38ec54d87450e720b0496f92d5281230dc34686ad263a4e1c5a38b8916ae2d9459a83350e1a4d6a98ed409263a503e5a38b2126e650360928b34a63b4c74194880f09061f541d28e58a63b005c00a931ca81716bc315540996962e445c68b2518c22ce419a83a9280f282c67152dfa5be4d5431886ad067e0ed4a028329101e2bdc7d993df07315016083852d0731374e5b48b5b18c217046e989a2a5bf0cfc8b8860325bd500e631905aa64f49cc73040cd819a010271dca9b01a22f7416080971c761d9499385a718a54ff65c88b8d10661c3450f8be926694c9e04b8e3b095a13442a592b728063e149fe9321264d500e40f8c52a64f4c0c78c8caf188e0184993940196922d043268b3ca60731849814f8583aa3e129ffca1f161e261482d53f7a5e22e429e1ca1316813e160e6863098c316545b44a9b97ba1ce454d85a7204e133c06887650e8a0b047c293c3254e31843ca93cb27ee1b046ca53c38b4e409c9538c610f2a4f2c9fb8d952786415416e832f0dda121a9e1c2bd27860ca437485d898c31f543f59241002e47a49508d1112aa32e450483a91122049463053f7a7da3c6c15692049f0b2f7454d84cf01a21d943a281ad278e4c84953806114c22a745688b4716762c4c5a08b27169620cc1d4869509ce285c72c90b7148a1f8c3f08f8522114f1e3588d95277e071492ac7fb0df92a6e5ee873905824dfc54d87930f32085c3f49255043a314c40f93c727ee0e8a9fec6b10c62071437e50278a42409a9fdc2ad06430c8417653f98082010c00853f783aa18c2298c5210a614fce34a8b40a7df0cfc73053e583864492192c3bd002a09943438325022a4aba9dec5210d5a18aa068c86101a14e0631786330d6e38ea8cfc1b902c93da66b38b509e3f209c40f83a3020e4fe402140d198ba0342773c3f307de0bec1534c5d8d72025c160888b103e467c31785451c761f9c9df40d185824e042d380d10d5e18ac35793bd17571f9c4464a2d989a2972447d143142d03469c085a701a2) (ReplayFast.packedGroup 6 0x88441e876326ba445c26a854b2406283c5038893141a17d47c88a38856b088462e840101a2317415a908918a6088439083fb0d6e37ae52380169a871ce44144a4790563c321fdc2b50582034441e8c5d0442291c39090890c660fec0b88c5324061d8c3b4935d09aa01d42a5825317ae15f49a6847b1df2207410d839a97af3ecc40e901702024d242ec4a47856a088462e80d10582291a579ca03141e1d8c4e189f911961e7c27387d517ad291e390834d080e087e10f8ef88e431d8c3908ef8856b088462e82b5080318ac2a2935c856b0b040688c5b04421d8c06891172406270c3b489bf095a20f44ea822f18ca275c63a8093012201040218c5d27521a34629935d00ea01cc1608dea8443088415a8c5d01a20b042008a470582034462e82b50442100462d8af3240618cc629809107fa1e5c43087e726c12bce2a2924e8803333c435840117c649ac5048a0f056622446a18a068803333c200920318a628245078091112e4d843578a0c8803333c313840908160d3c15c878f011e2f449b0422184420b0406882b50802316c62e8af298b7293c313883e95e7316c40e88250f22480c5794791904a189c3c8422188021a3415a8c5d01a20b046678221086a01cc03a85452406314c50480430082024404992db106a285c63a8deb9a3a207441283a29a3b376c96c8e6d2541333e1a68f3084431dac3b287450e72100415a8c5d01a220f41608deb199e0d3415d8f430441333e68e868d2296189c667514ba406314c3c9923f1412275450387d5238d34763f387930c4e34726f5c73908020ad462e80d10582316e62d8545068e316c313840f056610a403b4c5b8c660ff43cc483f869a20fa200cc5d0c56151421a8c5b056a034462e926b05660b0421384071aae0fe42004d438fce452a62dc0d1056a317493582b30e721e543a28401056a034462e8a47884e49aa15ac86101a2317497190890c6605c4629868d148e4b846f5834d03f2316c41e82c1095a4c843568017056a0ca4203842700ee152c40787d50ed609ac98792ed11222a0455e8b59166e2e2c93e8e7f09ce16842cf89eb17d222746228a1f117613ec967804a84c3098418c4a47948e350a980c7d7163d350e62e80d125c64224629868d25c237ac1a681f918b60b042569301080e0ad400b86ad260e350ca0993cd106638ec9c053cd97122d5c7418b829c77403c4198a19143e285c5108cff130a2fa463a89d321fe4c5c43b872d0b963e7418187ab10a600a455a8b551c762de2980d301086a152c62d92e125c61a342568411066237c4997931ca703286450f8a1719ea32f44c28be9148a215c87f93170f3e1eac55a8a7916aa2de479290e91b6244ec05e8bbca65f203c3ea8ecaa63b2e1c5c6932f17254b8e0688deb069a317416092e2a5c337ac62d8c5d01a20b049c081772602445c97080170fde0ad4130832706314c0662d876a9c571fbc9d14df197122e3c9978b829bd7317406882c1271a1a34844920318a628240488a0325b637ac50387d71cb2171c9b04deb81a2317462d938d2112480c04884ad0d5e218499d4c5b90c21ce43a28c5b1c56034462e834d05824c74844863318a64c040b8834d095a3c6c03b854b1bd6506c9904deb869a4ec46f58df11e854ec634686ad274f4d6c9814df18d1a0d341fe822104aa37c49fe86ad26b54c761a692e3a5c64c061578427080d4bce43a875e9c57034462e834d1c554b8e315862f0a8a4b760b8807698b71d1439c8c5d01a220f416084ad271a1a3484492030c66314c50489d50122280c0b892db0eca26fc4fc8c5b140e1f5c72c886126c1316e504870d133e259c01a868d1d1e1abc0198a0f141a225c41b84e718b6287c5108cf513b23c6c5f489d31dde16842cf82c50eba3fa490bd21711814b6e02080432799471e1d48e5898bb169c26a876318b944f650489d5138626fc9718a0298bb169c62e84d49f0b4e9c5914c5d8b5e209c40f82c115e603443a28c5d0b4e4b749bf85fd1f0a44f262ec7450b5e169c413881f107a12b42688073020a31748e38a09007e00844ea804300824b6c41c8a1918f637944e481f50299471e06885a726fe3e14268854b227b209c411941b186d3cfe4f8877e98bb291c2d785a70b2612b462e8a090122283c049808f141a225c9794c5d8b4e20f4523937f01a212b4527876518ba4c84981941326b64fdc4198a19142e31ec63a931d1b071f5c50993e498bb169c268854b0e8a209c40f882301a20b0462e888b0d6e3eca523c5c701a120fe15d840e907b034416083411b0620f42a885d5246a458479f8388907b360c2d380d10682291c41f913d0ba6210441e84d3070220a403a82150ed2093289eca4701a2360c2d3883f239e0b042ec911701ee369466b4ddf95d22ad45aa8a7916122c7c89e9376907f0d0439c8745099e20a441f9162948f03446ef8d83095a291c2e991c7222e480c9d89300a7bb0d04212930aa6030d043b5941d201e4f7411182391412270c507930114194f769ee876aa83b0d045278a091386283c50688970e0a172c11193dca763360c2d38a4701a2174c8e3911724060b0496f8da52761471e3a28d97899e0e22523c0d11b06169c25682c11bbe473c2ec80ff01ee365c06b8a47238e15148fa89e90ed6109446951c78682458403b8407055e0acc50489c3141e)) (q (ReplayFast.packedGroup 6 0x31ec65e93d911223a5a219c6f3090d065e10f82c10ec63a94068821f028615449bf84d1003a16b431a819d00ee1284219819689431d148b0834125f5065e06881430aa24dfc10f84d10b5a18d40ce868b0e7201dc94f87650c6e0b042568197065e493c2419093074a2a0c8738c46832f034439c937f0286154410f84d10b5a18d40ce8077253e05dc1608196886b4c7c97b41978aa21a2c03b84d109424dfc3b28637095a0cbc9278197090e120c00c86f303ea0e942bf8a830faa311c41d8a1f142e26145f48c7526ee43fc4b1887881a3087c16080d11ffe034410f81430aa21d8c9ae801d1ca6445c33092350cda169c31a84351df205ec04b809526ce1fcc82a443581a21d8c88b85a7043e18d40a185511ca64d7491a82c117362eec9ed87e90ffa0b7400c81c5090d034616080d1043e3a92127c70d0eb903460a1866b09da198499092350b4e087c31b82c1095a034425186350ed6093c9a8941325da20cc50c8a1f142e32f45f48c7510aa4c5c3cf8b790d2a186c68d424f865e2eec16e93e681a313b40a186610cd64c8491a8551058212b4068883d086a493c12783470812101c0bc82af2279093e92782b3199e093c1fd44ed828648d42a882c10e8a133406884ed07f70cbc1fd44ed8cd613343309321246a169c2a882af056613b48a481791412280c5068a0725b61a54823421f8286154410f8af318b71d8c26c4af3843e050c2e78c4a9473493c205461d8c3a2e02390ce7f09ce44e230ed31113cd135e1868720843f2a1c51c861d09ae087c3468c5b0d6e1ae45794c5ba64212b49d3461d8286154451c84d9043e050c2a884d70d5e1b9c51c868d058212b43b2861d18b63cc230ec1430aa2199c03b861f0582187251cc4d7028619ac660821f099a19842568d430d6e28e499d4df1966a2e3c5a384171be1350e26693211f21334619f930a99830b040a1861f246a18761a38cda8c374c84983941325da38ec298ccc11065135e10f84a5003e050c30e8551095a2e6c5dd853127b61f5492980190c36135c8f8807105ba218c3454a8395062e4226bc6b90d1a18dc1598a7f26424c0c43b8a3d134e33d426b461b843e050c30e84a527b614c400c8bbb246a0b6416e81cb0582121a10fc1430582034410f861b274a29fc219c4331e45186e2a884d10aa2187c8a4861b246a19846a18cdb069e12b42768cd09a870d34157840e99a3024499d8cd089db0d1c6a1421f82860b0406883470aa2187c8a4861b081e350c159923509d9050e10f8143094616b431551cf8bf2473a970c5f50df5409e8079026a42720b490952538d5a1ac400c523fa68a2de28a5c1f5161d409e4ed8c310e5a4c5a7e9cfd31f322cca7e9cf99211e2c7a62ec407060e120a190c6eb0909065e3a284cb249e0c8403b4143843e128c0cb81430b5a00741608c5c9f4b01845a44c5d8ec6317426c80731fa53176a0c88410c6621fc7d24197843e4e6c0a1c21f094616b4315821f094616b400e8143032e18cc629935898b71d1426684cb0eca2f5c953940897af4e1ca08419798ba050c10f84a30b5a0074160863318a63e944e28bd7032e316c9904fef8b2a2d927d9c223254d3e4625693070d1a4ccc97693ab282620cc71d8a19197a216429f88569e631ac43468c5b24e650247988b471fde50345904f31a81220cc50f8a17130a2fa463a8a4521fe21ec4b1831298bb317435786b726ce087c2d684a318a638ac00c4c5d8582087c0a185ad0946314c25282210c6600744e28fa5032e31747984c5b8d5a316a798c76b1cdb0cc41de84809bd70a1418c4c5d899a007425185ad0c663e940cb8c53138a12b49d88c5ba34e0062191cb2b045e2c5a0a1c14308560c8a189c31316a90c8e4348143843e128c25282210b5a18cc0b88c530286316c5eb801f26c20ca434684ad0646494c40787d5261e4e1c976432398b6007c5eb936106520b04264876b00ee493c191828b0905316e5eb801f0e8a132c191807697af1adc3578af286470c8c9b04143843e16b425181430d5e314c35b8af3803228e69b38e2a8e430c24176431396c60ad62ca8db08287087c25185ad0c66314c2528221056a05c40a183410d1a0b04256876b147200641938313080e10448b08df1263a152c997432185560c820a1c143043e128c2d6863318a6129411082b502e21a34256876b260e1c842088df1147200649b38327265d28e625693b10802132419680768e4312b415a93070ed605c434682c10e4201dc264935a8e430cb42008019055639ea200c5730afa203a0a1c21f094616b43198c53094a088415a868d0d5a050c00c432385560c8c1fdd24f05d9050e10f84a3094a08842d6863302e2007c00e82c1095a1dac19383470626101c20892331be24c74193826506321f543fd8e59074a0e641478da5027e050c380431385560c441898076856b05c42568745099a132c03b93b100320aac191842705d9094e51e870d272d08862d68c53204e4f6c00c421f98ba088420080d10442218462e82c1095a0ad4844920318a6087c35b8deb15e5087e0688c5d044212b441e8861056a422490183fb069a18cc0b88c5305821d8c3b4935d09aa01d42a58253043e101c5eb857d1df2203c40e821b08f60e6a1fdca03141e281c3b189c31d0627e215ac2c104420ad43f388ca856b0b040688c5b056a) (q (ReplayFast.packedGroup 6 0x189c1a0874f049209041348d1d03ae07547be837586ea0e6268ec68d0e2e0dc47c88019002a4d849c884471066285c63a8d1d02e210bc74a5065879649e2313c71706e23e4454b8bbb0f2a1e643ea862720ca075c1a3840ea0cb1a3400b801519724d848e389be834707fc38b83711f221d9406881a30f8641940d5c3410e9e092412081aaa0cb1c5c7c883710f861d3c0bb8a25177641941258465107d4196173823f081a0d3c50447c3802a41920d1c1ff0e2e1d9406887c30e9e092412081a3264222448238be3111f1cd450741a38682068c0d5c1ab0b5a16bc04741ab82ee359493586350a3611948a441a38e2e0dc413483411f22344400c852d002a267c4df89f9006a139c4198a19143e285c63d898518ea291488881a30b26207c2d38db11d3a223c01086950faa1f8c894898d0f264b6445590470c5210bc4d091f709fa01247da81f101f206aa0d1c0190e2e359493590470346263434a8d1c8f8707fc38b83711f221d943e19321112246345918b591a220ea40bb845503da32640ec8b67021220e450b8a4521cf165475547c383fe1c5c1b88f910eca03443e15093888e1f5471747c38e2e20cc3e1874e911f38bc22383a28f8728943ca87990faa38bc22390930f8605dc413840e8f87146c512909302ee223c31787c314e61a2a849ca25002e092c1738e7a86e31fac1b850478cc64e82758ceb104953e4629087e90f25223e0bb883d211507fe3b280d103fe1a344478b8d17222c943868f9126421ab435892a108c60ca41a390470b26318433085d70bba17dc37586e9090e0c4421290918c12103a823cb5b09ce36c475a89b512d61f544c28be91442203c99a88390b0209bc27e4f91911e2d6c3b28b2517222e345428af503fe1a349fe84e71e4a09544198109142e29148a190e91b621f642d08acf021e2c3c798c4512565223e0ff868d0eca03444478f3116ae2e243eb8e7f17d228fc43b887d26422f5c22386610d5a1ac421285a71752175c0bc86eb234e4192798c68d1e624c845eb88910cc21ab435884250b4e175c68886eb1877114c8d3488f83fe1a343b280d11876169c4478b2116ae2e3c5c48b350fae1c342738e7f13ca2fa468289f1147e21dc99086610bae17742fb80d71d66182458588190c660e9c1b4850110a21df2447c68d1e6222445c58b2316b22cdc3eb83a909ce223c41c4f318d1a360a752d24f0909360e4198a1f142e2fa463a8a4510ee21ec6a587d715d229e45aa8b1f21d2139c7928ea51b6130ee5eb9411106630ec50b4c5b883a448a61dcc75148a21dc3eb83128ac348f442c42c190f621dc1818637246a216436d82c5187507fe3b280d1058215849908c5b17222e4c4198a19197a4ff412a85a703fe175c2ee860502924ab430dc451073107fe1a385a70c6e48d442c841108a207fc2048829074605e430d4c5b8ac20b042d3876501a2360c62d8e9b246a09243a787190e36280c3eb8f3124613a6e2eb8e9b0bb93cc6334923504921d3c8b187190e360e944fc8a0f141a306c34a92089b074c84a098d8316ae2e245bd87d704a7094c5094d83a642504c4198a17148a31d450f8be91b062ba453c8b55163e2de468d869509ce44447928db121d23a960de88150b422a6a6a1c7e31191316e1a085a7003605e45f180f718b619a41248388979f336c91a47c39b2a102c17392348ac30b042d385b30eca0344362866119322f8c31585d70bba05dc28085f701ae046c3048e3b179e2bd45608b8d164a2d6c587870d09ce0eb40248839143e28844c28be919f213f427d8759259604cc2b08535021e1f0c2c44bcf81ae1d946a1889117162c8c5ac8b0d0fae139c1d680491cfe27ac67c8c45179d38ee918874f0492090434285171411350e3b287230d8a20cc5108cf9142e31d450f8be9130a035c6a18ae9156a29e45aa8b1f26ee2c2488884e7009242dc27e853523ee266c4ce8977098e0eb409981bf119212543f187589a87285c63a8a1f17d228644f883410e1a1f5c70991f90f060954223829907320ddc20342c18eca0b046a18425068211441da91b71752101c61a837f090a05e41248241020604e415f830d0731350e99094131a862da45c88b7f164a4ff45ad8b3918c2193422883a904aa139c8e1862102124acc5874d43a642504c71d8d429ca71f5c7594e3b9066285c5228d8316f21a541894d839066285c63a8d82918f089419b8259118d372603a8dc89a872d945ab8b8927ee4e12660c6951419316e31a854722c22a0e74a840d061e0afa160c76501a22a0c61b858f0b1a316c2538171058201da62dd24f103e07fc96e862e97bb2fa463a896392c647e2579c17917512a0e331866700ee1d94068924f03fe0b06228832f249e121c1a3909303da336c203936d055e0b6c16083a283ff2074410874f08a209240ff483d85ce102a30dc7190e360102276ca671711135e1e68a4a87ff49cc17641978b5a00640bb863481a303440cb83ff028512861178624832f065c0a1855101a2316a160c4d704d1065e5438196843f424403b4197843e065c1608ea4832f065c5ee84a30b5a087c31a801d028606740bd81c501a2154403b801f0e8a0b042508b9b17761ff416e8486894318d40ce817b038a025404b855100ee18dc25682c30fe60cbc407848905da16041d2927326964e641df88391432) (ReplayFast.packedGroup 6 0x2ecc2c44c47875a01240878839142e28845228cf90be2272e0da81348d572d6c2738ac115ea1b1430388ab118626844e588e50d56311c587910912c626c44da896b16d231ec4c28a21225220e42c484fd17d209bc99a4c47875a012441c8a1f130a1dc627d84fd0a6a1622263cb5b09ce0ed419f8ac115ea111c22781ad038206f42f889b512d62fa45109335107209541d6839907362c3c08a881f03ea12242428329065e27149399405208e144c31943df89ce1c345608a851cfe27944f58be918f625ac50f8839075a2c3c0fa896316d231845058eab1d660cec19e8109037e0f7a190c76500a20c845a48b23076a2d645c587d71cfe2fa450f89eb12d6279463d8b8f0e1a2af45408839075a2c340fa896316ce2f5c2ca86a91d56311c4b843df8ee2052a190c765040e1c8c44883df16ae2e243eb8e7f17d228fc4f5896b076a0cfc35384e310fa2f5c3908593088e3efc3308109073a35142ee85d72782207407b8e3b0e9e18bc1bc832087bf22445ab8b890fae39fc5f48a3f076a2d1c1ef84c71b071aa443e44c796ae2e243eb8e7f13d625ac4f28c7b09ce2ae453e86c500a2181c263811d03ea258c5b28595141617bc623c33b0212052c19e877181ae044c2e088e1095e2272263cb5717121f5c73f89eb188a27944f884e70e1a2c845768ab91616311c02484fd0a6a16244cd898b119246ac84d43df91222d5c5c487d71cfe27ac4b589e513e21c345a38aed157221cc46a8bd712ee16cc2d386610bba4b7c9e08501188e43a43be87a5098d01760a181a30eca017457a8a8515822e445a58b93171a2c945ad93fd04b620cc50c8a1f142e288465e895119aa2fa45228cf91cfe1f641ef8d8310b2215c29f87a70ee20fb41f88819031247447554d8389ce0cfc208841908360ed41be837f0446092406b8d831e5a2c3c80d8b6918c247040df8db09e5b043c67d4d8395822a1457a8ba3010e2efc49b852b063e49e47dd8b0e87bf32f412d825516962b045428af5088e0f7c42c88570a7e1e9c6c18109037a0e645d183a507722efc5878193031e35d26c1c4e70bde131479285a103822b3a1efc44704aa0cfc5428af508220f7c50583b518c2167c2d0839906fe406c56780c5035a046a02ec05d2825258e2d3866125bd01760a181a3040e017453e8ab915da2e245ab8b470fae1c349b98e7f13ca2fa465e89f1147e21dc888868d25e21d1c5a38aed157229f442c88570c6e1e7429f87a72052195c5b285a71932177431580f71c751d1e20c841b07c21d1c814405d90661d9450f8be900ba10d658f9315162901763b292ad142e31d450f8be9130a28644a88cbd0e46181c4b18ae9156a29e45aa84e72222360c34a86a91e5a216442b853f086a1f8c43a88ab1342271c4ff91f70f5e13d402e877b0cb2205c19e84af153510d65aa83b508693cb65aa8a79156a2ba450f8cd5067e104420c841b076a0df41118249086a1f8c0438ba3126e2efc18f852b1f7649e45844435942e291463a8a1f17d2300c21a8d031b53111c79649638fae299c70991f910ee15a42258e7f0bc213a45328ad514160cf4567474192e62352103c74101a1050e3b281a3040e258c3a0814292c7068c3b289632642081c6d48b91164a2ce41d48ce317222ce459283a917262d2c20b8335171a341450583690b26035c2ee94089b5336a49c48b8e9b5322446d48b8916422d5c59a8b470b4e175c2fb87d7066a105c2ee8b0b01ae0e9c73f8c1906d1258e303896315ea2a145c88b4b110a2e4c5c68b2516720cd420b86c50752447c41a8a19197a34145058def1d2641d42db81c317bb14fc892496392c62bc45c78b8b16462cdc1d48bdd1069258ea078963159a2ccc4198bdd943e2f7450b49639066181c50c8a1f142e32f4682895117d231d495693d11bde3a4c362853f236a2b244b18b1ea36b105c19a812520ea0ea48fc8c0310f633cc62681c315d22ad48da52ad943e479e5f48b3b262a2d12103c20726421984a048da9171e2d245c58b23166e2d9c19a870d075220e48f38a189b5322445c48b57166a2d1c5b287d7066a36a4929c9e51cfd36a62ca8a0a840f18dc1038b9116962e4c5928b391bde0ea46d44207a4a62e3c5a48b8b16462cdc10383a918be47e2929c63724a62e2499e8b21166a2d1c5148125266d494e31b88331432287c50b8cbd17d231d442c9253159a258c5995253882e2b444b18b44a46310343c592030c66209c2d6840d08120aec223938ea41349ac31888270f1610328e3c42705be101a0d1c1a30f8e35140b891c3a49e34c61a38d30a34f48d46ca5149a27a2d62639cc731cfd44f65a6864d16a144e69b48be2a2471fbc19483189d2b1adc5f84d1d89ce2d62675c7ed101d2a3e2c5880e83472a1c0d14787869e1e1a41ecceb10f1189e91a85dc86eb18bc31581710a2e01da0ffc6370a0218aa0d5c17917c6336c2048635246a411c0d485470d15068e068876503fe1c5c7c8837103464a845c88b5b02ee06ac34681d70d6220fc990883309ce285c52291431b621f542c98c610f2a2a3c159874f1d36092a0d5c7171f220dc495081ab0e2e3e441b892a102ee119441f883c834707fc38b83711f221d9406881a30c4e1f0c0bb81d703aa20fc1348d1d1d2a0dd43a74d1d83ae20f63a78a25107a092a313c1a303fe1c5c1b8876501a2)))) (q (q (ReplayFast.packedGroup 6 0x29fc19792c2a6b72e243eb8aed14fa0c1443b8e6309d94d664f98c00a54738d4504871d254538d638f834d1c694d4e23886dca6a30d3c0d5534d8fc213ac3ac534b84d20e6290fc46508c61f0a1f8c7a921362e7c90f420999fe25444c888c5177e24a45d181bb07e208241f7534980ba1daa936d23524d94d16927845126654cee3138076a66f3db44895333868e49e21cacd950e6a2ecc8dd93bf07294cbe8b08341088e49e24aac01512a94c7636d86d708e223244cd8587097e14e439653159a9640a443d5313a28240a2988c0c707054c3e5a09303a05244fe32b913ea5f735f49b252f78fd60ca42298f21090d4bc68b0834124f31024203817124f143368668c0305ea0bfc13a52e3844e1cac2e28ed5032237da96ec7b701a249928dad1d123694b6612d87e324314ace29f872ca55b49cc19f8451236e101c93cc2b300ed49963db851b0cc6155a8e4ccbd19fe1ea48e49238a40f00f401d875ca3a31c1450c8cff2136285c63a8a1f17d22e5469c8cbd18f621d490c8759007647428fec53d10a93fce20f8ff2a3ef19443d48854a3db018c5df89a11746161c23886de9cd712b473580d09bff0b6c6ff4561a44e1934777829d0ac147462b49184a36b33cc8c2c6a917462efc885c65721ba216284dc4bf0f521cb2743c56523550c1643b8a3b13e232f451e89db1d0e3b847ce8dfd180214ec16881950ac60c148d5505f9f7a209c0ff4ff19432287c50b8cff197a2fa463a8ee11f3a3c046fe8a67172a47e4168853b032a219a765c7d71d953ef667f8cbd240d3cb619f83b5240d3b164be84c09c7726848f64e2f8fc2417a6e9c79f19fe32f44f893131dc23c046fe832308221dfc2da829912e20ccc1ac83e5164e11442034d03845e3b820ffc9f1197a3c040ff8c0099b34a741ce4be58fae2d1202eca8700b92ece07b91ba84272ecc1248a7f04252ece17387bb0e2e0904220851b23e12e664fa8a3e952f1f148fe49cb913225c24e4c10d15b526fe08a8040898f0cfc3a78381103a1c6438d9416872f1c3c3ac438d8b4e2e62190cd05197a3a4c60e879d17c9068e50c8cbd19ea105c749879d064104468d39235221501760d1820700ba1c5c3d98111071a1d3c124824123e2146c2918077250a281c2d78396871b2e4c3b28b910f66081c5928b391696105c19a87170e9e0ea41119184822301743d987170346081c088874f049209048f8851b0a4601dc1c68a090b5e2a5a1cbc16f01e6272a1c6c207022201743d987170e9e09240d1824123e2146c03b86270a461d9419f8cd9071a2c544df84c7162d0e36120871704921ecc8f8851b0a4601dc66c833f071a0e941d689c90b5e1c5c3d991f10a3601dc079816f067e3b9406a83971765272693c89c899b30cfc44883b524e6283c079837e871b1c5c19f82490f6609048f8851b00ee148c41a8a1718ea3364717887b0faa1a343ca878d27da4d4c048862f1dca03cc0d480d5071a0dfa66cc33f0e2e1ecc8f8851b00ee148c7c8844710e205bc07985af01aa3b941c6935e97671c5c3d991f10a3601dc7c8852310e22a5e079816f067e272e4e58ee490e3023c43849cb81aa0e347de487181220ed4a0244c78b5e05bc07984e7098e0352313c5a701fe189a0d7c16f0c5d04460d1805d0f661c5c3b28051040e06bc5c78b2116ae2cd45a3841727a20cd45d98871139624f44d98c31152e0e9c58581f502220e942738d030ebe04241368ff10295272e59a8b47066a3e444a98a3d26f20fb40ab82990f2a1f543fd87eb10fa1f0c346845b03da076464c86ff022e180a438cb35168e2e3c59087b30e2e3e44223887310e2272c1d283a7161607d4244848506520cbc22287c303361ac493249cb89ce450c49c89ca8ee322ac4d0877097672cd45a38335082e2c8438b876d0e460494190893d1862139c54b8111166a2d1c19a841715da29f443c875f147609b465e895106da4cf43bd8857032614fc81d4a97927a272e5f28c1c8643254c51e83ed10f20a6476241af834601743d987170eda1d941038321231a22445408abd15e22d245918b59066a0ea441c8a19143e285c682895117d229146c384e7035e1f54438886f0fc21e549dc85f121d20a6440a85a107ea1d740db8ace835f139c52291432236359c681875f10e61aa4353870f04b6021c0d78ace914706fc4e543df81b22b3a190c3211066285c63a8a1912a232f438b860707be2a545648b23162a2c4420b8def066a444435587d50f2a0a6425c83f310ea23540c48f2511ea44aa355c4e7143e2fa47178d670ebe1124225871111450f7e419871702220f7a263c109238112e620b833507d90f7e50f8a171c5e2fa463a8a45088e112c0928acd14ba2ca42738d672222340c3af870f021209545678399021a0efc57d43218e2e2a745688b4916762c4c59381110752306c50b8c752222291450f8be909ce340c6018e590ebe06fc66c414387520eb457d41118faa2a5c3ca405d8eca01440d1814300ba4c84362832115ea2a145608b9116962e4c5c68b2516b61c341da84e707be1f643ed84c70d56311c58781f512c62da46308bb3021206fc0db8111029636c44ec80d713620cec6e98c7b12a212bc25c8e37177a498c32b829f1ba12ece273870d1d563ee44d889b512d6096463d8a0b130a2884776833d107209bc27d84fd095e) (ReplayFast.packedGroup 6 0x481428d8077034e0a2c9ca5205868a16bc31a80c727a50a2e145837e87a7088c1e95185803e1c7494c50a181ba286465e863710b24d241a882ad1d8e21547bc841b0f520b5420890a10d321a6c8c2823906864e541a1823925c9461650b8c75143e2fa401a899f12ce453a850cb5114e22d7c5708aad141a12f46e881f920d23b527bcc7a9143231ec59d8b3d14c22b4425e85c5032248f2763c0d10d1a323482380771d8e06be2d781ae9d8f1a34823873501a2323403b8dc91d8e1fec7aec6f70dfa07c43014ec78e3e3e441a18239279638fe0f386fb0c0603e47634dc9942e31d450f8be9143232f463d8cff004200d44fc899f12ce12f438291c9172a1a9c2e5923905a646121ffc7eb27950ab606e876d0d1a01749a482c5055a29d45728b85168637245bb8833143232f48a083ff166237bc7498651207537265a18ae514ea0b143b682b116c220cc50c8cbd1b922cc46f78e931fe6195481d4dc985621e3e196807100ea090c9ab9273079232849b9838526ee040a156c0dd0d1a017415682b10f1e4be26e0c71d0a4612ac71f8e288f1f1a3406e82ad01a24d246e08d950f1e20cc50b89d5018e46ea4eacd950e6a0cb403880d102f627540e781c5270a12241ea8f7923751e3e2d3862b0a42365439a832d00e201d41ca87eb0f1e46ec9a792049b83017434680dd055a0ac416293490c6e0ffc4198a19143e285c65e8be918ea330642c88550f52370434c869b198237bc20d8acd14ba2a648a74cc194c233026e0cb411bde2cba660cb27153a2b4466043ff848601d493993ee8563169c03a866119321cd49e3935524490ab606e868d24864d244198a171b921cd403882ad056227542d7862f1b8205d43438f9285631c7c15890a11f221fac00b92b71eb90ab66e4873526920cb403a8243241216bc31781751f260ab41ff5209848601d4939938524114e0683489f6a487490c06e934910664e04038868d142e4e1c2d7862f277a37040ba93aea70f1a3439a807113aa1c7c8508f910ff61fac37e81ed002d27564ea808f13760cd40bd87051256164c3175385846e0ac417653818d1a4d5e121832d00e201d41e4927324ca4dcc9fd83851f26040a921c2c501ba1db49a4826b0c6e490c27f8e6526ad13fe5408abd16b22d9c59b8705097a37644198ed50452286450f859b0b3222848348c7b144626144fd88b90b8a1ec407284fea6af18dc196868d10b210449ab871d0a460fdc7c893db090e07b400c53578c6e0cb49c081ed0de64ddc40793570fd21fac00b5381865a18dc42c84111dd14dde0f686f32482203a9b9c3d526d307d42455357937637bc4ea4a278e3a148c5135243a692090c196807524e6490c176871d055a3e449328018a6232d645b384bd2339490e121832d00ea1a3493982ed05620ab490485af248618d4290801524cb07b46505243868a4c42904c03f0086466e1e4828e81bb1a3402e80dd0f3a1ee46be926d02e220cc50c8cff197a466c8498b84a3371e7442a88570c6e1044904509396b247545b34d5582e2411c904810183421bf206ec05d01ba4d2434680d11066040497441ab8a36293a080ca1718ea286465e8b8506e23234080904700ee2f8c93581712126270a080c371056606ac080863717c618bc9de89c302ee4da2080c85908220fec3c382371385037602e934901ba0404346926d05664dcc6aa4f5d84c64f5a6aac68d24da4d9c15982c506e2355421387869aab28344ea803512ce267c50786990d3620cc50c8a1f142e32f48e48be918ea33067b6914e8203169c34683710cc232645f1926b02e219842d39367065a0acc0688c8d084e0fec145848b03ea040491240dda6921a349bb8833143e2fa49328a1718ea0dc438292071982037493592f903560aec7ae46298042193450641ab904e208c3ca87990faa18a46018447081d03764198a1f17d21c149038a1919fe34e450b8c75197a31ec34683711aaa0aec15c8f5d03561a2c28d863502f2490c4ea8021141a27e44cf8a0f25b61a6434d8dd9172a24c411480dc9ebb16bc97c89d5004248a450641ab834e05c431a852123360d3c0d58f5d002935564198a1f17d21c14903868d06e23554345851b149e1e64411863502f2466e4ea8021141a48a45074d5582e206a41a3840c99834d24346937724ca0dc46aa8be324d6208c8cd82bb1981466e824851b0f310dc638e85231f220dc40cb4d55a6920cc438293490d1a4ddc4199265142e31d41e489af084a4e0415d919b0a364d5c2d78d54a6af27e401f804326ae37628cdc4250682466c03b5381868241243c384070a36111c5278797141e1f5460150498682412403b52659b920cb439a82b300ea1c1493250939046424a9bbc0d1191a1a349a4870505124ddc82380770e6a2f8c93581711046164c4198a19143e285c67f8c7b197a2fa463a8d39240e424c4ea899f141e008449891c9172a339c8c25093857620fc8498794a6ef1c1464682b3065a2eec93253738e3e08dc1a692eaa6d31c7c1b88016a4cb493c93289ae89ff012c29c84fea4cb0bb43c38223046e37644fc428981a20a24646c58f24c90a266468289051a458a9b3c42d065a4d9a646c34122c24d9c03b904702e21cd45f1926b081a207c15d8041008632329b3c2b304860bb28dec41723794d860d986dca4630d048b09230a6bb)) (q (ReplayFast.packedGroup 6 0x1c141f8864d18461eac5dc8629145e28a44ed89a71862253c1fa4bb9897a1c1451e8a3b13b6269c618895107eb304c1fa85bc835f034482381ae8f1f03749fb93490d1a1e3a1fad1190b3207ec0fe921910ea15b493181bb07e90a2606e8b65171e2d5c02e8b8315da2ae453e868d05122cd45dc8b7b1c6638fe40087b903ce35f2719ce331c7d2ee625e87050d321a6c1f8864d18463fc43d58a2f13b6269c5dc4ff18e0a24c47f98dd111921f8c76389e514763de690c82ff10f13b1e25e8cff18f62ee271fc37101a23234823807724d62f8c0b88823141220fc15d9205039249543ca4e3386e24d241968d55884e0dd26a1c5c50b7a039c6fb428981ba2d945c7934916ae01745c1868d19820a243ce88011afa308c6aa8b7a85134d2406e828899831ee49b348fb8cc232348dd935501fe35f49e346298d321a6c8a093131ba2350c43c437585661e1c9c28a08835f323403b8629035e2822156c4bd0e0a3fcc1148dd120d2262c4958339177a138447d85650a1d0a26346828927ed037602e934904d6181c06e900f055a2b94558900116a60dd45c042ad81ba0174807934904d6181c1568abd15e22e2c5ac936b06eb20cc50c8a1f142e27c45f48c751c26299c8fc82ff0ad2137427081c1119a25cc62c8df30406097a156c2ad01ba01749a48375106522ee216824306820df21bac5a7201e1a3450c8cbd06ea1e7440188550c6e22ec3e985490c5522ee50c8cbd0f3a215c67f872f044622ec7ae8e3f12c72ccc20b8b44917701d4660896286eb286467f8e6b0c0e0dd476388bb1c66286467f879f208632f46fe8a1718ea27c43eb8ff123f21dfc1f08ad09c67286465e8b45124e0cc471948bba46a286431380771eba286465e8b45124e0cc45d985a70d1a22ec11c8a030a2e18aa763ca1919fe0dd450b8c7513e232f430382c5065a258c719879f1dc237f4111841105da0a643bf887523f138ce50b8c75143e2fa450c8cbd15d22ad453c8b45166647245ca8ec7143232f46f78335082e472453c8ae912a234142d986c5224a070c0c483a507560fbc58484470721258e1628a1904863d7445dca1718ea287c5f48a19197a2ba455a8a79168a47245ca896311761a6434d91411225258e5aa8a1f17d2258c02784e71a4609548cd43759432169c3468f5d16aa3de491a91a717c618ac1ba817102ee280c03b85430a26005c1938a1f17d238ca7bcca191eba35b471f4f5d8b4e1a343eb81fe9c7f0b1450b8c75143e2fa450c8d05197a2ba455a8a7916aa2ccc8e48b951c7e3b1e45d86990d364cda71fcb3314f22ad4574832d058a09ac213937316120eac35386a909ce23344648d2318b2374420f91e304bd35b603a824319830d0499342ad81ba0174156900116a62e04355cc73106513666b69092855b037402e900f1066286450f8a1709b233fc5f48c7515022af45788b8b16b22d9c8498e1314ce47e46ec84bd1b5e1e8c15644d98d56136245dcb7914e22b847f846ab943233fc355879f208636ec56a8ff08d57286467f909b142e31d450f8be9197a31ec5748ab514f22d545ca8dd91b760b4c8da44d996c62b645348ff0855b0bfc0fd886709ba41e49f0428b97c601c41a0842d04864b920d1c8bb133a012c8f040dd8d1a01740d1879d10021ee46be80dd055a2e145b081e710662ddc50c8cbd244d03760d187b71afa1ee4400879d01ba1a3402e934904d60a2c156c5a7246a469c3158199222e46ea145c1810d1a13640f38833143233fc65e828b212621547499400851720cc50c8cff2086285c63a8a1f17d232f41458f7910ae215420c9149055a47545af42ad8d321a6c3268651154a2b648a741e7a08e3d720d1c0dd0d1a0174156918503ce068c2d392351c7e469a0d1c0dd00ba079c5a18b8526922d4c5588ae504d62d844198a1719822cc419a86a70b2a24ac38181a310ea1aaa660c1e701ba0ab48c2868d2692017466092e89c7f18ac28d807702d605bc90289c299830344646904700ee18a40d789c28c5308e41a18e3f2409079e15680d101ba1db4346934904d608cc0f38a81157a2d645b38b490e0a37644198a19142e33fc84982d305160d4419a822909fe24ac834853f13ee1ec2145cb6716b21c146ec8833143233fc84982d3143e2fa44a88c7b097a2d245788abd15021db4303828b16fa1a6434d83f51fc24f8482c43f59032166c88c81fb03fa486443a87e307ea0fb4461818721d50a2e5b38b590e0a37641698af115021db4646931100ee14fc0c090588467169c91a91a70c56146c34291ba83cf20cc06e82ad230a1a349a4826b1432287c50b8cbd17d231d414581e7198218dca009225142e31d450f8be9143232f4314871f240a06b41198699228219343288aa515b229a45958b95119237264988dd08467286465e8b5f15c208cc19a893123a2068a660c85910aa0b5466041e7a30a03443468c8d208e01dc0d7868d1b9248140f3816b0df618bc40f88271e32180a145c2ad01ba1a349a48ec705164824912c5af0c5e18ac0b79268a4130d4450c918504d61a5411952058e3e3e441ffc3ff002d08ce67f8b5114e22d7c5708aad141a1c148e484bd03f236ec60987ab0466446448890a1a7c223127bcca19197a2cec59e8b412802308c7bc885885174d2406e82ad143232f48c2868d0c6e428442c83450822) (q (ReplayFast.packedGroup 6 0x6be68c81af01ba4d244198a1f17d221ec22384e71e4a265e691895382120954008459b90f6111c43b87d50b350e5633085a70bae46ec07f8d7d00ee0e5419686e88f1f34643c749098b4e148c6e081710cda18ca3c7c78f04c305bc06e934910f6111c43b87d50b4e0cc413087b70a3647d43cb83fd27cd1e3e0b780dd00ba4d2468c878e89ff198427f478f8b4e198437a828909ff21dc43d87d5088e13fc2014777814a027c3bb46f581a2445c6898d7c835f03749a48b59035e1bd468c8b2916762b545508a650eda352c3c746f596762b545508a651ad627445178a3d124e352c43d844707e22d448a093130ca20a720d7d34916b205bc06e81af16521bd45a888331432285c65e91c918ea24c47b68a6515aa2d445508d4b10ee1f8c4198d0f23d91bd614493448c53493c93c44ff8662493c24386f503e64bea201c5a70bad06be2d38cc1246a06bc3db828901a23a6a0d7d23525e2412403b84030c4e48c4068416f8eda037402e93490c0e05bc53e8ab915da2e0c5ab8b8f16ca1c1475481af166a0fd44d884fe8b370ef419882890912120c0f981ed03ea01dc97d804f05ce16341478265020d13fe5b284d9856a2d5a1fac4bd0e0a33fc65e8c13213624c47f982291ba223044c590690a1e25c419c88a109c224220d7cb8f16ca2d5c0d784d916ca1c145a38b571d5233fc65e909b124e0fd45768ab914fa21ec223931307e22dea0d7cb57035e13664d882b4835f2d5c38284bd19fe1cb43ce81af07eb28f44d982b4835f21dc43d87d5088e2bcc951416f81ba01749a4826b035e05bc1fa876d0e0a166c5408abd16b22d9c26c8b49166e37641698335106608a427f8a190a7e25c49c087b08b371c143b686291d52166c5528ad914d22cf4595878f90660cd420b8a19142e32f46828951239231d46f7892710f623548148923032606241b6874184523b9a2cdc7051d5212f46ec88330052286450f8a1719fe31ec65e91c9130a2fa463a8dbb21fe481c43d87ab0b364c0c593462994ca2a8456a8b3b169a2ca44198a19142e32f48e48c75124e3fcc98a45619c222054776416f82de0fd65a98b611066285c52282b482df1db4135870502de2a0455e8af116b22d9c26c8b37097a3764118822909fe14fc3d889f713fa41a4850416f8e0a0fd44198a19143e285c5108cf519fe2fa463a89d31a722e549038d4b27d205bc4d78c75239232f463d8cff0e0a12f46ec8dbb05a6166c2b08b2e82df05bc5a643f5851220cc50b8c7507ea21ea2cdcff304523744834892b0b330d742e043f5888e09869279332835f1db406e805d269206bc1308abd15e22e145ac8b6709b22d243828ea91bb220cc1698a17144231d44e9887b088e23541f8899716fa419c3d8426181ba01749a4826106a229d45728ab116a62d844198a19142e288467a8cbd18ea274c43d844707e22ddc833856087e30a2415b4261835e0d4406e870504c23aa41f888331432287c50b8a2119ea33fc65e91c917d231d44e98d39240e21ec9f483f516be2cf42b4c92726250fd643d91c9197a33fc3828dbb0f56158498743f181ba0fc49a442618e0a0d4406e934904c20fc61448d1910f6111c15bc331079249cc24142898b1e4b72130cb4d15aa2a84532883316a2286450b8a2119ea0fc465e8c7513a615820d7c05d035e2d645b388331442274c50b8c75170a13643828dd905a62bc455e8a810eda0374754887705121f8c5be90670f6227dc4fe88c9118a11c47d841af81ba01740d7835114ea2b945588b611066286450b8a2119ea32f463a89d310f6111c978852b0f6e0344646856116ed06be9a481af04c226ba144c8331432285c67f8c751cd621ec646932e84c31c141a08dd90446109473041af81ba20cc5a68ad515421c1450c8a1f142e288467f8be918ea274c7358b951a9621ec22392f1191a05be8a4931d16a1037602e93490c0e037455c8aed17062d5c5c7870502de2e243cf87d7035e2d941308b3505122d1c6f88e93097612c45178a31145230c44fa8c7509da1df443c85690e82142a144cb89055a1f5c3828b5715da2ae453e83dd1eba279451d84ed1c2621e42b482ff0382021c464892905110ab65738b9f12610a263cf8cc917fe1dfc20f89f31ba2276c70842618fae2e3c5ab868d0792417c92941af97121f5c5c18b8f0f3e387a0b7c0dd171e1a349a481af0b4e0a2459a83f5168e0cd41569235234e1cd431581570a36148403b816b02de1f0c50487eb064e0adc1309205088e1e748c342ad80ba1a3415643f58d1a49b43dc832d06e23552144c1af0b4e1a3402e8289246a1cd431593a90a364cea144c0dd26921a340d7828900ba0ab63dc82b127ed0a26660926c835f03745c7805d17061c145ab8b65097a0a240d78b35055a24c43d59168855b29f455c8aed168e0cd438282ad145e276c4d3892d1c22304c2cd859904522284460865701ce42aa156cb47066a105c25e870510b21954156873113ae278449589430b6e0db2156caed1fe629f46e8892111e60cd420b84bd0eda1c1455c8607055a08a44d19069125a254c77381bb215e05920d7c0dd05122d1c5b28b8f26922d5c02e8b8315da2ae453e868d04d6181c1a883f516f638fc06e8607269209ac02e8a7d15722bb45c18b57171e2d941448b4706a20fd45bd868d0f1e46140d743f5897a) (ReplayFast.packedGroup 6 0xed419f8075281615e440782e922a9271615584068cd703740ba8b65171e01745c18e4316ad0fde198828907e2328493284a903e61e3c03b42b7a08e0cc43338d7d270a0fc4650878f07ee4ddc021417582ea0adc2b8c66b198a40244308c911402066c96091ba856f0374448805d26421dac5ac82b70d1a1ab43588d110ae22e2c9b588fb8e4223be08486868ae31ac43568d1106621fac79082ed877a4b2215bc2b701ba2244990817500ba2e145ac866105622e2c9b582ed0ae22cdc73f8be9143e4b3c586888f8bee45f22b8cb590e0a1984939858f0dfa07b473f89e519fe39ac5d989c519310bb65ac8661249e10942c78b370dfa39fc0fa8be9161a287c96742b1851232649279273033611146be82b0856f0374448932100ba1dac19882b70d5a1ac468883bd08b2120a15bc0dd11224c8402e8175170a1dac1989373161a2d6438282b726d60bb459b832d9bd24b3a176d36b17160cc45ac87050cc20f246509265090607cc73f93ef08b2279411182431a2233fc60880770b1a39ac3ce85130aad0ade448833126e619842d3873519324ea415b88fb05bb18248dd42b786622f8c4478af282eb2a1c0ba428b984a2f320bac1750d1a03745eb80dd02ea4c8435688910d6234441948b670b2a01745c287050d1a0a243f58f2114122d243b58b5909ce276419a918d24e632820baca8702e9079e3e6843d10d505d6196805d01ba22449908b8516ce079c5a4817526922d6415b84a7097a1c1403b927303e62cdc37e833505150ade15b81f3094e01da15bc3311dd105d606e889103ce2d2402e8b850e0a2d9c990832d00ea05d49a48b59097a0adc9398b3705870cd41458c36856f2e2c19782c516922d9c5788abd15024dcc0278b0d05862cdc3c782b704aa1e7470988ef21250b0e382833501ca4b3c1d58b9d143233fc6828daf1e52008c6fb42b7865e01d415b82430f1e4cfc1768263058505d603a8b4900ba2e143828b670f721cd43b58b5926ae12f459b833502ea0b742b881ed0dfa1fec3ca93bf104618ba2b8cb590e6a1ee49028a0f24824154145c58125ad05d63dc832f0e0a4dcc4478b0d0b5e4b3c1d5862f143205d44fe8f9304464fea0f3c0dd11224c84196828b15e6079c253c58f186d079e03b817103ce129c2b8863095e72f8c144873524d601dc9278a0f104e05c415d840c85170374448932126922d64198832d00ba2e142139373161a2d9c25e828b166e4b3c50c8c7b27b1223e0388d7d270a223a196ca870659263600c898c865b0cb4346863700ba03744488b8516ce1b8c5ac4a09a49e114c243432d950e01743b5832d0c6e0374448932115022af45788b8516b22d9c331904706621c1425e82c514122e2c9b58af324e62cdc9628b9f93ca359a579d373009e2c343de8b370792090c3c7838504aa035c87e8e1294132d2431b8a09166e0cd42ca937a9413199c6be8331208e198c15b927319420fdc9c29377141d27f667f8d0520e625c2196c05d01ba22443b589fd14fe0cb496149fd80ba1dac31b9321170a2d645b386630662493c25e9373161a1ef459b8451056d265e00d81028f7b4b3c0728d3514311e3e1e48243051d1bd67388b548b37248c4b98cc91be513fe1ae802c81bb2a1c06e440396820cd459743058d2a2d42146c0a501421b820b7c3bd1add037602e860701ba05bc1468b8326b62e3a146c60700ba4d2406e816f28260a348008edf262d0a3613084e71e4a20cc0848a1f142e2fa463a8d23193e21ea130ca6515aa2d543eb8877060a4dba0d7c2d110ad05be06e805d269205bc2d381af14fa2ae45768b8316ae2e3c3828ea9051a2dec1308b4709ce0e542018a3d1476276c4d98c31197a25441608e6b1c2245142f8892722823a6c3f18bbf166a2e8c0db932c8807139c3828ea915da2ae453e887b088e0b044d889e5132e17c21cac4e70c6e48d41628395147a28ec52089b3186232f44e991450be2216436d87e30362425a1cac4e70e0a3aa443b887b1ece1f8c16088c31362273c4728fe90db644240ef902886eb0d243de42c199fe32f4708856884c306bc1468b7b26922d5c06e8b8f00ba2e0c3828ea915da2ae453e816f0b4e098451e8a3b13b626cc6188cbd1cd6384448482c11d3645146d890e9166a1f8c2d08f6d126223046e888a1119207e40d68a0922723c4c5f142c18c6e48d442c87b9065a10441ba426184c20a369a481af16ae03745c7805d17061c145768a7d02de16cc30386c50512139c1468b470b3628f451d89db127a26cc6188cbd12a239ac7088d231ace09543ea8927072a36c42f88b35267a20640849125038606241d28d5f088e0e62146d349035e2d5c02e816f09ce19842d393bd051203745c187050dea13fc51e89b31862348c6b3890904aa1f542f88109068e487c71a84030df20e64504881d051a4d449018bc70f161ba20d7c16f0b4e037402e93490c0e06bc53a8ae515622d4c5c289fd16ee20cc50c8a17144233d465e895118ea29144e98eef10f6352c7f482c10f1e2d0c46a902911ea106442b879d0596034474d8db11e4a2cc440c912b279d27f65a98ab115ca29d436284e71e4a20cc0848a19143e285c682898517d231d4522914310f6352c6d890e90fc6111c0de8771102a20642d088c3119a1d7445088e504aa07ec884812102520e641b583b71661))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d6c273868d142e291447785f087234d2406e81ff0d5a1ac4950832717221a3402e8b870e0a114c1c88839074a122424181f5084a2c3c1d58b388723114c5ad84e7143e285c5f48a45266a254c2f842c3856a396c11bcbc1106507fe54381fe846721ac24581ef192107fe02e80dd170e1c145c88b9303fe2d2c11b85a705864c849a488331432285c67f8cbd1cd60e4459c8e931bde1e747d38637046645444ea439180ba03745c3870517220b0c99093491066286467f8e6b143e2fa465e82370b4e2e4c1b8ce9b0792169c38286370cda48d4780843727aa2e346e09284858708dc06e81ff16962e4c02e8b87172219843b58b5b05862ce416e888f161d0b7619a84170e0a2b045428af5075620e450c8cff1a0a25c4708923b093604ac60e8dd104523822161c6610b4e0b7493984390b1e1bf40f682c3003a4ea45d942dd87920cc433092651942120c0f9833f08b24f541bf92a100ee4d542898630858705ec64c423781ba07fc5a58b9300ba2e1c3828b9116d208dc9908b7f0c9a20cc50c8c7b197a37bc42c82dd167108de11b80dd16d207fc5a5805d170e1c145ad84bd06e20b0c59c437180ba08dc3b58371094e49ca1b8c3c906620374932848308b24a84192c58d186d08de06e8b6903fe2d2c02e8b870e0a18dc11b8b39066a2d6c25e8b6918c24dea11bc63701ba2da40ff8b4b172601745c38705172208dc9908833143231ec65e885905bb104416e83c90f150b765bf8b69172220cc50c8cbd22822e1c3828cff21362a1457a84191ba2215463d8a1715822c949719347096e0adc19d85951f350ade83492bd177908de06e8b6903fe01745c387050cc6411c939832f26920f24121937316b60e1402784bd01ae0adc630934083ff037402e8b9103fe4c8411b83f7171a0c942d38d950c561dac5ad911706620dc459c82dd249e2f5c2c7854903ea203c58787d518e64b3a16ec37126e60b721b8c177084a0f2424191bb1176114c342851325410c9606e8b9300ba08dc1fb8fa703fe4c845c3870517222da41928b3906e20cc45ad8dbb17be287c41c92cf074a2c3c2288390864b10949a4833107921144241423783fe4c8406e8b9300ba2e1c5c886370cc6411c330924f065e08dc5b48fa7064a2ce41b8937316b62c3c25e87bc86e32e1c5c88b251cea0ea4637432581ba2e4c02e81ff2642198c82382371f4e19845b4832f058a493c31b83dd1ada017406e8b8717222c9419283a5075a452c245432586a21c145428af51072286467f8c7b197a426c42d90dd234107fe06e8b9300ba2e1c3828b910dd22ce419283f71f4e2e34984837116d2169c315850103fe0fe42088bd71efe07d41d58b0e83ff2d6c5c38b93171a0ab47d383dd0e0a2e445428af516fe4c1c25d88331c5a28641148cbd13e207fc7b687810fb63aba1fccb5b06622e1c156870517222a1457a86070d8a4dcc5878dc5075628647bf8cff197a107c70891251e010fde5f183f70e6a493c50387b703550dc65c98b8717223e9c276432581ba2e4c02e8b910c6e24245b492350cd20c9411bc4270f720acc1b8878707f619ac503823707f21032484c63701ba1ba45c9805d170e2e444198a19197a1c1467f909b16722b045428af512623b1c5ad46e981ba2e4c02e8b8717220d0421286e912120fdc7d38b870e0a2e443b583c9180a0df2484c7050c6e1984336923516fe366450c8a1f19fe32f45f48e6b1e022e344848d7d056619ac20646e9884a0d441ee80dd172601745c3870517222a1457a8b690dd20fdc7d38b8d1b6e33fc65e909b0e5e3c046fe82d10cae4682374c0dd172601745c38b910c6e20cc50c8cbd1e021ba45c6478b96b636b46ec46e9884a11449568d31199e15540bc8371140d19ae31181792792281a276cdb916b50fde5f18735140e0aec1a68ccf081a073c0b88d7d24090c967d38ebc82eb0d3420640dd82ea434406e410190020404648430f83ae427a158c30f0811037602e8175170603749908b8f07ee0ac434686ad0d621f0c194876b16ae396c2738b650cd62e2427687d713ca2fa467f8a3f1dc221f41118447077a0c94132868709120a3c09f8abe8cd719842d386b10d5a1f0c19487eb0cd61ba46be819b0c661e2c22c8deb09111ba633085a701a21ba42eb48bd866a24aa158c3f7082205d45c780dd264201745c1870515da29f43038b5705622e243cf87d7184607b45dc8b47117a2d9433092ed1cfe12b44f291bb13e24d545ff4bb997121f5c5c1879f084e493c5dc9047094d308e0ba82b117121f5c02e8b83171e1e7c06e932107ee2d5c208870515da29f43038bd7168e22f45b286610dfa1bec976858f0bee39fc256927313ca46ec4f8860917ff1df42808630917b1f5c3cf8705097a3bac97e84e509c2275c5ef89ef14621df43bf885b053e195c32a88bc97af109c92790471ef50ac606e805d02ea2e0c99083f716ae2e3c1588e4316c92f1e2ca870513b626cc618892d1f3230fc7688e13067a12dc56748fb934636fa1fbc0dd264201740ba83f70d1a1ab435887c30ed62d5c5e38b890fae23ea5e3c6b10d5a1f0c1948ee90cd70ca43f58f2087ef0374990866b02ea2e3c02e8b830ed60fdc5c4879f0fae2ee65ab86610b4e2e0c382862b0a021df49688e7e87ef0cc49b9804f0cc2169c9de873507ee18bc9d482dc95e7) (ReplayFast.packedGroup 6 0x2a343139021024e19a43188da502f6073c66b4db380c20f346d94dd39ace2fa451f93c29b6720b43eb833f20be279451d8e1323f2095422388ec9b5b2e1c5c08b7711264ba498b8e631ce135561f28ea71b2a1d8c8078d5517262d9c5ac936b25f239ba6aacd950ec60f947538c838582220c5aa8b5b16a22d4c89e8ff1060a3b3a441d00f11062e1c7eb92e91cdd220e25e88831d062de45eb8bd98d2a1b8a441d2f519063e8a160d00f16be2cf45348ad9154a2d345b08b69141a1a5450988931d5228ec1608882910328bc42b43e59d4e36543b4876307ca2204579c5a70cc232642fa92e11b5a1762440d00f105a0f044408b4917262e2c5b38b5926d639fc2ca84e713ca1874801810919ae2cda440c3c1105a403c4408b1516aa2d6c5a68b3b16a616545798333066a0e741cd8b292716353c8ad8bc7886e4262579c79f078220b44958a0b13ae27947708e751c26088c594825527164dd2440c3c1105a403c27388811ace27944f58cff12d62bcc2ca8971203e17ba579c3c1105a2d8c5b08ee104460c8c4ead38b136d2206273882d201e28347eb8595097a18740848cd7073a4c64199916c8c3b3ee42f7825513620e6c199897087cb36543b18ea71102355430e87d513aa163404b84470d8a181c1f28b8b15022bc45b38b59170a39fc2ca84bd13ca47fc63d87a10f4616f47ae85c087cb36543b1900f0ed22f645798b1516aa2d6c5a68b3b0f3e16545e386371b66275c5ef89ef125628c43bf83e510b536ce3cf8ee11cea088c9538b2895e7403c57988829aab403c416845908b64a748f48d11002e005400c8cb9004227e44e18a03066a165425e879f146922063b186611102355230ecea713aa36543b184b3201e18745a48b9317162d9c5ac8b8526d639fc2ca89e5200633fc59b8fb3182518764ea8d95078212cc2c68097088e1d8c80787690c3a2f646d9888316aa2d6c43c8a3b20be374a441d00f1ace27945f48cff147e21e444184bd1f452f661e0882d201e2e1c5a98b6117022d0c98b84e70b2a27944f58a0b200625ac1998b310bde4a9c0848bd9184136ce1e084b3105a2bcc58a8b5516b62d3459d8bc7208e0cbc82a82eb091607d43788aff196e2ca453589a30c6e36fa5e3c79f16762b5453286f70dfa17ec0f98aff28162f1c280935895e712cc6b38fb113ca2d8c67f8ee104464a9c191461d9b2a12cc2c680970ec6403c3b48a0d0b2a3f5c7f884bd1f62187431b86fd03e611e403b880f15e61e7498c8a351b662f7c5188ae306b6215a571d02d1671187625e8ae313ce3ecc30e4ff196aa1f5c5ad4fb18b2a12f47218fb11c462c9431b89810dee31042fd8b0e9faf40045c34fb19c3a390c7d34a0d96c61f5c5b449d5812e01cc3318513281513b64468df109da275400b80150032283444b87c29f371f3c33788609f272d2444b8b409ebb064c1614f138b1e198c61b4eeb9fee3f5a6fbc45f1bed37d63268df49dbf15e42934ec7848e4e4a757c53b256539863828b309c7f411c845862a9c671c3c388889d15b644b42f44deb87924d7a4eac45f13a936e66dc805d1a6a36e402e8deb105e37c44458df788de1f0a6f8c82f08da222a6f5c05d105e3a526edc5af26a1376638b8f909b7301746ca878b8d721adc3468833142e291450f8be91b72378a253c7170fce1ecc253878b0f2a4f2c82a8e2b057937062448485065e11126dcc7d50fde005400b8019228a27e26d6c1c526a93656753805c9adb32e420b91e89abf0cfc9164d559b2a46ec0e793549a73051c0a48488980b33fc65e89f1180934d66628e8a910322049b14d139afa3e42687c82f08de11b474a87c2984b0d1c6124cc58fde378a660c7d51bc5325e1d48a92991b115c30d4c6f8eee2b52612c467105e49ec64b4c23802e00644e14c059e023e746fe879f1dc200ac29d8411032a0b442038dd10532262c3bf91ad0f012f3e5d98b528c3f187c5e74bffa376292c1c0823d24692f5e91f8b8a977320bc9444bb3856a2d82535cb4d1652165445e4a0796764c8c6d849d588de34422ddc5bb0e61254e0f986fc9213117c30d48ef8b4e226c2ec86050ed607bc45dc3d509111ef62d3862f26aa17723c5c78b0d6e1642253c07300ea129a3c5c7e7110e223440e91e51f2244523c3c6af1d4d088638e85230441189e03886268dd3090c9f7466b90420dfa32ec45f2245186e4178888894f376c253807689db118435c888c894f207428d91d287f71c14608822d0e590fe659383ab15f90fde6188e1287e320642df428f85ce0b8c147437181f645e21b2ccbd10ae0d6453542c380c6271c32e41ff8b5a16bc93340dd833e06841bf405d950e07fc346805d01ba2e1c3828b9115822a1457a860717264d245ad82c326422dfc4198a19143e285c67a8cff18f632f44a88be9148a39ac1b28b6907e22d2c777837116720cd44988971227623cc99a8f2521d216848958bbd04064f3a1b8c5a706e22e1a1f8cb91170e1c145ad93211066287c5f4868d266a3c9412a810907230ef430d43658c9a12f46ec88590b8a088c20880d706ca4b4c59c42dd816e03aa161c0dd26922d6c5c981ff0d1a01745c38b910d5a1ac495082c316d20e445a583f710720e941f88b3905ba452c96443f18cc2169c35686b125424b7c22c868707e22afc9b692c117650fde35686b12542)) (q (ReplayFast.packedGroup 6 0x33da741c7170f661d243a5937f1a3d38fe11183849bbf1c5c3d987490e964dfc122823b23e1375e2738595127a26cc496836d056a17bc387871101be06fc80c4dd3a6fe36ce9ed878d0f3134fe2ca87051a7d36962fd90349aab20b461c406d874e01b2611c417066a0fd46aa87050b2a24ac4b8893913ca36846118b1487eb2d341fa8b689b2b039420b83350b2a24ac4d18a2912723794749872b06d9178e5a68b6909ce178a6aec331052a0a5c107923304a2122c1748f589aab1c1457f85951a7f4394611419987820662611c5950e0a242c5ef84bd1c9a4b5c39687d51e55066641688ed1089031e063819902052f9e199881917ce0dfa5ecc705097a4dea1f2c3e516852bce2aa854d10252a3620b933094ff10e40d3866a94d72cac5988e1d1651278e423814b0bfd23b6543812690032ce45ad8b2518c23bda39dcd6914fe247a39bc3cd22c9131e39d8737098d1afe2d386610bea175a313cd5d0eb101a61a180688b774f7c52544a1897a2d6a1cac07300ea146c3318e3f28150a2600a8c2284c3088c06b8e068413224c0304127824e365465287690ec608245ad8b9304c2169c0e78b3920422e1c592822f1696105c19a84e7161e4dc402483a7127e31e466a898517d21e7413e84fd22063932130cd950ec6049c6528209170e1c145a58b5b0ed22c945b48261051231841ca89e316710e566308b69170e1c142dd42619b2a1d8c0938ca504122e1c5ad8b69097a1c145c98769164a2dfc326839509422ce2104c1271b2a32943b4876304122d245408abd15e22d645c28b230e0a098457992f909ce1afc59b8f85066a27642cf85a12026139c02483a7216e275c48a893912fe39d413c8d87025613f429c921684c336543b18209170a1c145ac8b49024e1da45b38627051216542dd82608c4f2d9c6ca8763170a2d645a48769072a1654130cb371f0a0cd447642099b2a049c1048af30b4e32943b487630c4e2d0c5bb889304c1189e6ca812704122bcc65287690ec6189c4498b1b16821afc998889316a2139c5708aad14e21c148108b05074e2a4c49f893917d242dc4378f688c4f3654093820915e6169c65287690ec6189c1308b3a8c4f1c146ca812704122bcc3b487630c4e29845688b13153a2d046e987e30d7e2c9c6eb880120422bf2400c69509ce1c1402483a7216e275c51489151c2226447b685eb04f91afe2d381ce8c4f3654093820915e6169c65287690ec6098603081cf905a073a104c12704c208246ca82890ed21d8c4008b5316c22d0c58e86bf0c4d20066ca8801167a390c59d48018e0a0a243b487630d7e20041fa8b15169a29ac5948aff12720cd49cf43f589ce390c5348ad9154a2c5c5958b01074e2a4c49f893917d242dc4378e4c8413365409382610ec61da41048b5316c22d0c58e83f50c4f2cc419a84170c4e20045834627a18e36821fac7630ed20fd2104c1270412098218ec5fb06390fd64168e450776073c2fd85af0b5a189c4db42098e0a3654144876d0ed20144303820914c22b445898b3d26462a7459d84e717f616ec59383f5130226c462085ef15fa04241e081f50bf6054a2ddc3cd24e60f4a104c7051b2a0a243b687690ec61afc1048b15169a29ac59489d7145224e419a8417045e37bc2dd836c84131b14303880100b71c143b484e70bc612f42ca8bfb151a016c58883352302379202dc595097a1c14620898112fe33fc63d9003182e291402d8e110e5a390454c8acd1c9a4b646d8865710a621d41044a8d95f62be44f1c335045e23b649589d71825178e3828a6915b22a9458b8b2b06462c0419a8417074e31e45e68d2b221e1ea449c8941224a42dc4958cf901c2063c2f1813090030f043b4805103ea17ec0a981550df60454333810487a712f440083331256275c4d18c1307a61702400c4bd06fe0df406b82231a7d1afe1e6882d039e4a9c9c585af0b5a189e7d7820f00850986130862711262d447218b5e8c4f09846ca8127194a1da41f28061072b36541ca812687cb2cf459d8b4128022f621cac3cd0ed21d8c4168c4b067e073c2ff88230b5e16b478c8045060a14843f48f91100215fa182c33f253a4eda130cd950ec629d45588b5315ca2d0c5bb92e711264ba45d989b1136632f44e88a3d1dde0a720e7c3cd0d7e0cfc73b88290d961c749ef41279aaa0f947538d950ec6403c3b4812716922e4c5c58a81157a2bc45ac8b8516462df49b592f909ce359c81091430e422fa4586893912fe042451f804910fa13ec898844711aa12ec66b8fdf166d049e6aa83e51d4e36543b1900f0ed236b40938b2516b62d2c5c68fa716fe139c1309021161e073c8de8b38839f0f045928a8d079a2d6c4169021067e2c3c02481cf13ca27ac67f8cbd188a3b8427e82230da2278c1be4261910a0eec54683cd105a408419f8fbd13ca073e99a8255184246c447641279b2a1d8c3b48ea707ca35546d685a7201e181c0e78127168a29e455a8ae916f21a544498ea9072a01848e788930d2a139c58f8ae9156a29e45848ddf216e12ec4eb8a29132215a48a08d1b1ba228f44d98c310be24b6408788c8824f181c6ca83e50ec63a9c6d68127039f2d44182889304c1049e3eb8d950ec61da475383e51aaa36b43cf900f1ba636cc4498b1b1ed247fc4f284ad19fe27c47708e751802088c9988501079a) (ReplayFast.packedGroup 6 0x323c2ff90c7039e320c5c98b5926d639ba69acd35033135e64d385be85830fd439d819916ce34d436090331896323c2ff82c1218e073e0e788231a2534d60eb81d519ad0fd60cc86b90d6e0fd247ec19911fa2c9a611c3331cb923f65438b3711fa4cc4030876921ad23f635b86b91e1232e237acf59039d187663d8cbd12e23a5c5f344d991ae03a21facf090a5a041c61040b981720f945b28b4707ea1ac435686af0f86017426c87050e1a2e0c5c485e386521ecc3f5880a89b31a342ca9003094f26c426c43f587ca2d1c5b280b907ea1c143868b89094e2e4402e8a870e1a2e243828b8316f62ae453e8b8f25fe1ecc47e44a797061ae425343f587ca2d1c5b28595017234d45c88a8716f62e3c97f901e87cb02e41a883e50bc60fd4382870d16862d143b18dde87eb1abc35686b10d1a35e440b83510e0a0fd41a88d952066013c1a88b8516a62c1c20b82b5136234146d08de51639178e05c83e50d5a1ac434685e3167a47a49918b3b09ce4a0c199882d078211641ce81090c39178e543833501720f9435786ad0d621a341a883f522461ac435686af0d1a178c1a883f5066a365437a87691846105c19a85951cb624ac57f8b151272368237ac3350dea308e2ca892f12d640cc5e746f5809e0d443918d5d1845178e35886ad0d5e1a341a883f5066a36542f18595125e25ac15a86f50ec62d4a37ac595125e25c44ec896b1476139c5e78b5b1bbe1bd26cacda503ea0f642fd876900a205540a981150a5a041419484591135178e19a859513b236542738afe87eb2d9c80285e315660ca47a88723009e37941fa45e396ce181c55983290bc63d460fa83d9258d178e39186c5009e178c6f2c7691abb0f5c6ae90b487cb02e41f287051bca40cc5a14de58e0a1c346f28a870d1a0d447a8876321ae377c0308b8b171a224c5bc4f51970a2e1c9738b77179e105c4498f5110b1435e1eb83311f161b040eb8f529bcb1c146f24d7997e635e48074de58d721adc78480150032005c81989c29b0b20446c2880a9baf005400c80171406129c4e143e581722a1c6eb8de5169640cc1f24de58d6e1ae478491e89baf0d44543868d066a379486b90fd066a448c2ca83351bae27642738b5b11262d4287ed0d70d1a1adc35c8f090b2a276427389f8a1af0f645438b6721ae3da403083310ed23e2c36081d721f9435e35b86b91e1240126f2c351150e435c8879033066a1a342ca9119155a2b845828b7d16ee03948018417103624ac4d88943134641fc1b68de51b7e043432b822ca2330cd434691192247347494151198b2a0cd4326901f1256224c4d191159b7e2c3a887cb671ed243fe6478060a1af1adc35c8f0907821174a024f0990563c22802c015003240124fcc0150032005c4fc5005802e0082789c2e3101d0fee7fb83fa9baf0cd42ca901f2009343e2cf84e913b102e6476819901721c143868b8917060d446ef44ed809e0a5a05cc4ed0332375c5c18d8d03322e3c0cc8dd7170623b41a88ddf017102760728de5013a0db205cc4ed03322d945a383350b2a25c44d8892d147a27cc40d8957125624e451489a31bae2e0c55c8aed14fa2e246878b910fae435c87f910f161607d437e8b571e26163427382b509c617bc43986a9265a12e40ab80b905460a8431888cd0a4e1234450510f882e0cd40728dbf1b420db442786550cae1dfc16382a323b143fe276819916ca23b41a886370cce411c6df8d45065e2c2c7c4880b03ea1fcc9cc8317095a121c1738750a1af105c42b8ff323f244443d387a52051343e0cc8d0e9baf06645a388ed1bad40664fa890a9baf0cd45b28d3f16ad343e41789759a1e222a276c19916ca2d1c47690d7150e1c145c1870d171237643d98b7b157229f45c788fd26421f9c27648fd8c9a105c388870f0e0a0cd42ca88591a5228bc51989a713a647cc8818ff7095a2ef43a888fd12ea088c80c85351bae130a86bc19916ca2d1c86b8a8721fd440e073864f0b7d43fe7539320a1fb07a424450eb81ce16fa86bcb7b0b2a407c5438b8e853b224c14e436580520d92719c8151c6522fe3ef88be9e77169c86b4e77912a3cea39cc82d1ced131e39c84c6a1cb22448e450d98d8a49fa42fc1d710bd0b961728f46a18f10e486350938b2e49d2217c42f2125261e95f8986a01735a46bf891e9b1b31446c68bc8853b402c14e43b18ada0ec284bd00b212d15a64498568917f224c45f449d9126127286bd3c50bad129e6ec84a6a1a31c8c98c412590da04925fdc4eb17f50c161da8304820341240804c5d88a63172541c3411505217e04a92b885cb217c17250c780e248aa438c09310e13f160eb8fc4a15f1c349654aab91262aaa053c335014d0dc62fb83708f1f0cac3c748c78e22231a850c7cd20a9427e19a93ce855320bc15450998b4e47d2096c3a90259424e19f91b69e0b1c7c7824e878a5e3a1a634c3b518d141ce1a1928ca0cf026486b505f8a5e46aa52bc4a314ad412617590d8a03f0cd43268b971bdd40662ca8dbd0dae1b8434b81e09bb31ecc6ec501381663b9a6e9c7491ba61d2a7d9c7170f76084c3a54fb1827a1b2a7d7c8131f1216427c8c369117a24e27b4cb5f11262da27aec2a31be538262d08e089eb31c5c7724f2b84824572741c5510e9134a66f78d291b7d377e6ef8e8287b717ec1ed4ecf89d2))) (q (q (ReplayFast.packedGroup 6 0x1cc22bac5750afa1bfa8c3c3cd1f7d46162cb8b74a30308b42e0517d967e3a4c59640a7968e029c59a516d8e2e1efc3a78249048247c42a380769177111c0fa88ba89432da42508b86974f2e9c5b24aa38f722a8c405478782ca3b9a0a3c787028d45a63d287a71181459e4178f749407006400a8017140545560f488baa29325ac2f74de582ee3792871c7ed177142360b281fd07e5051e0a38ea6a0c705941f95005905e222c5f8846f20093e0e16d82be879f091c1e7837c8d2713ac3494f3b807a00e483146938d264132745c03d007247026b1c4bd00592e9e5ab84bd17051ae65af8ba716ed1ade3d987171ac5150e53d824500ed051e0a3805b0d721adc6628017229200544c68147200a3a2c5438d110a8620bc8f4830508ba32e496d84989b0b00e4456455d8c9a165450c8a17144233d463d8a4513a63bbc71b904d20fe455c36b86db0aba361274ac1b11159372e2418489249e49cc1758db9834211126c2c1b1023e2a2a602c833180a286269ccb5f056a2d42692cb77112e2e12133c82f08da099c1a483a29a1f2b348b38ac89743349c5c249c5848a0a42477c24121c511a623489c4913714ec29a86d68f1b2e2c3838b84860f0c1c3c647d3a1fa49b23c5cb591a4a2e12357c2492119197670489708b231c3c6874147a776051a2a5d19f07e50b7e88b84d30f2e152c16f4543905e2e8216fc30710190a161958f82847f16046e54147828e3a9a103c71b047e1d2a0a3ce950d6e1ae43578571028e19b491a86690b22081c69c832f22d2117c71590491a8a0b7c241876b050a1972103c6af0d6e3a5435c8db922da3a546dc86af0d6e051c91a86b90d1a0cbc8b491551b09051e2b886af0d721adc74a878b1a721abc74a87d30d6e1fbc8b4832908be150c0a382071a8a226c8dd41478b4e1dac4778f3b0c0a0f542448483028e0bac93785dc8f171abc35c86b71d2a36e43c5916ca2bb20cc5f792388fa715c435786b90d6e3a548ae87d31a7345f474547d38ae21abc22b86b722d23c3469c882101a2471c2a982070fa545f69fa898c9a73115c74a85a7065246ec2eb8d390c09457635786b90d6e3a546dc915d22db1f0c8b4c7ef065236128b1c82f0745457641786b90d6e1a3422b8f0d111245564fc87d5241545465c28b37156e2c8a8a5cb8917061e7c5c741118b4e04428a4c6b70d720062896d1170f2e1cf688b873d0f35150e6c285a7101e03442c885dd0a864f0274ad12d10563a547848c090a5a44e6415845d07823832896c6b908c23ffa5ccd29314951e0e5cc8782a2470254047834f1b013a367468876a2330b6415f4ddb98c2376a6c0cd81081d445625e822f1629443e88a8b68a1fb0acc3dc87949f973b847e550d78efa2e6443c4fcba1662d526edcb6916b62ce45928b0f00da2e1a6cac70710010f6e3b483da9b170f146c54d73818e10326a3c1c90dfd0f96386877e83330d3c6a3405b835620c46b983e50332016a6b9c1ab1ae60d0421283cd06fe11442128ba9090a07d40634d7388a206ac8658d73013202546ca882d07823f2c6708ddb023542f67a78d449ae706ac8198d5d105a0d1c1e0831d19c20e6c2dc8d729abb1da46ae83db009d3f56174825080b7016c593419f833e122a7e5cc4b08a20f0437584891a6a0c24a024fb38e2e0acc3df87989f37411c9354197812a025c0cb4f7588ae222a7b4c22f13f93d66072836c94df0ca422c8a6e9ea301848f44f2394f22ad457489129d2f29d45588ae512250c9e1938265052939768648b8480cf1c6c03342b185621032702c79f16652f5e42c885717ae1e7c9734da7869a369a701cc210952335a6f2c6351c0a18ba6c5c34708c6362a021c04100860e7a537c489090606840fb4883a17a21620e7d1811b7906ae41881cf14de06ac5438831039e11441e08d3504aa220c5af8b6316ce2da47b48e02910706ac54390331bca2df44418b509bcb20c40e78347105a11441e0839d021234d412a8a87035640cc80785951f72139c5aa8b5916b61a544498de4835720c40e7834708a218a43db81ab105a0f041ce8d35191e312c2538269012204542ff42e585ca3a3a701c69524c129be4158f091d2a29bc5d04de59e7239c25d7c595175d377e1a0916122c60dfc12480f900ed375e3a780d10e952e86083852d068e2e826c0ccdb057d34d6416834707350e5e27483969a2712b427d4c838ec60b02537c6b908d711ac44549759e463e6c92648fd807a00e401d8fb8832f148c0cb473b905a0d1c1ce8d810745177e43d8877088e1f5471a44a78e3a3dd20ccc1990d621ab41e6882d18960cfc94e839b0dd6177ca0243f59afa203a02dd03303321abc59c86ad0d621a347308b3116561b143038a871b2a2cdc5948e5b1cde1f5c02d8c5684271d8c6aa41cf8172073c5b28b3516f616541fa8b9100ba4fdc47e84a70e061c143868b831712084c5c7864d0e76380c4d88fd4894f073c1fa80b9166a23f49fb8b7b150e2d942ca8b8f0c9a0ed430e84a691fb2a1c99043f5839e0fd239dc64d18f632f453791f287eb20bc4ba8e951d1637dc95842138f76084c7d982070e9d0b0638b8fca839f02e40e788fd05821c0c0cc882d20660cfc6478c4b201e17fc8638f191a261b02160c70d0e0a066435b86b91e12375a0e7c8fd07ea1cec0cc868d058234d436090331896) (ReplayFast.packedGroup 6 0x280c43d868d0a5a0064083801508a22a6c68d8f1f103a263487e8f9b214a3fe2035c017003200540bd802100861f0c009895500664a844488833144233e450b8a4518ea2864682899f12ce14b408384470bc221dc3f188711e6232e47da814301ca04b48ca859500d6272482645e180664a8443a85e1006b07041ee8019002e00544cf8035089a259435380868bc3010c3e1801312aa00cc95088911066287c5f4911b088e17844bc8017003200540bd802119aa286463d8967006a14b408392d904b61d6c40a870f10e23cc44508cb91f6a050c06f90b1226a170432a80490985178600b8019002a05ec01080430f86004c4aa8033254222444198a1718ea287c5f48cd5143232f44cf89670a5a041c2f08cb907523fcc1d883dd0f7a1f4c43b81c112c2096c17a875b04ea2054798822b1f6a230432a862092c3258422647d380861f0c01992a1112220cc50b8c75002e006400a817b00421ef4522899f006a1f843f18875119a06f483f43b180861f0c4488a19197a32e47f9801312aa0ea450b8c7512a2341400c8017002a267c01a89bb1ada049492c803f076221ea2f0c0430f8600cc95088911066285c63a8017003200544cf80350bc2006400b8015088e21c23dec0332542010c3e188910032005c00a899f006a178601f887b19e61f8c35488cc8513111c6a4417b8bc2010c3e1801312aa00cc95088911066285c5228c75143e2fa44c28a190032005c00a899f12ce00d429681070f7a1f4c40e911102f6114479888711f6a32e47688bdd12e21c1414489f9153e139c02489b909f601747ee4bdd902e0cdc19c88a1159e23343f1875a82f7006400a80170fa620842d980430f8600cc95088911066285c63a89bb02f632e419a8bdc82f7006400b8015181e0ed4438898d1f7e111c0bd887b214a1a3464c89b897bb006400a80171376010c3e1801312aa00cc9508891106628644a88d05197a267c4b38cb91ada0ea45ee47d38032005400b85e10b66010c3e1801312aa00cc9508891106628644a88d05197a267c4b3852d020e0c1465c83a90fa6205c54d89bb1ada2f7686c812524b24cb46c38def192a447c0c28bdc9537114477d47d392e2400c19989bb08a20e8a3dec019002a005c2f080430f8600cc95088911066285c5228c75143e2fa44c28a190a5a041c387897106661ef418283a31972114480189ba8f7b1c3c0048019002a005c01992a1002625544cf8035103a30fc274839714ce17bc74e85e90faa1f8c50188ad0d1a1a7c34a89b9131a1f4c33087bd13f212b452845e18b42167c02187c300664a844488833142e31d42f08d4b10f6010c3e1801312aa20cc50f8be9102a006400b8015133e259c90789f88bc3010c3e1801312aa00cc95088911066285c63a8a1f17d2006400b8015133e259c35488152222178454d520f89ce3c943ae81bd159d3d4629681071ea13d8e3dd87171ec500ce02187c3002a041c00b80190a5a3d4441c8a19028e3fe4696882f08ba32e401988890b3a1f9c5058a029ea30e947a8403f8086483c3e14013807e263402187c300264a8444a8833142e31d401f898d00861f0c00992a1112a006400b801519264fe2688cec115161b6a01fc03f2542004e2968107002500fe4fc80430f8600fc7fc859d0d3e2a7c93e896b1406288431d8d11112220ca01fc04310da006400b8015007e041c02e833124630ef414a503da1821a7c81e4d89934e36227a8c45d073131ae3b48c6a808714b400c8017020e0054610882d19720f04819804313860ccc604895513f208bc3828f510042304c02d89d71ff2165c4954f518a5a041c1e0839908ba4a8441680150032005c6708c21096629244c68f51112634420f8c68f2489053607d81f1029948b600a8019002e2254448898d141e18ec50187d7112a263400b8019002a2244507900b245a2a1c7fc80210b2e32e486589bb066a18ec5018d8d13861c1c4b88a19125a28f434f883910fa111c96d522d8032005c00a8891180e283a915c59f0e2625c2607c019002e00546498870819f075408d80cf181d43c62fb90f0a3a32da43268b928e9b0cfc3a6485d912e217441951cf8b5213342ee90490e9d2fbe41c8bef1dc147160a393bb16dd424e56e814715e936d665e8c7b0b2e477c42a85bd05aa064429e8dd11152018c46e897d13fe424c8e280e906b636d48e88970a38b002405a91c4a12731ec2cb85bd0a7a25bc25e84af0f5e36d407480b5016625c43b990929b6b31ec2de853d1fee473c5de4c7f9b6a359a440cc7f110148965c9869116e52b1e56389b0a43f083c062ca4b018a2e6290bcb5f0d7216f2905c59516bd482634a8d1b187a4132630cc61028e3cca7d3cfa7172548165b68b730f3e2dba901d1dd0b8247d65ac84bd170947b65b68b5d16de47b45a741038206069c43551ed8e0e386a799c5951e6502ae05581368553099415451e9a7aa01da8f2ce2116e9478e5228e20a3b3092403b51d589c213945d251d385362dcc5be863916cd474688087130f5d473e48383370f5e1c544b851c9a0c22332130c2610b8146f60ea86bca36f28f443d51b588b60e628d8c7051c591af635e81470d8146b62aa8682a357051c02e519f8b2a16fc14d863916e5466e67f8ee104522b9c65e87071e0237f47578359083e25c44609061224946361118db30e06)) (q (ReplayFast.packedGroup 6 0x31d467389d31fee41fc2968e950db518a61718b11028e0184589935d16462c9458d8a950c5219a49148b168c530b8c0a38061162611441a38d3102e218dc58d8b25074a1a5403b8629065e2c7c24081db0db6273463a910492bf13343a747d18aaa41245f147bd999e088496d4689905e3a9c78c84319f362222171cb1107560e945fc8af903ea42fc3e882e30bee488c197848b0912412422d80130b1a100437f42e395f207d43e88d6b164618dc85f8b1712be004c2c682e302121ef403a8071065e1a242458489028e10448248447164a10c482a47bd9ad62c8c8238b190f7a121420881a923be111451789b3218241fc592868d21c51ef6223845d0f7a2c926b5cfa11afd0b8e57c81f50fa218dc5888b2305c61214245844708ba11441978b251626411c6f78b19145231d485242e396462be40fa90bf12be004c2c687d10c6e104482482e3088e11742398b25101e10c63ea922085c706a42088b2315f207d45888ac9152a12241719047088a2c64940859723be20bc5148b2518ea35ac34f84312149257e57c87d103ea2c445648a95035a116c08b90ef090a1224591841103520b8c222904725022c644178d6b16491f460fa90bf16221f444af801308b6045c24283991f2e17dc028814b020b0694082901d803609a27cbc1f5251535ae34f859d0c86477c5178a29134e26cc63a8ce71fee41fc29688ac92bf2c8c0fa8a591592163438086fd0bee1a3435686b322f62c5c58c8b250c8635ac4de8a2f147a184c308885910aa429429685330372257a3e8c1f5217e43bc7d080130b1a1c0437e85f70d1a1acc2bb857d22f62c947cb84850fa210ac3e58b13239a0cd480e4f978d1a111c228911f10f62c4c3e287b5147a0cd458e917f163d2fe658883ab15f207d41d2908b164a224459190bf21de004c2c68bf908a22c4c19a8fa11afe3e5c37e4fa1887a3e827cbcc07162e363458e858d0d5a15f458c90a11afe2c5488f879d0f6a3e5c58f511fa70621aa5fcc3a516220eac57c908b164a07d44488bf9164543be0fa845b17f31f4433c8bf8a17f0ca496350b19256275c4d18c1306c61702845c1f508ba12241948abb905e3a9c8c98abaa09f2c6c44a8b25207f3a9c22e882f198a378c3f691bd1c1940de0fa83cb0876328424590c7065e32446bf8fdca06b1c444b882050eb9010e0218b00a00b19d44354fdd887621aa7e6c865235a218a55dc6b300251f067e68695028e2ce23ddd0ef0c25040e1bc8102833f10ec64887cd1006067c55d434590c240fc431434386860d14047402181f20ee41bf400f80421eec3e08c43001e06a48b640f381e6023a77dc6b31df53ed6063837e87bf0e9c09a813303ba0f7a7cdc57d0d79337666e8cc500261ad48024f69a3b20df27b1c7170f6640da78fcbf70aa23d8a77dc6b500250d3e1a7808e9d13452449743c387864aaa729c3ab191e2e42183c8091016163452b83070f2d38563f487eb0025331e8458c5297e72fcc6c68b7e97e720b45ad8c5108562d2c21d8b39066a2fcc5ba868f0c72165c6638e21136231ec4b78a0b0b7a18445c684ad0a023d8a25ac89d096a2efa6c1c45b002535ce5b5889316e935b63ca85790f3135261de8ce099e7118c8ed4ccb8bf240d2044c9d1139e269c65e92030112477a65cc82d198d0fee67f8c7b07f532a615a8b289933224c3488e88981f19b402d4be38812471c0ce807681eb03d404747358e6a2f8c0474b999366269c7998d39233e4fc2551c82d067e0eec365809503a609a490941f781ba07da54dca19143e285c65e90e517d231d442b8859172a1eac92b4175857605d2541c7e3089221e2524c63d23123d02507c70f209d280e911929493f30ba412640cb904e032a4e4c8551725270e8218a74937747743218e148b5f20841be45ad972240f45b8432b80ee1a0c1959372812316bc2d6808f811e0242049c3c91f7e49cc8f440918126024400949b989424bd24cfc16b0c65259e911870092c3493c22a848692ab2d943218b7090e3180c37d47d391aa360c5d147d1979212123e1cb8f1d1a2e42252c4a5003e01d42a991f08f7b429461e90c0891f227483c848f0b811dce31e8815197a25bc16485e18ee61842296c877060621ea218c643088e06e42428613082225b451991de87630f546544395924622741c7c1611dcd0c162ce8cb282f7165c923412d8d3e394a083c7170f7601be43087490aa234f2035c8890afa222a02ec5530bad010e25e8afe807f0eec1bf403586fe37fc6b940338bae17642a9868480430d04218886310ca310c66587d1033a4e541208a8280330dac1b3819105aa42fa00bc89b0b79005602487708027004c00b8019002a00fc5078021071d004e00c8015002e00844dd80430f86004c4aa803f141e01bc65c83a91072285c63a8a1f17d200cc9508a030fae42bc9168e59006a47e2010c0430f86004c4aa80150032005c01f8a0f00de32e41d48839143200cc95090d9066a263402e8a030e1a400c5248a870042165c7fc405d9166453401089c30e0a3da201fc0332542004c02187c30032005c00a88911066285c63a817b004201ac1d8833f10e2303c18283b5088e263440e881f007e21ec8fc87d50d1a280c85289b900ba0e545519065057a2e643d9879480d7010c3e18033254222444198a1718ea01ac01f91f90faa) (q (ReplayFast.packedGroup 6 0x12d2103ca03040e03c20b3c04102ce0352813c7050d7502ae05585be9403009c50047eb8b66467a096c70d02590b7e3f582dea03b20c4092485d8c9a21722ddc3430b7533ce0b991228b5702449c64021867e0082202c40506990d2e1a38cf282fb16a41a540f7869205f2047c0f7011d05b60b6808e82cf059c047417382e6023a078c0f1011d03be077808e82f305e404740d381a6023a1a5c5ab011d05f61a5808e815f02bc047401d803a05f200dc01b02f9046e00d811a9fab187450c4fa196022c0c8ef8b0c9f2f2c643218b169e732dcc3478b7c9acb0d346b24ed381ae4772765c0d702120542420c82b1082136c7ff47f190563ffc44487f11df53afe8e88b7e9d4319346de4cc7a08e331a6eaca691baa337a74ac59519cd0d3e2ca8ed3106d0d361a6834e99e31864678850c9cbf205442a85b50e5935e648f855510c5086e40e8825073e086c3654d4181f231a22aeca170aba31d42964d2f831a065436d48ad902e139c2cb89b113ca0ad461985ef1ace1d7435080bb060222b266ec0512365326607e9170984718f464c4af78faa18dc9104abf87b24592489c15f12251ace0a284671ffe232c35a86b315ed28063098611030a12445db49e3947621ea4eec109218122be22b8484908f17e4423489f9a820d9a3face5f16fd0d963cf900f142631fc51e8a3b15aa2ca44ed9027197a24c41b28ee084a33f5412880751f5d07262458483039222ba3decb1b00da2dda2b8cdbd0b7a010c58342e5961a2d9c5ac8b37164601b45c241f196062bfc4ee8b06833f1a4473841038a0e492a022cc07008901be5718eb4808b067c08180451a5e15c40378b61169a2d745958705167a0cd4172831d03e22d7a172c045033e2cf4081806f16c2315c3b4832316562c5c5a68ad914d2312c4168d2f16020b945b48cdd0bfd0b961d38049066a1c14801892b122e27944eb893904fa4b643988d8702560c7c25d889e833f114417241038782312c2b88c570ed201bc634925f0876067c4358d9f068a2ff48ad8c21242a04f408146f1866a24ba35dc4e71ede36c22bfd02f15f1136e1ce839b203a2afa1a2c6f11ad501161e08c57068a218c43080450cf22f221a2c7cb10062f245d8848a808b15c42d98bfd0782312c6ca8c571f8e1aec2ff87bd068a050408b90bf002601143fa87cb10062f242454045878242fc62b882d0ed201bc172848509122f24403880317ee47342bf900f09b6011400f826918464a0a1a2c7bd078220b42d9857118ae1da44f18861068a1fd42a693a31c19278e62585b30bfe32440f78c5710060f0441685b30ed201444f18a0109151fd62d9857110c621841a284731d7d1ef66258c570b6617fc2b88d951f8e0f044168d2f0ed2014403787d50fea1ff460f886310c218dc74a8e870fd21ef47508e0d088e11d443e89e3147a035c6bc4ea18212050424484471e7221f274ac317062a42fc0a083989d0f004c08b845b1c19365662b87691e123a9c6f182e322721fb48de4d3d83aa49ea697c571180e3cca468c25911a130165b6859716c12ff603a80710d06079a081cc69067e067c0818d2e97f3043c5674be38b3a2dd2579ce15101d29ce807897094df36c458a45718ae2016a4c9cb13066a2c4206ac0d5011d259600986bd0fde2ff2473c461090d08760ce8a730812087415f411996960cd459c4041823201023decb8716d236545c64629a30a2da2037c7630f8a18a4037881d108a11ec431406f8f8a1d8c03746298f8a1d8c40986290f8a1d8c409881d108621843778af31f5d18a66c88d3c86130c54184880a8acb20ac75042a58aca0a944948993010e1a94743444d812a29ba0ccc3a5209e04540cc8b251122402c5914199833204541d280cf867e1174417839b019e3bec44687ed15ee09a40f6820f09124a9c4db87ff0ce61bf2067c82f08ba34b419f83291be242fc50e84830dda1bac0d086e71c56033c6a289f91a9d0b8e6628aba833304540cc8b1b074a07d41718b2511222c8c6b590370f8a3f72171c11503322c6c1d2908a8333225c591843b10c631f48638c90822b0e94171904f05c60e9408a8b13207e018208ac11516320b8c58d8b1107560e945648a9507ba0d1c228868f0b3a06648b98b230c7a18a44d889cf14763cdc36d8109089a0e744178b248c5332f44b788590c2610440ab840a83330e94228811516321ef40cc82bb042e18a20ccc451022a0b8c1d281988f7b0c3415c86298732051458f8109164a1f5c81e419996362c643478269073204247928b14822b0b8c58883ab15f20e940a3806116261144314801b022a06641cc86c1861a09a2314c2e31636051c59280611626114434a86070c521b04698817111ce1ef458f81471d962c92473c451068e2b246488d7d1a8a2c8c58f8b1d0e0e3012360c62905c62c6c0a38b251622018458983ab10621044927842b16462f8c605879d0d82146c2a28517163e023c3cf8b1d0e3646ac3a446c18f3a169c0a3862b0c66314c36085730afa0ff42ab8797099e15ae58f879f1639113634a8a131a3614b4238844d12ca239c481808703c215ac77789b322112f8e34a8ac9152a2c5c8bd864d10b228bc5148be3146518a61718b1b028e2c94588806116260eac34a8ac9152a18dc9ae8b230c52104492788590cd228bc5148a33162e45ec5f1c9a71366) (ReplayFast.packedGroup 6 0x3bec4434fb183da1ffc2c789609f032d143cf8b429ea3107c07088b7031e35da6eac18f026d353e3d487a5170134064488f8098ef08241384c2f9122301641b8c7714c52afe42686c50412452c73990da8e8f202c7c487f284132134647808d0ad60d443628209028e1acc9024209909a323c1a886c504111ace1388e051b060cd43598a9323c624e2359c59d1702388450589b0841309c41048fa684ff12cc6e6884d00b64814423900f1b0609fc7d38fd702f509fe41683c11b9a476c3ce827f0d663024702874701d909fe22e882f067e34b41da91ad0736353c067858f04fe0a0c4094a8f809202aa423ca8f1fae21347d383c7108e016c9028dcd201e05ec6c14a8f878e211c6e6884d00b648143218c05201e2e0455f85fb1ffa34046c189b11cde25bc3b7c76f0c21211e416884693bb04241e08ce08e8f15ac426808d0b2a2e043d287a715ca29d45588acb082e0cd49028da11356051c49c893d109e195c7d38bbf19ce23548c742719baa2dda0d5c1ab17021eac79141ab8f4e1e7c74b413da4e611cc547408d978e023409e914b185e0cfc1d28fb11e32403c3a3814708ba34b4902839b0b3a09c421b915b13ba42fc7a887ed039a39cc64c829b03563732739cd25112e37563cf8b7893bb34b409c917084e312142418139065e09c23a3c08d027a452c8078c2f06a23e9c44888331432287c50b8c7b13e22fa463a8a4513ba37346ea8e8b0b2a3a5426b8e7310a643748ce87390a7a2e045728fd7247a1d1c8fc4e73912237347458dd5197a216432b8e7293bb023409e914b1f4e22444198a17148a0e945e38c2f1f620cfc64c901b0446104421b8fd522b6169c1cf89dd24093ec619f881f105e3e9c7d88c992036088c2088fd581fa224480788331432287c65e8be910b218dc2ee9317095a172a7d8c891201e37347458dd50b2a20cc0d58a19143e285c32b8be918ea291474a84d71ce74c5c39cc79f0f562ba481e44d78d5248320d5cfd5106504f66178bc7074a20b4625831d204206ac26b85b11ce604f439c4e73867e086c41444d7905a0cfc7d884d6985f02345e3856b1c0a0ea48a583a5105a211c6e68d83201e016c9028f330c863bdc5c084e7185e04b42fd8abf1f4d37365b1879f16c1360e5aa879f16a530be8078c2f134626a45228bdf1b9a34067fe8bce985f47742de8ff7185e3bb407384bd095e2e045588ae51ffa1e9c46088a10e2a096435d408d978e0e943c68b851646023459b8f850752452c4168b59108e2d9c8fa8c1313be2f7c6448b67273a17041ab890a99b311646c14bff867e3362138d15b070902361d28bc7170a47a43b58b59067e2c8c3c68b8b0f3a139c1388b671932406c07e8223086e456c6808c65095a2ffc902859d025a02345c94d0196b2139c4eb89df182e31143c58d6704de1f5473984fc84e32d642738b8523ea09c43c5826d04de340472e427193ca27ac67f8c4518ca09c427d51e9905a2d64810805b16ce4e2c79c91d7a3a61b8a8e3c61d1361453e9c5914f16f12f1e5e391db0ad60e9c702833f075a452c41683a50f3a315c807858b2426335c12a810900ca475c8e391fd089a10943cf91e916a9019603a843700ca483a8fecbc70ad6476c1d6914b074e315c5a983a51c0a1e742c58cd70212484c12a900f067e20b48fe51af8b3a3ee2702ce051661162e22c845b0026312c416833f0b152f1e1d2879d16462c341d383ad166e452c19f882d1c8a2f1c94e845b0b17483c90a8d9f235e4a9c4db84730b1617442e993390aad4856126915b02363082907c82d067e01d421b832f254e37ec11e81f70d9612cc0624bc7961a2c8c1d38b37074a2f1c5918b0d075a452c1d38b3719ae042490982551aaa2d641d2882d067e1e348fed1d7238e113421291e989b6139c0938fb90b3a48128ebc82d0966484c8ad89b6a38f475c2b591c723b72c243cf8b06a3af2c8c58691c7875a452c909915b1b3d46b69398485090607cc8cfc32f00ed073677d888c819b03340e6801a819b03340e6801ca04b207481248e783da239a8c9cd4b0fc2475a54dca1718ea320454d5189906632fc7f9518584521cc28bfc7e118cd45ee0fa83b0a2db17d4421514987760cfc1cd8c2103a6421a89dc1d302353a8e857812e81db40cc076474d8e9a3b1c7958bf98e32023a54ec63d153903b68a480ed09662d0254ec68f1d463882076c0ed16862cec0a38b3f0e0a16743478cc11d6904be273859d130226c42f78c33021e1dc2076cb43008a2d245a591490b661c145308ad1153a20b42598c09202e0f045a08b1315fa113459d88930d2a01242738c7f1d5242dc3f189d711d225fc70889911c1e02f451e8eef2276346c46088c9088e06cc46d81ad021e44bc706812f074e421c08d80af01d902f64d98c310bd217c469180bd17f145964d185bea293016c8b29149167945965a1805b167e2cf40228b490c862cec25e85971b3a16f43cf89a3168a2914652868d140d453e34786e2a2932cfc5a18b4b16761a7c3718643008a2d224fec22913fa241a891c1f5077e1222877ceaf2439438e198845d1a5a413c67781c7252d413e22e903f877a120a1a7c837143232f432a91fd069d40f6872914ea05f1a6c808c4710db51e1634d87849b6b31ec6da91dc94070ce406f836a93fb205440c89fc896b4044397872d0452))))) (q (q (q (ReplayFast.packedGroup 6 0x4814032900f1b9a190c2cb830904e209fc3cf8d83097a16f44d38a2f23be10444b183cd07a50c2642681470d1e48120d5c84d028e48140a6914b1056385c4238dcd1b061e7c321914f030631dc702414d80ca403c6b08d4f109a053413888330f1e0f9c2cd856d0612476c032884d029a09c46c18833142e31d450f8be9143232f463d8d4f1f4e3f5c5ca869b0356194c7b6914110b238147c0819127ba42ac6e6459ba01e01946c18de910650f9e1f38065109a360c4198a1f17d2403c7d3917f00ca21340a682711b0620cc67a8eef1f4e166c8078a1f17d2481c50b8c751432358435287388dc3202440783310ed51a960328d830b0720cc50b8c7510f606f47924309a01e0194426814d04e2360c4198a1f17d2481c51089d3142e31d450c8cf5106235843ce83090f3e160c1f38fa70dc221dc77787d50e7211c43c286df1f52160435246e180ca21340a682711b0620cc50f8be9142e31d418483e71f4e2e5451089d30f3e160c574900f240e33e450c8cbd106235843ce86910d36481439c91ab0ca6077c8a088590dc206442c088670faa2034198856b011a35d2433d207195a21e241dc7ed23dd160e138900f109a45fc27285831f4e1d640a3856d1f521b5a184c84d00ca05341388d830b363e9c6a78d61201e0c223c7c147051a48122cdcb810f4e2b944198a1718ea287c5f48a1913e232f48078d611a9e45fc8008e1314ce39c48fc8ecd05fe138443384dd2282166a39bc33123461d1c18b848887cf05341388065201e35846a7884d0613051c9028833051b1a3c31e8a19142e288465e8a4513a6216416a896f0b3a17b469786db051a25c430981b1017637441f392b4829b0c240328d831066285c5228737029a0cc4184868d00ca360c4268833142e291439b8c751f4e21ec22388770faa05343ce880f0dda14a239bc68d109a051c76c920486130b8c184814d1b051a968d588088ba71e9c73891f910ce299a0a6c065109a023441a8a1f17d2403c7d38a1718ea464c4c28cd50ad605348ed88311a9e1e74024876b0ba60c6c19783291f7609ec12d86a51c622022352c2d30b02163c2c6905b00ee004c3958181035a3a5a2e9c14d23b6019441a8a1f17d2403c4268fa7142e31d48c98a2119f2353c3ce881310161d1c2c787d505de0c5c72c8879038206ac7a88e05076a46b2184c5d303da07cc1848447066221347d3814d106201948078d610f3a013c4198a1f142e2fa463a920710f221ec8fc87d520022ba48d1880f2356163c2c6920500ee004c25486a508a61e3c4b18a9a86130cc44268fa7029a476c4188065201e353c3ce8309074a0eac2418e05082249cc212858f1f02203c40987d5235648146c188331432287c50b8cbd17d231d442c917f150621e4324844b03550c262e981ed029a019439b858d1b06013c009883b109a20c418491ab15ee4812184c3310f3a0c249184af7942e29144268a9f1f4d21063248f6a8e6f0cc44268fa710621e7440788130faa46ac61792048ba70cc42948331109a3e9c03285d3106e111c198884d1f4e01943ce8a1718ea21e43ea880f0d9f163466c45d3888e05348ed80650f3a0e941d5848b1c0a104466c858d027a2bdc37e414d83ea1b3c6e685f7029a1acc4478fed065e18dc2c685d30e6e33641d84737906201943ce884d011a1dac45b880b0e8e104418b84868ba721343678dcd029a223c2fb8fed0b1a18dc359832f03ea01946f8801308c2239c1d88411011a22da0a6c1f510621e740a68efb0652117c1d885d2829b1e740fa868d0d9e37342fb883100ca21347d38737011a39643ea814d0e024154911414d8bee163c2c6876b00a2202c197832900ee004c0ea814c8e6f1e740fa83310762100466c46cf8e6e047403286cf0d1a20c4032879d109a051c8d586b10d5a3e9c00983291066202c9d68a168e6f07d408e883100ca1e74367814723561cdc197874710160c5c8914737823a1b3c0a3884d1f4e20cc50b8a4518ea287c5f48a191ac2411c37e858f00ee3a2c98b81810b2a3a5426b87388d9f360c4268833143232f463d900f1ac248148ef86430b2e47748038ed5032202d41ad84bd01d22e0457288db22d11ace911888e80cb2134032914b11223e9c1718e728ba71fbc3b5880a8a530ef424440ab8b1a33aa032c0ab09661b3c055879d109a09c44498fa7028e20ac9028c090ad602341e08c5708ba312c22680650d6603b41a3884080cb312c4158c092272117462b83c1028e0cfc0329213230e136c1348077111a007c1c587ed0ff614a42e885d30aad1b3e81080ab909e403c4268dcd00b648142cb80ab108e360c25e818304e2388c4d88e20830712f41ec85970bf60f6c02891b301ae170c4d48bdf1c8a4342055cdcd109a016c9028597201e476c8ad87691b0615ac055827f097a388c4c08c408157476c0558e05109a09c44498fa70bfe1cda055d15b1b061da42b580491b9a2134046805b240a165c4278d611a9e039486d806d15964774055827117022b944d189ad0d9e077c3d3896911e23adc6e8813311e6060a8adcdcd109a016c9028597109e456c13888931f4e20ac61c8e05157e36f407689a30aca3c3422b8f7512d215f434786130026055c0ea873aa2b7436c6aa8e04a1b709fc6e6884d00b648142cb83511b063574036856a9ffb05e406a4fd59e1a) (ReplayFast.packedGroup 6 0x307407685250b4e3be2088cb2511f62c3c1d38b5b00922bd45428b87045e01145c9811113be24744a0827d04f2297c73a825785e61ea43d585ea82232d6c592880111f62c3c5c3822f008a139c5c98c4b074e0d440248b7f19f231144b591311c1e13f427d84ad12121c943ce87ab04ae161434690bb1f8e1b1c3668d2b026e04d408880ed01ae04241598405177620b46f38ffc8b0b2d6c273880116fe2d6c4168e211b6222142f88b750b26369c77c8347094e042438e85d11ff9095e5bf8b5b0b0a2e4c1d3804915ea2a1456086d510a204dc09a80d901c2043c4608dd11142232419b825706ce306499a490996b62c9447d8b0f009220045bf8c45170e011427384fd19f22e4c1d3835112121b5409a8109105a0f0467080ed02322a3463c490992d62d6c40084e712123f1c5f185e892132d6c59288fb161e01244008b7f170e3114707913113a633e427383a706a22bd454285a71cea22144eb882d094e379c77c8c170c6e1c7469192cd015e2b3a47dc80120422d6c5bf804520662e4c4dc886793462914422c05b23c904be273893f1a0a2fa40a6812e900312cc4228b69008a2e4c02d8b750c86219c4008b870ec640c2400cb690e0a2002433ce45108b2da40228b9316b62c942fd8c61161e016c5ba882d0c86211459c8d5507761d8c4db8b870942088c84a4845808a2e4c2738844908f1e7442d48458c860f0441683a7159636fc07689a319c22914713480383da2582292c7950f3215e429247f1880e118e232846300251f3e087810d17491e460228b928f1f2b1c826473b811e0dfa130ccff18f60984398473993ae277c5ef8c7513a628c468d8fe90ad11cd62fa8cb689b7136c1ce80992379129e4168347094e169c4168ef91bce1cd40bc834b0c663f040098fc50f211b4620e9133176913161d6804918590e8626282490742176c1bf84cd068513161c086d10709125607580072025048626f8495098a048427d47378d3a1a84466403f867e00fa368c825239e0d0a352c71b17f10bf634782fc815b01d43e780ac88d73bec23580128ae3192446043658ae20d9478386a51ffe0c5c3f687fb1a8e004a352c5710b371fbc77d40d381a638922b8c82b0ad7221c4848efa88df07b4009446d8e0a12f464586f086cb0d94236846f00263bec4158bf086cb0d9407687f10bf617d44158147008a15ac5c58b6f16aa2d8c58486430ae21d8c42283a51596172459945719702019470e456b87821c3436285f50bf61fc42b5826b008a03b44368c611056051c7aa87630ae2166c909833f19ae487c4db459b85ca2cb45958b291662162e03286431c3915c638688fd04d60d4419a88bd05ca25c44eb897f1a0631bc5b68b07071a2d4a2b5c0ed0bf621b42fa8c611056051c1e08e57008a2c8c58b8af91f2e15ac2b6c8bd11f515ae5888845136e484c19f8cd70ec6487a1b2ca471df63ffa180c82d204212cc604900f0aca36b41b28b1b163e2c541808b2486cb4084259882d18121594807806506ca2ad45748a7916aa2e345bc8b0911261a5427390b713ae28a43978e7510ae088c6fc8b328acb0f0422691391d4e378c2be91bc86cb403c1e0902109660d945878b5b09ce159459c8d03074e275c4f08c1712861d74549825501da114469a456598ae4084259882d18120f04226836516b6139c5878b7f201e019419f850b0b16116c401920f03ee48546fd8e070822159412a8c212292046c047456589ce3ab469189e5197a3ef4368885a8a170cfc1e0882d2426335c26d825504d2083c0848f151f7223b45f14365a01e0f0403283650fae139c8ff8c7f1cfe12ec2588b0513ca27ac02489f112d6189c3be8a9f0ab6142c5d6858886cb1f5c5a8889314260d9451d833f1f790f9e22b8ffe871b01244f28ea286031f5c63f42718b3a1a8408785ec8413190c6da41838ca622da0a8c0ef137e05420a6c75d06021d62032d00f109a05348a5830900ca060c7028d83071a17d42fc827109ce082407683c1105a323c228844d1c1a34d408482551ede17c21c6c84d029a312c8a541839b0621340a6914b030626d45f48d55109a05348a580652042139c1e6900f0f3a1da43ae82550b16484a0c1c84d029a452c03283090f3a36c40c1859d23b6481466585f901a20e320c1c11d109a05348a583cd06121e744168c8f0b160cfc1ce8109223901966c183e71b9a21340a6914b03060f3402d92050b2e190c1848065201e471c5d943e7909a05348a58dcd00b6481432183090dc5060e6e6884d029a452c02d92050b2e190c032900f1c0a060c7d383e704e215940768def066a2e5a2b2c82b148e3bec7ba43e7909a05348a581831f4e20ac7028dcd0d8a2afc0768565148e115c7ba87ed12ca46f413fc1d10e75060e7028dcd109a05348a5805b240a165c321830900ca403c3ce818304e209fc2b58d831dee2e044238e71179615c213fc86d0ed20f5c19887372346204c0ed87d50b02345a0c1ce05109a05348a581831aba0f9a0c1c84d029a452c13f8dcd00b6481432181831b050f9e2b5884d029a452c13f8dcd00b648142cb91db00da360a184c84d029a452c1848fa707ce016c34f920487cf21340a6914b07ce12cc13843e7909a0c2434a8fa6861321340a3920506120f9c347827087cf21340a684b322950c26426814d22961a344158f75028e)) (q (ReplayFast.packedGroup 6 0x51c3918cbd007e182c5b88b6b112e3a4c03287e70f3a254430d844709720a643ca881d06e1182e391896f12a232f420b83350c1618f442d879d00ca1f9c3c085010d1e3eaa292c335082e25443f38781028e00fc2238df70972147c28a829906e2207429247818f2e1e4c14c881d1cf20fb2305ccff1056182c1188c108c1732f420b882b10b6191c3248a71155a051c10389f1066a23049dd8fa90e0e25c4305906105461e02415c72301a1134e71c83f281a34eec032403f89a632f401f9033082e216c032879d01a11cf63f3837089a740cc39e830109a51e6e2ce8a0a8e7b18dc01f882b06ca134c819895110ce32943f38d7d1112111c0eb84b905321cf435e85770f36208c38e871f01ea1772433c03f01a3254406845d185a64a6c4b2437190ce221a068c82b06ca2aca01fc4d301a20dc485a803e89a7105c068903318f6134c2e8884d06ca474c65e885b0f3a01944158951156732943f388679112111c0eb84b90d7a0a642bb87968ba32dd45b486290c8612842de44d381a2219a1b8c0d11a0a17e4587803f1ca630741118aca85bf133c7d742a78532085c76e83ec81a30344259837081a30dc4682841701a240cc5bb82a7179a0b7c6478b1a85bf0e9c89342a7844608bc5658b1a81a340cc65e84171126216431b8e930a7e1e747b68c6d06e2081c682833500ca1db41538b6d14ea40ec169836d01ae46ec0688c56854f32f44498e9300ca1db420b88590a7e3db46368371040e24c41538a6d118a22a449488dd05be088c1178acb16310b7e2d989511a0a105c19a8bcd06da12541d38c8f16310a9e65e88931d26019420b88590c6e1e741b88d05066a0f742d38221054e0db406b85dd01a2134c88b82df275201cc03a85d12132314c2be8743057a44b2153ccbd11263a4c3ce841710b218dc11083710b4e24c43b6853f1eda31b41038951066a00a411488c5115224a447c8ee7105a379c05781650106112c15384b8933f020c0b2437180b621b46828cbd082e0cd44cf8ab316ba2db41b88ae51606368465c8b1895cb1d8c6d24371909a474c1b84ab3933e2acc65e84170b2e477c44990030e06105c2cb8643066a2b945bb8d0518f60d446ae8b1d00a2368458385fb1da643d2572ccbd082e216c3ce8c7b0ec63b243a44a478f3e1ea43d5820712a2341420b83352006241c38487271c723b9c8708fea933f0cd43828f3312e10dc66b98dee840f267c56c820715da34141b88c1d04462b2c564822f148d2b2e85a876907ae0cc42fc84ec86e30dc457a84b315c2224c6478ad286e320ac70b8c09158a0e9c564420786e22b7402b805300f601f402a8079040e3a5c19a8ac78e0a0e3e2ce897086e3181c849889106432b543bb8c631065081e1c790931122081c57080a1014a2b5434a86df1aa61dda103ccbd082e0e3c849889110b218dc749879d133e2b6456e85a710620c841d58ac5235617dc8788371040e45e2190c38f15aa424c448809f00fa01ec03c805700a6029402a83210e061c5c791862789ce1f5c3134abf912e31b21c7c59d197a0e3c7498891112e2bd45708a8d151320e4526cc6318dd0e3e19a89710e061e741c7863d109e2b8419083a907562b2456287650662448c7c48cd886432b5404f8321095a20d42738c48871f0cd44b887231512015c526805512a2341465e84171bde224444b8af515c22a3460e8201141e282c3d789f712420e3c5de4a8d87520eac5648ac513f70cc422e9122933f32f420b8335133e216c6f78a8d15da224484985971f1a165c4b88a8900ae293402a8c7b141e282c3888ff70f5e22844fd4a9b8ec63862546c9b715ba165c19a89710e0a291e8198ae4936f16cc02d499f8b66190c56e899f00b62bb24cfc595066a105c3219093112232f4749879d10622b746828c7b12e2267c06f836d04461c9c57291ab20f61d424cfc33512e232f484988911d2601ec03c805312a2267c47b892502ca212484f499f866a25c45448a4d0e1e1c4445049658e4e465a09ac3a7082e126c095826b06a23f7c87c88ff12ca20e403f8039074e288467c81e302692596418884d0d8a225c9e88c6d028e2aa24b1c493218914ee29e853b10b52506024905b23c214e429b885a918f09ac01f8b91075a20e450c8d050256361c50b8af5150a2b044608335280e418415188c69213192445b48fb867e46a2433c147108b323c01f480182f210323c8ca0900251b5602782848d9b00fc59283a9172117562ea85cf074116ae04885ab211218ca363c35b07e117ae19f93248ba732f47f945d198a61af431545858e16142e19d892a835322a446088f9114212447d641a5812206a40d2899f0a46035209ec18d032204da088c7a50ba500fe47d811116720f348198b870e0a20b401f897f182e4cd412a8c212426452422d811b0b7500fe0888b39164a2d6c40088fb20662c3c19f8b7f079a16148c38b870e0a139c02484fd09f6160425680451896315c5c9844d0a160c0466c845b1afa1fa409e920f007e01dc2e885150aad16165c3870516b62da463084a1108a09844d8411191f62c3c40083510222376c6308b6916b62dfc5f98b9310ce3a82088c111008a2e4c819830082231e440888b2516b623ec58780490b0a31142738d13190516164a081110e2e2c9447d8b0f074e0d443d98f631906088c51284cd099e) (q (ReplayFast.packedGroup 6 0x17dc3568b65174e3ccc4aa85bc8ef707d4183936881d704fc01f8335082e34145e6836d03fe16b442693210d8a009c1d2820712a232f467f835107ba0cc40758b0b01ca03843bd88490b1a3e24408879d0f361fa4382885b0e66111c5c489710a7612e4996829f11af183489248498662336424481ed0026013c193477ba3562b1c5b840eb807e04fc0ff826b066a105c6828bcd06da16b455c884d2642009c4a88cff023a45ec1d98447128a251c99688d9030a02cc075910111bd16b64269321074a0d441d483ab11220454587833122f607d49b48cd9060e46ac3b28be31fa22e1a183c58d1f1220447c590491d7507fe19a8849040e32f420b88591d2614fc682836d004e16b4391819303fe282c81d42a7997a3a4c01f8951066a25c40928775097107fe6828335082e0db465e885903263a4c5e6813f007e2544165877b07e606e405982a70c863d640b288f7129207fc52b8b9083ff341419a841706da32f442c819312a23a4c16583f301661dec0dc82a70c86059447a8f590c9a16cc3d382c5109216b45e683a5027e081c4268351075204543b28307160a2c247d08dd903fe178c6638012860f111c8bd864d16fe2ab45fd88d4854f341419a841706da254465e8e9305960fcc05981570ef606e422387a7109216b442c81930f3a035c5e683a5109a0d444e083a9075625c408a80eb0e06235c47981650c0e31b41538b0122f6474a153c76507ba0a9c3a587490476133407b80d5137e01045828b091c2a0c1a4e0cd05066a105c1b68951197a3a4c16583f301661dec42c8193179a04fc01f8b9116ca270407588d9128e295e09283b2938332f4749879d0b5a00fc3d38b890e2e0cd44a8877b027e2e442248d05082e0db416583f30166055c0dc884901ae2f341d28207023a0e9c0278b2110561d94153823b0e920c9c26689710e221c3c07b837101aa1564489c041002521262d68d05066a105c1b68cbd10b2064c31b8e930a7e035c5e6813f007e081c4a885b7016e2124165877b07e606e4306816511ee23cc46d89c101d6196408e83ab0d8a2dc4302910c909302dc2db8723032614fc3ce8027074a22a481d88dd0eda03ac08e83ab074e2c8419887650ec3013c19387468b5b341419a841706da32f442c81931d2614fc0138bcd027e00fc103895100ca1db442485b7016e244c07583ab02462ae45c88b83126223144948a5707de427c773902904061f843b086070b592a9e70a87948ec31f8440a91251b8e13ac51e8c310ec1295e45488f916ca164c31b81570c1a44940b28b710d8a06b43178fc10d79244e65e841710b23a4c29f813f040e254419a88d711ba23cc454893105961dec5c383f3089618340b248499a0a0cd420b836d197a21640c98e930a7e009c5e6803f040e25c442483ab01b22ae45c191011b91212619a8971197a3a4c032876d1a0a105c1b68859032614fc013813f040e25444898ab1170e40ec165877b07e602cc388870f114a229c47c88dd125221248ef80ea922732f420b885903263a4c29f8027040e254419a8931120e22a446288f911ba24a424a8ee70c86244a153c823103e209c0be823b054e4baa4cfc6c52249263638b8dd6922732f47f9841710b23a4c4a883350b6e037c4b881650372244a424c44908962124831491389724cb44cf88488c1732f420b88590c923a4c29f820712a20cd4305891292cb466425c49138ba225c238ac207197a105c74988590c921c548b44867a1da25c209accbd1d2616cc3d384171bfa216431b853f0d8a081c6828335189a30741b481c3224a035c8b490510bb2243c2fb8715000a00dc548813504691c5629f820712a2105c19a84d30c1625c2269c7150f4e134a3cdc48325aa372a237cdf10fda11bc75d4781a34a05f230dc525171225c43d98705170504fe171813e8a4b1e6c5b84371957229f45d242df903a222a09fc147007e25446828417066a0dc42928b7b16ee259409f891316f21c5c3f387810f2a0a641f6844710ce2eaa09fc525027e2c6c682803f16f60ea460e8d8706e22ddc5388aad028e186c39e820712a232f420b83350f3a1ecc6a2885b1f52060432388c10c16282a09fc45d109a00fc19883710a4a2ddc6828b7b12ca105c19a8351027e0da416f87c7077a372a16fc3310eca468c7c482df0fde26345af915517d504fe1988765074a0eac14b8489160a04fc0f7921114f5259620b884d06a20f741118bcd07520eac08a8b050662091422e904f1b720ec2292c03f028e186c39e8371197a105c1a888970c7a2e0c42d879d0a4a244c5c487170fce1e5479e8a24922700fc0a3861b0e7a0cd43cd4887807e29f455c820712a212e499682a102ba244a292c03f028e186c39e8897066a14943cd8b888a4b32f420b803f028e186c39e863d10b61e741b8889717061c5c29287e717561e4c433c57714ae1d3a16fc76506620b7c3a8482b8eca0cc41de82968e7b2dc444b8b6a8c370dc40a3803f040e341465e8417109a0cd474988590f3a18dc8e98aa71f86186c5368b6b1eda1cf48b488db10560da450580d70b66164c05b85d901d60474302482b828e0d441d483ab022a2c0c3b2833108ba468c7c491550fde3fe239ed1c50c37051c65e841710b23a4c3ce8951066a20bc2ce8a0b0e7a3ea2269c95120a21dd4269460b8c1a41840fe909e86e3) (ReplayFast.packedGroup 6 0xfc65e8417109a020497f80b915a609ac057822118da2ab42724221997a105c01f884d25fe21648e985b315a609ac749853f01d60b4c014820712a2341419a8b0316d60eac7b2849b1b8a22a4460823b142e23e44878dfd044102be040803f109a4bfc56980eb044602bc178c04f1055088663a82351ece4232057c607017232f420b803f109a020497f88591d2603ac63d80650eda02bc973872b044219343c48b048443341420b8b010756126c11d40af8b6632f401f884d01024bfc749879d082e216431b806504421db405c8ad32356181c198853f01d60b4c0148223040e0cd41de829104c602bc11d8a91160a2c1c7b682290e4e2304450859f12e108ee65e8e93082e216429f80eb05a600a410389511a0a0cd41d58f6511522314892903b11f224a46e282291dce285c0b28c751ecd02e665e803f109a020497f841710b203ac111813f1f8646ac05c823b164102e61a8826b27a10206075803f040e105c19a808105e202e45858cbd044608bc5c18d051b420e9c5ab804909363d942b784f910b6191c29b8b710ae22e242d6c70d0c4d15c63d9898c89f31e743d284f88adf08bc1158ab90d8a00a465e90f7141e449442d922b207502e601f82f1010202e459083bd109113e68548b8889db00a445488c10ba223e445089710b460592178c08101721b146828cbd082e224442c82a705e2070c09a42f186a20e944248114826b0cd410380eb005232f420b88591d2614fc2e889710b260b4c46289290d8a254468283690b6e4494272860d000a2a9409a8ee6854f03ac65e88911d260b4c20b88590a7e00a410389511a0a0cd464b901d07524cb41b481c320760a9c2db88d681031b140758029040e341465e8417066a0bc44488e9310b214fc1698081192e40741d481c3183640ec67a918e8103224401f8081152213948d58b0289cb03ac65e8e9305a6105c42c853f0052081c3058570810303ac65e88911d260b4c20b88590a7e00a41038d05066a0eac5758f650b5a449446080810c150bc60758029007e081c4a88cbd19fe105c19a8ab9161646ac5b882f116421d945c18b57046208a4507870512e238448308e39124a230477386491c150bc601f80eb23562dc41038d05197a105c19a83a71eca126c3e48b570a76191c024885b0a7214cc17884e50d461f842b7897f09f10bc601f80eb2356341419a8417197a2dc410383a71eca126c3e4864710b61e9411580291572089450788a1124a2544773815f177a266c44e8b57009214ec36288d5159e0dc425c82f104f62474622894081731b1401f8cbd082e156405c84ed0c36216c44391ab16e1221e01f8ab901d600a41038951082e0cd43248647108e0fbc84f82c72051211e3238649007e2ae40758207066a18340b087c916421d945c1823113951f2655c8029141e43da30dc58d01721b1427687c9007e2c2c55c8559012e03ac0148207066a1e7442791ab16e2211c0af816102ba186c3d287a917122e0c70a8765101e2c845ab831b074e01245078acf04f62454433ca45153d211e0758029040e25bc4a88417066a0fbc84f8873089611240fe91c90c25186e07582d30f3a00fc55c8029040e186a3e4c03f1572156404b80eb0052081c65e84171d2621643ce853f05a646ac5b886490c3740a44438b8920763854117880f06622c82276c55901d600a401f8207197a105c4488e9310b214fc16991ab09da16cc2d68a9116061c54324903b118208bc30545ad81d632f44488e9305a6105c42c853f005200fc1038d05066a0eac7b28c1b224a287c5ea8be9024a40a42e8920689db03ac65e88911d260b4c20b88590a7e00a41038d05109a0cd47d083ab15d63d9460d8aa516ba40a45ea40b98b1a03ac111803f197a105c05c88911d2621643ce863710121fa42be806509da30da05cc58d007e341465e8417066a0f7458585ad16ca3684590833110261e7442d80b912a916b601f80eb066a1634111823b164208bc5c184ed0d5a15f45b888090b3a186a276c58d0f923e243a8832f099e488c4a9807684770cc40ffc3bd09d903ae09f803f1a0a105c4268335179a0db41d281ff264216b4075823b161603941d38b6516420cc43b288491f123e2c2c687c98f9235149118952847704fc01f8335082e34145e6836d01ae07fc2d68b91157221349908027074a081c4b78cbd18f607d411d88df217e045c00985590bc62d942ca89710f3646ac5b889550a4a1a7c308885b0e1e1c442998eeb0a191e6e5b2859512e2163455c8cbd18f61dec1978b571dda1e6c61b8637208e216c5b8879d09a620243f48b888f371634356857d12aa211c40445e38bee014487a423b909a04fc01f81ff264207d40758335082e34145e6836d01ae16b455c8027074a081c4a88cbd06621d941d8877b088e12e499681850166082c00984a9062e178c4e2829110162e2411d879d053e0a8c42d879b16ca05f4947479b804e19542db88671181082e0fa83b1157232f463d81ad03a64a1c5ab85f716ca16544b88eed041633b447b88c102ca0b2c321885a81d70cd401f813f082e34145e6836d01ae07fc2d68b83157221349908027074a32f463d8cff01d62c841d38b0b03ea42fc46f8117002616343cd86371dc2216c5c4879d1c2a4154823922311b1237e028814a91b32dc45b28f33148d1e6e0fa87010dfa)))) (q (q (ReplayFast.packedGroup 6 0x4fc03f80050d9a0da401f8b91164a325c075822520ea0d4442693d1158200a41038951197a31ec0408083118a230449488db20c225c4057885b0c6e190c5b48b5b1072287c50b8985148a02e47738495024238e205ccac100520cd482890f7118e441ca0a8b0e815f134c81d40838c0e1b341b480d70a76191c42d853901062da431485bc81072c945ad805101062c3c2fb90f48107500c72740819a0a105c19a813f00fe0014366836901ae00fc5c88b25192e2e1c1a8884d27a203ac1118cbd16ea020429d808310b6195429b8b6922f22d6c2fb93ff1071020e3d285711719020609f807f1a0a00fc5c88005164a325c5c38b752356105c19a80eb044a41d456080290446081c65e8dd10102216c3ce874b0e061972040c0eb0052341409f803f00fe2e440028b2520ea081c6e88351109a4f443628417066a1b341b482251582449483480df12e21c3c87b4005815e020c135813f007e01fc5c880eb0052081c4a88cbd082e213419a8b7f26422afc749885905a614fc45485d111f225c40408005000e07f42a540af827e01fc1988083007e2e44075820712a20cd405c83a507562c3c8bd8cd9088e1dec25c932d235607f41638b7502c202ba05cc13f00fe03ac11180b9170e0bc409f807f01722e1c3b2841701d6088c682833506d22d6c06b8331010609ac014820712a231ec0fa83d522f61dec1488447095212e40e981fd058e053c11a85f712222da46308eed118902e609f807f082e03ac01f8d05066a0da405c80b30662020c1038231045202bc0608b0f07aa082c8bd40c1866a081c01f813f01d601fc04182291a0a105c1b480b9016608c40578223066204740ff40b99a0a105c19a8083027e01fc01f80eb040e25441f7909f088e07f4163917b161e126c057844722f60cc411181fe815f09ac560802919fe46ac3b28b75170e2d6c44c8a0f1c222eda041c13f00fe00fc4a88d05082e213419a808326420cc405783690256061458788bb07dd02be09f807f007e020c198884d26422e444a883a507562c3c8bd844719b24cb43bd815d23562dd2041c13f00fe00fc5c889511a0a32f420b833510b245040c481c316fe0fbc1d5844722f62c3a040ccbd082e2164075895109724cb40fe860d000901fe0758029044604fc01f820712a232f463d8417109a0cd41a883dd0102000c03f932103ea020c590833107aa0ec49b4844725aa12e499681fd058e02bc05c8b83046a1d9448689110ef60a4425481d7026a231429d815b018205845b8816516ca19542e141658cc2223a0adc1f507620cc41ea876505221dec25481ad11e62ae45de8a0f02c904d655c818102b605746a28bbd16e21d4424684d10cc24d0a05cc951007e07d459083b1088e4cb41ea8331026a02e40ae8b712356082e3bd8cd8826b2544223932d066a03047e840b9815e03ac4a8803f03ea2c841d8844709720b1c0fe932d1572081c65e8c7b082e0cd405c8135035a075c110885b0c6e1bec447820b23022d92110c7a909d9082e2fb8fee826b07d459083b107aa0cc455c84a90ef60e4c8d582871132054c4b885f71e6502be0758951007e07d459083b1088e12e416381fd265a088c0148207082e0cd406b8185016602bc5c180b907262e0c55c8c7b250e17dc5b28ba71c82165432a907d12e102e601f8b2107aa03ac11183311572081c65e8cff082e0cd41488b5723562dc444c815f108e3844276885a815f02cc0c280d703ea0ec41ea83310eca082c3bd84a90521020e04083bf007e04fc07580810006213403f932104d608941158ab90052081c4b78951197a105c19a835107ba02bc8d58b7100a214942ce869f0106283c1ca855911aa221c996885b0c2214cc71c40af882e020401f800300fe213409f932104d603ac0fa8029040e0cd41a883dd00a2020c2c6877b0f360cbc2fb8966810707d485f8cd90026448c2428117065e25ec0a5407f807e000c55c808101d600a41038951197a105c749885905a614fc03f8083097207f4057826b045e40ec3ba80eb005232f4749841710b214fc16982071ba204fc01f884d066a0d4438a897127a241a44cf40af997a3a4c20b88590a7e03ac1698029040e230401f8ab9066a1744305800512e1020e0758029197a3a4c20b88590a7e0b4c1038081000601fc454894b11ba00fc08e8d05066a04942e883b306d225c42db82dc80ff00fc4a88d05082e213419a835107ba0604329818903862dec1f783a503ea111c6e04003810203ac111803f12a2341465e8417066a0d444488e9310b21e74169853f0006194c324818903860a9c1f7909f074a045422381fd0662448c5568b6b23560a5c0238b51015e20cc5bb8235143e1d444888985095a26648f04003997a2244749841710b214fc07582d30052081c4a883351152230446288f9121e24a405c8ad304d617444b8800309ca001400381fd07da0fcc2258164800b03ac65e8e9305a6105c42c853f040e00a446289291182243c45488f912a20cd411a8dfd1dce03040b2808303722592001c00300fe00145568235157e37f43c340b981d600a465e88911d26105c42c853f05a6081c45488f91ba202044a8833506a21b140fa82a70ba204d44b881150762111c25c932d03fa0304306912502ca01fc83440af85a600a44a88cbd1bfa1c9c7738971125216842cf88a68103) (ReplayFast.packedGroup 6 0x1c641264383828e0f2c2128341196a115c1c1887f03d2007400d839381de0dfa1c1c425115d0c86007852d1dde344214bc05319be0a5a184ce5116cd0a5e86e923c830f22542ae403d9a3232c201dc7e91c6900e612393ef07921d941238331052e3cac21c8a7b0e324aec077804e806f014c449863d1e822164308861305aa14cc0c3903a801f2a8401d8aa90b3a003c01b8039007a3aac47e89b50e1a1c144c28ab515621adc27d403b80762a1c55e403b86122ae40a38ac111222a8401d8039007a20cc50f8a1717d229143ae88151d550c2662b800f807600e401e800f15720c2455887051a4627944f58cff12d63cec55283211552051c7358ac10d7e2ab434a85f08643003c55c8aa1007a00ec1848ab11a4627ac4b580390b3a38842f98aad0d3e0d944224309801e1d8c55c400f801e2a6441891ab1552167401d8039007a3ee4184870507522ac43b28a94801f20c48d58aa90b3a00ec01c803d22ae3ee44b5870d0e0a288455a8ab11066003c55e8891112e2b045568765019d0c2641c8bc122ad0bc63e08b2e83cb0aec159817302d2146403b410783ca1ed460f804517062184621810717921d9478f41e5808a1ed45ab8863008a22cc5b284bd0e0a1ed460f8b3508562d1c5438335054e165c0f282f1066224ac59089d71c8d0796022842b168e2f2454382a711662d942cb87b5183e2cd419a84bd0e0a163c0f2937a85e3014c022842b168e2f2454382a711662d942cb87b5183e2cd419a852b082212f4382876d14fa2ae4178880f17221f54801892b103627944eb895722fe1d643ad873109c207ec1188e39072a23541f742f1887a2f2421587b50fce38ac5fb91cc854f01145b842919aba00fa04fc6551fb5014e0298aed013e323c56442878b1a004a13dc67322b109de7ea8f0d0fda11aa128c005193508963e58bc8814b10ac4108e8f0fa2218a051c16d00ed02863218e408007000c281407b8f3a2bcc0324079800a338a029c0531511015e3b2874c80a7014c570809f15920cc402b8acd07562b1403c889515ea3a9c417845d111245547cd407980a62b8403c80a1014a028a03cc68d1d4e1a5457a405780ae014c04f8ac9067e438c22e868880af2bd40298ae1112a0c82029c3a500a62b141d58acd00ae027c56482e300f22bd4578889100f620cc0e1c3311432285c65e8c7510f221dc2238cef235a120c0f684111c2a215c184807d8eca34da03dc09f15920b8c57a807915e2224419880571066286450b8cbd18ea21e422391ad0906163c2088d3b101d015e3ea8057064101e619882350876090c6fd8d7f03e632447ee4057813e2b2419f805515ea22448058af080ab117415481cc80a708941d281c3159a20c404f8ac900fa01ec03c805700a60154198917b26d22a34223845119b2104457a8ad10ef60cd43b291ab10663a5c56e8a19142e1c144a88c7520060fbc307887a844b0e940e18acd03ea027c564833122f64da45468cd915ea16344488af117921f2c6b5911f0df9070e19081f5013e2b2465082e30876070a0fecee3047205f2051ce7d0dbd027e112807900f6015403e805300ae027c05280a31e4616b456a41d3884a3532051c1fd15da0c840fe8aed0146089444881d315e108861a39248814707f4576822501462bc45268c1a8147028c566822120162b82110c22503fa2bb444a891b01462b3421d809f03fa2bb419f90d30446089444a80a106fa0e0c1dc80d7044108d619f843b2649028e13580a3013e0d4411a8a19143e285c5108cd5148a274c13d8d0f044a07f4576826b04a22b8444a90d915a225d456e869127d109461128a9721962b74568859d1ec21d5c801423583fa20e45764225844a2bc40fe8aed04a20e9411a83a9075a2b34562891f087649dc4314251844a2bc457a8c0715b2424c1288ae10c7207f457680a1014a20e451089d314a61b62112c1fd15da089444b8ae104a30b8c57a40cf876a422c067422583fa2bb44198af503fa2bb4051809f143e285c66a8a45044a2b3412883ad158a34b40458ea702120954346827720fe088c64c8ad884a308945668a1f19aa2bd4051809f04f60954045c82f067e022a112ca1f19aa2bd40fe8aed0146027c1d4812104f62b4412a8467068e20bc1d18d3d1ee907f61128c6f00f201ec02a807d00a6015c1288acd1302262400288b515a20f0481984511a6a3a5c12a81fc84a3213403c807b00aa01f4029805718ae40cc74b8ad50e0a0a1c228845d15ea1ddc12884e712fe09545228c211ec2042456e85f10d1a049a044c59701110a1e03c807b00aa01f4029805720663a5c3828ad524260954128c77709ce329c4bf423b8682367c909820f04d2026418687f0846b0ea419f8acc845720cc31c85971b5508960228af0844320dc67e8ac4841720cc65f8dfc840f21fc06641ff8752306a0fec22f0146027c13b41d3875a0ea45628acd1a8210ec5e241c395ea224457841659ec22dca0adcb9326d62e820a7c5dd095a463209ac8571822397c20d84190b0a4f8a090c0050752326a075c55f0db503060f686f315e502e61e59368815f00146db408385661032040c3c9186901fe3868b8c807f0f5c198876918d60f4414b820f04a1001620b884d066a0d44682803f027e01fc00286cd27a20da406b808102563ca458785e316d102066828417066a)) (q (ReplayFast.packedGroup 6 0xe9c18e8b02847740cc5b680bd16d620b411d873516ba2d3c25e8f3327162c0c1e68c8f16321c146208261130108ee6478b1920662db4596822f047624fc5ef827d16060e9c1eb8b5d09e62d3a1ebc0bd09662daa13ed03316da20b480b8b5d21922d3a11dc99f16e600d40768335191e2c648198b6d045e104405e8b6b183a0db41d283a701ae3374581406d877620b41eb89d4806b081c214924f017a2dac01a8b2d0476323c416827d0bf211ec0368f05065209a4110406d991e01445a78b1920662db44168e150ffa11ac8b68b0316ba165403645f98f6e163c4078e1503da3a6213ed24f0f6e115422984731c2a095e407858d0b1e200c0094207905a0f046708451040e34c201ad033191e02f45b58341105a0f342128f1527161cd401a423b933e02f45b59033105a481411d8b2d06820f34212873506fe3ccc06b91ec84772dbc8198b6d133e2dcc6478b191a06275c60b8845105a384c12a83c1044102f63628845191e20c41538b73112608ec076806113962d7441680bd160617e465b40bd908a40cc5b68831054e2dcc4498c8f16321c1411d80ed0d8a29b45a78fc70092139c75487150e7228a44bf89911c224504707860f017a46da11dcc8f04ae2cb421284510475095e41689cb16ba2d3c6478b19202e2c0c024903316da20c41538b7314da08bc1d3862913b6246449e827904fa297c12b8e748c5321144e58b5d105a405c5818c8f16320e9c8198b6d045e2d3c0248831054e2dcc4498a6d145e28f44988f6d1402140c4999153122e247467f8cf91a36284c89786289403224c8fb49cb8d8a20c47e38b4f054e40cc5b685b30d8a475a4e2c82d07a1255638d89549383289475843e787ce03b2465c57111b109fe23388cb0afa3c2461281d504fd267e41882a6930f261c82049998682451a4c6c099012a1af2221c1a708860dfa4c4c55f18b2097a0c9c1931ba925ee4b789b0825b139c096410385420a7c0814975a10e023a4b3c06312f90f5e2fa8e4486930d241eb4965811e2a8c8434911922214324abc17d0bb9255638c89bf043525262ae9084928308e49c94925811e176248dc5dd099e49ca0fec82703f90726648886b1b260cbc0e4491192e615ba232c4cf08c9156e2b1855b09f9243e8ec92a680af0edc02b47378b6e1cda486c82324b605f247ec7171b661d3a47bc4cf0aad187e1a18c0c8b5705e42d545738e321c6c07744658f8e1d421bbca850fae29e2175c5731019020611c8080834b0b440cbc1950c19025e0d280970b4e065c291871d18a648d4159929f05d645ba0d2c097003e05dc04a834708ca36020a4c06510a9025e0bb8097234e0d3422a8cda812f025c1a685a703ae075430f81a518a5025e2d3834d012e37940eb861f18a6149c0398177081e33cc10b8f7d0b4e05dc96085dd03aa075c0a48377073105262d381772582175c2ee81d503ae29dc0a4839891e73a3c99042e7971e37f45c141a582ee102466d851b107e069403b406780ce3594679424381ee0b9c11e8243077203bc4df866b0d9523663d387a509f1235e5bd93f70d1e051c5b848d58c7e040a27bc24109ed233622b80a48643224c4e88320919337fc3ca48c78b6e157a462cdb1169d230e2f188f891831674596467d8cfa364c5e49044917f15c427c4849897a304c39682d3109122ee2ae84f8915f4ecc90c48ada49e120a09acb2311262c6a029c05302690dc602983708353014c81d400f801e014c0d44737801e014c39b4209801e014c104412f80a6003c09747cf801e014c3e7411180a6044239cc053001e1ce21c6c00f00a60e3212bc05304ad040e029800f020512d6029800f096922ae0078053115902f602980bc9153003c0298cac914f014c007903c914b003c0298a00854b003c02982a4891f003c24743df80a60f7a1fdc00f00a60fea3e9c053001e1f4a450c053001e43da44ec00f00a6475244cc053001e2f72443c00f00a641b2425c053001e466a00cc0530031005600780530029212602993e2908f003c0298f028ff7014c6c247d1801e38223e4c00f1dfd1e6e0299058856f003c15b456980a6003c2b442c380a60b0a3c6c05323411e26029800f1c651dc6029800f0ee1113e029800f089d1e1e029800f1a851dee00780531c711dde007805322bd1276029849c8eeb014c91e4769801e48a23adc053001e39da3abc00f00a63f623a6c00f00a63fea393c00f20c11c56029800f216d1c0e0079096809b003c029804c845b003c029822c89bb014c26e46d980a62b6a35fc00f20f11ade00790688d13014c83b465d80a63f7a314c053001e38ba313c00f00a6235230dc00f00a62b5a307c053001e40a2306c0532249182e007805315dd17ce0078a8a853b003c14e400d801e00322f1c00f11491746007889c8b6f003c4504571801e2ef22b7c00f00a62e8a2afc00f00a623322aec053001e23222a5c00f00a622aa29fc00f00a6230a043c00f00a6021a29bc053115114ce02988c480c7014c031452580a62302281c053177d13e60298dd089db003c7f144e580a62b3a269c053001e22fa268c00f00a6366a254ce631c99126e26b8e9f1f2912562738bae88d707ac2fd815310961fec0ea86fe881b3b845c28b670f1a47d439843d7873e44ec1cd43959842484c18e913a87270d0c1c9413982720dfa10ac21501de) (q (ReplayFast.packedGroup 6 0x394901886713450a462d9805b017a165c382829115fe2c541d3822f0776334c73443bb80b60eea148c7050b66016c05e8597097a0a4457c822f18ca275c49583bb86660cd414d80ec852312f438285b300b602f42cb80e508da4dec07683330535084e4e28d5d007d081e103821305210dbe416938b07a201b419f836e85230a44416803f040e4e2c1e885b300da0cfc1dd836f91c630841ca80c48523025404c882d007e081c9c583d10b660cfc1dd8e03023603120f5c1a70e0105060f5811702a5008e4ed89a7127a0504148822f078e03941d385c300460dbc5018a5f083a221a1e3c22f028216cc57f8043211e170c60992010f561ea43858800840f20b44269033078e323c4db80bd0b2e130c1038b53160e2c7402480e5074e1d5490180ed135a23c44ee8132840f130c4db80bd0c86165c64783c7040e28bc4ed89a7052213646df8afe89b308bc8674207817a190c6f791df01da104410344c3936e02f43218597007e323c1e390330d8a29745988b2915f62c4425e80490b7a26a44d38985145e416c83791df0a721eac20891e1133a140c20d820701d90f1e18e803e853720b41e08451040e0e741cd8429019a20fc1a5826884ff057407485e311b9050601580270b8504e68638e2881a325a475b408992ce130a01fcc4b007e16cc2ff403f989602241e3803f08221174241848506620ca40a09138807f04e4532811d024e02240a380bd0b2e00fc32685b3109a09fc0b18b5301da1c1429789b1209a13a40688a2f14522e6449689690b0a441c19a863f056e136209cc127011200fc32685b3053604e413f8bcf136214be65e80d082730a6c0448411078e058c076841704fe2cc422e8d2d090a0cfc09c40d181a2216a13fc82d078e31520b2c7170f66374a0b1c27f22cd022601f8845112616cc326882d1812016c05e8691011201840b14089807e21142d9805b017a1a442cb882d181240cc1e08893109a193419f80890db6076c85f87bd11c6484c223887b147a28ec0b289a7197a25bc30e85bd0592216430887730a5e1c9416a867e8f7b00fc42285b300b602f434883c1112621346cf8e070822035c8ef8b99145d1ae63488c7512d221ec2968dc70c2606e445441638b6603b402d80bd0b2e081c20891df1d1a28a463a896910f614b430886130372159c45440b3816606140b1467f94ea06a22bfc0e504110f6663a8969237100fe01f83d9105a31545a88b77053716cc02d829b0afd00fe01f8b2f0b662c145a88a71105a17246048b770d72016c58d80bd05361c140248597242e279c6ce89a31352088c11387a9130a3c548f08a5101da0adc4cd403f8b6600fc32dc05b017900fe2cb9033009e2c145a8882d007e1ef22bfc1270dc50f7e20d860e87b718e45ec41f196022c1c38281f085cb011401a42918afe2c52130c9ef12561df43bf833b0a12141414f88be82e705cc2044165947625bc51e89a70c8a16fc0c28612806b09841729033170a01447c283df206605945b38b59170a19fc5c9865b23ae2d640b28b6705220f1c33f83df006a40cc8fa8b930bf639742cb89d7115e277a172c29107be2d640b28b6720662e1433f83db16fa474c91286e2852305945b3867f07be00d42cb9033105a013c130829105c9098633f83df006a2e4c5ac816516ce40cc5c283bb23ea165c382826111d326c454f48af948a32248608ecb0b8116ee5b391d317b50f7e02d816582ca12cc5be42799afa0acc0bc87970696148400941658d8a19fc8108b0d20662e145c98a81105a323c1e08b2316b2347422692f900921c54474897f1c1e44c40b289b517d24b64691825504b20d243e783df166e30848a485ba82cb19fc5c98a81164640845868715122a40cc5c2882d0bd205942f885a10212043c70684e5088e09e445786f526d5250e6838948923b018c4d049199d8e1b2a471c20f04d119fe62b8365028e02f42ce8f390ec62e143828d1d19823aca13ccb23166e3e141d3827889471c642518748880b1f1c7414127824e1014436805b1f8d101633f8844824f40cc180868d194a211420280ed10da3f1c41681270d1a23b461c8c0900c110164368fc7105a1a34202805a9007066c066480181be039c45f46f580b6169c41686f48e7334243cb46298aba2362202c0970b4e49b46d38e150f720acc51384050f2e20046848f12824f18a462b86290e7221347e3868d024e1d8c02d8301268a01d493647398c5219fe346845d1ffd18a64268a532641189623091548bf30cc48aa44f3837a22a2235c817066e0ce4398800d1d890f9e33f8c9087af33fc3984325863e0a9e299893684fb238c2af423b87962dcc05e8b7116ea22440d58a19142e291463d80bd16e222440fa8b5d217e2d3c25e8e411e6618dc01680d711be042408b85ed00261a3419241ab817a20cc5b840bd806a471405e8b2d191e2c640d58b03074e40cc5b6822f008a2dcc01a8d0313c2250c60e80ed04fe0f9a0d5d03316da2d3c01a8e1716ba12f41b2804523a6323c58c80bd165a08bc3828624817b01145b9803506ca40cc5b68b4f017a2c0c70b838316ba474c0768e1d0dc606ac3468ca4817b00d41b28c8f023a159201ac23b20662db41eb8b5d006a2cb41e68f33169e1c141e94035806a03b441882a716e6105c19a8c8f163240cc5b683d716ba02f45b58b4f17ea) (ReplayFast.packedGroup 6 0x203c5a7879d0ac2014a0e1c7d5038508ee42685b3038a0bb458183bb019e08ea1ddc725167e16cc1768351017a2dc413583af1e662d3c4a384bd233a4f8441983bb14321eac20c8a2a8e4b0bb40e28725074a10943f5c4511add1c9605e8b7116320eb40e98b02838b0bb405e8b7116d61cf40e28b19075a2c0c3f5889916ba20cc392838316ea3f1c0c347258fd62db417681c5017a2dc458c83ad11322d741d2884d23a62dac39e8833143233fc63d886710423af439284b7197a1ea43d58a1714da2cfc8a084f9056e3ccc2c248678822219a44cc0bd16e22db419f8b030e7a2dac53693dd01fa4c2c64c9113167e49cc107852b01162dd47e388331432285c5108cf5197a31d44e98eef124e3d9c296860a8fd702f45b881c516320eb4581873d16d60bb41d287eb082249cc4338b5d035603f42678a1920e632f40be8de110b1219e32685308fd70bb405e8b71038a2c6419f83ad16061cf45b583a5109a0dfc98580d716ba1fac6a881aa838b0bb40e2803916d9071605e873d038a2d745b88833143232f463d8cff109a474c17683a510b2104478888218b7a171406b8e3f20e107160e282ed00ae2db45a780bd0e7a2dc45b58833143233fc1d2833f0e0a384465e826b06a229b408e93dd20360ebc59f84111296450442b87ab0a6d07161d282ed00ae2db419f90e316ea208459f842508a239b45d481c503ed217e4f48e6c904302f439e8b6b16e229b44198a19143e285c65e8be918ea1ef68a089270ee73d9c3aac7052326229a176c3a5017a2dc459683ab16060bb45968b6b017a2dc45a7873d1066286450b800518ea2cfc3aa8b751f8e346c6e38f250a5a13ca3aac34708a220bc6708f1924f51c4e397835f10ad1bbe223917a85db02f45b883ab16060ea458c82ed017a2dc48bd8451015e2cfa176c1f5017a2dc444882ed15762dd233fc33126d1197e1a8824b066230ec4b08f890025196e0c8878c8113119c41783470fda3e6c8de81d10111191e05e883716e118a65b68147170d108e29b81a912ba3bc421140e98b824f8407445ff912220dc50b8ce7069e22ea2fdc17d1249178651089d304023b04454432199ea080419045c3948a392460b84e70eba24ac10289891c9e318c00a456b82521dc22a7d2cd0c5114be50c896f197a18f47a085e1051913663828d23029a2622261c339021a036485c44a789621cb221fc9d1145e28f477786d710aa216414e85390ee910c641784311d4d022642f90df074500265b2859714150006004800101110eee1dd86470c8629a428143bb94da2d7432a850283a707d41dc81d287630ca43fc81cc86ef20842b54233a2f6180a100ca2113a6285c63a902e83cf0ed42c7858d19b246b201ec03d03ce0eec43141e78776011498287d510da10ec5e4842b205a153433c8be5101e1fd419890d8807b011498287d510da1f5c100886b1792079c19891a3101e46ac2c0858f16de1fd401e8691112a4aa441942018fae0114982886d0f8a32440f7843f007a301c1e39037141a4c0481683a906ed079e022930510da1f2c435843b085640b45f290d90fea07d41009158807b0114982886d0fea22543ea81e726020cc41ea83b10466111c5e4854f235600f45b741e7808a4c1443687f5112a09ac0f387cb10d610ec215902d15a62f920f3c26b03ce2f2403b886b0f3a1f147eb900f156e431c5994377808a4c1443681f504023fc441c8a1919fe0ddc8ac93290f3a1f147eb900f1b750dde0fa83bf1ad50da68508d7e84031f541008d7f0dde4282100cc0703ea0114982886d06ee1f54253852b0f96163c4358f9f1fba203c37e8411085646ac81683310d1a2f947999301066a0ea441c8a19142e34148018a45179a0da483a82011e6a0c4c3898800894f21b4022930517924ca43ce87c51fae403c81b902d078e4c041d483e7845e3b6a1e3c33126e50eee022930510da1f1464883e71fae19c433d87f50fae2d8c3ad8b6e86df1d9419890bd23450c76810805a84f319443d282c8842714b44544097868e025c2d3882d1b4e38542538ac3181e09e491a41f1987a3d82036c2551f7100fe9008898804740cc01f8023138a3572011c9b7017a190c011806d206601942d98a6b007e0f0462585fb206616cc416833f06de026422c8a1d018a2ffa011c5b30046190c32d40238b6600fc62585fb2066084c1b2884500da01944268023145e216c02d80bd0d3e07c41ac835b2406268c4d48a4517be30445e741f18b66213401f806d2066019462585fb00b602f480781f0842716cc02d8f328047269c0118dbf160d07c62cb85b303e224ac07289a3240507e659980e5161101b6416806d0b9207e2103c5b7131d07e6036876300da1ecc2d987170e921d2c9bf8cb91a3d01b63b68213040e00fc41683cd27160d9442285b300b602f4321806d16a6197c24a80d7067e444c60a834880db16cc02d80bd0c8600fc2ca8365105a4e2c422806d14ca2bfc58a81f913ae277c1488c89013d07e63828643109a264484d82911346480c2de80d701b6038c44381f922250a4634f8705182e29144b4871525b24d34768861109d22442036c5b300b602f432184bd1c8226a45ef84bd007e3194111806c840f00fc18e803f06ca211410382911652390c5984291807e0d944228213109a16cc02d80bd0b2e190c1488b53160e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bdc0e6405582022dcc0c78b2d00aa163c9278b3f000a286409fc053017a20e45b84055882204045b98053017a2dc40c78b2d027e1e7402a8b6d1a8a10a403c8b3e80ab04045b98053017a2dc40e18b191efe22445ba837700a9070e0808b7300a602f45b8818f165a08bc3008ce2827f10440808b7300a602ac05e8b71101e0cc423f8329163207345ba8891183622dc50f8a170c6e2fa463a8a450dfa1a3405e8b7110f629b45a788c51e4a43a46a584e7102a16840de84e50eb904060808d8d16d9040605581010386071c09f86ed100a121a0e3c1c3015602f45b8818f165a0da4435879d0f6a32445b781f30e0e121424383a506620f9c58c41c3817a2dc40c78b2d082210ac5e48b3f0b1e1f2c407833116320ea4117828a820304045e486790b1e1f2c37e847f101d0406080813f192220147a7413f8b1e3e7c9948807086504061b4886b12a63242051c2b905660794009851520ce028a055c0bd16e2063c59680ab05da0ea41d58b7316322c0c0808cd8824319d433d8d7f0cf210f41954101866216344078225078d02ae0c78b2d017a2dc40558b7502022dcc44881210b1a118c1288b3e824302f45b880ab16ea04045b988910242063c407879d1836286465e845122f904060558b750242111c05e8b710d9e203c1b487b519222dbc4a9868d107228dc50b40ab8242115c230845f1df62cfc009813f0b1a02ac40883690202219209fc0bd16e2063c5968b73027e338a090c30b0386048423082868243070c5ba830b031e2cb405e8b710662163440388051632004c7cf845516e62cfc4488120838711cc1858447031e2cb405e8b7106622c640e1868d1df62dd42288b3f038e2db40ff8b73112200144f141ff86d230aa0e3c0bd16e2063c596822f038e2dcc1b4886b0f3a1ed478b8b6e838f224467481fe83870cc458c847908ee02f45b8818f165a1bfc37e834516e647bc5ba8891204628640028451167d063e05e8b71031e15840e183ba834b02f45b88053106a286467f8b6d1c2232f45368b6f00ca05246fe81a51dc1070e0c78053017a2dc40f38c1b1432285c65e8c7505120cc40e1880f038e08ec650844703e647e46be8b6e851302f45b8818f00a6306c50b8a4518ea287c4c28cd50d8a2c6402b813316ba2c0c7998ed11d2a2d3c02484e7002a1f8c89a887884770cc41e4848283870f240e141c7882249cc42b858f1d0906c63d48502834b36ec0d24193818e34c20c7d00b16e5060e52d8838826f02f45b88053106e33d44268a6d16d6474c21f413380ae3ccc05e8b7100a6015c5ae8837143231ec09b8133026e02f45b8805300ae20dc50b8c75076a213431b91d303ea033c5ba81e7186e0a242424137817a2dc4029805716ba20dc50c8b4f142e291465e841110ce21645b5863703ce08ec61b41338b7e035c47d4057876a0cfc02980bd16e23efc02b873d02662c0c44c8c9926160904487841102fa064a099c0bd00ae1cf45b583b5067e3efc58c8b4f026e088c0c19273121e01dc47d8b6d1bfe0ba411e80d70266023a0c1c0bd16e2014c02b8b6b0e7a2c645a78049026e088c6168255011604f45ba8837143e33547dd82f3142e31d408e8a6d0a56060c120817d031e064e45b8637099e3a6a0c7c31b06a21044166810f0f1a140c2ac8f670add060e29582f3044602f45b88053106e286467f8a6d16da30441678324827b20dc5108cf9027a060a09bc049017a2dc40298837144233e450b8c75143e261450c8cbd076a0cfc536837d186a381c9538411167e035c295885710b233ec09b879d02121b4c3648d2d20b62dd4256887b10ee111c3bc90250ad21d3c5b6410f876a0cfc66c848103ee071c04a88e30731015e1da833f1f7e2c6402b901b11f60df458180d70446043c98d890f011e27e45b68dff031d04ce05e8b71076a014c02484c51c9e2fbc12a8a2116de33e438e8132831f02f45b883b500a620e45f78b4f14422dbc02484c519f21c7412a8133826604241cc8cd90a3e1e62087c22316061b1402980bd16e229b4295810f169e01247278a1f1442335467c8fbb026604f409b82cd0362078c29b890080af0ed458c805724e61044581819301ae14ac087c6c50b66014c05e8b71169e393c0248a2119f204dc0998109021e34b45ba8891116e063c32c8bc303c5064e581852b0d8a16cc1da8053017a2dc45368e0704462d3c72780491432287c51084c5197a335467c82551f76022c5ba889110ae22dc16781930c19071670385fb0bb2083c40f834880af07d42fb80511d21014e17681c50e4a014c5ae83a5017a2dc41718b7510422c0c1d68b19067e079c198805701262db44198a1903863ef440787b716dd017619f80930ce6079c41091590dee07b402e84750bf6098c08d83988bf705f466685fa80bb0cfc049833109060df466c8239080205f402e482183ea17dc13d8e9124e632840284725838a02f45b8856191220eee1718b7480a70bb405e8b7100a62db41dd83ad00722c621ddcb0305da014c5b680390b663ccc5a781c503ea0bb43928b3f14da033c0d58b751432285c63d8cbd18ea291474a8eed2216135c0f38a830aba13e420c88590c6e1bf411dc68d0569014e0e282ed017a2dc411d83ad03ce0b8c5ba8b19066207143928b3f05da0d441d280bd16e229b44198a19142e33fc63d8cbd0386) (ReplayFast.packedGroup 6 0x1df218ec33f105a292c4b286ca861f1a64754430b8f0a1c0a14dc71d23e108461088f82843715542a3879682c715142ee409782c60a6c04b83c102c60a6c1a3882d0b4e20a4185830f0e361c6410d8ef327be0c742e785aa863b0a6c1a38163105a169c414871b0e3205e42ee866923850c3e02280350602058a185c451105a362c1e2829b068e0dd41ce8d81063a16e2166c21701563d0a14dc2e507822a6c0b18347105a302414d830082c7016c0b182cd068e0a6a176ca2910b1058e0b18845008a00d40118b6300b600cc799812d169906ce0d988a883e307c485242cf9ee601da166c045006a008c4d7422580460b9210ec0ed168d080e4228b9083ff142428288be83ef0cfc1cf8c150d95070e2818e6681931c7c06440558db20ce402a400b84be080c0058df280430ee419f844100423da20d3c6a50e7e365a0c7c71b103a15cc4df83b9123100b640a8729005903a6292888711b603a20c1c89b098104de38c895e80af0ce42db40538a5a135c67388a88067015c228805316e604dc02b803317fa10ac7e68e8f1f1e2ec461d821c817b10ac22b88cd111622247cd830f0ff23d1a02bc057165a2cfc19a818316da1c1409b8f33017a2dd40c791c4817b00cc5b580bd16e22254803418f826e1db40c18b6d0e0a02f45b88057165a2cfc19a803316d63ccc53990071432225441c8b7507520eac22e8b19160617e4218418380ae2cb459f833500a62dcc0198b6b026e2d7479387c50c6e218c7998bc917ee154447e8b6f0e1a24bc4b881cf191225ac4f28ff70d262d3c73f90e7056a1f6c0df87fa827f19f479341378306014e02b8b2d006602f439e8053167e001450c81c282670bfc45440898f2634244064053817a2dc4019873d011204fc50b8c75169e2dd45b58dc707ba014c0c78fc71a023c9418184f281d714b42f04089806647146f191670eda022202fc2d512b2266c4fb842100be06440c687af0b8a12f40754057867e0ed40ff8b73034e0d440198b6b14da070c50c8a1719ea32f463a813316ea3f1c0c79111026e10fc296844700ae194401c8b6d0ad22cfc4548425059a06b40fb88d2826704cc8e241ff826607945b741ab81621742099c0bd16e204cc5b681a71066286467f8cbd03563cb45b941ab817a2dc40998b6d034e1c1c21d82350446417471641a7817a00cc39e8b730876247c92f8d790d06069c6344133806602f411281ff03562dd40458255105e117419f83b50066070c50f8be9263e1f5401c91ef0266136a0d5c03316d602f45b881ab142e31d40e342cd884a0d04029884d006602f45b883cb27ba0dfc5ae91d31ca90a2e32887a51de10a263d384191efd089639e81ff98fa2dca0f2c43b1f1d075e1da833f0735071e44a91048387014c323418f80a600cc5b580bd1f0e2dc20c1cc0716e505a649388a68037066c00d4121868e1fc4055c803081d01562d08970806700cc05e8b71031e2cb43628a6d00aa1e743fb816916e6014c0908637015611bc4a98b751afa3514448883516de2db48078f7f1c5a286487282ad22ba065c1ac85b5200d02ae019868d0156166c5ba40ab806601540b48b7300a61f5405e80ab16e105a63fb87f90f9632445e4867b03e6121c37e831703ae15f40094121806601543fc80bd16e204844488b750fde1fb477d801308de4124473412180a601543ce80bd1de22dc2055c8911cb101565a7818f165a02f45b8805516da02ac5b98705024205a458c822f038619d40c18b5c8387063c596805516da05a458c822f017a02ac5b9812116e221ac208842b05162cfa0b4c05516da1c1405e8b7100661f540c78b2d02d245ec1968b0282d301540558b7302422db4019818f165a33643f4857d16de05a44358475020104860c78b2d017a2dc41d483ab16322c0c8bd81f50242336488f810082d302f45b88a6d0c6e19d46bf8b5d058a12f441c8a1919fe31ec4fe8daf0f0d04067bd9328815702f45b88b6d00661f5402980ab16ea306c50f8be91c9902ae01987e70155015602a8d8d16e501f6198807c80ab0154055cb6f00a602f45b8883900661f5463940558e4600cc3ea80bd16e2063c5968a6d0eda45343f387171c2a2dcc5ba81ed00a6224441a8e5914321a3465e8005167e11547d886fd0c6e2164208841f083a108c2438ccf0a561ff4197865f0e9500ce0c78b2d015604045b9805500660dbc0b48b6f0f661c5c09f8a19000a2cfc6678d570f2628940518409069a2e6c3a7416982022dcc09f816901560154019836f163204045b9818f165a02f45b88a19143e285c0028be918ea2cfc0d28b75111a073471586ed18750696857870d1122464c8fc8e71038222a20b4c0bd16e204045b980ab00aa00cc6a281f3090e0ec45ba8891100a1e740298c1b1de2285c31b8c7524a21bf2019c05502022dcc055818f165a1b1405e8b7116da2d3c09f8a1919fe001459f816916de01943838d03034a36ec58c889116ba0cc45ba8781090e0ddc44681cd17a211a437686eb0dce00cc7154169831e2cb40808b7301562db409f8a19000a2cfc02a81c31aae071c15c82b30b1a163c009807702d234c20e3c0bd0dc1070e0c78b2d015604045b98b4f027e286465e80bd16e201540028b3f03862dd4448893119fe1b14536879d1afa215c42a81f3090e0cc458c822f239642cc0cb41c3911a)) (q (ReplayFast.packedGroup 6 0xe941de870d1622501c41c8eb306760cf450f86d917d242ba10cc2e302e60bf441b82191d4d0bf619282e327762ccc17e8b37165e05cc52e82f10a5d0bf651089d3142e291450c8c7b05c62cbc1928c071d4e2cac0e586391c6e0efc17e8afa84330e940e5c98d08ba20bc2fe86bd237a072c1cc839d0912086419882688bfb20bc035c45d00d514be44b859d143214bc3d292908bf70d441d583d1000a2c322fcc3351f2117d65228c750b2a1a5471b8ce709ae14b4344856e800f1d740a68989000e1fea146c897051910363b6840c81db206407641878d2a061a145c3011f49032644b828a80df0324037418f8e32063a2f4c0711f65178e30386c28bab181c34145cf8c0e1a022d8c6070b6105fe303817e806718cc01945cd8c5e00ca0bcc1790065147628e80328b9319a401945bb8cda00ca2dac671006516ae311803282d705ac019417182e200ca0bbc1770065145e28b80328b5319bc01945a78d6200ca2cdc6ad0065162e33380328ae7199401945698cc600ca2b2c6610065148629080328a27144c01945238a4600ca28dc51b0065024604880328ac3169c0194559905e115c6a483470746103c10b86c0801f009c00740d38ca2034a206c723081904f644b813c896b410c25a4545909a2f5a1cfca010ad10d0e1a1839e8863181c2dd43df88320f7a1e4c45d086101761e4805c825b167409643098612099a2a1c7230b15147e1df8e86869f22441a74505a2a2099a279c30111090486090829089b71d942a14167804e200207bc0f702cd016602c87ce89670b8c87144a580522282239c02b110d11be01587c888d320cc133446788b2363a0c7c343031d02f686580bc88c30f2c410445f8b9a1752220c3470fe1108e1da8bfe8843151425243fd8b5243c21fccd2502890f461fc821c879b3e4c10e43c598e20a420ccc1990599045608a82cc87834eec00d43bb8c5600ca1dcc63100650ec631a803284fb20cc2738a17148a450c88487e10fc609f21cfc07701e64df46f5824c87370e6c1da83bd00c1008e01193048467008c1194009804600221cac02311e50e3601188d685cf008c173437180460dc21bbc0231eb50dd6011887086df008c3e140a78046029a1b2c023174d0d16011914a863b008c74d430d804630da180c02326410bb6011937885d7008c99e42e580464bfa092c02302490b6601185fc859b008c590429d80462dea148c02314f909de0118b8884cf008c5c7422580462d5a0fbc0230c0906ee01186028337008c5b2417380462cd20a3c023161505160118b82826b008c3b541278a5a1fea090c02b233a29a2076c6110c2e06ec77e40d38f524a4452489cf205502ee7e7859d017643cc497896d0c2502ae27480ab072d03362f188e4818b26348e640ab829a1f92033c023028e00cc2ce88d7171e3f0c308401d828e00cc3468fce8037019c2338347105e051c00d809501560e8c133830d080e103c069819b003902ae00d81470132119c09083111bc5006e00d8c8d22ce075477d8f9a8147403c41a8a1913e21dfc58f8b81156e2cca00dc0ab105e0d1c23383a3028e09a410b801b081e07448b3406781460d1c233882f074603147a18983061a3dc415f807500e20b641a38467105e0e8c13486f90a86208c38c806700261fb41758bb8818b0d1c233882f01460e8c0628217061a0ff46c040c5814602ac4178277068e119c1d180c504d20c544c68bb8818b20bc1a38467081e051c00d81d1111502ae4178d488147119c1a38147014602ac20340a38146119c1a3882f028e03141888f0a818b360415f80710199028e8b38347028e119c166814503aa0efc08d401b880e006c2074097869a05ca037c79501461e4a02dcd7d101101160118b8f17264c3497c82370bd100d62de85bf01c6221a011c05b008a00d4037882d07a2172401186f50601016e019859d1b2a2114019882d00de008c39a8045006a049c1e6829120420f442e48a9f025a26c465e896f063a0d2412a902714ea00dc5bb402380de0a4404b80ed105a031402285c9006a016c01181270066474c7998a6916be2d849f89027136226cc12a8cbd12de274451e808b0c7e0a7442240c5826a01bc19f8c8f105a4e2c61c83cd03ee1d8c062413580de0cfc416938b079a30541ca406fa06601bc02d8045006a20b4112916d1086049c09a422580de025c476868d189604d6148806f00b620b46048045028e405c01a8845012e03b42fa80612662224c09a8a71160a2ddc1d38a9309ce1c5449c406f844a01bc36282e51656025c076833505223ccc7e48db11362282c4b8800516c63d344c3803485cb20c417282031c2e01bc3628e570ac90b96022886d00de1b1404b80ed006a224c87f406f80660a44176834506ca21141728b3311821a7c386806e868b00cc1768225105a2d7c5978b79202e2c14148809701da20b46048045163600d4196c00507190bb611282ed05ca12cc59542e580660d94422809701da0b9400289b1153e0a42176c22500660a4404b80ed16be2cbc459859d006a049c0028fe685230a441128b4c85230a442598b50852301144169017191e2c5401a8a6507821b1404b80ed105a2bfc8198b530aca0c04422876d1126018418e86f50692083c01992a71b3e167431e852b08220a44176432b89ce16744ec4325828e00ca081c77f0206) (ReplayFast.packedGroup 6 0x173e00d820304eb09d413b45b58b720e8a2d4c59d0d3e141e75a8224849311441da8425186a120c124824106520afc4cc44338ad2162c8cf8f891026118c21944d38b4e07b41ba445f8b1a166c37e43a182ee169c20488270b990e560a3819b151e08921c9c0e70bc90dbe3b2833103da34dc4b0432b9b7e05ca149c70d09ce3a22106c3c70eca0cc479e804f0e8e0c5414941cf8c72165c0e740218546096410640098012080c13b870d064a008418bc38d0656089216dc82f104a1c6438d83c9198a09a402083a285a71d940ff41618eca204c3a3880b062e0c44205840702e220946c884da80131e74303814500420dbc0b0800904ee066c43682db05a50dc6224854b06e226547ae42db8c7e0c02004c27710da066c14e800913620cc43b287470c661a1a0b0c161043a21b43ce82db1e8e0c0216dc27706de066c01082d3871a2b7a0b0c277053a00841b7819b00460b340b0879d0c7e0b6a0b0c70d0522165c3488639125a206c7618635137a112c22482d305963adc30881610a12141c27288cf06e10dbe60382db85ca0a7412ec27700460b6a005c70d1c264d3412e800a85b7441451e8c31046b1c346b3822483ff1c6c78741b78e3213343a441a78eca091c4ad81a70ea1049e2da8616816b006c10e40219032205c3038145053a09dc14880b5023a07fc0cd836f043a0cf419a81730042099c3d387a50c9a049c1c686031362273c51d8f37021234b4101830105b5049e133819b064a0c041928203053a193419a8173077e0cf408e8819102e18741ca89b1139e3d9c7608819071a049c2f64021843a0cd40b983bf06760cf40cd811d053a0a4421d8c69046a008406b8241072612342e888e1071a06dc04885170b5218ba0dbc8190c7238dc4d18a4512d241fc30981b702250dbe0ff819b016a0a7413b879d06de0c941018f4704ce0c0432683bf220a0e5640c8817147a28ec4d38cbd0c3a16fc42c835b02e50dbe3ce8f47053a07fc0cd8639016a0e3408e8819102e0a44133801b04060c0410489b1139e28ec05d907f05b714b476084d70ff507fe05a88190c0e051414e827705221e7416d839507424f740b9833706720e341b7886904ce006c3d3863d03fd0dbe3038145016a0b6c1d0838d072a0a74208842b04ce006c31e82030602008c1b743a18666087419a83bf02e6406c07e927320e6133c4ab439585b6181c0a280b5066615841ca821d066a0efc0b9901b01fa246a1cac32504060b6c05a829d0f3a4f741ca8173066e0ce434a862b147a28ec4d98cbd0742171c13343a1853a09dc1488f6d11b20894874857085b702d41998607028a1e741d085c905b608746af833502e50e8605a83330c0e051413b879d0742087419a83bf02e6406c22f818f24e6243426943a18c6e02d440c827705224f740b9833706720e341d08a1104ce006c3d381ff8602197c11288d903fe15c4308897b21d10e8660381570c6e0a7400d82030602008c32342138d2210fa05ac819102e0ccc303814504ee1e74318826704260ed405a86370742173c0cd832504060c0430e8a3b071a39c21d0c3b51f7e117c487890d09a624341da86a503ee0e82269c5c9226e0bd61018275825a089205ac3b504ce0ccc3ce82f504ea208c05a8fbf02fa497448740b584ce0e340cd879d1046256c1668147052202d213ac33305ea00e416682750336051c148838d016b089440c88170d761254273825901c602d4330878e84eb0ed413a42f5876a0a7431e864d0336158413acfbf121e133c0fb85d6842718c4133881706660a7413b8173066a087400d845104060c0413a82130c7a19340cd856109a600cc20785cd0a020a6434680230f0639c2109c2750c6205cc19a821d00360c041018267028e206414e827704260bd46de819b0ac2134c69885cd08221a340118e8c89a7158430481f70bb10bd614e8291134631ec4d38c75139e28bc3c284d3071a21da13ac63102e60cd410e801b0602080c2288267028e20643038145053a09dc14886370cc6066c75089a3135231ec4d38c7519aa273c5178ec10f0a21647f984d308220d4c1ac88d910f234c42ae89e905fe0bd473682750599198e31b830102e60cd410e814706660a743ce821305b711442e485bb249e470c03b840705b60abc09b81788427080c19c8337066a099c3d3881905221a4432f81ff0c2225bc4e78a3b0f0a3b04109887a8cc312bc465465f84ce2064420841f14520dbc4b4876e8c631e747a386310439191e40c86910f7621da068c0d11345181e3ce8723068a181c7a3821c84431144203822118ba120c7a191188c2f16a403b46078e46181c1a2879d0c2e0a7410186910c7f218c43085a91791185e391834504ee1c1c3d186070406185c3ce87a10c62008c60f81730b2a1bc47618c8912d60a7414886932206183a31ac5970c7224b476189bd0892112c46a86108c6704242784631866a307c0b946178e46185c1a2462f87764ed401944a984ee008c25491048c570a74311d10504ed181e39183450c0e185e603819a8c0f0e3414e83250c72181637182248c0725bc30185090c21180e4b789711d6e0cec3bd460181b611ca2fec99712810bf638687d918cd086641986431b85072e1718b2f02e62974436845d105e4eec5998219112e2cdc60380bd1d4e0f244448c61164e1a340e581ad0faa))) (q (q (ReplayFast.packedGroup 6 0x118c2d58a3886d3148423142a78a4217a452782a686bf1e4c87e851b00ed08fe43b823f0dad0d16321845e840f081c82f43339bea33fc65e89711262215c5008f6d0b3e018c1af897d09821cca196ccff197a1c4a17acd4503de10a4242416b82d61732157c51307750a9e1ce809104831484119c59b0775087e50b8c750d2218f419041d586a20ea408a41cd80362d220aec46308110346322815d01a216f20bfc69f0569040628582b6813b238c3a7400980120274171802304050276004821f033602742b282770b3a0b8c1578202813b087c0cd81cd00121e74447814703aa040404e845919b211d423c858d200a203c1a287d50af223dc0bf409d8012087c0cd879d134a027413b8009020207b4386821f0336073444781d5043a08cc00982e30652080c24182a7076a05ca119c09d04ee00241a2810103da1c3410f819b039a223c0ea821d013220ec10182a702e60ed42f5823b11f6238c12089750731027613b879d02021c3410f819b039a089423f8233101e027441d8579040604b42b083ba846709dc004870d0b1a0272080c21f03360734004888f03aa09dc3ce86fd020216341a282e30406008c17a86fd0b1a33642c7888f028e121c194817e843f073400485b3065a087c11986fd0b1a336424283bf06e908ce196879d0012087c2d981cd03ea075410e823319b216340dd86f6846716cc11981730657079c186423384ee1c340fa814710d6099c2d98005082e23ac19586f704660b342ca8368865707d40a381f303b6163c112807722d60cbc81f82cc843f0cb42d9800904ee18dc10f85731afe165c197832b03b607d40a3833309060e941de83b5059a05cc072839486671c340fa814708a20874199900b02e50cce2cb856c8657002410f8d7f065e15cc2cb8637065a09dc2438dfb091611440b983bf043a051c072870d117a459210fc267068a0cb40e680090f3a089413b870d0c6e0ccc10f83a10faa1ff46b389e518f60cac22e84510406087409680050ad2162c48781728657448c2418147076a0caa1d0d1ef20aa080c096839d8ad2162c03b43338b1e16343798cd9090e0cbc3ff807723de162c0968202843f139c2ca82770e1a18dc409880906620ca43ea8d67196627944f5833318f625ac72085ef095a04243a888e3073a20ec101821f025a162a1ceccd922c61fca142c04f050a01da1b4c0e5074e17e2196c5b3039a0024196858d061a00240e6832d06d220ec10180230739087e7c4832f043e01da1cec595044a359c0bd89e50ad2493c939821d200605ca1b4c70d04ed0cb613b82f58e1a027617a859501390bd60e6800904ee1e740cd82e304060bd4196843b03ce49cc1a28673099e089437e890d03da177409693550b990cb60cd82f5043a0024171820302e60cb433a82a6865b05cc0cd82f5043a1e7400482e304060cb499482a6865b269496a42f5839a002492784270ce61acc0ea42a78046099c0028b9f0449027600482e30b6607340048203013a05cc0f3927300460c3410182f504ed027610181cd001209dc04e821d249e008c15381d505eb15a4157c69f0a0d0a9e2c781f50dfa087e112817b0ad102761a8841119b20734004879d07ba0cd445e89a31272087c1a2809d028e07d41df9123217e0cbc0098445022e21fc0ec409d813a3684124c7650599087e2d984111792163c33c86fd0dee07d411981471b420b320e6c0090f3a07341a2821f10d635fc37386e506d20cbc2be8cd9090d087e5e4867910c107360048d8d00120b8c13381cd0eca0b3410f82030046089400484590652448c0a38049012a026413b870d0d1a1e742f18d671cde16b439089e5033616040848565062a07541cc821d076a00140b9421f84ee08940048efb0406087c009812d0b35087e09685a6839b002413b879d0492336410f87d50fae202c10183290399087e3ce80090492336413b82670e1a087c00983292246204c0f386e5044a05cc0ea821d000a2e7a124c58d0afa202210fc2770d6a0bd42d3417f90d6099c10e8277052205fc223845d19b2080c2c689530dfa243c0ed847902e63e24002876511d6279451d931f14ce0b34112887d2236096c1d380491aee228c06c889c82ff087413b817f043e0ee411a80130a4e07b424386fd100e128a11ac58d0af2254c9b2421f90d6099c10f80130b1a254c4878173000a279411a421f8d8a07b47368485059a0ed40b9832d044905fe10e821f02fe07b412484870dfa080c3ff81cc82ff004c0bf858d12a50926435826703da12141da8173044a0014474421f849207b40b5821e8493004c2c6895300ee1d0c3b3905501223b7c1dd41d5801209dc3ce834708a2171c1a2826700361e9c3d282030046173c0ea83a11a62101c0b8824900ee0cbc15582af04ae004c048857d0af20eea124c451068e07542038d31049205cc2e3826704ee01d42c7807d06220b3415f82a71e8616d20eac24902e6171c00d826708a20d1c13b924f00fa0b3415381d5081e16e41ce447b8a26004a1cec58f073a0e8c23d847d062a175c37e42a7828e0e9c148881d044a1c3427380491ace27944f589ed1a0a311445a8c9d095a1d3c1118a5f054e454a18ac329062a203a283c70d0a0d175e2c7880f08021fca0ead24f0b1e109c228834706220afc10b8349074611f408d81d50df90c461948311101d) (ReplayFast.packedGroup 6 0x1f147a38127005e2c6c597840316f20ea42ce94068087010c59c4107805e310c8048f1f1791040e0ea8107171a04640818b68820f43645f28ecc8207165ca0340a58a66012449b915280872c9c44a8060807b00f4021842b08a228441a386ad014a068c1df85b913d20e8c61d8487042e4462021c127007a010c017810308ba20bc9588c071bc6072c1e4859d0faa1fb40ea81ad201e147c41c81ef1432287c50b83c512e22fa4522899306720e5c90c8c3f09c9040e017810702062e1c5c68b390d9a04642df410796ee2c6c5bc8b2f08060ea42df4103805e22543478061164e2d140ea88390b3a15b4602403d8086301c9dd87b5024e062c2ce802f007a2e1c5bf8b390d9a2da408c86391072394450c80e71f1a0fea01ec02f007a2d04597810300c100f6017889500c22c9c59e81d50079040e19a802f03aa22545bb8b1b24162d7c11788390d0228644b184bf1a0a241c83a8666808700bc166810702e6051400483770206080c753804313ae39d2081c127020e0a74081821d08a228441a38c07014a055c0cd81a30c720efc6ac81471b1226f2081c1270b3a0a74348810704ee0cd480188bd0de226c44d1896d180e066c08181d10c72073c27887df0fba037c6ac815f0ff507462ce829d2072066a021c82f08ba22242be83250b3a0f248de88bd03a2156410e402f805e363401787c50eca41ac198846c805f010c01782e30c76403c5ad8127201616742738203171a1b0413581191672282c1c3830507a60a4c4f283ab0fb21a84003417ba01e2e72021c02f06620ef40f28b87024e2dfc347859d0086403c1e98c0716d205ec5ad43d38d82167408c89d906e7139c5ad41e59d4e11747a983c880870cc40838c0703ca4eec21e8b6916722dfc70a863908b64554336403d8d3e225431c8837245e317c075402f980e19f41b981270cf2167480783bd10da010c7eb803d0fae3fc4017817b88760f4a021cc070cfa0dcc31f81270cf2403c36083bd0d3e05ec59d900b0cf21674362900f0662185c19a80430dde3b0a31fc67d180e0dcc093886d0c7e1fd47eb875b141918fe33e8373024e1acc09686b486e71b043da843d0faa0dcc31f443d8c761ed43608331101e34245e99237103a209438f8f8f08ce10f415e46c1877a10ac3f543738cfa18ec0f28c071d9a0dcc5af46b59d9a2d42359cecd16f119f6603819b028a041c13b80090fae153670f822488db1f147d7854d1e4d0f6e2cb83da86e73b345bb83638b2e2cbc5a8840316821c1423690a712160d8c1b94113912a044a0d1c42b044100be599802f16a9010e2cb900f12e224ac4c089e51432275c4d188390bce1a8c0218b07259e2cc2021c26b00862ca46098e130446095495740438a122b9c33e83ab0a062bfc02181a28d471a8c59946b183da116c24441278c7e1f3464881271af517a62318486805f12f401741ef96ee2d8458386390c4103e61e581ef01f20552170c2e11ada043a1cac717072a14842f446ad88a245ca351c3ab16111a4e58083ab16550f662cb863907b11a2613888a88287050c08a46858b2a2caa325c79d0e5622c443545bf8b3a4352248d0190efd02ce63d80b31fee230a016c167005a0daa237c2b51e9611ba089c6390d22165c50c8a171442080463d896f18ea274c00b85bd0c2214b46408491122103360668112891f1c1441b8a1718ea28646e389fd200e1afc2b740178c96005a059c59718f602ca0d5c4e90db216dc15087db131e37ca059c96f0b7e02cc75b411f98ea14b45228c7b0b2a135c278904d12e23f842b788a9067a0cec0d587fb091e250c08f86de8057247c6b48126805300ac0138029237e29722ccc33908e616643984683845e165c383883921aa286419b833919fe31ec57387310cfa11ca340c83919ca286431b8d0522ee21aa33ec5970c8a43aa33dcae314c50c4e34f8312845b1e74648872f0e5a0604116467996c604b45a6467595c6359c59440e381c62472338c5a7154d19be5b1870716c105de0bb85a70b9919b63108b0e8ac71a8c2b186108267070409940bf8db215bc05f897319e1097e2ca887909ae04ca102c20504bd19a625b88c68ccf059c1b5466599fe31ec4b885991825198e0b382c3218506ae522859521d241fc6b1858503550d2e1a580128cc3169c00945098b2e420226fc4af0a12137c482465f9db22d5202bc33700ad191e11485ca8c6b055c41f463389ae22a2318c71d0a321e4a315c51b0066116622c81771c29185e599812d1651181e4c983868bf30cf42e842338a3a08ca2f2d15d170d175e28d803283fb207c0be81fd0693098c1a445cf8a2e023a2dac0231c9909ee0fa85f704f516b622881f5224617dc87a827b065e1a148e145ab845e2fba2bdcc27040515e63488e5883f30b8c5c6402f961207e41d5802e87d720641f586128207066c2cb876d00120a44485892d1d8627d44de844b0efe040c32284d08ae7363411281450fae1db40048c071c3e066a2b6d2ef142e1f7418188a918ea291426b42bf8a420eea00fc01f013215ec15f422b84ce08ac5be45278e2e1c7c90d41eb80ee41941bf81bb03d5142e2b4839d24e60cbc3dc80c10915141e412871f0e3a1cea251cdb30c5e0e1223ec51b0f3111d60378ba888b305c41d08f0502f1103e2b492d508be118a1d0c5230e3a1e4a1cac2b3253e)) (q (ReplayFast.packedGroup 6 0x2cdc59783010152462c0008b370c9a072c59c8a2113a6285c63a8ec1143232f442c8a1f17d231ec59887ab0f3e080452e81f9114e15748a0805e800f001c0a28705033605cc1128365045a0bbc149859521610bbe0008267064a4eec2cb864300123672149c0010d8a0a4413382030b2a1c143328bd9042e24ac51a91831302279432a89d70f56037c8bf8c130452078a116c70503360a1c1168203277602d2143c81906aa0d5c643422d8e0a066c40c866513ca45fc4c08335043a08b46428e1b190e0b343ce8009044611448bd8118845b000419c833710321c140cd826705221b14073835d06b63b5c84e8655145e078c7218930816b0cd405a4217883e195c1c941f98fc63de20f2ca671c2647e417f86d8814b33fc63d8cbd13fa25c44988ff30b31001e0038b2b16c23d340f28b69277607e40008b6700ca2d8441c83e714322c5c00280a483f32cac0ea89fb0d2507be4d781d483cb00043628a6916562d9c0258b4c83c7018c27c89a10ae2162425884e109e9012e4488833143e2fa450b8c75172a464c50c8cbd1262261427380310b3e1684691881903a2229c2ae877109ca05ec45c83ab009507463548582839f116469841c98db213620d7c907172a224465e893121ca00144b7869f1082429427c88a70eae15c424b8e9c820f167c2d0810682f7107c89088b6820f018c27c897d0ae213043234031912220cc50f8be9142e31d45ca9193143232f44988a451a0a401c48384d706721b6445385ef09b21fec11783a914bd001e0008107064a072c9dd8597201e001c5c2864300ca02f44968a2f10b6105c01840bd83960cd4018c01b1685001e083832503964eec00386430b2e188401881f5017a0e9465581d4817b0c949dd81cb000e165c3218621006207d405e833107aa368a018c54315fd001e000900f064a165c5ac91f5171600c433289b113ca28649dc82fd1072347435083a9000e3aaa090c64302420302083c10702f606bc5c3417182e235f422c41af80022e144488b531066287c5f493170eda000453a8b85112216545fd88331432287c5f484e7206a068c5838a17148a05fc0028b4303ea06bc8bd83c7081e493a0d7c00114ea2e14448859517f620cc50c8a1f17d2139c81a81a3160e07d450b8a4518ea135c0c58c7b1dda00145a18d05197a46240ea86d10352030c7788f7f05de0efc08184110051062e0a6818a834720cc50c8c7b0b2a3bb450b8a4521ce139c50f8be91a0a32f48c483ab27d60434257857100b213e4368814c831716548038339066e20cc50c80550ff647020bdc107027f04fc382817b112231845ad84a109ce396c0188665130226c44f28a1909f6439c61f8d23107206fc137800682f720cc50c8cff0bce049c2ca8906827f00045c9939d16b247d438286651362279450c8db11c9a21bc23441279066286465e893119fe462484d84f90d6e401c19c847309fe172a083cb31020e2ce208cc331077a1ac49578e1504ca0a1c40740c1818220ca085c6b11c29041e0008b3711222974342883317f6286450f8a1718f632f45f48c75148a442c26b88a70f5606bc8d841038c6e0d12071c8bd12722a4a061c837142e291463a84d70bfd03061048a18817b019441c8a1919fe3f2c88a8fd2815b00045b3806516c219bc55b8b17192a02964d78b3c809b10a42f4402b80022e4c5c38b250b562e32000c02b1b1a000201ec58f03760c348ac81ed08fe10042f140018056402c603802b0c760002017c0c1090d0006000803d005e080a01ec2e3005500be13b857300550006093802f000200f40ea80a5009a2c9458b80bd0b2e264c0bd40a5800200ac1718b86809b0004017803d03aa00ac052804d03f102961718b68809b1a0c01ec1cb167100a6231801303da1212000c02b005e00040fa8029163a2c7c08a8b11162e1c1c1df8d6b1072429c3038a190672171c67f822c805300bc0148b3103aa2d4c41c8a170d3e29145d940298056432c017802916c62ccc5a281d5045e2d5425e88390d0228643ce8cff1fa500a6000802f0052075430b402980561c1c0fa8839143233fc6828029045e1a0c398872f167a0efc19a8d6b0c9500a641c8a1918f633fc510870716562c9c2cb8daf21aa0cf459484bd182616f426f864500990006015802f0286000458e8b1f162e1c1c2cb8b9d2196264a000c02f028600ac865800117022d8c5998b45161208bc19a883917da39a2000c02f028602b401590cb005e050c362802914ea2cc45b08b43066a03942cb8621107219143208a19144231ec682905119f2170483a836b0cba129447f80c30002042c0f1916a805300ac362802f028620e450c8a1f19fe31ec68289851fea00a401e8b2b1652165c6d784bd0092478407185c0807b20e450c8cff1fea287c66a8d050e0e08bc341803d0e622d3409584bb014902b65808afb0d062c1a01ec839143233fc7fa8a1f19aa3414383884d0d0608bc3988b4d0e5e13147dd84bb09620bcc18f801900ae24d2015c03d067e0ed4015404396f22dfc0968b508057010c015891f183e110c2aa85d4808710ec9858fbf039100f6021803d024e05cc3e28f47043a0cd408382770e1a0c5a021c03d0f8a3d1c0178119015a072c02140ad807a04fc01e8119020e1f147a38127005e040c22e8f2718a20b6c5e48551015a16c49954119820e) (q (ReplayFast.packedGroup 6 0x139c7268f1d03a21f5412a87550ee206040238d7d101e163c2c68077077a33641478482835f1c144488c1b1432285c63a8a1f17d2464c52281af040908b640782570b1e0ae49278d56840b306c50b8a45153e2ca2100c7ab10ae0b4439741c19836285c63a8a1f17d228644488191083624220c8ccbd1122249c382919321ca229c307837a82b705dc0b88e15016f17340198f210b36146c3c8401180160044448800f0af6305c67180071672019467f800518222d2c1118b5b09ce348c12a80b7020f0f1c13d924e816f0cc41de92ae80ab09c41b984d88023002c032900f0d8a001c2d98ef1106a286450f8a1719fe32f45f48c75148a179c6088eaf10ae0b440cb80111672212c5c64011a32606bc33d400b8002003c5c9800b00aa0004003802b1072287c50b8be9148a2e846918f6110de09542b085650be20424008824119b10156614800102b600ae0008d1c8017000459b800b001d00660008a810a96157c4ff80570031002e000826b0e0a20d450b8c751726287c5f481f9001600043b68705106a285c63a8a1f17d2464c0fc8a191a0a33fc135878b16b207442a5855f13fe31644c48205045218b4398853d003348ec3d8400b80022e4c41a8a1718ea287c5f48a1915024dac5c5815b1cb221e40e084dd12e6464c2af8c5913e2298c0058054801f001c00c802b016e041c6718891164a08bc67f8d0512de001473a899118ca2d2c3ce884f10a21ea410083671c96206419b8339001e297c58780510b59041e05b802b0032001c0838835143233fc5928e750f3a00145a585e7142e291450f8be919aa1db42d98191040315842b28177026a082a0c8ccff045e1c1404d8cbd239624c42ce884112e213e40c8893b18661f92083c019016e00ac100800680971c1402581070061082e70a8809101616340334201906a286467f85e70d8a1c14100804b1629080641a8a1f142e31d43828be92326286467f8e750f3a179c50b8a4518ea287c5f480050d8a06bc2b08565026a07bc0bb84591c2a1734405859b00cd07be382804b167506be382859d12e20ce40d741cf8d12429205bc019167239840038b111836285c4488a1f17d231d48c98b95148a261436280511652139c54f81d10aca028e00a80ad15f500fe40c833d09ae1b642a5856f1ec226542e8850f093d00ae00c86c5000e16cc01f80a3112200aa051c065201e20d455b8a1914b2212c58f403f80ca2ce45998b11205a224460d90151cb2028c50c8a1704b6096467f8cbd13e231d491c8a1510ae300443c83e1054900660008007166e3e145c9803f016e338c00081cf16462a042d98cff1a0a39d4632853d0032206441c8a1f142e2fa4522819110de4ee20e7c0010eda2c8c6718001150233fc6828e7518ca41d45e6853d082a1e6a05bc0011f0a2cdc00380b700022e2c5c9936b1646338c0008a810b6633fc6828e750f42006461481918e0a359c1cb846a816f00045c58b231502338c19a870519fe34148018e7518ca3fd45e6836b09261e8420a80b70a4a23442db403f80021c145c98b23166e20d42828a19143e285c67f8d0517d231d452281cf00022cdc5918f8518ca14f43b681911502006400088190e0a464c5918a811a3a2d6474e803e83230004540819120ea1e6a0e7c0010e0a2e4c8c981f926d6396443c81c1203a22a20e6c001142e22f40e64191882a40320b5c3590fa225c204bc097002504fe2d3816a824f07cc02640ad877e07d42fb90bf08be050400940a5832a1cbc75782d10c19019e1948012805b0ddc05a892a800f000401682670336001c14e864d02e60a44052886d064a4eec1e08597001209dc1bb821d082e216c514894f12d20e3403384d10e9a184c2b384b902be0c0c22740a5800200b400383010406066c0b9814500021c14133829d0c9a0a441c68595093a2fec80f887b0a5a126c454402d8002001c0168b5f16562d9c44b88331432001459e81ef000200b45958b6716c2001c5af8897169a02b49dd8b6900022d9c44b8b2b1066286465e89311eda29a45008503126614940028b3d1442274c50b8c75143e33546828cff135e2c5c1919153219a4804024860b00ae08041b388531ce900b60008007005a049c53a8b8507f22cc41d580c1014a18a2093c007005a049c0ea8331032204fc19293bb003601948278363082221720c8c001005a001c0938b5923ea2df4382813f050e0f6c19241278002072c59b8a5d165e2ce459483010c9a12f44198a19143e285c510820118f632f45118be918ea274c2e288590f563b040c888a6814b00045bb87691709027e44b820a80bf19341ab83531a1a0fc2016c001000e017c0168a75170a0fe49738b770932462c5a18a19144232f42e989d310b2052442a8411083a1db49dd879d035214e45c38aab039d00b6003805f005a0c949dd8597201e2e7419293bb0782027a016c001060220dc50c8c7b197a34141168931014a28b40168837143227f409340a5906e286440b8819014908b60008301106e28844e98a1718ea287c5f48a191a0a33fc5408b9316fa1c144fe81f9045a123c4b8923b0d3611c410086b71486193c27c409f80020cd420183cd169249c4032835b1efd00b640a870b0e12027c016422d80020c0441b8a1918f6337c40c88171442274c50b80a517264be45be92ef1d2a047a02fc0010396) (ReplayFast.packedGroup 6 0x87420b86270ade0564176422b952624e44a7822f0f521eac00289170156183c27c893309721f4418f919083df002c0a2870504ce05cc00289e500220894273875d04aa070e19883bd19b2448c957839909061ac40abc11b246503662288e7a805b00b46be81f308523ba2043c565003100be911832f084e00ba016c00b0b3a051438280110662089475a87d508a208b2008c00b02e6004404393bb016a0ddc13b800908ba0a7413383250c7a1674485892f005a27d44b68a291ab2216c0ab8411082e0c042058bd105321f543bf4087801600449dd8377053a4eec004826702e60c9431e80b50b3a37b2031c93114023db4281401180160e341778203053a0514003817304ce0a442d9801107ba018c0078277004644146118a3b0ac232f406c400f87ba021c5148c7510f6177c223817d001e18f40e1408785923d0431b801880c70f7413382910012021c5148c7510f6177c223817d00c6003c32981c38b3a1ae2043c26700120a447b680ab0f521eac1ee85b308a2018c51e89b3016e18f4710808710b102de2b081ee80c71ea43d584f90f3e0f746e3852d0bbe15740be8471001e2a74031401182e6099c10e80110f3e02da042c08503ba070c36e406381561a4431e87a90f56371c29681c300c615bc4e69352814f274451e8dc70a5a029a000c00104550da600085fa86cf000421842e780020b9a184c00106110d96000840c811b0004046436380022f1a1aec0011d7d0d6e00089c886b300048fa435780024e721aac00123a10d160008fa6864700046e5431780021e2a182c00107f10c0e0008e5c860300041e642ff80024be2145c00105150bce000936a85e3000423442ef80020c02172c00127710b7600084f28567000496a42ad80020b92152c00115010a4e0008b8a84cf0004133428f80022cda143c001161908c60008b66840b00045be41f980022e4a0dcc00116b106c6000868a835f0004222418580022e120b5c001164503b60008b4881b3308c156870514023c047b686370a66140c49480bd0d1a1a6434d83bb0ade140486b8c0105fe0fdc4f940bd9ce2498451d8cc91e7d02de3828335000a105c63c89e5147622048c98e1303f23d9c114898880c71a4463a887b12d21ea43d5863d00c602ac4ca856f037206bc35c40878a6e23e429286910e0a021c4e789e51476464c0fc80a790f6070c9b0856e810f25e43828cff010e283c4b884c1230a1c9a043c96f1a0a33fc076835b06b2286c8df401180021c140b982670522087419a8005082e279451d919303f23d9c2af80870ade236c4948011016e215c0538881145e28a48cc892d129e427c0c282dc816f105c19a87ab01563db43298a291106227c4a781850e810046000826702e6087420b8291002202ac42b80a7110228bc06c823113b612d2055c7ab0361004620b83350ca60384441400b801600449dd900f017a0e1c19240378ac215941dd40118002002c5c38b8518362864000800b170a2cc400280110b3a2e1c34f88911836396450b87e10fc631d4522863321490046008800b1662001c0008565170a2e1c60d8a19143e00145f48b43262e00662b08171001e0da401940118002002c5bb8b85170e22445988a75000e4ba441c8d011432285c80087d7197a25bc0028c75168621ec2ef844702fa003c2ce8036801f05ec0b8924f14721024159834d00ee148c2dd80328017338c000800f0022002c1e083cd064a1c140e58335071d004600385b30016003c19281cb277620d450c8cff0bce00643828010803332f40328f4110962de2007c00100160c0400380190e0a20d450c8cff197a179c10080b7000a003c5bf8b4b1eda00c427c80ab1f4e1cbc42b822902d502ae2998a050a4a20d450b8a45143e2fa450c87050eda02ac2c9859d03df05c40bd91c2815725c461f80ab00ad00c63d486511de1003e41a8a190e0a33fc65e82010bce285c63a8a1f17d2001c8729193001e3db43aa869b08e221ec0de8030835f168c31e850d0c2905ee2e487b70c55056e31e86b8806328844e986df1e4a070a007c5b30e0a003c018881902f502de000801900160c0441a8a1919fe179c51089d3142e31d450f8be919ea011c59c405582e234c2025c68d0761011e382919321ca2cbc67f8cbd04020bc47778755008b018c23881d11c750066000800b166e00045c98301106a287c5f48a1718ea07e45228a1916fa441468d8b8b008a164c2ce859f0b4200645a48171142e31d42f086370bae470a00cc001106a287c5f48a1718ea07e438291931432341467f8a811ece189c2e8822923621cc429e8018808b1c144b88907067200045c98a810602011426b86d88017002c0e5804719c64eec0328705064a33fc65e80050bce304491c838f045208c49dd8065064a0ce41ac885b0a76192427c8571094e0f0459d40478016072c382883927760c94008c59d0399003e41a8a1921ca32f4498804a8017002c0078007066200440238b3900aa15842b28b5b1072286450f800517d22d2c726817702e21f5405b4055808e2ce4007800b000e338c0028b4b020e2c3c41c8a17148a287c5f4870504d616744838c3f00a9011e008800f0662002c36280071836286467f85e7035e15842b28047000a056c0f740478e0a224460d8a1919fe32f41008a1718ea287c5f4919303f2261419886c51652))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9403e85650ac21c5c06f813f09b5044e198876500fa15941de80f503ea07cc14240f588be336424440df8f66082a02bc18716c50046177800b01ea015c030801102e6080c0cd829d04ce1934117829d04ce193410e82910e46037c51e8a3b1482269c65e85d313a6489c42c8411083a092a06fc21d053a099c32680c99b8e09442cb86910d7221ec29689cd202222a2008c05701ea0bbc005872300222da40fc8b7f150a0d5459c8b2505ba462c8c48a19143e288477888b718f633545f489d305aa1044363824b171a032450590af11b2140c35b861b12661eb2008c2ef00ae018407a800b01be0044597820514e22d0441a8a19143e285c5f48c75041e094432185970c420822008c2ef01ea015c03080df001620dc50f8a1717d231d412e828b1b8e0044089883684bb0bbc07a805700c2037c0c38836847f069457c40df801608c45af8b3d162e20d450f8a1717d231d40d28b63142e31d4075825080af03d417780570406066c14e82670c9a05cc00580df07ba067c117c2770012008c3869227107a28c451489f518ea1dfc6e38e7105f61a6c454419f8f661c5c198829d04ce193414887650e460e342ca819f147a290427689a71366274c19b833923e6005c237419f87ba08bc11f815b1399037e14e82670c9a05cc0058765043a0bac19a8417000a34ac5178a31110628ec11189f501be3d9c6e38d5b04ee008c386819f23f2428c1b8405781ea0bbc005872300ae2da40fc8b7f150a0d5459c849923162d2c50c8a2118f632f42e989d306b6216416a84110d8e092c5c68c611415092e3b681a90a7214f436b85bd0d1a164c2cb815c82db08c40028b3c80af03d4177800b02da0f744d788371432287c50b8c7b197a2fa463a8a4519be092c597820524163fcc1a78e95049e09443fa8b7918b6282c12f85251d9e015a128c7170f6608ba127cc7b0c8636fc104422f88a208ba125c0f502da26bc1778837142e31d40058113030e0562089c451142e31d43b687170f66044c117c09702e21f548e1883f10ee146c048804a812f05c441f87950f260d7c1d082b90a4210a404b415d82e20ec42918521069a05720b6c0f505de05b441b8211045e2cac0c3828e845f0bbc41b8a17148a31d419a825105fe08c482688770ea645d2108cb3d030e03b20b6cb2f040a09445a041578c1e47e207ac0f505de002c0b980bd00c2087414e8203071a097409bc7170f6604cc51e8225136630c4710914500321f542dd835e82671ecc38b8877026e21ea05ec29d04060a4413382ef02ae0f741c6812f04ee002401191050e1a28ec65e8c5b0266248405e41339eda09e4099415786621d9414e8267043a001451d9105142609dc3ea815681eb03d417788371432287c65e8be902da07e45bf8a8516722c9416e8f6d04222e3406490af16b6139c17e824f04aa08bc2ae88d909f210747bf422f89ce1a5c6238f25161e0424798422b943232f41468f408423285c5228b5b1c4202da0b6c2ef106e285c63a80f500c2002c0ff8211040a05b40ac421185de03d4030883703fe285c5228c75143e2fa41088b51041e2a7c05b4211801620dc0ff8a1718ea05b441b8a17143e2fa463a817b034a29e45aa84e703a21a5438a827c82f7071c58f416d8f6605b42b0801902f60e542dd8076841f2de40d28b1a83ff285c63a93f310f614b46a58b3b03a222a20f7c63d0a9e3d02008c0110525078e50f8a1717d231d40d240eb942e31d4075416d8d221ecc38b8cb110ee04de2ef84470faa43f4037824b026e3c6c1a684290811056617782ff1ce20a4a075ccb10d2218f407540f580161d9419880f516720a3c5978d010faa40b40abc7170f66022207ac33100161d9417780f503f20bfc41b8a1f142e261463a8e7110ee0a4c3ea87b3058220342568581037200ac27a413398b613e207ac00b01ea03540978451077a0cc43b2804f03ee0a54193882b041e08440be81330e7e133c266924f09b605b420541338eca176c5578d450a8248443a440d5868e11441de876505ea07fc0db817d137e03c490880d50e9205b426784da825f1d9438b87b3058207fc0db84cf09b605b48e140f586621d9417788351432287c50b800517d231d45a08b4b1b8e00445a287170f660b040ff81b7099e05f426d80f501ee38540444011a3f239c40998e128017002c171801081c743f4167409b82ee05c4120834a805b11440fa827b077e3a92005c00b040600b401181450e0a16a404d402d80160514101809b002205cc003802d04ce1c14166859d01c6087436280510b5a0894273859d0d3e08bc38282670522051c0248eb50e2a276409784c30fc2275c4bf833714be264470881e2805b002c101809b00220cc434f802d0016099c0b9821d000a26c404d8a9f0449026e005809b001205cc0a28157059a39d44eb8c1702b1055e04d800b002207bc10e8107800e041c2b2856102ee0cc422883bd090608ac1c88157255d08ae1a3817704ca098c0098d81046605e20f7c00b02e60514133800513ca05662da82248137001c00885650ac2021c120800b04ce05cc10e8417066a051404d8c7903de0b3204dc00b028a1c141338173043a00144f2934d122e0cd414880070b661ea40f782cd045e2a4c04d893f12722f7c4a7892b18ca167c2d0822b02b225dc2e884c104b237720acc26702e6) (ReplayFast.packedGroup 6 0x2c34f859d0022066c321822509ce0ad43c789b1136a12bc4b78be90c221404096903504ee02cc38b87b3035a38543c940118032009c2ce82030d3e000c00886c500160894273802d028e2a7c4d889b512de33544c28be9005e06b41b78455059a01240968c9d002a09dc256855b068e1c5c3d9874f0c3218d44e0402f844a080c0168a9f136a26140a384e702220b340968c9d04ee12b41a384510e2e1ecc093874f00762702013c00300320044362800b004e2ce42ce802f035a0dbc5928b5b00a2139c41c8a1f142e33544c28be9148a30cc7558109002a2c3c01680de805f16740fc8b5b1072286450f8a1718f633544c28be9148a30cc7558db102121a840178b690c86394488780d703ea01340b6402f96b6139c362802d02222c3c5928015802a012412d82f70ebd009e00c81770006006400881671122009c41b8a19142e29140178a9f14ca093c5a6402f82ce2244005836f106e285c5228c75143e2fa41ee81db08aa0dbc0f687170f6604cc017806f1b9d009e00c8003002204bc0b388910016009c0df8104825f00640b380030022002c088800b07ba224441b8a1f142e2fa463a8a45025e076e21a81a50d3e197a097c7170f663854099812721fa1e4c34692230a2a08d2088c07d025e0cc492781db0cee07cc504811083b701f46a28077048a0832088c3310eca01f400981110b1a3e2c4a9406f8b1e3ec403791c2837f1c5c70a81270f661e4c03785152385049e70a801308c60ca40938d450459009e4d786430b2e20dc8418a19004e15fa0d1c419083606a20c5c5970c8622441a78837245e2fec50c83df197505de0b08b2882db0efc46f41119a8a1d9426d87170e8d000e001821d003205cc1128267000a26c454f82028147059c0fc40799122306c77888b7143e285c20d8be918ea2a0c08840038032000c59c828f16522244051400380f2000c0b3c1b902c334cc54f40039122000c09fcb3b014708dc54f4079814607e2026c07d249e0f1a00cc019027e066c10180790022002c04b82770012008c026870d0b2a089402884e71ace3acc4f289eb0d1a27c44b583e50bde0a6408480d901be109c92781bb073a412a09fc07900320044005813f16d21b1404b8b8d009a1c345928c611072287c50b8be9148a42bc61f8b5b056a211c0df8eaa827f01e4008800b027e0a3c4488837143e285c5f48c7502970a3c1ee8097166601340d28b10827f002c0088079012e013400c81051852021a082c05107ba02b444888371432287c50b8c7b17d231d45228cdf086a06945aa859509ce439c74a90350212037c0d18b0881bf11440fa83bf1e6242fc0a58105090902b61188b1716c6078c60d40978e2e1ecc0b882a708c6025c41f8e15012205dc2b483950739013603e8765009a493c2c58d45086501e60568b391696080c03c81f8815b006400880ad04ce0a440b9819b043a0cd400289b113ca28ec112859509ce138c10b80df04ee0024011870d19ee124449582f9053e268c3e98eed0a05037e0cd859504ce05cc00289b10016089427385ef02120ad434689e511d6105c19a813f10de05840a381bb135618dc37d81db03da45ac12480de82c3066c11281f509ce099c1df812b11be035c3af90c304aa040c66c839882571d94198812a827f002c3d9871702e6099c0028a3b027e21e43ea8f3d0f2a1e4c512937f0e9d04fe09282cd0eca0cc41de812b8d62037a056c01900221b14005812b054a0a3c11881b906ae03b401588391432287c50b8c7b1a0a2544801898517d231d452291291e521c3c3888087056a138c35480ad10e604fc20982c302ce0c2209fcf29066a0a945e68663058e0fb2056c0ed054a2a0c056856f02d641d4281412b8d8a002c44888371432287c50b8c7b197a25444c28be918ea29140958a5d16562c9c3428b2922162a0c1a784e717f6135c755853f0ade152c061903511f2268420c912b0b123dfc27a82cb095e17e41f9412b912220dc50b8a45143e2fa450c8d0518f61b14107800502da313c38b87b32646281c59d816509c63aac35484e70eca042481a822f077e068c0fa88df0316035c40b836b215a1702089c76502c902b63d987650662468c06f87d503da21e42238528810f06e41798e7f0525006600885650016158400c8087043a099c0b98203044a0014273898113ca044c53382770f66090412587b30e2e0b3411285650ac2051c64e84ad0bba1d3c3048a250ce21732043c00b002200642b286c5010e0a940fc828f037203b401588391432287c50b8d05130a2fa45338293027e05ac0289075015a0a1c02487150256327427e86a70a6a24742c440878016004400c808711222ce4051c079169500662b28019009a0942043c0110aca002c362816100a220dc50f8a17130a31d4128808716722c9c5948b111506444427381d10145021e41b8a19000a2d2c043820e84a3014412885650ac205dc0098329024e02b422883471a8a09742c784cf062242442ee425da49e01dc155844084a315942b0858d0b36254c1dd8d450a2608d2043c5650ac21b1404387b3048208bc125c5f7111e0ff42ec85a707fe03c2117c8371432287c50b800519aa261463a8b3b16262bf488884e703a2012400a87e3226a300a0b0c0110226002a026c33100fa493c0b08d4503e6117c026420f9432287c00291e6827f)) (q (ReplayFast.packedGroup 6 0x4eec00d81cb074a0eac0ea8331209e10441598323000e2c141438b09013e2c1a003c3311d4e189420086bc800b000c1d2800f008e05cc0168147074e0b341988005025601f43b287611a8a0c8c0f98cd9060e122a002c00f008e05cc001802d028e0e9c166820304ce0514112800704ee16d409689e5020e00141e84007828a000c1d283310d6205cc1338e15000e001410e845100be1edc116400789ce001c4d889e5153e348c2b0856504aa09040e1402d808e080c0b98267001e1b1400183a5007607d408a90bf005a2554112805100c2066c0318097197a001410e845101be0bd424281170112104400980090206216a04bc59509ce26044d889e5209a138c354886f0ebe096c13787708113000c1d281f5217e00ec22880df090a045c21480131c2a038a031c04700060e94007802d00760144030819b0b2a0894273820302e6099c03182770012008c3868a67196627941a98a2a80c7066c2ca84e700060e9401d895503ea42fc08a81730f66018c4d88a3b209a17bc0bf868d0212025c46f821d1e8a049443c87d50f2614840098cd903b1018e1488267000a093c04b821c80c307d485f85f704f605040aa801301f616342ba8d4526c900b600781f50076011c101817304ce000c1d28007028a17dc016821d000a27941128051026a16d40a08155041603ec6be4047801e000c1d2804716720a3c448806102860cc4031812b00fa1d943518ae300be02248fc84470912120c0f986d5035d022600183a5028604ac3518a3d186239fc594406380060e94007806102860cc4358804715f62ce4147889114ba001c5988e611066286450f8a1719fe32f44c28be918ea08045ca934d00c61a7c35485610aca229c0c086751afa090410581190506070a031c28f11221b140018b2909ce07442b58f2480c304740238b39051e224452e800f0d8a000c01d811500c2018c3428b2b106603045fd8a19143e285c63d8cbd12a226145f48c75148a442c0a584d7164e2a0c2b788f501122ca42738eed21ce1dc428187fb225609bc20c833d25e60fba044c0471951018e08e828f11222ca4031806e80c3003c0238b39000e0184031c68d0d3e15944474061808e047459c828f11220222023c00f00060eac0ea803b161e000c1d581d500760cc41d28047025601f435187d700be0da44f28e7f15fd017e22888ac808f000c1d581d500760a1c4488007160e16cc3828db70756295414383a503aa0cc435886c506d2212c196845116121e7470a822c80770cc48bd83c703ea3364183858d0eca001c2fb85750e024124407400f80060bbc023826702e6080c14e838d0076051c1d382cd001e02f40cd80e50c9a38dc69489a3043a31d40cf8622801f05cc00183a7059a0a441338007028a1c1400784e7095231fc75487e3009e32f40028063043a15bc05b81dd1539013e4d889e5147617c4691887b0212327a007c1450e0a16cc1488267009e087400782770012441451d8cbd06660d4c173404f8e0a0cd400284170b22273c51d887b1a96189c1cf8977145e060c4ed893d125a16842e882290e660db407080aa8077013c023838d053a080c0b9826705de000c112803b00c2017c10e8267026e066c32682b5187a032201dc29d04ce00ec02fc2770046094a01dc4e7023a0a74133803b033616543268495033e48245fd836101ce087422584490be63a02027c11d008e0e3414e820302e60a4413382ef000e0514382822509ce12a41878c7f0fc6013c273829d0406099c1778003076609ac030821d016e2a740d981f0809f25144a3855d00c628bc51489b318ea17c40de887a801f1c1405b800f0c7a16740ad87a90f5628a47b6806310b2029c1a9892c808f0bbc00183a500be297459c8b2f0f82011c59880af02862bec1988765009e2ca414a84e710660744792825525de287c50b810d17d231d4522875d0a5a1e22057cb2f0f822ce4177811d011301bc5944047851e29744198a19143e285c5108cf517d231d44e9804680bf000c17783ab00be2c14587869500de2bfa02fc0b3000607541d582ef015e022406a81f916fe2da46308b8d00be1c3480340d583aa0eac07889af01ee035417f81b905260d5c93e40f785de2d445bc87f50d5503561778db70c9a31ec65e885906c238da044c003074a075405983ab015e0b6406a87b30e2e1d9419884510112385408b81e90786054c140874a81ab02cc00183ab03aa044c057c2ef01aa00ec07881f9015e2d2a078c2ef01d6083c419403b81aa1d9419887170f660b040db874b05a6133c4df80f1048a05f426d8687057a03dc70a8739007502ce001800705de20cc50c8a17148a02cc5c381f916fe2d6c38280051c420cb45a580b7068902ce1778833143e2fa450c83ab01d602cc98b8065201e0cb2075c2ef05fe01bc0dc40b3906628640028833142e291405980b701d6041654f8b5081674fcc59d806f83a209f2026c1910836192442c403b8f663854406402f81d620ca013ccbd22821dca00cc63d16bd00462738014801701240f7400380064eec00d81cb064a002c13380b504ee002410e859d0e1a105c4958a2910b618f4171829c8017000c0e593bb064a002c149859d0e1a073441c400b80060b8c00181cb2776006c1928839143234140028c4f16822d14347852e8007009c10181730522099c00183dd0032) (q (ReplayFast.packedGroup 6 0x25e001800d008a00e416c80511836288467c800f012e00940b2806300af03dc326807900ad025e00183b51e56063c07c8d45121e1d24265815080c72d7c5068d00808b000c1da833f0ac23efc48784cf0b920c7201fc0750e2e1efc28d91f0806f00ec031400f807622440068c1b143231ec65e8037167a0d3c0078219052e477a007cc1b112200dc59e834f0006224459e8a19197a31ec88582111682285c522800f058a0e74503868d065500de50b8c752222287c5f4898519aa07fc09f80030d8a15842b28b3b25be139c0e88afd000600e400a8b12804f3b4c47d400f8076000c50c8cbd112229843c68857142e31d450f8be90e4600e40d481a516250036001800f030a1c140fc80ed054a0ed4013823106ae20e450c8a1f142e33fc63d896f13e225c45f48c75148a161419e934d006e0bbc0f3803f001a16dc2e889950c4e011434f850910fa1f8c3eb855f0a1a057c30c404580061c149a682a50ba200344ca8357008a142c01882e4808b0bcc14987d3054237ca01fc4e9072e21bc82640378e0a2fa49a6833d09ae43bc54181e50cd200fa013c00f030a07e401b82ef1072286450f8cff17d2059c0134037801e07e40b3800f030a20d450b8a1919fe25bc0fc8c750e0a287c5f49193002220d450f8be9143233fc013c089010d004600180ed03f231d40028a83148a0cfc1da8fbf030a1c14152820505fe05640e388771afa1f54008859d1ec2401c2c284e9017d004600183b5067e009c9398093254e141c464400f801e22445c38705002231845b488391432128471140118006003c1778891170e1c145a58a85112e118458788391432287c50b8cff197a33544c28be9148a00dc2ce801104e225c40328b8d067a304411185eb0822216c32482610fb6170c5ad40378006003c4488b8705de11845878839144233e450b8a45143e2fa450c8cff0e0a225c2b08565011201945c68fa3182212b42ee80d716b6139c25382fd1a4605340fd8059026217c40da884680631a34186400f80060ed40078b87168629d40188b61106e061c0c585951432285c5bb8cbd18ea44fc54180c3058a1064144839d10ae2e040f3879d006e46b403b8cd90b36254a01bc39d0a36155c21084d48063003c0188b8702c22d4a018c003076a0cfc7df800f16862e1c2b080310aca20dc50c8a17197a31d45419111000a152c4e38037088e02bc04f403780061b142d983b5006e46b477888570a56106c32c4031807629d45a18b8716ee4ba468088370faa1f843f19001142e33d46be8c751dde10fc00286370ca23a5c16280770a3603141dd400f8076011438288351432287c50b8cff18f632f45f48a450bce0804007803118c22da42c2892b213644fc19e84f908e630fc074898b02023e7404b850f09d2127a018c003001e20d450c8cff0bce285c5228a1f17d2261466a8705076a0cfc7de8b8d006202cc008c003076a0cfc7df81e708c235f45878271186600443588af28023000c2308b0f0d8a0cc4592801116b502ce001833f106a28641da8fbd171a33fc044c0030ac215941208cd9076a0cfc7df8d7d004e46b2018c003067e20d450c83b51f7a2e347df8cff16fe35f4018822b004e49cc04992a700ee33442838dff05c1009e00185610b92146c317814f0701003e41a8a1919fe179c02280b3000620d450c8c7b197a33fc3828201143e2fa450b8c75172a009c00790e50382022403283b500f6079c1988329065e142c05a913f000a1d5205ac1c1106a28648728a1718ea33fc3828cbd0402287c5f4802701121e7c3ce9193172a29144a88b17000a229c2b781810836248c03b88b70a3606242ab91cd095a1f5488d803f1dcd003e5af920b001d02ce41a8a1919fe179c0e090e5142e31d43828cbd0402287c5f48027011201944c28561016615940578037800601942b0856504820ed403d91ad0652146c00985a7006d02ce00181c10ac21c148c98b9521ca0014453854b0836268445b85890c6e2d4418e84e71ead02be2238cd910f61a3415f404580060ed419f8a6116961c1460d8a19143e285c5108cf519fe31ec65e90e51f7a2fa463a8a4513a608045a28b95269a01140579323001e2cf2057c00303ce0ed419f8fbf1afa118457e81cf0ac215941208cd9235a146c2ab862f095a46341c0404594c22d049f98d1b1dde011445440a78076477c32d91dc813f47e45c040978b2e190c8ee858501b600d203dc00303ce0ed4358807a811320d450c8cff0e0a32f41008a171de2215c91c841b032e12dc27c8e5f020101f612a84470735018e31e821280c301840018cff0bce32f419f82ef076a017c032900f0292011c42b8b8716ee2e0420d8419232619440ab405f80060cfc02f406180060cfc5a58b13034a2d1402fcde71586023c8894047800632f467f82ef1f7a2e345bc8201004d00ee1a88002805b109c7bb400fa216030a003cf4110aa190c5af40058d52415a001c00305c60012001c00f000600149dd801b03960c9400381d504ce02d414e82770012087431e870d082e216c0168a2e800f000c1d2845d2776006c198904f09120acc0d0832309b6001c7db82de805b1674496400f800600149dd801b03960c941d2845d001e099c14e8009043a051431e841710b628bc4ed8e75059a0cc482784890566068419180071e91003e002800308ba) (ReplayFast.packedGroup 6 0x31ec67f800d075a2c3c5c380330e0a26446308b6925ea02dc803403f80060014177800d074a011c0228833142e31d403080c300d200fc02583ad02f500fe0018091067e1ecc38b803f1dca10e453f837f00ae03ca030c2ef000a011c022883305b2014400683a5023a255403180f700970bbc34a8a1718ea0c8443b864d1419011e00282ef001a20cc50c8a1f142e33fc65e8be918ea179c02580c3008e035406283ad0f7a2c72023c003001a001402580c305de20cc50c8cff0bce285c63a8a1f17d232f419f83a50ac201847df881d00e61724047900f0162031402383ad1639023e0018d7d0a3636cc3178e0680e7000c40e833f1f7e158493992a700ee19ac6ff832f05d208f4087808f1ada14740a486370c5d012e00282ef1066286467f85e7142e291463a8a1f17d232f4019804b24162d7c5bb8b4109ae44fc49387548097001417788331432287c5f48a1718ea00cc67f85e719ea00341d28211017a012c03980750f6e146c057881d1c5211f470a8273022e46d2057c0030f6e01d419f8f191c2a18c48e68099015d012e001833f24e6012c2918521015e16bc1219064815f000c66c851f084628744df404b800649cc057881f0cd6012c31740af80060cfc78c8e15015e208c09c40af800649cc025862f015e0eec1c281d7131a238a019c003197a0bbc006856100c2334464c881d082249cc6ff88570f3a11f4046400580060bbc00683a5007200cc5bb8b7f168229c44198a19143e285c65e8be918ea249c0028755227e2d7c06480cc8067000c01c82ef001a0e940198b8716961c144198a19142e33fc63d8cbd2282080405a80cd161e31841ae8b6925ea16143008e36816b00ec542826b023a0ebc5ad89471c22140a019c00300720cc4177800d074a032c06680d5106602f4019807300ea1edc28d80b5103a17f48f840b580060cfc23380df0fd24732019c003016a0cfc93980330a46148406d8cd90cd6120437480dd132e0d0a06fc3490536036e001833f08ce0d244898422817b285c63a8a19197a0bbc6e380bc8067000c9398a1918f6348450b8c7519ea012c317866b0065012e01d863703620674025843e8067000c05780330b7232ba06ac2111b310336001833f03fa024c2e481f7063a071488b862e819700ec135800d074a04741d78945129a20cc4818a19142e288465e8c7513a603241088f67228207846858a830ab90326001833f03fa334464c8093082210dc11c85c910ae0c743ce8065222e13248f880af137e207465740c59ece32f48a08a55160e371c0b440c396360eb458240bd80ca0bbc8a0814910ae0d54326923f0ca210647b38a6909f2183c05e40bf800617742ec8745099a187a05ec77710f102865b484a1014100663218018816f161419e8472816b000c0488239019502ce2b0805e8163000c5a28fbd1685001e65f80068147000c1e58f2b02fa0cfc417818f105100760458d2d000603f41c59112801b0074006409780064eec149870d064a022c6968255021200ac8d7401d800634b475381091a660072005c2fd215e002a013c30114c2030459e402184021e32007c5790409003600780a30006003400780950042079c04f81b9121e0d5c04b402185de0bc450b8a4505fe0d5c1724015804e000a007c0030166003c05a8b690b2e190c0068039164a2d2c542872300421b145ad8ce51ca220e427384af1432287c50b8cd5130a2fa4522903518663d7c87386a10162005406640b5801e0034059806705de2dfc41a868f0b3a3ae45ad40b38006003c0068039164a2d2c39180950042079c04f8c6116b6243c04bc8390ad2285c8fd830c8043000c5b483b5067e2a14177835d106a22dc7788a19143e285c208841b083231ec47d837d17ce035c11185c5210614f44b1881509f206a401082b6812b025c02240578006148c251403da6aa0ee2007c00f001a015c05980b5000602cc19f83b503ce00f403cc00300e601c40f9843903d500f60018c1b142e31d450c8c7b0166079c1da833f1122351448780790aa20c3434688770faa20243a28e0706fa035c01e91dd023a01bc5a640798006243c6a28c1b143231ec6908891142e291405981e700721c8c4778095062602dc31b8078816f285c63a8a1912de167418685570d1a140443b86110c86283204ac52b0eda010431b88b703463bc2020c00303ce0ed418685570a3215dc66c85e3012a01049a540b5801a019e001833f076a079c7df8d45121e133c339890d11de17742ab86a5011e14443a78cd906f2121424181ed00cd02ce44888371432285c67a8c7b18ea29148528a6310ea02cc2ce8d3927e2330c01b40b38006224441b8a1718ea298c8528875144233e450c896f067e0ed47df8d45121e14ac267890d063a18dc45b841107c6334430a80250ace0f7a02bc0031836285c63a8891001a015c0f38097013e35144878569061a1a342cd85a710ee336400987d506520c541888318813f000c1da807303e6162c8d6845f19b1025e00181e7076a0cfc2b08fbf0aca351448784cf11de155c2e785dc80af000c1da800d0072003c022805105b2025c26380570f66018c034803f00e210e48f888fb0a4603ca01fc003007e243a031c00301f2027a02bcc1b143231ec0318cdf00ad027e001890f1a8a0ed419f803f0a361e4c47790731c2a1544317881f1e31)))) (q (q (ReplayFast.packedGroup 6 0xc08e8013000a0c9400382a501da061469680cf003a042410282310b3a18e479b868f136231ec2de84b700664eec80740078006004c00280cf000a00e408e8013001a4eec753808d0d1a26340018005064a1674045833f0032004c00683a511c6009c00392a706fa225c0cc83050a56104402c8b5e8073004c002801d803a000a003c0071065004e001800509660014001833f055220bc78c806b002500d658b83ad160100ae001833f121e01c48324015841200dc5af401182d60eb41434005800600ec00683a5000a0a9407681f900820a1c1d6816b0072061438281b90022015c118835906ae00ac00a8a9f0d3e26c4371928301a233fc320833b10910056001835704620cc435881e7050e06e401c81850e0a0a9404f805d05260bcc043801524fa32cc4f287a30d1a0cf419d8c7b061a18dc01a405d9c2a0fd202bc00306621ac40f3833f0126011c09682931c2a1edc407404780060cfc049867300ba07f419886b101ea1bac0238687055e004a023c11b0b72421c9ef81630771005638280470d4e1aa400a89e51a4e486412a92af04463f94608833d0676275c4f781aa802b33fc5f08014808f1c1475984eb09d200544d889e5147617b490c8da910f9005667f89f112e21cb43be833d0676081a008c003000a00340208287075a05ac01c81850e0a07e415282ef040a20cc50c8a17144231d44e98dc700220054118401180060014177820503f200340208287075a05ac01c8833142e31d46e38a1912de33fc00840418006001400683a501da06e40fc833f008e11840fa81e7009a08c485f835700562a7c096869f136226d41498cff18f626145f49129206a015c0b580610f6601e4487807500c60b044778041057a086c3fe810a80c7000c25684cb0b82035c46f9073137d010600188ef008101860dc830304da0c5a02bc003007606e4152826b007206141ac870501a22122023c005007b047407581f8806700ec63d896f12e238dc75b833d067609fa00ac2ff023e346a002c0470066003400a804b112220cc50b8a45000a167403083ad0d3e29ba002c015006600340258047000a019c01e8056802b000c00281e7067e011c019800d074a047423081f50b3a42fc031895500f2351448780750a5601845428b4b164a2d6c5b4864300da154420288ef0e9e0af4111806f06361ff410d8b8d0e1a01ec00a841106f2237c084807721ce1e9c14f896b05ad01ee4d18c7b115624aa03bc70d09ce04244df90e71f723a2424689b104b6096419e87370c0501be001846116d207d40f386b126d2203c1bc87d51c2a237c5c681091cfe38f4873406d89ce1bf434682b50f1e26c4256896f254a155a031c13500c22e1c5ad8b69014234fc63d88aa80c322440908b4d0d3e01ba02cc70510b626ec5178a2913b626cc4b48585132248e405d88a4808f000c0198005001a0e940f3809f009a012c44888331432285c67f8cbd18ea016402880471a8a243c40785690faa3cbc18640478006079c09a807b008d016600683a5009a019c02b80670bce16cc1d2804d0d8a02241b1900f0292029442b4057963a0eb458340518006013404f833f06520cbc01f839d00ee0dd4269847f0026144c7da83b8809b000c0f381f5217e00fc37e8569073a49cc19780b8807f166c330403d912204fc4198a19143e285c67f8cbd17d231d42f3804c8067000c01c8331000a003403d803d006601445a58b870b3a00fc0018b0f00722e1c2ce8705150a079c19f86c5074a3efc049852b16b6139c02b8e4d23fe3ad465989eb09621a7419e833b188a25ac2e88eab133a04a42c484fc80af000c2738b0f00722e1c2ce83310d8a0e943ea880f1afa2e343ec87db00ae26044d882710ad63aaa02bc4e70e0a33fc4b8872f094e0cec111805900da4aba028c003112200e4198807b1066286450b8cbd18ea215c208823b088e4292019c003007a00e4002833100f611842ce8033170e00fe5ad803f16d100ce4488032807b000c01c8005066201ec00683a500a2015c5c38b0f0e0a00f46308b6916b6128470d85e51c46048c4d890e6807b000c382800d074a014419886b103ce0cfc2b281fd00ba024c07a86eb16b6139c03089d7182e1d643ea880f0aa6152401e85dc80c3000c00683a503fa48e460884ad04461774957935504ca11ec1dc4057800600e4198807b03ce224402b8833143232f442a88570c6e104418680610475011e4488a19142e32f463a88570822011a030c59b19b1015e001889100720cc403d833f0d8a16cc04988330a56286467f8cbd0bce215442b819708320b448d88b4280a3000c19881f50cfe03d42b4927280972c941d68b0e808f20448f58482807f190c6ce40339066224450c8a1f142e33fc65e8be918ea179c42a906f0c922cf40c88b60800b0bbc0068005006620cc50b8a45007e2d6c7108b7e807f20cc50b8a45020a33d410f8037075a2962019c003000a0bbc01c8033150a2dfc5c387050d1e167441980d3045500ce0018005007209ac177803316ee2d0453887051066167434f9007143e285c9778bfb0b0a0cf45f4844b08920722019c833143233d467f85e7006d001600182ef001a0e94002803f164a0eb45878833143200cc022895518c20d745b4805105b2018c03f861c80670bbc5bf8b4b164a20cc50c8cbd2282285c63a8a1f17d2) (ReplayFast.packedGroup 6 0x4a445178a291476276c4b48f6710f630441f580810abd00760008005001605143d587a9003a28ec5208cbd13a6450404280a4803b001400587a90f563d9c43d8943073e183c51981df21f5006e0078001043a00ac036852b00230004002800b04060a74348863d05de0514382859d006e2fec4d9892d1ebe02ec6d8833b09d215c42e8899b0c4e161c68d8d151c01001e003801f004e00e4698804d0442031c035400f800200440078203003200240118001033615340a2401980720134048809f012e134c028805c8023003c01f8001001e080c0008005043a02340a381450072011c16682250092004413b8009004616d48ff89e513d62fa44f88c4507ca3004150855b20be25cc51f87d2802300e40468047013e15942b0805f0482207466c801100e1003e0058001000a0514101829d05de003c00c819b0c9a127400f801b02e2324c016401b8002001401382770012008c0a491f91462111c4fa840705320f9200cc00f0027018c00f84511a62217c050400f800a000414e800f033619340a28225071a1b8a007c0010016001401c802b043a0bbc14e81450406010400782cd044a004c0a38019103a0e3425484e700221c545148072803300040028145007200ac1778203016609dc011806913ca28ec90c807d23f1004e000802b007201040a2805700de016400e824d09521c7c008c5610b92023a007c561007200ac03685c9019a00040a28225053a1c14037869500ca088c27384ad07ae013a005c0010521001613380018106001400d8013001607e404e800100ce0ab2000c0190016000404e8005007a004400f81f908a2014c033807f1a8a003c03b87d501260bca00cc0950139002e005809d05de019c009400b8026002c04e8001000a0f7400c804b00ce030c0178044803300643b2809908ca351401980608017002c2d98013800a007c000819300fd002e002809d007a020c01a8095106a00840008a2119f2009467a80670146010c0098049000220d45108cf9004a274c50f8be9143232f467a8037027a002c5c64083813a001401e8005010e007c00080790072114469888e30b720e62010ca1718ea287c5f48001000a0f74587823f1611001e0038021004e05c404180068103089c393892a807f028400f85610aca00fc040816f02f208cc231403f804e0ac401f85cc806b000400283dd006a02b45b440a5815615ba04ec005013a0282051cb25006e2c6a050c01f01b237fc03c409d800a007c04e408788a60ae4043409d88a205ba001c1eb0005026e47780028133069c00140978a16000a049c475000500ee01d843e8123079c001408d88c2000a040c0810005022e35780028113243c00140879332000a03fc8fb000501ee045800280f317ac00140778d4a000a03accd1000501c68d6800280df3264001406d8126000a035c66b000501a67de800280cb0c740014063a7ba000a030c38900050166939800280af4c2c001405580761dd2029c42f000501067df8002807b328c0014039876a000a019c0ff000500b65d4800280570cfc00140278682000a010c42d0005007e2128002803b10dc0014019848e000a00ac3b7000500361e58002800f0e7400380910135001e0018171057605d438f91610f6e11f2000c003000a0e0c001800d000a4f7411883cb068210941bf80d7000e074c1778000801b000c1e58005068210941bf80d727ba047400381d305de20cc50c8cf518f600548ee8a68800f001c00680048027285c63a8a1f17d200141ee8b5b162a06945aa400d800613dc04883cb068210941bf83cf1bbe01d41be821501de132c28b84ab01b2007c2774007800600149ee83dd0706001c0fc81d306ae0bfc17782f125de285c63a8a4500a5001e001803b000a00341c1800727ba109408e83dd03a60bbc4198a1919ea33fc65e85e7002a34c40b8808d0292403c00c8c0a801b000c00293dd0796109433f89af00260bbc00682a503f206140dc8359040a20cc50c8a1719fe31ec1b3802105263e641b287a304460e1406b85f4801b000c0028425023a4f741e5867f00260bbc4198a1919ea0032003c007003900860018005084a015200ec003000a4f74118838303f20f740e9835705fe0bbc5fd91951cb24bbc0de87e31151003665e8c7b19fe00141ee801d001a35c400ac2ef018200545b4401d80760bbc03281490a8a270c973913d032a48fc38382011c221e32003c003000a001c1c183cb27ba10941a08451085e074c177801d005a333c6be824d0a4e0dfc2d785a50275007601d8835143233fc2f38cbd000a0f740328149201e3dfc00cd2e71d5e0654010401380060cc42128cb508ae4f9a006c003000a0bbc2128171175205d44dc844701224bbc346815c800f000c00293dd084a0f2c33f89af023a0f0401e82ef024234c40b88065015203da002c00505c600640028013001a001c1d280030116113400e806904d10076001808b08ba0cfc7df890f1a8a133c16d809c80330014171800d0026001c002801101860c9431e8897277639940a44007800a025c0018013000a033c0038325003a0064015818f01160cfc00683a51d4e1f1c346898d11c60df43a78411095a14c444b8b5f16a2139c3c7401d8006001c0098005001a0e9407e9073000605f407e8d2d0116063c01580a3137e133c05f8547095609a404c84ee800f)) (q (ReplayFast.packedGroup 4 0x27c0488089044a15a40188eb4803300041018011003a0064156401d80020044101801900160014000819b053a0e34326803b13660ad4112401580020014013819b0c9a489c41e8a31088e27d477a84068027000400580050e1a066c3269227107a28c451489f518ea1dfc6e382a307d2189c35f8dec80230254007c001000a003c008819b0c860514101869f0c0900460008011001e080c2ce869f002600040a28705005600e40488041044a04d475a87d500b6008a009c001001e080c00880010662005401580910d620104112805d025a09da008c00500160004007814504060a74177801107ba009c00f801303360f644d18a29244e28043d580a6803726cc01b40118002003c10e801b00020014101829d05de066c2cb8691028a034c008401b801e006c0008005059a0874101829d0d2218f417781450e0a00740a38075082216746368a2f145224b463a896907d6346a00ec001000a002c0a2821d0d2218f43828021184621dc74687ab0f5228f451d8a410822106c4ed8c3112de274c03c852525b2446c3ac82230e4e158c632905300390086000800b000a0874348863d028a1f843f180210f561ea400e802510f628ec5208cbd13a60c2c63640258016001430783df03be3a02010c001000a002c3f187e1028a1a4431e87051e82) (q (ReplayFast.packedGroup 3 0xa002c001000a002c00f819b0c86165c01383dd04060a74177869107b2268c51489cd002e489c8ef86db031a0152008c001000e080c13a80050002001c101869f001e00240cd86430b2e1c5c3d9822502fe139c4d8878f12de12b4308808b013614048f840098002003c003820300ce0bbc000800500161a7c2ce8225053a006c6d84007800200440098203003a006413b8009002a001c156401580021c3400f8015000e0a7200ec0010026003c10187d500461c5c3d9805306bd004e0008203003209dc011870d0022004c00e82ac80270004008801904ee1c34101802300120874009829d003b00040cd8595001e) (ReplayFast.packedGroup 2 0xc171800100060c942ce838d277609dc386807b044a095435d40038002001c10182750022007c0048027000e003c0438005000638543f481ed1f623df401486ff001a06ea001c0870f661c5c00f80270f2643f4049825708c611e423b858d0a2a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447683 : (runProg 6 (evenMask 217) (s2447683,get4 s2447683 0) p2447683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h44 h51 h52 h58 h59 h61 h91 h96 h100 h107 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2447683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2897 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z802 1),Z3818,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,(R Z2272 u107 107)⟩,⟨⟨(R u7 Z294 7),Z3255,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z980,Z3935,Z980,Z980⟩,(R u96 Z1634 96),Z2376⟩,⟨⟨Z468,Z3472,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4021,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,(R Z2487 u128 128)⟩,⟨⟨Z633,Z3653,Z633,Z633⟩,⟨(R Z1319 u122 122),Z4148,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2011,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2938 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z840,Z3863,Z840,Z840⟩,(R Z1502 u32 32),Z2307⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3321,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1019,(R Z3955 u100 100),Z1019,Z1019⟩,(R u65 Z1670 65),(R u43 Z2395 43)⟩,⟨⟨Z529,Z3517,Z529,Z529⟩,⟨(R u96 Z1191 96),Z4045,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1892,(R Z2537 u115 115)⟩,⟨⟨(R u70 Z673 70),Z3696,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1373 91),(R u57 (R u43 Z2080 43) 57),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3098,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3885,Z880,Z880⟩,Z1525,Z2334⟩,⟨⟨(R u1 Z386 1),Z3375,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z3977,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1715,(R Z2433 u107 107)⟩,⟨⟨Z560,Z3569,Z560,Z560⟩,⟨(R u121 Z1249 121),Z4082,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1926,Z2579⟩,⟨⟨(R u7 Z706 7),Z3742,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2141 u44 44) u58 58),Z2787⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z925,Z3911,Z925,Z925⟩,(R u96 Z1570 96),Z2356⟩,⟨⟨Z433,Z3424,Z433,Z433⟩,⟨(R u70 Z1095 70),Z3999,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1749 51),(R Z2461 u44 44)⟩,⟨⟨Z599,Z3609,Z599,Z599⟩,⟨Z1281,Z4116,Z1281,Z1281⟩,(R u7 Z1968 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z760 u32 32),Z3783,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1430,(R u43 Z2181 43),(R u51 Z2823 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R u120 Z2906 120) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z809 1),Z3833,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1477 u125 125),Z2280⟩,⟨⟨(R u71 Z301 71),(R (R Z3259 u125 125) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z990,Z3939,Z990,Z990⟩,(R (R u96 Z1638 96) u128 128),Z2380⟩,⟨⟨Z474,Z3483,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4027,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1869,(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3660,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1355 91),Z4159,(R u91 Z1355 91),(R u91 Z1355 91)⟩,(R Z2035 u56 56),Z2733⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z854,Z3873,Z854,Z854⟩,(R u96 Z1510 96),Z2320⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3327,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1028 u5 5),Z3961,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1685 65),(R u43 Z2401 43)⟩,⟨⟨Z535,Z3524,Z535,Z535⟩,⟨(R u120 (R u96 Z1198 96) 120),(R Z4051 u100 100),(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R Z1904 u69 69),Z2551⟩,⟨⟨(R u70 Z679 70),Z3712,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1390,(R u121 Z2098 121),Z2770⟩⟩,⟨⟨⟨Z161,(R Z3102 u122 122),Z161,Z161⟩,⟨Z889,Z3897,Z889,Z889⟩,Z1549,Z2339⟩,⟨⟨(R u65 Z402 65),Z3382,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1065 6),Z3981,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1724,Z2439⟩,⟨⟨Z569,Z3583,Z569,Z569⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4088,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u70 Z1941 70),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1412 96),Z2145,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3209 u122 122) u125 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z947 u115 115),Z3917,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1575,Z2360⟩,⟨⟨Z442,Z3432,Z442,Z442⟩,⟨(R u70 Z1102 70),Z4005,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 (R u43 Z1760 43) 51),Z2466⟩,⟨⟨Z609,Z3620,Z609,Z609⟩,⟨(R Z1292 u58 58),Z4122,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1976 7),(R u120 Z2691 120)⟩,⟨⟨(R u96 Z771 96),Z3789,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1439,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u120 Z2910 120) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3840,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,(R Z2297 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3265,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3943,Z999,Z999⟩,(R u1 Z1647 1),Z2385⟩,⟨⟨(R u43 Z487 43),Z3495,(R u43 Z487 43),(R u43 Z487 43)⟩,⟨(R u71 Z1152 71),Z4032,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1879,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z650 6),Z3666,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u91 Z1360 91),Z4166,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R Z2059 u100 100),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z863,Z3877,Z863,Z863⟩,Z1514,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3335,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3965,Z1037,Z1037⟩,Z1696,Z2412⟩,⟨⟨(R Z550 u44 44),Z3545,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4056,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u6 Z1914 6),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z691 7),Z3718,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1398 u27 27) u32 32),(R Z2112 u107 107),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3173,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z896,Z3901,Z896,Z896⟩,(R u96 (R u91 Z1561 91) 96),Z2343⟩,⟨⟨(R u65 Z411 65),Z3388,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z3987,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1741 u100 100),Z2449⟩,⟨⟨Z577,Z3591,Z577,Z577⟩,⟨Z1269,(R Z4105 u100 100),Z1269,Z1269⟩,(R u70 Z1949 70),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3760,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,Z2156,Z2797⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3220,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z965,Z3923,Z965,Z965⟩,(R u96 Z1614 96),Z2365⟩,⟨⟨Z451,Z3439,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4011,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1800,Z2474⟩,⟨⟨Z616,Z3627,Z616,Z616⟩,⟨Z1296,Z4137,Z1296,Z1296⟩,(R u71 Z1988 71),Z2704⟩,⟨⟨Z778,Z3803,Z778,Z778⟩,(R Z1452 u61 61),(R (R (R u43 Z2195 43) u44 44) u59 59),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z832 65),Z3859,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1490,(R Z2302 u61 61)⟩,⟨⟨(R u71 Z313 71),Z3317,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3947,Z1004,Z1004⟩,(R u1 Z1655 1),Z2390⟩,⟨⟨(R u91 Z512 91),Z3510,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1158,Z4039,Z1158,Z1158⟩,Z1884,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z664 70),Z3680,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1369 91),(R u57 Z2072 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3881,Z873,Z873⟩,(R u96 Z1519 96),Z2330⟩,⟨⟨(R u1 Z379 1),Z3351,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3973,Z1045,Z1045⟩,Z1704,Z2424⟩,⟨⟨Z554,Z3563,Z554,Z554⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1921 6),Z2570⟩,⟨⟨(R u7 Z700 7),Z3733,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1404 91),Z2126,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3181 u58 58) u61 61),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u51 Z902 51),Z3905,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u96 (R u91 Z1565 91) 96),Z2351⟩,⟨⟨Z424,Z3413,Z424,Z424⟩,⟨(R u70 Z1086 70),Z3993,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1745 u100 100),(R Z2457 u44 44)⟩,⟨⟨Z583,Z3598,Z583,Z583⟩,⟨Z1274,(R Z4111 u100 100),Z1274,Z1274⟩,Z1958,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z735,Z3776,Z735,Z735⟩,(R u96 Z1420 96),(R Z2166 u122 122),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3233 u59 59) u61 61),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z975 u52 52),Z3929,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u96 Z1621 96),Z2369⟩,⟨⟨Z459,Z3446,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4015,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1822 u52 52),Z2483⟩,⟨⟨Z625,Z3635,Z625,Z625⟩,⟨Z1312,Z4142,Z1312,Z1312⟩,(R u71 Z2000 71),Z2712⟩,⟨⟨Z792,Z3811,Z792,Z792⟩,Z1457,Z2265,(R u120 Z2889 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2898 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3823,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R (R Z2273 u100 100) u107 107)⟩,⟨⟨(R u7 Z295 7),Z3256,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3936,Z981,Z981⟩,(R (R u96 Z1635 96) u128 128),Z2377⟩,⟨⟨Z469,Z3473,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4023,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1858,Z2488⟩,⟨⟨(R u6 Z635 6),Z3654,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1320 u122 122),Z4150,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2016,(R Z2726 u61 61)⟩⟩,⟨⟨⟨Z35,(R u121 Z2942 121),Z35,Z35⟩,⟨Z845,Z3864,Z845,Z845⟩,(R Z1505 u32 32),Z2311⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3322,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1022,(R Z3956 u100 100),Z1022,Z1022⟩,(R u65 Z1673 65),Z2396⟩,⟨⟨Z530,Z3519,Z530,Z530⟩,⟨(R u120 Z1193 120),Z4046,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1895,Z2541⟩,⟨⟨(R u70 Z674 70),Z3707,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1374 91),(R u57 Z2081 57),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3099 u122 122) u128 128),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3886,Z882,Z882⟩,Z1526,Z2335⟩,⟨⟨Z391,Z3376,Z391,Z391⟩,⟨(R Z1056 u69 69),Z3978,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,(R Z2434 u107 107)⟩,⟨⟨Z562,Z3570,Z562,Z562⟩,⟨(R u121 Z1251 121),Z4083,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),Z2580⟩,⟨⟨Z709,Z3743,Z709,Z709⟩,(R u91 Z1409 91),(R Z2142 u58 58),Z2788⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z926 91),Z3912,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1571 91),Z2357⟩,⟨⟨Z434,Z3425,Z434,Z434⟩,⟨(R u70 Z1097 70),Z4000,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u43 Z1751 43),Z2462⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1283,Z4118,Z1283,Z1283⟩,(R u7 Z1971 7),(R u120 Z2684 120)⟩,⟨⟨(R Z763 u32 32),Z3784,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1431,(R u43 Z2183 43),(R u51 Z2824 51)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R u120 Z2907 120) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z811 1),Z3835,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1478 u125 125),Z2281⟩,⟨⟨(R u71 Z302 71),(R (R Z3260 u125 125) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z992,Z3940,Z992,Z992⟩,(R (R u96 Z1639 96) u128 128),Z2381⟩,⟨⟨Z475,Z3486,Z475,Z475⟩,⟨(R u71 Z1144 71),Z4029,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1874 u5 5),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 Z1356 91),Z4160,(R u91 Z1356 91),(R u91 Z1356 91)⟩,(R u120 Z2040 120),Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3026 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z856,Z3874,Z856,Z856⟩,(R u96 Z1511 96),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,Z1687,Z2406⟩,⟨⟨Z538,Z3531,Z538,Z538⟩,⟨(R u96 Z1200 96),Z4052,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1905,Z2560⟩,⟨⟨Z682,Z3713,Z682,Z682⟩,Z1391,(R u121 Z2100 121),Z2771⟩⟩,⟨⟨⟨Z162,(R (R Z3104 u122 122) u128 128),Z162,Z162⟩,⟨Z892,Z3898,Z892,Z892⟩,Z1550,Z2340⟩,⟨⟨(R u65 Z403 65),Z3384,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1067 6),Z3982,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,Z2443⟩,⟨⟨Z574,Z3585,Z574,Z574⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4089,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u70 Z1944 70),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1413 96),Z2147,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3210 u122 122) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3918,Z951,Z951⟩,Z1576,Z2361⟩,⟨⟨Z443,Z3433,Z443,Z443⟩,⟨(R u70 Z1103 70),Z4006,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 (R u43 Z1763 43) 51),Z2468⟩,⟨⟨Z610,Z3621,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4132,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1977 7),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨Z772,Z3791,Z772,Z772⟩,Z1440,(R (R u43 Z2192 43) u44 44),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u120 Z2911 120) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3841,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1486,(R Z2299 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3267,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3944,Z1000,Z1000⟩,(R u1 Z1649 1),(R u43 Z2387 43)⟩,⟨⟨(R Z495 u27 27),Z3501,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1153 71),Z4034,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1880,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z651 6),Z3668,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u91 Z1365 91),Z4167,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z2064,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z866,Z3878,Z866,Z866⟩,Z1516,(R Z2327 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3337,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z3966,Z1039,Z1039⟩,Z1698,Z2416⟩,⟨⟨(R Z551 u44 44),Z3546,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1216,Z4058,Z1216,Z1216⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1400 u27 27) u32 32),Z2117,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3178,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z897,Z3902,Z897,Z897⟩,(R u96 Z1562 96),Z2345⟩,⟨⟨(R u65 Z412 65),Z3390,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1076 6),Z3988,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1742 u100 100),Z2450⟩,⟨⟨Z578,Z3593,Z578,Z578⟩,⟨Z1270,(R Z4106 u100 100),Z1270,Z1270⟩,(R u70 Z1950 70),(R u51 Z2606 51)⟩,⟨⟨(R u71 Z729 71),Z3762,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,Z2158,Z2804⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3221,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3924,Z972,Z972⟩,(R u96 Z1615 96),Z2366⟩,⟨⟨Z453,Z3441,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4012,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1803,Z2476⟩,⟨⟨Z618,Z3629,Z618,Z618⟩,⟨Z1301,Z4138,Z1301,Z1301⟩,(R u71 Z1993 71),Z2706⟩,⟨⟨(R u96 Z781 96),Z3805,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1453 u61 61),(R (R u43 Z2196 43) u59 59),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z834 65),Z3860,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1491,Z2303⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3318,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1006,Z3948,Z1006,Z1006⟩,(R u1 Z1656 1),Z2392⟩,⟨⟨(R Z522 u107 107),Z3512,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1163,Z4040,Z1163,Z1163⟩,Z1886,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z667 70),Z3689,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1370 91),(R u57 Z2074 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z3078 u44 44) u52 52) u58 58),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3882,Z875,Z875⟩,(R u96 Z1520 96),Z2331⟩,⟨⟨(R u1 Z382 1),Z3352,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1048,Z3974,Z1048,Z1048⟩,Z1705,(R Z2429 u107 107)⟩,⟨⟨Z556,Z3564,Z556,Z556⟩,⟨(R u57 Z1234 57),(R Z4078 u100 100),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1923 6),Z2571⟩,⟨⟨(R u7 Z701 7),Z3735,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1405 91),Z2135,Z2784⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3183 u58 58) u61 61),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u51 Z905 51),Z3906,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u96 (R u91 Z1566 91) 96),Z2352⟩,⟨⟨Z425,Z3415,Z425,Z425⟩,⟨(R u70 Z1089 70),Z3994,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1746,(R Z2458 u44 44)⟩,⟨⟨Z586,Z3599,Z586,Z586⟩,⟨Z1275,(R Z4112 u100 100),Z1275,Z1275⟩,(R u7 Z1962 7),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z739,Z3778,Z739,Z739⟩,Z1421,(R Z2167 u122 122),(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3234 u59 59) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z976 u52 52),Z3930,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u96 Z1624 96),Z2371⟩,⟨⟨Z460,Z3467,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4016,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1823 u44 44) u52 52),(R Z2484 u128 128)⟩,⟨⟨(R Z627 u69 69),Z3639,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1316,Z4144,Z1316,Z1316⟩,(R u71 Z2003 71),Z2713⟩,⟨⟨(R u1 Z795 1),Z3813,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,Z2268,(R u120 Z2891 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2901 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),Z3824,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,(R (R Z2274 u100 100) u107 107)⟩,⟨⟨(R u7 Z296 7),Z3257,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3937,Z986,Z986⟩,(R (R u96 Z1636 96) u128 128),Z2378⟩,⟨⟨Z472,Z3477,Z472,Z472⟩,⟨Z1132,Z4024,Z1132,Z1132⟩,Z1860,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z638 6),Z3656,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1321 u122 122),Z4151,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2022,Z2727⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z847,Z3866,Z847,Z847⟩,(R u96 Z1508 96),Z2313⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3323,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1025 u5 5),Z3957,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1676 65),Z2398⟩,⟨⟨Z532,Z3521,Z532,Z532⟩,⟨(R u96 Z1194 96),Z4047,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1900 u69 69),Z2547⟩,⟨⟨(R u70 Z676 70),Z3708,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u57 Z2083 57),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3100 u122 122) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3895,Z884,Z884⟩,Z1532,Z2336⟩,⟨⟨(R u65 Z396 65),Z3378,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1057,Z3979,Z1057,Z1057⟩,Z1717,Z2435⟩,⟨⟨Z563,Z3581,Z563,Z563⟩,⟨(R u121 Z1252 121),Z4085,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),Z2583⟩,⟨⟨(R u71 Z714 71),Z3746,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1410 91),(R (R Z2143 u44 44) u58 58),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u91 Z929 91),(R Z3915 u100 100),(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1572 91),Z2358⟩,⟨⟨Z437,Z3427,Z437,Z437⟩,⟨(R u70 Z1099 70),Z4001,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u51 Z1752 51),Z2463⟩,⟨⟨(R Z602 u5 5),Z3611,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1286,Z4120,Z1286,Z1286⟩,(R u7 Z1973 7),(R u120 Z2686 120)⟩,⟨⟨(R u96 Z768 96),Z3786,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1433,(R u43 Z2185 43),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2908 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z814,Z3837,Z814,Z814⟩,(R Z1479 u125 125),Z2283⟩,⟨⟨(R u71 Z303 71),(R (R Z3261 u125 125) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z3941,Z995,Z995⟩,Z1640,Z2382⟩,⟨⟨(R u43 Z478 43),Z3488,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u91 Z1358 91),Z4161,(R u91 Z1358 91),(R u91 Z1358 91)⟩,(R u120 Z2045 120),Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 (R u91 Z3029 91) 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z858,Z3875,Z858,Z858⟩,Z1512,Z2324⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3331,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1034,Z3963,Z1034,Z1034⟩,Z1693,Z2410⟩,⟨⟨Z539,Z3533,Z539,Z539⟩,⟨(R u120 Z1202 120),Z4054,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u6 Z1909 6),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z686,Z3715,Z686,Z686⟩,Z1395,(R u121 Z2107 121),(R Z2775 u56 56)⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨Z894,Z3899,Z894,Z894⟩,(R (R Z1555 u27 27) u32 32),Z2341⟩,⟨⟨(R u65 Z405 65),Z3385,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z3983,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2444⟩,⟨⟨Z575,Z3586,Z575,Z575⟩,⟨(R u121 Z1260 121),(R Z4102 u100 100),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1946 70),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3758,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1414 96),Z2148,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3211,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z953,Z3921,Z953,Z953⟩,(R u91 Z1578 91),Z2362⟩,⟨⟨Z446,Z3434,Z446,Z446⟩,⟨Z1105,Z4009,Z1105,Z1105⟩,(R (R (R Z1796 u100 100) u107 107) u115 115),Z2470⟩,⟨⟨Z612,Z3623,Z612,Z612⟩,⟨(R Z1294 u58 58),Z4133,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨(R u96 Z775 96),Z3792,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1450 u61 61),(R (R (R u43 Z2193 43) u44 44) u59 59),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z828 65),Z3854,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1487,(R Z2300 u61 61)⟩,⟨⟨(R u71 Z311 71),Z3270,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3945,Z1002,Z1002⟩,(R u1 Z1650 1),(R u43 Z2388 43)⟩,⟨⟨(R u91 Z503 91),Z3508,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1155 71),(R Z4036 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1881,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z653 6),Z3670,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1366 91),(R u57 (R u43 Z2067 43) 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z88,(R (R (R Z3074 u52 52) u58 58) u59 59),Z88,Z88⟩,⟨Z868,Z3879,Z868,Z868⟩,Z1517,(R Z2328 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3339,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z3969,Z1041,Z1041⟩,Z1699,Z2418⟩,⟨⟨(R Z552 u44 44),Z3547,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1918 6),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3721,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 (R u91 Z1402 91) 96),Z2122,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3179 u58 58) u61 61),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,Z3903,Z898,Z898⟩,(R u96 Z1563 96),Z2346⟩,⟨⟨Z417,Z3408,Z417,Z417⟩,⟨(R u6 Z1077 6),(R Z3991 u100 100),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1743 u100 100),Z2455⟩,⟨⟨Z579,Z3595,Z579,Z579⟩,⟨Z1271,(R Z4108 u100 100),Z1271,Z1271⟩,(R u70 Z1951 70),(R u51 Z2607 51)⟩,⟨⟨(R u71 Z730 71),Z3763,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1418 96),Z2161,Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3231,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z973 u52 52),Z3925,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u96 Z1616 96),Z2367⟩,⟨⟨Z454,Z3443,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4013,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1820 u44 44) u52 52),Z2479⟩,⟨⟨Z619,Z3632,Z619,Z619⟩,⟨Z1306,Z4139,Z1306,Z1306⟩,(R u71 Z1994 71),Z2707⟩,⟨⟨(R u96 Z784 96),Z3806,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1454 u61 61),Z2261,(R u120 Z2886 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2936 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z835 65),Z3861,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1499,Z2304⟩,⟨⟨Z315,Z3319,Z315,Z315⟩,⟨Z1009,Z3951,Z1009,Z1009⟩,(R u1 Z1659 1),(R u43 Z2393 43)⟩,⟨⟨Z527,Z3514,Z527,Z527⟩,⟨Z1164,Z4041,Z1164,Z1164⟩,Z1889,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z668 70),Z3690,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1371 91),(R u57 (R u43 Z2076 43) 57),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3883,Z876,Z876⟩,(R u96 Z1522 96),Z2332⟩,⟨⟨(R u1 Z383 1),Z3372,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1051 u69 69),Z3975,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,(R Z2430 u107 107)⟩,⟨⟨Z557,Z3566,Z557,Z557⟩,⟨(R u57 Z1235 57),Z4079,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),Z2573⟩,⟨⟨(R u7 Z703 7),Z3737,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2138 u44 44) u58 58),Z2785⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3184 u58 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u51 Z911 51),Z3907,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u96 (R u91 Z1567 91) 96),Z2353⟩,⟨⟨Z428,Z3417,Z428,Z428⟩,⟨(R u70 Z1091 70),Z3997,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1747,Z2459⟩,⟨⟨Z590,Z3602,Z590,Z590⟩,⟨Z1277,Z4114,Z1277,Z1277⟩,(R u7 Z1965 7),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z746,Z3780,Z746,Z746⟩,Z1428,(R Z2168 u122 122),Z2820⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3237 u59 59) u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z977 u52 52),Z3933,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u96 Z1625 96),Z2372⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4018,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1824 u44 44) u52 52),(R Z2485 u128 128)⟩,⟨⟨(R Z628 u69 69),Z3641,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1317 u122 122),Z4145,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2004 71),(R Z2721 u61 61)⟩,⟨⟨(R u1 Z798 1),Z3816,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,(R (R Z2270 u100 100) u107 107),(R u120 Z2892 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2904 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z808 1),Z3830,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1476 u125 125),Z2276⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3258 u125 125) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z987,Z3938,Z987,Z987⟩,(R (R u96 Z1637 96) u128 128),Z2379⟩,⟨⟨Z473,Z3479,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1866,(R u57 Z2493 57)⟩,⟨⟨(R u6 Z641 6),Z3658,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u91 Z1349 91),Z4152,(R u91 Z1349 91),(R u91 Z1349 91)⟩,(R Z2034 u56 56),Z2732⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z849,Z3868,Z849,Z849⟩,(R u96 Z1509 96),Z2317⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3325,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1027 u5 5),Z3958,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1684 65),(R u43 Z2399 43)⟩,⟨⟨Z533,Z3522,Z533,Z533⟩,⟨(R u120 Z1196 120),Z4049,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R Z1901 u69 69),Z2548⟩,⟨⟨(R u70 Z677 70),Z3710,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1389,(R u121 Z2096 121),Z2762⟩⟩,⟨⟨⟨Z141,(R (R Z3101 u122 122) u128 128),Z141,Z141⟩,⟨Z886,Z3896,Z886,Z886⟩,Z1534,Z2337⟩,⟨⟨(R u65 Z399 65),Z3380,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),Z3980,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1718,Z2437⟩,⟨⟨Z566,Z3582,Z566,Z566⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4087,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u70 Z1940 70),Z2586⟩,⟨⟨(R u71 Z717 71),Z3749,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1411 91),Z2144,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3208 u125 125) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u91 Z935 91),(R Z3916 u100 100),(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1573 91),Z2359⟩,⟨⟨Z440,Z3428,Z440,Z440⟩,⟨(R u70 Z1100 70),Z4002,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 (R u43 Z1754 43) 51),Z2465⟩,⟨⟨Z607,Z3613,Z607,Z607⟩,⟨(R Z1291 u58 58),Z4121,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1974 7),Z2688⟩,⟨⟨Z769,Z3787,Z769,Z769⟩,Z1434,(R u43 Z2188 43),(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u120 Z2909 120) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3839,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1480 u125 125),Z2289⟩,⟨⟨(R u71 Z308 71),(R Z3263 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3942,Z998,Z998⟩,(R u1 Z1644 1),(R u43 Z2383 43)⟩,⟨⟨(R u43 Z481 43),Z3491,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u71 Z1150 71),Z4031,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1876 u5 5),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z648 6),Z3665,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u91 Z1359 91),Z4165,(R u91 Z1359 91),(R u91 Z1359 91)⟩,(R u120 Z2051 120),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 (R u91 Z3038 91) 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z860,Z3876,Z860,Z860⟩,Z1513,(R Z2325 u125 125)⟩,⟨⟨Z368,Z3333,Z368,Z368⟩,⟨Z1035,Z3964,Z1035,Z1035⟩,Z1695,Z2411⟩,⟨⟨(R Z549 u44 44),Z3540,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4055,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1912 6),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1396 u27 27) u32 32),(R u121 Z2109 121),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3172,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z895,Z3900,Z895,Z895⟩,(R (R Z1559 u27 27) u32 32),Z2342⟩,⟨⟨(R u65 Z409 65),Z3386,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1073 6),Z3984,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1736,Z2445⟩,⟨⟨Z576,Z3589,Z576,Z576⟩,⟨(R u121 Z1261 121),(R Z4104 u100 100),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3759,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2154,Z2796⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3219,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z959,Z3922,Z959,Z959⟩,(R u91 Z1579 91),Z2363⟩,⟨⟨Z450,Z3437,Z450,Z450⟩,⟨Z1110,Z4010,Z1110,Z1110⟩,(R (R (R Z1797 u100 100) u107 107) u115 115),Z2472⟩,⟨⟨Z613,Z3625,Z613,Z613⟩,⟨(R Z1295 u58 58),Z4135,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1979,Z2703⟩,⟨⟨(R u96 Z777 96),Z3801,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1451 u61 61),(R (R (R u43 Z2194 43) u44 44) u59 59),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z830 65),Z3858,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R Z2301 u61 61)⟩,⟨⟨(R u71 Z312 71),Z3276,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3946,Z1003,Z1003⟩,(R u1 Z1653 1),(R u43 Z2389 43)⟩,⟨⟨(R u91 Z506 91),Z3509,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1156 71),Z4037,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1883,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z661 70),Z3675,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1367 91),(R u57 Z2070 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3075 u44 44) u58 58) u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3880,Z872,Z872⟩,(R u96 Z1518 96),Z2329⟩,⟨⟨(R u1 Z377 1),Z3341,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1043,Z3970,Z1043,Z1043⟩,Z1701,Z2422⟩,⟨⟨(R Z553 u44 44),Z3550,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1920 6),Z2568⟩,⟨⟨(R u7 Z697 7),Z3722,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1403 91),Z2124,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3180 u58 58) u61 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z899,Z3904,Z899,Z899⟩,(R u96 Z1564 96),Z2348⟩,⟨⟨Z421,Z3412,Z421,Z421⟩,⟨Z1079,(R Z3992 u100 100),Z1079,Z1079⟩,Z1744,(R Z2456 u44 44)⟩,⟨⟨Z580,Z3596,Z580,Z580⟩,⟨Z1272,(R Z4110 u100 100),Z1272,Z1272⟩,Z1952,(R u51 Z2610 51)⟩,⟨⟨(R u71 Z732 71),Z3775,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1419 96),(R Z2164 u122 122),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3232 u59 59) u61 61),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z974 u52 52),Z3926,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u96 Z1618 96),Z2368⟩,⟨⟨Z457,Z3445,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4014,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1821 u44 44),(R Z2482 u128 128)⟩,⟨⟨Z622,Z3633,Z622,Z622⟩,⟨Z1307,Z4140,Z1307,Z1307⟩,(R u71 Z1999 71),Z2710⟩,⟨⟨Z787,Z3810,Z787,Z787⟩,Z1456,Z2262,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2937 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z837 65),Z3862,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1500,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3320,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1013,Z3952,Z1013,Z1013⟩,Z1661,(R u43 Z2394 43)⟩,⟨⟨Z528,Z3515,Z528,Z528⟩,⟨(R (R Z1187 u32 32) u56 56),Z4043,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1890,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z670 70),Z3694,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1372 91),(R u57 (R u43 Z2078 43) 57),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3087,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3884,Z878,Z878⟩,(R u96 Z1523 96),Z2333⟩,⟨⟨(R u1 Z385 1),Z3373,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z3976,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,(R Z2431 u107 107)⟩,⟨⟨Z558,Z3568,Z558,Z558⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4081,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1925 6),Z2577⟩,⟨⟨(R u7 Z704 7),Z3739,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 (R u91 Z1407 91) 96),(R (R Z2140 u44 44) u58 58),Z2786⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3204,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z919 u27 27),Z3908,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1569 96),Z2354⟩,⟨⟨Z431,Z3422,Z431,Z431⟩,⟨(R u70 Z1093 70),Z3998,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u43 Z1748 43),(R Z2460 u44 44)⟩,⟨⟨Z596,Z3606,Z596,Z596⟩,⟨Z1280,Z4115,Z1280,Z1280⟩,(R u7 Z1967 7),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z752,Z3782,Z752,Z752⟩,Z1429,(R Z2169 u122 122),Z2821⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3254,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3934,Z978,Z978⟩,(R u96 Z1627 96),Z2374⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,⟨(R u7 Z1127 7),(R Z4020 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1825 u44 44) u52 52),(R Z2486 u128 128)⟩,⟨⟨(R Z630 u69 69),Z3652,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1318 u122 122),Z4146,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2005,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z800 1),Z3817,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1465,(R (R Z2271 u100 100) u107 107),(R u120 Z2895 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447683 ok2447683)

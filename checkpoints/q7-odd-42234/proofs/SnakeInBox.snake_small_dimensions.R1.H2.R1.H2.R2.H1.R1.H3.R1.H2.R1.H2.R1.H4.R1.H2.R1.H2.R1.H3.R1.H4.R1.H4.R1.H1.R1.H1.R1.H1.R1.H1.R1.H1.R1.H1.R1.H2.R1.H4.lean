import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1007699) (lf 286739) (lf 286739)) (node (lf 56628003266595) (lf 3506553) (lf 56628003266595) (lf 56628003266595)) (lf 1548349) (lf 1777753)) (node (node (lf 117110136348821) (lf 3195139) (lf 117110136348821) (lf 117110136348821)) (node (lf 90673421238059478307651620) (lf 119859250413626) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 864796144030826654) (lf 53332690034767)) (node (node (lf 50029859659795) (lf 3424553) (lf 50029859659795) (lf 50029859659795)) (node (lf 3691405347) (lf 1966192) (lf 3691405347) (lf 3691405347)) (lf 1468220762757849154) (lf 15906676963)) (node (node (lf 53328528777241) (lf 3375445) (lf 53328528777241) (lf 53328528777241)) (lf 31339772813337) (lf 14966989007) (lf 62129722662957))) (node (node (node (lf 147339658756124) (lf 1117028512710705334) (lf 147339658756124) (lf 147339658756124)) (node (lf 1035927981531652258) (lf 100065759117336) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 68723570810909) (lf 136904298930391)) (node (node (lf 10256777031044749778962) (lf 3178765) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7449485359) (lf 138551351017536) (lf 7449485359) (lf 7449485359)) (lf 141300197744817) (lf 1008928926708973774)) (node (node (lf 981886983818403986) (lf 3277107) (lf 981886983818403986) (lf 981886983818403986)) (lf 31339638579237) (lf 1712325) (lf 16175128805)) (node (node (lf 1008911880453062808) (lf 3211615) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 66524816023577) (lf 15101206735) (lf 139104127639725))) (node (node (node (lf 3422724115) (lf 8255266907) (lf 3422724115) (lf 3422724115)) (node (lf 11879653513) (lf 125355600674856) (lf 11879653513) (lf 11879653513)) (lf 139101174472885) (lf 12765696389844703002650)) (node (node (lf 963870386419851410) (lf 3227925) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16040583343) (lf 131955757547606) (lf 16040583343) (lf 16040583343)) (lf 6644359235) (lf 123710025113761)) (node (node (lf 1286293) (lf 3178813) (lf 1286293) (lf 1286293)) (lf 103915996881045) (lf 129207314768067) (lf 2040049)) (node (node (lf 15235113123) (lf 3424615) (lf 15235113123) (lf 15235113123)) (lf 136901614280873) (lf 48933972369477) (lf 62129856897103))) (node (node (node (lf 46731190509587) (lf 141304224751841) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361715875) (lf 1474612) (lf 129204361715875) (lf 129204361715875)) (lf 34638576148527) (lf 16980336797)) (node (node (lf 101715094462601) (lf 3244321) (lf 101715094462601) (lf 101715094462601)) (node (lf 106114751783081) (lf 126459138850916) (lf 106114751783081) (lf 106114751783081)) (lf 13758931139) (lf 15369789635)) (node (node (lf 12819112095) (lf 3293509) (lf 12819112095) (lf 12819112095)) (lf 135802505339063) (lf 15906513101) (lf 129207851638955)) (node (node (lf 125905692565667) (lf 3408241) (lf 125905692565667) (lf 125905692565667)) (lf 94905178124558541550665770) (lf 47834326425623) (lf 62129856946257)))) (node (node (node (node (lf 1335443) (lf 679987) (lf 1335443) (lf 1335443)) (node (lf 10847144907794660253730) (lf 3195259) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 68723839311931) (lf 66526963769431)) (node (node (lf 954862087519273109) (lf 3293443) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 15906218155) (lf 128655343566906) (lf 15906218155) (lf 15906218155)) (lf 35738222010417) (lf 52232909938767)) (node (node (lf 10404368998033204142098) (lf 3162411) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 92484965266054652776169490) (lf 15503777987) (lf 15906676901)) (node (node (lf 10625756950164884652056) (lf 3490133) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 66524816023607) (lf 16040714443) (lf 68726792429613))) (node (node (node (lf 13691617436) (lf 206716306915384) (lf 13691617436) (lf 13691617436)) (node (lf 31339370061863) (lf 123155503644696) (lf 31339370061863) (lf 31339370061863)) (lf 95509714830349899516968988) (lf 136903762043033)) (node (node (lf 118207768879251) (lf 3293453) (lf 118207768879251) (lf 118207768879251)) (node (lf 7449468967) (lf 123159530176596) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545776) (lf 1004422578034032798)) (node (node (lf 2214830101) (lf 3473717) (lf 2214830101) (lf 2214830101)) (lf 33538930286629) (lf 1663051) (lf 16712081639)) (node (node (lf 3422855203) (lf 3408225) (lf 3422855203) (lf 3422855203)) (lf 101717107974297) (lf 16175079633) (lf 139104127590605))) (node (node (node (lf 5570224147) (lf 2072701) (lf 5570224147) (lf 5570224147)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 139100905971869) (lf 14967070875)) (node (node (lf 18143619768329) (lf 3211543) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695688745) (lf 125358956118106) (lf 62125695688745) (lf 62125695688745)) (lf 15235326147) (lf 1859683)) (node (node (lf 2214846487) (lf 3211583) (lf 2214846487) (lf 2214846487)) (lf 846776247694688404) (lf 1679437) (lf 1117024664420122792)) (node (node (lf 55528088969251) (lf 3441003) (lf 55528088969251) (lf 55528088969251)) (lf 136902151184537) (lf 1531272257522516036) (lf 13503521126143666798638))) (node (node (node (lf 46732801155093) (lf 141304224555201) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053937981860438178) (lf 117659958689846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11732417495893667069982) (lf 16980385997)) (node (node (lf 119307817394325) (lf 3391779) (lf 119307817394325) (lf 119307817394325)) (node (lf 132503030833321) (lf 138553766936676) (lf 132503030833321) (lf 132503030833321)) (lf 125907840311491) (lf 15504007331)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (lf 105015642742935) (lf 1695823) (lf 1062978719843958954)) (node (node (lf 125906229469349) (lf 3359091) (lf 125906229469349) (lf 125906229469349)) (lf 105016045559987) (lf 12617996333166656897046) (lf 1657386792662171696)))) (node (node (node (node (lf 1122313) (lf 1859763) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 3391869) (lf 127005875314855) (lf 127005875314855)) (lf 68723570860077) (lf 53332287332377)) (node (node (lf 30238650343447) (lf 3449251) (lf 30238650343447) (lf 30238650343447)) (node (lf 12684992677) (lf 1523770) (lf 12684992677) (lf 12684992677)) (lf 11806208975238779502624) (lf 12913148743045081579550)) (node (node (lf 120409073885339) (lf 3309867) (lf 120409073885339) (lf 120409073885339)) (lf 12148170899) (lf 127007486173379) (lf 61029808136231)) (node (node (lf 123708011454623) (lf 3424599) (lf 123708011454623) (lf 123708011454623)) (lf 35737953542185) (lf 8781650092566125297862) (lf 132507057873125))) (node (node (node (lf 148439304618014) (lf 141303956299961) (lf 148439304618014) (lf 148439304618014)) (node (lf 10920724715757726105608) (lf 138548666662936) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139101174472891) (lf 136903762026649)) (node (node (lf 100615985488019) (lf 3244303) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702695) (lf 131955623329876) (lf 11879702695) (lf 11879702695)) (lf 9445602263833815416992) (lf 1585320401457315920)) (node (node (lf 10805813403) (lf 3408183) (lf 10805813403) (lf 10805813403)) (lf 11363446580124630417428) (lf 12175256455500821782594) (lf 16711999657)) (node (node (lf 87650737709102135901454371) (lf 3375461) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 136902151184567) (lf 5704933443) (lf 8855504637150434525356))) (node (node (node (lf 10403094675) (lf 208915598884924) (lf 10403094675) (lf 10403094675)) (node (lf 10994736881380318609451) (lf 105565196386356) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9298023808194401632412) (lf 15101288661)) (node (node (lf 84628054252196339615170568) (lf 3162395) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 62126769446957) (lf 1785946) (lf 62126769446957) (lf 62126769446957)) (lf 1017924579749298371) (lf 6778806307)) (node (node (lf 4228112411) (lf 3375425) (lf 4228112411) (lf 4228112411)) (lf 31339772796951) (lf 5436448837) (lf 109411845445267746617638954)) (node (node (lf 55528357437477) (lf 3309933) (lf 55528357437477) (lf 55528357437477)) (lf 9150449853405299277976) (lf 1531272257522401300) (lf 132507192090799))) (node (node (node (lf 99516071190675) (lf 141303419248833) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 106115691405471) (lf 1135030266031145164)) (node (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1080969475564880040) (lf 138553901154406) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 15369674949) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3195211) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9076653869361651925158) (lf 7449747535) (lf 68727060930667)) (node (node (lf 1026919682362613922) (lf 3506547) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 105015911276699) (lf 122610110881943) (lf 1657386792527724592)))) (node (node (node (node (lf 11275534473) (lf 16712130743) (lf 11275534473) (lf 11275534473)) (node (lf 819750800968704162) (lf 3506557) (lf 819750800968704162) (lf 819750800968704162)) (lf 68723839311925) (lf 14564384981)) (node (node (lf 47830836371475) (lf 3383707) (lf 47830836371475) (lf 47830836371475)) (node (lf 1433647) (lf 125357211287616) (lf 1433647) (lf 1433647)) (lf 141300197744829) (lf 123710025162959)) (node (node (lf 120409073868947) (lf 3178801) (lf 120409073868947) (lf 120409073868947)) (lf 12550824099) (lf 1630405) (lf 1612349146650951718)) (node (node (lf 864779649745649816) (lf 3391835) (lf 864779649745649816) (lf 864779649745649816)) (lf 66524279119913) (lf 62128917192781) (lf 139104127639781))) (node (node (node (lf 13825851550) (lf 1153058410315055288) (lf 13825851550) (lf 13825851550)) (node (lf 11342766245) (lf 102265856147496) (lf 11342766245) (lf 11342766245)) (lf 139100906021037) (lf 16711884953)) (node (node (lf 819742003801809042) (lf 3391763) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819226795) (lf 119861129461846) (lf 12819226795) (lf 12819226795)) (lf 5570601027) (lf 1585320401054597152)) (node (node (lf 10805813397) (lf 3522871) (lf 10805813397) (lf 10805813397)) (lf 103915996995733) (lf 129207314784459) (lf 16175112361)) (node (node (lf 11476983971) (lf 3506533) (lf 11476983971) (lf 11476983971)) (lf 106115288703145) (lf 5839151123) (lf 1957999))) (node (node (node (lf 801725406134829203) (lf 17249050813) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 102815948431523) (lf 128654940913716) (lf 102815948431523) (lf 102815948431523)) (lf 35738356244527) (lf 14698586317)) (node (node (lf 84122774184073) (lf 3490077) (lf 84122774184073) (lf 84122774184073)) (node (lf 11216124835161333678124) (lf 131956428636256) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 55531042021443) (lf 7181459523)) (node (node (lf 6375858207) (lf 3522881) (lf 6375858207) (lf 6375858207)) (lf 11437233557518980268054) (lf 13758980293) (lf 131407546245323)) (node (node (lf 10773348923201055662114) (lf 3285391) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 33539064487979) (lf 118761551593620) (lf 1080995317913796782))) (node (node (node (lf 117110136283283) (lf 1157563658807279808) (lf 117110136283283) (lf 117110136283283)) (node (lf 7315267629) (lf 1490998) (lf 7315267629) (lf 7315267629)) (lf 105015911309471) (lf 1135026967093543068)) (node (node (lf 17044376608787) (lf 3211559) (lf 17044376608787) (lf 17044376608787)) (node (lf 3959857203) (lf 138554169589866) (lf 3959857203) (lf 3959857203)) (lf 47834057990211) (lf 1603340847750594628)) (node (node (lf 35736342749209) (lf 3178833) (lf 35736342749209) (lf 35736342749209)) (lf 9076653868811560468630) (lf 6375989319) (lf 59930565189709)) (node (node (lf 30239321546787) (lf 3408249) (lf 30239321546787) (lf 30239321546787)) (lf 855787295844221082) (lf 1108007568621101206) (lf 17248952529))))) (node (node (node (node (node (lf 548883) (lf 1007667) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 3539321) (lf 56628540137507) (lf 56628540137507)) (lf 35738222026805) (lf 53332287348821)) (node (node (lf 810733705035423890) (lf 3219847) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 860289795624386718) (lf 53332690034719)) (node (node (lf 50031738740763) (lf 3457321) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405331) (lf 138555109113976) (lf 3691405331) (lf 3691405331)) (lf 1468229558850871362) (lf 15369789637)) (node (node (lf 53330676293661) (lf 3391829) (lf 53330676293661) (lf 53330676293661)) (lf 66524279136309) (lf 16040730831) (lf 68727060930637))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (lf 95507501207548606221221916) (lf 123709622509721)) (node (node (lf 10256777044239291965458) (lf 3195149) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3154468903) (lf 1572928) (lf 3154468903) (lf 3154468903)) (lf 141300197744801) (lf 1008928926708973726)) (node (node (lf 1286173) (lf 3375413) (lf 1286173) (lf 1286173)) (lf 33538661834789) (lf 1777861) (lf 16711999717)) (node (node (lf 1335331) (lf 3318163) (lf 1335331) (lf 1335331)) (lf 66524279021593) (lf 132506252353743) (lf 139104396091621))) (node (node (node (lf 5570207763) (lf 8255266875) (lf 5570207763) (lf 5570207763)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 139101174472877) (lf 12765696388194831515674)) (node (node (lf 1253401) (lf 3277077) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 136353804124246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6644392003) (lf 15101272225)) (node (node (lf 1548445) (lf 3244349) (lf 1548445) (lf 1548445)) (lf 846777897163571364) (lf 981897982156300482) (lf 16712081577)) (node (node (lf 8338730055520019054755) (lf 3457383) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136901614280857) (lf 48933972369429) (lf 62129856897071))) (node (node (node (lf 46732801122323) (lf 141304224751809) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167055019) (lf 102266795671606) (lf 129205167055019) (lf 129205167055019)) (lf 34638576148511) (lf 15101239501)) (node (node (lf 119309428007063) (lf 3277089) (lf 119309428007063) (lf 119309428007063)) (node (lf 132503030849705) (lf 128658162139236) (lf 132503030849705) (lf 132503030849705)) (lf 14295802051) (lf 15369789603)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (lf 101717107859607) (lf 1679557) (lf 1071986469458690250)) (node (node (lf 125906229436579) (lf 3441009) (lf 125906229436579) (lf 125906229436579)) (lf 94905178124558541550665754) (lf 52232641372183) (lf 62129856946225)))) (node (node (node (node (lf 1597587) (lf 1666398938913718322) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3219847) (lf 96218610196643) (lf 96218610196643)) (lf 33539064504365) (lf 53332287348761)) (node (node (lf 1237015) (lf 3326211) (lf 1237015) (lf 1237015)) (node (lf 11879686309) (lf 131953878499386) (lf 11879686309) (lf 11879686309)) (lf 35738221944865) (lf 52232909938719)) (node (node (lf 10404369013426501156891) (lf 3195179) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12282405043) (lf 14430101703) (lf 15369543845)) (node (node (lf 10625756967207516225564) (lf 3539285) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 31339772715033) (lf 14966972615) (lf 110016382146554406048989228))) (node (node (node (lf 385055) (lf 206716306915384) (lf 385055) (lf 385055)) (node (lf 26940786663433) (lf 125354526933016) (lf 26940786663433) (lf 26940786663433)) (lf 106115557187765) (lf 15101272277)) (node (node (lf 100615985504407) (lf 3326221) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449600047) (lf 125358553464916) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595545760) (lf 1843297)) (node (node (lf 4093911069) (lf 3506485) (lf 4093911069) (lf 4093911069)) (lf 33538661720085) (lf 58829979623499) (lf 1974503)) (node (node (lf 2886000675) (lf 3440993) (lf 2886000675) (lf 2886000675)) (lf 136901614297269) (lf 1080987069898670284) (lf 139104127590573))) (node (node (node (lf 3422773267) (lf 68727732019261) (lf 3422773267) (lf 3422773267)) (node (lf 58827831861283) (lf 1376296) (lf 58827831861283) (lf 58827831861283)) (lf 7084401006900703232156) (lf 14698504347)) (node (node (lf 18143619751945) (lf 3227927) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446959) (lf 131956025983066) (lf 62126769446959) (lf 62126769446959)) (lf 13624729795) (lf 6913040483)) (node (node (lf 4228128799) (lf 3277119) (lf 4228128799) (lf 4228128799)) (lf 846777897163456660) (lf 5436448843) (lf 1925227)) (node (node (lf 55528357404707) (lf 3457387) (lf 55528357404707) (lf 55528357404707)) (lf 9150449853405433594024) (lf 1531272257522515988) (lf 13503516619794991923246))) (node (node (node (lf 46732801187861) (lf 141303956250849) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944578930204834) (lf 123157516910646) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11732412989545260630046) (lf 16980385949)) (node (node (lf 6789122479188201341064) (lf 3457315) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 1867876) (lf 132504104607917) (lf 132504104607917)) (lf 125908377182403) (lf 15772442819)) (node (node (lf 12819095703) (lf 3293511) (lf 12819095703) (lf 12819095703)) (lf 135802505322663) (lf 5436465227) (lf 1071985919098699946)) (node (node (lf 125906229502117) (lf 3391859) (lf 125906229502117) (lf 125906229502117)) (lf 105016045559979) (lf 12617969311018801217558) (lf 13577312605488510795824)))) (node (node (node (node (lf 17716936713) (lf 16510632114) (lf 17716936713) (lf 17716936713)) (node (lf 100617059360931) (lf 3416479) (lf 100617059360931) (lf 100617059360931)) (lf 68723570860061) (lf 66526426865689)) (node (node (lf 47830836387863) (lf 3482023) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 116561118134336) (lf 15906218149) (lf 15906218149)) (lf 11806208975238511067168) (lf 123710025195735)) (node (node (lf 102815008776339) (lf 3457325) (lf 102815008776339) (lf 102815008776339)) (lf 12550856883) (lf 127008023044291) (lf 1612349146651181126)) (node (node (lf 106113677893785) (lf 3473751) (lf 106113677893785) (lf 106113677893785)) (lf 35737953542169) (lf 1712209) (lf 139104396091627))) (node (node (node (lf 1433759) (lf 16712130745) (lf 1433759) (lf 1433759)) (node (lf 10920724719606218145800) (lf 1245208) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 103916399665325) (lf 16711950553)) (node (node (lf 118208171532435) (lf 3260687) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819243183) (lf 136353669906516) (lf 12819243183) (lf 12819243183)) (lf 1597507) (lf 1585320401457315872)) (node (node (lf 10537361557) (lf 3424567) (lf 10537361557) (lf 10537361557)) (lf 11363464594523139899412) (lf 12175328513094859710530) (lf 1892521)) (node (node (lf 11208532131) (lf 3391845) (lf 11208532131) (lf 11208532131)) (lf 101717107875993) (lf 5704933395) (lf 9298240007368015970476))) (node (node (node (lf 12013707411) (lf 1711436586065690684) (lf 12013707411) (lf 12013707411)) (node (lf 10994736881380184383522) (lf 116560312827956) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 9298023808193998979228) (lf 15101288653)) (node (node (lf 84628054252200188107210760) (lf 3244315) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 62126769446953) (lf 125359358771296) (lf 62126769446953) (lf 62126769446953)) (lf 1613893) (lf 7181492323)) (node (node (lf 6375596059) (lf 3408193) (lf 6375596059) (lf 6375596059)) (lf 30239992635415) (lf 7315529805) (lf 109412288176133265261412394)) (node (node (lf 55528894308389) (lf 3342701) (lf 55528894308389) (lf 55528894308389)) (lf 1531963) (lf 14564368581) (lf 131407411994831))) (node (node (node (lf 117108257235091) (lf 1157563659344281824) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (lf 106115691372719) (lf 1008926177527169180)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1080969475564863656) (lf 1884262) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 125908377247941) (lf 59930162520133)) (node (node (lf 1318945) (lf 3244363) (lf 1318945) (lf 1318945)) (lf 9076653869361651925142) (lf 5302214727) (lf 62129722712141)) (node (node (lf 1026919682631049378) (lf 3539315) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 105015911211163) (lf 122609976533143) (lf 17248952559)))) (node (node (node (node (lf 368669) (lf 16577781975) (lf 368669) (lf 368669)) (node (lf 1035923583082487970) (lf 3539325) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 68723839311917) (lf 136903762043093)) (node (node (lf 47832446984211) (lf 3178761) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288719403) (lf 128655746220096) (lf 3288719403) (lf 3288719403)) (lf 106115691389105) (lf 123710025162911)) (node (node (lf 837756402579759250) (lf 3211569) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824083) (lf 13356277897) (lf 16577847527)) (node (node (lf 1008894837821505688) (lf 3440987) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 66524279119897) (lf 1513262256791076940) (lf 130307900350669))) (node (node (node (lf 1204243) (lf 8389615723) (lf 1204243) (lf 1204243)) (node (lf 12416524455) (lf 105564391079976) (lf 12416524455) (lf 12416524455)) (lf 139100906021021) (lf 1794139)) (node (node (lf 963857191877664914) (lf 3522835) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16040452267) (lf 123159664394326) (lf 16040452267) (lf 16040452267)) (lf 6644342851) (lf 17248821471)) (node (node (lf 12684894365) (lf 3359035) (lf 12684894365) (lf 12684894365)) (lf 99517816152213) (lf 120410416439491) (lf 2040037)) (node (node (lf 12013854883) (lf 3539301) (lf 12013854883) (lf 12013854883)) (lf 106115288703129) (lf 6107586627) (lf 62129856929895))) (node (node (node (lf 1220629) (lf 16980484285) (lf 1220629) (lf 1220629)) (node (lf 129204227498147) (lf 131953475846196) (lf 129204227498147) (lf 129204227498147)) (lf 35738356244511) (lf 16980336853)) (node (node (lf 101715094462613) (lf 3490079) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 136354475212896) (lf 97318524526761) (lf 97318524526761)) (lf 55531042086981) (lf 7181459491)) (node (node (lf 86441664369572614550798358) (lf 3547567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11437260579666835849238) (lf 1679563) (lf 130307900137643)) (node (node (lf 95119098552483) (lf 3309935) (lf 95119098552483) (lf 95119098552483)) (lf 33539064487963) (lf 1761367) (lf 1080995317913600174))) (node (node (node (lf 99516339658901) (lf 1157561459784024256) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094009381) (lf 105565599039546) (lf 4094009381) (lf 4094009381)) (lf 864796144299327662) (lf 1135030265628426396)) (node (node (lf 32437673631771) (lf 3227943) (lf 32437673631771) (lf 32437673631771)) (node (lf 3557187619) (lf 1917034) (lf 3557187619) (lf 3557187619)) (lf 56630151012419) (lf 1603340847750594596)) (node (node (lf 53328528793625) (lf 3211601) (lf 53328528793625) (lf 53328528793625)) (lf 1515577) (lf 7449731143) (lf 59930565189677)) (node (node (lf 56627600613411) (lf 3424633) (lf 56627600613411) (lf 56627600613411)) (lf 855787295844155546) (lf 1108004270018969750) (lf 17248952497))))) (node (node (node (node (node (lf 548899) (lf 811091) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 3162491) (lf 56628540203047) (lf 56628540203047)) (lf 35738222026797) (lf 66526426882133)) (node (node (lf 954848893111279762) (lf 3227907) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 1581121) (lf 53332690001999)) (node (node (lf 50031738707987) (lf 3506473) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 2031736) (lf 3959840803) (lf 3959840803)) (lf 13893165251) (lf 15369789605)) (node (node (lf 53330676293657) (lf 3424597) (lf 53330676293657) (lf 53330676293657)) (lf 35737953558569) (lf 13893198023) (lf 68727060930605))) (node (node (node (lf 1679517) (lf 25233924184) (lf 1679517) (lf 1679517)) (node (lf 26940786663461) (lf 116558433779736) (lf 26940786663461) (lf 26940786663461)) (lf 95509714830349899919622172) (lf 16711885015)) (node (node (lf 87421443301523) (lf 3244301) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228243499) (lf 117661971955796) (lf 4228243499) (lf 4228243499)) (lf 106115288670369) (lf 1008928926708908190)) (node (node (lf 2214830107) (lf 3391797) (lf 2214830107) (lf 2214830107)) (lf 33538661834773) (lf 1613961) (lf 1892581)) (node (node (lf 2617548835) (lf 3342687) (lf 2617548835) (lf 2617548835)) (lf 106115288719541) (lf 15101206733) (lf 139104396091597))) (node (node (node (lf 1812127763) (lf 8255135803) (lf 1812127763) (lf 1812127763)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (lf 139101174472861) (lf 104576584825607806998102042)) (node (node (lf 18143619768341) (lf 3326229) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 138552827412566) (lf 1450033) (lf 1450033)) (lf 13356277955) (lf 15101206689)) (node (node (lf 1302559) (lf 3277117) (lf 1302559) (lf 1302559)) (lf 846777897163571348) (lf 1053955576194228418) (lf 1974441)) (node (node (lf 1351717) (lf 3359083) (lf 1351717) (lf 1351717)) (lf 106115288604825) (lf 46734814781461) (lf 61030076833871))) (node (node (node (lf 29139004497941) (lf 141304224686305) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167022243) (lf 105565330604086) (lf 129205167022243) (lf 129205167022243)) (lf 11732417495893935570974) (lf 16980386005)) (node (node (lf 88520954912905) (lf 3293473) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 131956697071716) (lf 132504104607919) (lf 132504104607919)) (lf 15369543875) (lf 15772475619)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (lf 135802102669479) (lf 15906480325) (lf 1071986469458690218)) (node (node (lf 99517413531813) (lf 3457393) (lf 99517413531813) (lf 99517413531813)) (lf 94905178124558541550600218) (lf 12617996333166656897094) (lf 62129722499121)))) (node (node (node (node (lf 1597603) (lf 2023651) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3309947) (lf 100616656707747) (lf 100616656707747)) (lf 33539064504349) (lf 66526426882073)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 12685025453) (lf 136351925076026) (lf 12685025453) (lf 12685025453)) (lf 11806208975238779568176) (lf 12913153249393756454942)) (node (node (lf 120407194837147) (lf 3244331) (lf 120407194837147) (lf 120407194837147)) (lf 12550840499) (lf 15503909063) (lf 1062975421309026468)) (node (node (lf 106113677910169) (lf 3359063) (lf 106113677910169) (lf 106113677910169)) (lf 66524279136297) (lf 16040714439) (lf 110016824881924623630434348))) (node (node (node (lf 647199) (lf 206716306915384) (lf 647199) (lf 647199)) (node (lf 26940786647049) (lf 128653061865496) (lf 26940786647049) (lf 26940786647049)) (lf 106115557187757) (lf 16711885013)) (node (node (lf 118208171548823) (lf 3162383) (lf 118208171548823) (lf 118208171548823)) (node (lf 91277957943850287122169894) (lf 126458065109076) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 9445602264933595480224) (lf 53332689952801)) (node (node (lf 4093878293) (lf 3522869) (lf 4093878293) (lf 4093878293)) (lf 11363464596172608782372) (lf 58829979639883) (lf 16175128745)) (node (node (lf 3422871587) (lf 3490145) (lf 3422871587) (lf 3422871587)) (lf 106115288719529) (lf 5839167571) (lf 9298240007368016167116))) (node (node (node (lf 82814444134824463330082835) (lf 208915598884972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10994520702001000833058) (lf 100067638165556) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9298023808194401697964) (lf 122610245001371)) (node (node (lf 31338296188949) (lf 3277079) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737416605737) (lf 136354072559706) (lf 35737416605737) (lf 35737416605737)) (lf 15235342531) (lf 7181475939)) (node (node (lf 6375612447) (lf 3309887) (lf 6375612447) (lf 6375612447)) (lf 1499191) (lf 5167996997) (lf 109412288176133265261609034)) (node (node (lf 55528894275619) (lf 3178861) (lf 55528894275619) (lf 55528894275619)) (lf 9150418326558640242840) (lf 12544182333624451366932) (lf 132507192090855))) (node (node (node (lf 10182836931263069331474) (lf 141303956250817) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691405495) (lf 16980287693)) (node (node (lf 7969714099905612644488) (lf 3522851) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 128658296356966) (lf 132504104607913) (lf 132504104607913)) (lf 14295867589) (lf 15772442787)) (node (node (lf 14966579351) (lf 3342663) (lf 14966579351) (lf 14966579351)) (lf 135802505322647) (lf 5436465223) (lf 1941613)) (node (node (lf 810742502202319010) (lf 3424627) (lf 810742502202319010) (lf 810742502202319010)) (lf 105016045559963) (lf 12617996333166656798742) (lf 13577312605488510795824)))) (node (node (node (node (lf 17717067785) (lf 16712130791) (lf 17717067785) (lf 17717067785)) (node (lf 127005875298467) (lf 3441021) (lf 127005875298467) (lf 127005875298467)) (lf 35738221977645) (lf 66526963769369)) (node (node (lf 47832447000599) (lf 3514795) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 117660629778496) (lf 15906349229) (lf 15906349229)) (lf 11806208974138999439392) (lf 123710025195727)) (node (node (lf 120407194820755) (lf 3440943) (lf 120407194820755) (lf 120407194820755)) (lf 12282388643) (lf 127008023109831) (lf 1612349146651181094)) (node (node (lf 123708011454621) (lf 3490135) (lf 123708011454621) (lf 123708011454621)) (lf 66524816023605) (lf 53331750412365) (lf 132507057873101))) (node (node (node (lf 1695903) (lf 17249018041) (lf 1695903) (lf 1695903)) (node (lf 10920724719606218129416) (lf 98967321215016) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 103916399665309) (lf 15101272217)) (node (node (lf 118209782145171) (lf 3293455) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040468655) (lf 138552693194836) (lf 16040468655) (lf 16040468655)) (lf 4765294659) (lf 1585320401457250336)) (node (node (lf 12684861595) (lf 3473719) (lf 12684861595) (lf 12684861595)) (lf 11363464596172608667668) (lf 113813212455107) (lf 16712081637)) (node (node (lf 11476967587) (lf 3424613) (lf 11476967587) (lf 11476967587)) (lf 136901614297257) (lf 6107619411) (lf 9298226494919463764140))) (node (node (node (lf 10403111059) (lf 208915598770236) (lf 10403111059) (lf 10403111059)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (lf 1564735) (lf 16980386011)) (node (node (lf 84628054252200188107194376) (lf 3277083) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11215908654132681343016) (lf 126458870415456) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 46734412128323) (lf 6913024067)) (node (node (lf 4228112407) (lf 3440961) (lf 4228112407) (lf 4228112407)) (lf 11437260579666835947558) (lf 7315497029) (lf 109412288167125515646877738)) (node (node (lf 55528894341157) (lf 3162479) (lf 55528894341157) (lf 55528894341157)) (lf 34638710399003) (lf 14564368533) (lf 131407411994799))) (node (node (node (lf 99516339626131) (lf 1157563659344281792) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703013) (lf 136351656640566) (lf 3288703013) (lf 3288703013)) (lf 106115691372703) (lf 1135030266031145116)) (node (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1466419) (lf 131957099724906) (lf 1466419) (lf 1466419)) (lf 1026937276964839618) (lf 55531981545509)) (node (node (lf 35736342749213) (lf 3260747) (lf 35736342749213) (lf 35736342749213)) (lf 9076626847213796245654) (lf 6375989323) (lf 62129722712109)) (node (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 102816351084699) (lf 1108007568621101254) (lf 16175194289)))) (node (node (node (node (lf 630813) (lf 16577781943) (lf 630813) (lf 630813)) (node (lf 1035927981128999074) (lf 3383707) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 68723839311901) (lf 119311441764505)) (node (node (lf 47832447049751) (lf 3211529) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288719399) (lf 131954281152576) (lf 3288719399) (lf 3288719399)) (lf 106115691389089) (lf 122610245099727)) (node (node (lf 981871590655615122) (lf 3244337) (lf 981871590655615122) (lf 981871590655615122)) (lf 1482805) (lf 1777863) (lf 16577781927)) (node (node (lf 1008911880453079196) (lf 3490139) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35737953443865) (lf 1513271052884099148) (lf 130307900350637))) (node (node (node (lf 1543675923) (lf 8389615707) (lf 1543675923) (lf 1543675923)) (node (lf 11879653541) (lf 116559507521576) (lf 11879653541) (lf 11879653541)) (lf 106115557138605) (lf 12765696389844703002698)) (node (node (lf 963870386017198226) (lf 3178773) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819226791) (lf 125358687682646) (lf 12819226791) (lf 12819226791)) (lf 5033746499) (lf 15101321377)) (node (node (lf 1319069) (lf 3391803) (lf 1319069) (lf 1319069)) (lf 103916265447589) (lf 129206509461699) (lf 16711983273)) (node (node (lf 15235080355) (lf 3359079) (lf 15235080355) (lf 15235080355)) (lf 136902151184565) (lf 6107586579) (lf 62129856929871))) (node (node (node (lf 29138736029715) (lf 140754468831420) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167038635) (lf 136351522422836) (lf 129205167038635) (lf 129205167038635)) (lf 35738356211759) (lf 14698586269)) (node (node (lf 119307280507029) (lf 3178785) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751783085) (lf 138553498501216) (lf 106114751783085) (lf 106114751783085)) (lf 1459212463857246274) (lf 15504023779)) (node (node (lf 10805829787) (lf 3178821) (lf 10805829787) (lf 10805829787)) (lf 11437260579116744491030) (lf 15906480331) (lf 131407411962059)) (node (node (lf 99517145063587) (lf 3342703) (lf 99517145063587) (lf 99517145063587)) (lf 67624059232299) (lf 48934106587207) (lf 1080995317645164718))) (node (node (node (lf 117108525703317) (lf 3162371) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315234853) (lf 116560715481146) (lf 7315234853) (lf 7315234853)) (lf 864796144299327646) (lf 1826911)) (node (node (lf 50029725442067) (lf 3375401) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187603) (lf 136355548954736) (lf 3557187603) (lf 3557187603)) (lf 56630687883331) (lf 1603336999258325028)) (node (node (lf 53330676293663) (lf 3244369) (lf 53330676293663) (lf 53330676293663)) (lf 35737953558581) (lf 7449862223) (lf 68727060930661)) (node (node (lf 56628003282983) (lf 3449251) (lf 56628003282983) (lf 56628003282983)) (lf 846779546229620890) (lf 9076798002144061472918) (lf 9445818464107209818288))))) (node (node (node (node (node (lf 141841429446674) (lf 811059) (lf 141841429446674) (lf 141841429446674)) (node (lf 10846928735012546469922) (lf 3187075) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738222026781) (lf 48934106603545)) (node (node (lf 954862087519248530) (lf 3260675) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992683) (lf 126456320278586) (lf 12684992683) (lf 12684992683)) (lf 35738356260913) (lf 53332690001951)) (node (node (lf 10404224882845128286226) (lf 3522857) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 2064508) (lf 3959840787) (lf 3959840787)) (lf 14430036163) (lf 15906676933)) (node (node (lf 10625612834976808796184) (lf 3473749) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35737953558553) (lf 14966972619) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 25233924152) (lf 1679533) (lf 1679533)) (node (lf 22542605918217) (lf 117657945423896) (lf 22542605918217) (lf 22542605918217)) (lf 95509714816837451367415836) (lf 14564384921)) (node (node (lf 100615582834835) (lf 3260685) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 119860995244116) (lf 4228243495) (lf 4228243495)) (lf 7121298999747529801888) (lf 1008928926440472734)) (node (node (lf 1946378261) (lf 3424565) (lf 1946378261) (lf 1946378261)) (lf 29140480991253) (lf 972891882010476680) (lf 15504023721)) (node (node (lf 2885984291) (lf 3375457) (lf 2885984291) (lf 2885984291)) (lf 101717107974313) (lf 132506252353741) (lf 139104396091565))) (node (node (node (lf 3422740499) (lf 13946297033705294348346) (lf 3422740499) (lf 3422740499)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (lf 139100905971885) (lf 14967070923)) (node (node (lf 13745439023113) (lf 3162391) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416622121) (lf 1753174) (lf 35737416622121) (lf 35737416622121)) (lf 13624713411) (lf 9445746397715736690848)) (node (node (lf 2214846491) (lf 3309885) (lf 2214846491) (lf 2214846491)) (lf 828761849185206420) (lf 1053962173398221003) (lf 2039977)) (node (node (lf 29139809902627) (lf 3391851) (lf 29139809902627) (lf 29139809902627)) (lf 136902151184553) (lf 48933972254741) (lf 61030076833839))) (node (node (node (lf 46731190542357) (lf 141304224686273) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654370) (lf 116560447045686) (lf 837765199746654370) (lf 837765199746654370)) (lf 11732417495893935505438) (lf 15101239453)) (node (node (lf 101715631349909) (lf 3359011) (lf 101715631349909) (lf 101715631349909)) (node (lf 106114751766697) (lf 136354743648356) (lf 106114751766697) (lf 106114751766697)) (lf 117111747289283) (lf 15504007363)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (lf 105015642841239) (lf 1941709) (lf 1071986469458493610)) (node (node (lf 125905692598437) (lf 3482023) (lf 125905692598437) (lf 125905692598437)) (lf 94905178115550791936065562) (lf 103366625961301253300994070) (lf 1657386792662171728)))) (node (node (node (node (lf 13020446866) (lf 2023603) (lf 13020446866) (lf 13020446866)) (node (lf 100617059377319) (lf 3375485) (lf 100617059377319) (lf 100617059377319)) (lf 68723570860085) (lf 66526963769429)) (node (node (lf 47830433718291) (lf 3416479) (lf 47830433718291) (lf 47830433718291)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 11806208975238779568160) (lf 12913153249393488019486)) (node (node (lf 102814874558611) (lf 3260715) (lf 102814874558611) (lf 102814874558611)) (lf 12148170915) (lf 118211393151171) (lf 1892455)) (node (node (lf 123705863954585) (lf 3408215) (lf 123705863954585) (lf 123705863954585)) (lf 66524279136281) (lf 16040845519) (lf 110016824868412175078228012))) (node (node (node (lf 647215) (lf 17249018103) (lf 647215) (lf 647215)) (node (lf 10920724719606218145828) (lf 136349643374616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 106115557187741) (lf 14564368537)) (node (node (lf 118209782161559) (lf 3211535) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702699) (lf 128657088397396) (lf 11879702699) (lf 11879702699)) (lf 9445602264933327044768) (lf 53332287299617)) (node (node (lf 10478020867438799962132) (lf 3359031) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11363464596172608782356) (lf 58829979607107) (lf 2040039)) (node (node (lf 6644129827) (lf 3514795) (lf 6644129827) (lf 6644129827)) (lf 106115288719513) (lf 6107603027) (lf 9298240007368016167084))) (node (node (node (lf 10134659219) (lf 1711436586065690684) (lf 10134659219) (lf 10134659219)) (node (lf 10994736874783114616866) (lf 102266661453876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9298023808194401697948) (lf 122060489179290)) (node (node (lf 84628054252200188107210772) (lf 3490073) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 62125695672361) (lf 138553095848026) (lf 62125695672361) (lf 62125695672361)) (lf 15235375299) (lf 6778806339)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (lf 31339772796967) (lf 7315497035) (lf 109412288176133265261609002)) (node (node (lf 29140078370853) (lf 3195245) (lf 29140078370853) (lf 29140078370853)) (lf 9150449853405433495704) (lf 1531270608053633044) (lf 132507192090831))) (node (node (node (lf 10182981046451145187346) (lf 141303956119745) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 106115691405487) (lf 16980287645)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1080961229026328744) (lf 136354877866086) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 15369609413) (lf 8634112179769926238370)) (node (node (lf 14966841503) (lf 3162443) (lf 14966841503) (lf 14966841503)) (lf 7010591510958326464662) (lf 6376005711) (lf 62129722712165)) (node (node (lf 1026915284316102818) (lf 3473779) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 105015911276715) (lf 12617996332616565440534) (lf 1657386792661942320)))) (node (node (node (node (lf 11342651529) (lf 16712130775) (lf 11342651529) (lf 11342651529)) (node (lf 127005875364007) (lf 3473789) (lf 127005875364007) (lf 127005875364007)) (lf 35738221977629) (lf 123709622509781)) (node (node (lf 30238650327059) (lf 3547567) (lf 30238650327059) (lf 30238650327059)) (node (lf 8707709976289488486564) (lf 123158187999296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 106115691421881) (lf 123710025195679)) (node (node (lf 120409073901723) (lf 3457327) (lf 120409073901723) (lf 120409073901723)) (lf 12282388627) (lf 1035945575865442498) (lf 1612345298024710182)) (node (node (lf 123708011454617) (lf 3359067) (lf 123708011454617) (lf 123708011454617)) (lf 31339638497305) (lf 62128917192783) (lf 132507057873069))) (node (node (node (lf 1695919) (lf 141303956054201) (lf 1695919) (lf 1695919)) (node (lf 97318121824421) (lf 100066832859176) (lf 97318121824421) (lf 97318121824421)) (lf 139100906021045) (lf 136904298930329)) (node (node (lf 118209782210711) (lf 3326223) (lf 118209782210711) (lf 118209782210711)) (node (lf 11745452199) (lf 1736788) (lf 11745452199) (lf 11745452199)) (lf 5033730115) (lf 12986944728738332016672)) (node (node (lf 1286299) (lf 3506487) (lf 1286299) (lf 1286299)) (lf 101716973740181) (lf 129206375243971) (lf 1974501)) (node (node (lf 15235063971) (lf 3457381) (lf 15235063971) (lf 15235063971)) (lf 136901614297241) (lf 5839151171) (lf 9298240007367613317292))) (node (node (node (lf 12013723795) (lf 17249050861) (lf 12013723795) (lf 12013723795)) (node (lf 129204361732267) (lf 125356405981236) (lf 129204361732267) (lf 129204361732267)) (lf 35738356244535) (lf 15101288605)) (node (node (lf 88520954929301) (lf 3440925) (lf 88520954929301) (lf 88520954929301)) (node (lf 11216124826914795126824) (lf 128657893703776) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 55530505150531) (lf 6913024035)) (node (node (lf 6375596055) (lf 3473729) (lf 6375596055) (lf 6375596055)) (lf 11437260579666835947542) (lf 14027432139) (lf 109412288176132714901618730)) (node (node (lf 10773132750418941878306) (lf 3211631) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 67624193466427) (lf 14295802005) (lf 1080995317913796814))) (node (node (node (lf 117108525670547) (lf 1157563659344150720) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094042157) (lf 138550679928886) (lf 4094042157) (lf 4094042157)) (lf 105015911309487) (lf 1135030266031079580)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (node (lf 3691421747) (lf 136355146301546) (lf 3691421747) (lf 3691421747)) (lf 1630279) (lf 59930162274341)) (node (node (lf 53328528793629) (lf 3342667) (lf 53328528793629) (lf 53328528793629)) (lf 9076653869361651826838) (lf 7449731147) (lf 68726792478821)) (node (node (lf 25841275035683) (lf 3375481) (lf 25841275035683) (lf 25841275035683)) (lf 855787295844221098) (lf 999917878962077846) (lf 17248952557)))) (node (node (node (node (lf 630829) (lf 16577650871) (lf 630829) (lf 630829)) (node (lf 1035927981531660455) (lf 92369177608216) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 68723570810925) (lf 15101272279)) (node (node (lf 10256632915856673923090) (lf 3227913) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228259887) (lf 136352327729216) (lf 4228259887) (lf 4228259887)) (lf 141300197744825) (lf 122610245099679)) (node (node (lf 981886983952629915) (lf 3309873) (lf 981886983952629915) (lf 981886983952629915)) (lf 33538930286643) (lf 1630345) (lf 9076870067985174806694)) (node (node (lf 1008911880453079192) (lf 3162463) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 66524816023593) (lf 14027448525) (lf 139104127639757))) (node (node (node (lf 1812111379) (lf 8389615675) (lf 1812111379) (lf 1812111379)) (node (lf 12416524453) (lf 123156577386536) (lf 12416524453) (lf 12416524453)) (lf 106115557138589) (lf 12765570287405265141786)) (node (node (lf 963870386419859607) (lf 3195157) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16040452263) (lf 128657222615126) (lf 16040452263) (lf 16040452263)) (lf 5570617411) (lf 123710025179297)) (node (node (lf 12684861589) (lf 3440955) (lf 12684861589) (lf 12684861589)) (lf 103916265447573) (lf 129207314800843) (lf 1876137)) (node (node (lf 12013887651) (lf 3408231) (lf 12013887651) (lf 12013887651)) (lf 101716973658265) (lf 1744981) (lf 62129856929839))) (node (node (node (lf 46730922074131) (lf 141304224751857) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816082649251) (lf 138550545711156) (lf 102816082649251) (lf 102816082649251)) (lf 35738356211743) (lf 16980336845)) (node (node (lf 101715631349911) (lf 3211553) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 1835104) (lf 132503030849709) (lf 132503030849709)) (lf 1459221259950268482) (lf 15772459235)) (node (node (lf 10805829783) (lf 3227973) (lf 10805829783) (lf 10805829783)) (lf 105015777091735) (lf 1712333) (lf 131407411765419)) (node (node (lf 99517413499043) (lf 3375473) (lf 99517413499043) (lf 99517413499043)) (lf 34638576050203) (lf 48934106488855) (lf 1974385))) (node (node (node (lf 117110136316053) (lf 3187075) (lf 117110136316053) (lf 117110136316053)) (node (lf 7315365933) (lf 117660227125306) (lf 7315365933) (lf 7315365933)) (lf 864796144299262110) (lf 53332690034775)) (node (node (lf 50031738724379) (lf 3408169) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873587) (lf 138554572243056) (lf 3959873587) (lf 3959873587)) (lf 56630687948871) (lf 1603340847750348836)) (node (node (lf 35736342732825) (lf 3342673) (lf 35736342732825) (lf 35736342732825)) (lf 31339772813353) (lf 14027448523) (lf 62129722662989)) (node (node (lf 56628540153895) (lf 3473785) (lf 56628540153895) (lf 56628540153895)) (lf 855786745484361882) (lf 1108007568553853078) (lf 1007715))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30b60e98b90925f30b44974cd789a6149a66ac6291869334e3b686f897472e8c0184cd18c1e2092667c611199b06143594ccb80d20cc2664c1ff0e292f5e0ff880b0e2a2f5c4f5493393fa24ca663c9fd1381226640589e91132248c4d883310b8e1bf2662c0af19870ebc0794cc18c2601a465fcc71105532f605780f2997726544d789368ddf002400586ee9973263c50989ea996f0e84603c185105227ee3598c0713f532d62008850996707fc1698232980b20646024cb1985627da657c0950bd1263604a8899131a17a2656c2d30fd132ae2d685c899531ee43894ca78b5a172a61ecc3d0df532965b886fa9643202c590882a9947085438f4ca18a8a193a4acc6ef1025225e44b8958993f30444294c9d85fe0d5a591cb231369326e1d5830b068532661d284b0992f0d54112848c992b16dc43f4227844e0342649c0951923115c1ab4c8f83fe1c5a646c5b10b662d02645c6cd0ef2136c37c4c8990761ddc4274c878d9a32163b786f89103282c4404c83830622be4578030990302542f54c7f84f609d424a475785ee0d5a2a7c7570e9e153c2984c7d82fa117c2494c7b80ca0cba63cc39505f2100c19648a191420082592cb2513f531de2d68c7580d2172a639c39b10512ef617e887e968f2ef437c487f90fe2d1a638ca0118df22542e54891912227ec4144c6d909a223e4478a1098d710644284c6980d20cba633c6f918cb2c944da4c63848e092c320863d01fe0414630c52f0a562d0262fcbb30df525be503896e889f131c2ac84f4889b113c011844c86c706cc1b1834698bb219c62e866d0889317642e866f0f49316e20084b09787015c05c4445888a2f0a62cc3ad06e1315e3348bdf10ba19ac5e14c558ab6150a3dac567005219ac3da4c53816e00e2628c56309e9313e6248c4d8f562d52625cc490f4e2d52624c85d08862d52623cac70c362ada622c15f02d612b25aac66116a9310e1e2819701e5310631a86c6985f11041a24925985e249260fc61d0bf524b64968c1f104d30fe1ca8828987b2dc4412488f911e30ee4fc882498732fdc41245fd8d32142c2fe4c37976a27e261ac3c3107130ce5da85d0986322644c685e4985f284c47f4c2d943a26c24c8c9fd132130ae50e898c98530a441a34c27972a26c2612c8b313b2252a611c6df102530864638a0711b92f461dc8bd0983f225c501499f940e267a60ec2e1094d306e186842b068530661dc82ed094d22de4d2888d8062223445b4c178b6a19fc3204c158232193a4c1c983142626a25fdc2f70661241e44b8906920327f448047a58f4a2fea609cb23124d30465918984981f1b2c3894c0d8d961c5a5f4c46d17d1302e4d988fe98130af401c4c07912226aa602c3ab1071300e5ff8952928325042124c01877a20e25ffca1312492ff634985f89367284c4d94bfb8f4e00a2467c9af119d2fe64978a1d12a12fde44889fa91a3281c4684bf593f627f44aa4bf3862610c41fc4bf18efa2e425f7c441074a12aa5f6c2ed095d2fae21b83f897d30c4c1b94be793fe270c38a4be590320c2c1d583729207102442848939126240a5f1c80b124628744f44be18d3a14fc3274bdf8f5600a25eec85117b727e45ecca1314212f5e44789be97ab0c2c1d2837297332e641184bd38d3e17fa5e8c2ed09612f3e5e4832c979b15043274bcb912e24b25e3cbc713052f264928bc7911e2f164fc88289787110c0144bc193f2284c4928330912b22544c44bbf90c620e25dec5cd136f26dc4f3898697770cc45dcc989176f26bc4954bb59426260a5d9cb5f12512ec63898baf972a27da5d6cb7110552eae4fd89fd13c523ee4fa88fa9277226449d4ba98a1a2e6a5cccb9912052e9e3cc885c974b13fc2f2857d0e252e8e458896993ea25a25d0c6d310152e7e2da8689173b13fc2f24b9b8c3217ea5ccc89313fe20aa5b7cb6f1249243e46a89d9121d2e5e17c840f06592e5650e89bc9727158c0144b918d961bea5c7c349171b10fc5c5c43d00512e2630d85f8970f0a6c1264b8592de281c4ae4b838b1a2de25c0c2650ed52dfe366876f0e9d2df640a881296f71b343bb874c938b28744e24b79858200e25bbc6cd0ead2dd61be87ff05a607fc0e98715045e26f450e88fc96e709541fd4b7193662dbe50989f896db027404d8b6896d724d44e1c9e713852da6101820516532ca40034b6780b6172a5b2c05b06612d8e23883f896c327fc37c8b5f912626da5aec09506ad2d6e0ff835496af2d5c4c64b598dca204a5abc89913012cfe00381d5167d2d5632f802896a710ec21c802896a30c645a7c31b001d15763b2876b052a15740144b4d857a070a5a5c1f5038a070a457c8af11470084441c88311452d263dd8714968f21f40034b458dd615043b44b4380c601ac5a0c007167f008443e8a0711412cf61aa8b3b93ee2ce650e892e966f22b45038978966b1e843cf802896670c3421583f896631df420c884e965f14342fa4b2d8a0a2cae29d84d0965300c44408a0b115d2c9e4578030964b2134591c89114292c864f48a1d13ed2c7e26484c70ec52c761d980f2963702bc2fd4b1980fe176258bc38910512c561ca8a6496272994588c39f146d2c3e5868a65072a2932586c38307122942585cabd0c122b4a584cb0916162a943048aa89617183c3028aba96132acc561860315b5) (ReplayFast.packedGroup 6 0xc3c40981b7068536d61a2834b061e07ba69cc7710efa2b8a515cad30c2a28aa536ca6d13fa2932509ca13157618345144c578dd62fce376800e972f05042ec49f58cb227d2540c0b506e5287641e883f1501284e3048615144d27ce004831113e5283641f8cf5109a1df452b4a0b95b62b0c3058a2e9413103c41f877d13fa304c4274a078d9607fc502c95b0e2e17862f08358939f06d44e749fd83a62e5a4fac6470cba279c01449f380f227c61a38345052207ba4f7c2f90722074c19649ed88ae0e1424649e98a8213424f3c76305121daa4ecc185073a12524e7c28503d926be17f8457070a07fc1aa89a397f212324cec1d11721266617b8db4932f21a462b494f88da2fca010c94f0041001e4a78006918b253c4624031934600c2444c9a3111125ae4d1896a91cb268c47248a793b2229a445c9d91115221e4ec888692eb27644ba488593ea2212479c9f511e5232e4fa88ca918327d4460489f93ea227a423ca0b108d265650589ce92e3282c4b8490b9416242a478ca0b11e122fe50588be91db281c4764909940e242247bca0711ed231e50388c691cf27f4473495b942634e245dca1311750136509804c927b284c4cc4921942624f246dca1d11b522d650e88b4922f28744cb48b992b622e2455c95b1155056e4d7815a825f26bc0974915935e2672489c9af13290ab64f382ac8503279c14041b193ce06c2423ca09108d23b6502884691d72834423480b93e6202a474c9f11015239e4f6880a91b727a440548d993de202a184c92106110ab648b82ac91af2454156428192260a020d8c8eb036122ee47481b0917323b40d848b591ce06c20adc8db02b504be46c812e9167235c097404d91720132455c8bb009900c645a8030914f22cc018402191560082452c8a50041222e4538020800f222c00348899112001a443c887000d2216442800697031bb45c04c639086318a6ddc39b1981312e4338c4a9a871b2c6a14363862a0d8a6d9c81d1b652e2640e8b889a7f0ebc69f4beb861a2faa68dc81d1a3530fe3048c3e96f720ec5bd41f3850a07ca23dc81708f536e64318d7c9b6f0ef460d4d6f877235ba5d4c81b17512e1e1388b869a671564699487d800e076443e8a0711dd36d6403830103ae1bea6d9c313171136c60c28393091d36be0a1867b004e114a6d6c01701e536ae29f87689b53167c2934ba18a2a1c7a4f5ca1313d62e826d3c79310b9369629f86e50fa61d8a6d1c53f0b21272e4f389ca942328444144da1802e03d2493c9fd124d367e40d8812938f284c4e34d9d89ca1342508ca1113f1366e0b483f89b3316d455247958f2a1e5c0144d9784ba0fda456c8ad0061365614482689b2710844284d9185560aa41aa406580ca10841974d8f96a2044c1fc48a98042268c4544d8d900a1be26c5cbf7104d044e089800e9b131dc44274d5f9abe1f9a6c3c4bf0e2536163658aaa984b309401848819102001a4b0c9a312c1220e16a80211106246a6c1c02109ba22944afc9f512bd360613183f69aff10041fb4d7d886221720f9c1b503e503ae00b80ea837706ec0dc83f69af720f44264a11942628444274d79850a0fda6bbc2030dae1c526bac7c10f8600c461284669ae7167459bcb37006135c613283f69adf07a460d4d138636344a6b6c5070be935ae0ae8131033535a62698d678b26149a675c77d1ac126f667589bc9acb14f42684d638b6a2a9a6b0c7e91abf213c6aecbd913c1356e1ff83f7026a15723d7c031115a226a3d6c7ad004e1eba6acc83b16fd355e16a8031115a24626aac91912cb281c4b24b8984220dc24e0c9fd13821c5223ec02500461ec223dc16b02de2e221bbc47d006611ea1b7c377101e0dba6a9ca151356214409586b2970711e45c14bcf90062f3a6a8cb6f0659353e337866d00513536334866b0051352e34286b71a9315b42f2444b804a009c2254d4782de11fa6a2c6031955350e4138baf0e2d35061a38343027e021269fc47501560dca69ec3851a770bfc22b83549a7327ac4054d3785f20bdc5314d3583a634d46164aed8d961b3457648ad940e22b269acbb3065934ce26385449973202c65c85e493ab281c4ea4d318062027c45989d9119934be17c832c936f17244db86fc9a5b20ec3bb884c9a5707d438b4d2985a61fc2693c84d182217224c2c9fd130934963ff884c9a470c4c40949b593fa26d2690c7610c9d343630c8d0c9a3f01e41a2493992b624e268ec1e90485346e36e8d198616204a68bc3c5094d34564df877d1a13284c6844d1380aa0fe2688c4550925343e0c286b89a1b206c5974d0b8bca1c4c4c9c9c31325255e4f289569a13284442649e593ce2792683c825186e17225dbc311102526264c48bb7065d34163b78d038d9a1bea680c35716da0d52458c8b100612ec65d88824935b26bc4d64cff90761dc44264cfd801604646504cfb97b621521fac541168a0fd43274cf98efa1be267bc185195e33c667886b299eb20fc2078850920720fc4814cf390022142678cc2b134d33be0ff8358964b209c3be8b24991f1b2c6474ced972a283a675ca1d13bd33a618683f899cf2c944134ce5876e03ca671c7bb0da61c4a670c2f70659337e18983f699bb1db442e4ca989ee32a266cc05b19b1336e03c8348983f02bc60f4cb78c2a32da1e5c3cb00fe0f3a66cc4d30bb1)) (q (ReplayFast.packedGroup 6 0x16cc43f4e57815e03ba63ac61118e9387e70f8ade9cab16f44424e4d927a336440286409c971e3401089d29637207c58d4e3983a6336270fce39050238245688a61160e292c5758e4b160a186c40b88391c9a387c4f7840317fe254c7278e5385a639463a08b009c9f27644f68a33076e29e2726c61b102e20e41bd82f903a61b3466c89bf13c21d043978b0115e61dbc3dd8cad0e2a2a8c0ff83b114f133664d98bff0dfa33641984e4b85f22bac52581d30b7e0e6441389f913662ffc4f7832d1c3e103420586cd1c861bec37e87791b0539264af84dc9c8f1874722c0af0bf1390e36c8e418b76256a71fc1870d7106c64e182f90da6256c2de85bb1c7a1c543e388b1110a092c0e381b09c7b07f40fd8b289c731cec1408b0514962c1c530839905f2209c4fc8bff09e2186471c85d91546016c201832e9c7722b44ae4e398cda353c22287ab10b938de169848c9c6b02bc1b94e33881638c60e7832c9c5725944ae4c5598aa353a70aca791c2a2a8a62ac7ab0dbe217414882870e1a1d943b484eb0b12315270bc96f11410a061408e2b0de237dc704873b16122c1456f8a4b158e2adc70b8a60986330c44fb48cd910e2332715c2810e7638aa717c4f100b61762716c2d307221232715c281160e298470482f9160a2b7c5258ac715a20e6430485b5105227e45ff895b0d9238ac63c81c51c522bec3cc84f10e1938ae2da82f914960e6456f8609105227e44ad8e1f1c531b4c713c72515e5388e2cb86b085030a04575498b903220e2140c3d313160a045838ac714c238247118ad105f216d446d89f7160a292c712c399104d388e56f86cd160a292c70f89ef16de30fa140cdf7158e0a045684e2180de0cce44388c285030a04583833314c132e640c8e1a866718042da8adf0c16292c17c8e0906662a8c4f7892311b61b2c631c72f15e50cce51984850666384470f82c711b2205453c89c30e822bcc0ff8b4916010b1e40c883907620edc51142819c122b7c1408b0714c216d417c82c711b623a446c8cb9134e248c48989150bd2292c0e989ef1c3e353c31e86b30c82318c137852d097a14ac0a480ff020a228c4528885164e07dc0d842c794961b3436886cf05f2115470f89ef0722100c4918bff1276254c1f183e1091a041416382cd110a24341274e1d903218c470dc3b710710cce3668e1b1c220cca140c28114c124fe0828b408503292c7048281160e0be42da8e1d11b623a44ad88e71972269c4918913122a24c449f86b10d6627bc2f486410c7a15b42a5817302922a8c07f8105097a387c63183e10802102c25584ad11420dec1d882c5115a21fc53c8d9103ee235a70ec5b50d921b343378e1f15f6353c4f78b351246217448b82870c7a14a43b44e118c62384270dc8151c390cce70c8a2c85030be42da8e091c36236c474895b11b2269c4918913122a27bc2f48aa313de074c17c85b50c8218f435983d5066634bc062837b06fe0a0270dcb070d9a386c5ff89ef1c3f2bec70c8aa29c3b38645764e1b8d9a1b4436785b51c12263c4d485e50bd20554358856d15f6386455189ef08b2248c5938917110201143204e198cde19b459a844510b9385e1cc82f90b5a20a44fc89f714022ed44ad8c2b135a179470286b09c2b100c4d7c2d3135d384e26f800712c53816260856d0b96172403185511c0938461e488389843245c4e28c630e9d262e4c58a908bcf2214469428181fe040c4c789a90d621acc0b9854b0ad6061c61088dd11be179c25584af12de22b445184bd08020b1429982490ef60a024c5ce0913162982707c6cb0da2381a704c84515a1262e55b898b15d5381626f895d12ca21fc36b850293172b44525898b158e180c56f498b9bee2b1c4c58ade9bfb156c2b184d0931716bc17c8e09131e26a42f285e90d621acc2b6814913160dfc1c88397184219044cd89851c0a239a610c14901fe04140c38c21013d262e2b681d30b5e383c36786d11c0a26044c589171796190431e8d2f01fe04142a58dfc9c0b1b4436786cb194e018c7024e0f83a616bc17c88e711d2202c4cd88951796190431e8ca713de34bc07f854b00d2102c706c1871c17222c4714e098b5e0be45da8bff127a256c2e48ca713de190431e86cb0d9e1b4436684db00d601a403181031c0e179461589a70d621acc2b58975830e14cc4ba88e29c0f15cc702c503000e25b2701c2f9176a2ffc4ad83311a5e1b3c368806b00c6102c43f88a11c03136c2e44dff910a25ca6fec40b168137ee2da85e8946b37ec1cf8395146937ee51d839914a137e66fc838d073229326fcca35070628da4f7c40313dd37de56f8ac70cfe2b426fac2ff06a937ce12b87669be309946ad4def8b32165c4574ded810210fc1a245ed812a17b26f5cdeb146e0e8c5104deb871e0e3450f4de982c6066a6f3c2bb057e070a6f2c2650f2a1d926f1c7950ec5378601b85871bbf1dac4f382669bbb162c2c384d09bb705b405f4dd39ba6376657d877715d5375e57d8b0115e637563dd874c9ba72bec5758dd18d9a1be269ccd3915ea1ddc5724c8f95d6292c5798c8f14f1373e2c787dd1b9b00cc3534dcb8dda1a8e18788128d431a8c01a86a09b931fcc3fb87629b8f20fc5484dc58dd6204a6e1c16d0175370640088030bd232ec1ac4dbf89da149a509c4e30a4d282e5098a0a9b7b) (q (ReplayFast.packedGroup 6 0x25d62e486b30d6215444ba4d2b9a5637da75ac13d01e93ace057881f06e5385e70b8532835f06bc5258ab71d6638761bf8399072e29e45828e1d14653ace0d78a4b05f204942078ead160a33d450a8927065e27f4575805b156e18b47554eb182b21a145934eaf8d961bf2756cab705f2103c4968aeb19ea28544938bf7065e20a402d86011d5713c42ec4e478c2a31ca719ca19135a1aca702c03d0b7217a24c5c3b11315352e40f8e46979334bc71981c7168123962dc80450bd1232e46a810888d32f2473141af8c760be4092840f07a6371c56f8a4b19ea28545078a19130a264449d89ad1d520dfc1cc8391072e2c145518a331c3e2b1c30185ad1a8a329c75088e7097601ac23483e307c206bc44288d302121a1c0a386b288d3180c234815902961aca234c603194e01ac6a284bb1d4216b417c8469054a0f9c08488d311a2232c44288dd013e1b440c385eb1c0a1ae2234c469129a239401881871a953aa667a8a1517ee249c73f89fd1cca2c12753c8d11141391640c86291c893a862d980630b953a7e4e188d89d3b15ec2f24125824a298274dc06701a93136626885c9d0f183c4568b270e5232fc2e484db09b222840308880824b049456f4e6982ae0d5a092c125160d386e63a87298b6216cc44044d5915a22c444284d511410a06239803883f323fc11741259cd20be414081251002210c5258afb03f228cc1cb80690e5224ac44a8c748e530cbc198840103a62e9c57541f990862bec52588010ffe07e45828c0315460e446018aa301861cbc579873b15d6074c4f7892912562d7c44988950dfa2d5426d84d904de38542e58603158e34ac74f87289c2b01ac03188a1114a21fc62fc89f03f608c600982309807198459a8c4883f3210c57d8a4b10020e64307882913f22ffc0fc8aa313de31e457581c50f321b7c38684f989a6341a0fcca4b0732183c41489f917fe38cc7398a01135a27fc44989b313ee030c42187ff05f2313c57581d3125a1bec37e833108020f7426d84d900c6228401088a510fe274c44f88b50f1a004c0fc823514f20b143f283af0d7205cc258412585f2292c27c8b05024a0e441cb8aa31d0e28ca092ca4b09f22c1417c8e1b024a28cc0348c5f1546100c6014c5f98be3a9475041259c36292c27c8b0505f218ec7438aa308061ca45638e9d14f2049470a89ef15d5385653c87350e462c044d78af2824b180c20182f9124624ac5ff8b39127622544a9835706aa0f8c73b848f091a026c0fc8125059a3a6c084472988060be440b8e150c5234ac575883914f227bc4918bff1672254c1aa8e4f03fe1ca2743ce1f1d0e3a962d68ac69c37292c27c8b0505f2386c3018611158e28cc62f8d2b1d472a8c74fc45714f1386e52584f9160a0be470d8ac70b5a3a7c51980691d422a8c20189889d43313c3308c4915d62cd40e98afb06621b345f14e9f949613e45828e1b158e16b417c8e871546115c53c8e9d90320edc31c8838931326246534e879496313c3308c4915d61db459a81d315f61b34729c8db13621bea70dc2f918be2a8c201845714f234ac5198069065e2ffc4a98e5313b134ae40b86291c35317e62786611c3e31245758a330eda2cd40e9806915f60cc43668c5e919b2d7c37d44f985f218ec1cc860f105227e45018bb517fe248470188971ce638cc5758c4f1546100c63c832f038e018c74d84f91cee04241f144f98732183c41489f917fe0be47018aeb189e2a8c201832f00d2018c63c81c71c6639cc4fb8c2b08ae116422d8d2b1d0e2b1c34285ad0bd2179404f84f911993a6e46988d5110a13544454d2b8732183c41489f917fe0be47018aeb189e2a8c201832f00d228cc4ff89c308aa115c53c80af103e3a443138af30bf613dc2838e9910260de43648d2a9d330c5418b800e9d2f189c2fc4e95903a02bc7484e938d3a00e2748c6270a1a17ea747c51500713a3615082a9045d3a1e307882913f22ed47434e8b8976256a744c8ad1142136c2e84e87915a22c445084d51d0a2212701cbff1366183c17c81d31cc2380a742c5b300c632fa26ac5b109aa172264bc9f714062ce444b8c969d07207c7224e8189a61c3273fc60f1051243e084890f049d387e1e488171c3d39f63f487e7059237ba601c0691b62300c1974e7b8dda096c3b24e798b5a17a273bc4031ceb05f42474e7385f21034738c06b065d39be36f879d0e1939b63bf85990fcd24b60e9892d1a5d39ae0e986fe9cd30a045838e678cb62ada72dcb3510b90a06530828115bd387e314883885030be470f82811c12292c5838ab715a216bc72d8b050732183c41489f913fe28045da8bff127a256c4f289ad18ea172c2e48e630d9201ac03184bb1cce1a043418e6915d639ac63c8d2f08022e9c57d86db110e21fc47188a1030e154435c4e6b89a607140e3870d10fe22143b687990f4622844588afb160215443df87e69cd3074c7014e67897618f4358854d0ad622844b7887f0db614ca72dcab70b5e292c72d8e658e762baa70ac8170c5220e43918735076e0f245798e151601396e40b82f903a6396c519862910720dec1db83c914f22a8c22b89ef0806248c5ff88db12a61b2c246872995e60b4c3948b009cc70e64719c2f91c65398619888050b8a1bf272fc317102539760e381cf1919396e1cb8bbb80d22eec63a4e598b62) (ReplayFast.packedGroup 6 0x110c6a64e3f9136004a714c59b1c3b00844bf4e1589b61dfc7354e03880638da597c61f165d028e0518a609a5721b4609c9d9114227b63c1884c93b3104c4284953862a3afa496c4a306dd21b62088785109d1abe13e884e88d30e740c28492836311d414041258dae07ec38a40a3824a0f4c52580a31b8e103c0d88b050d5e0e44551886d160211a4575877d109e28544da8c2d18c51f9674c88128d5f292c2348aeb182627f2234ca4b1a5606c656f83991da23ab2051ca4b15be049458380a310c6217c5518b0108060e4416981b10e762bac0e989ef12522ffc4f2889312a608d411789ed13b21254727848d00220a9c53c8a3302e6060c3568ed70fe22b1c3bf878111463ac20d8ca4b10c62a8c42f8b0105a60e44201873b15d6074c4f7892912462ffc4f288931856254c11a822f13da276424a8e4f091a00440fa8a79146605cc0c184551dae0dbc563808b03621abc3f880130efe1e040fbc89f114906c673c85e9156e16d477340a3960e292c56f82f9024a2c141cc80a3156e389430789f913fe27dc50084691c7e26cc5ff8893135a06c457581d3125a380c4f7833107ba1ffc551806900c61bec37e88670aaa136458088a51116227c44288e3002622d411a81f70fca38741ebc6b1029a1ae20d8c737160e028c0d8867d0de22b7c5258b051c4a28044d689f7167227fc4e1889313ca27e44e38bff176a2adc3078e3f08d20e6417c812510f62c0424288571c2a20044218e091b76172457d8b551466134c36f8e6f038a273c5e7876507ae1ee476588a913a21e3c73e868702ae2b1c1ab8ebb14f138563078a4b16020e64740874b1cba38547144e5d8c1e0e641988e63197e17442aa8e5c9d031bc45258afb0dbe3a0470a88db0b9212ec269870d139e1d943dc8ecb1dbf22944af84de9d9716642aa87e69c2b01a4519867d100a16b42d785b1158e3b2c77185991c2a3b7a771cac7146619f435c814d030e23744cf86910af215f43898edf95e6206c3138b2e9d97071c72e8e590b3223747654e81866217440e28e809c5338a446d4ecb8d7205340c34e63866217442e588051cba15343928dd68363049439b81b0992f16bc2e441b195be292c5828ab71c4a27dc4fc8bb517fe28044d681b11672183c71f846907320be443d8b01192e12145198e0b0d661ac40b985990c4e222c471818702960d5c53c83af015e03bc02d83311cba172a717c6d911b536c636c8884992f21ec2428b0115be292c5828ab71c4a27dc4fc8bff140226b40d88c2b0c1e38fc2348ac70983382c73c41b18c1e38fc1cc82f900d23b7c19884031546219c5808ecb1b75028e5258b0507322c1c17c81250362219c5518403104e27e45008a0317fe233c44b8c79098219f40518a33187e352c53c8457192d028e551840305f2292c5828399065e31e40e38adf018618540c28db113b201741e8845508ae116c1168a7901a6022c61f85db103e028c1b988c91d3212cc4404c3f8cb637da260cadf14962c141cc8b07024a06c44338aa3104e27e45ff85bf196e28cc32d8c3f1c122b442608ac6987f18745258b0507322a8c201892d15d60be4717832e8983100c1cc82f90c1230fc2da89f913ee236c5ff893d185631e41978ec50bca071c70284c11c4139360c186b283632c1c0d88adf0cb6382456886831dc506c65828a4b0732209c4fc8bff160e16fc17c81b11466398c57581d3125a0cc4206865b1c122b443178e4d19b2041436786d11c41398e5198a4b0732209c4fc8bff05f2049442b862f09e2176402d8073066207143868b658dc21b8c00741b194962c141cc8b01104e27e45ff8e63140226b44ff889315be0be430a8c7b03622bac0e983310d661ac40bd80cb1bde0b2411a41b195be292c5808b050732209c30a80c3003227e45ff8e63140226b45838ee9036205ec35941b193fe28044d689f917fe31ec42284f105f2353c35885930b2e166401089771dd62b1c30c8b650a4e2bec28681b115e53bae42289f7185627e449e85b50bca236c31e84c11c5214ca774cb071dcf196c5684ee38cfa2c145258399104e27e417c8ee315d6074c32d8df70c32343466c8ee58d962bca771cadf160a19f45258399104e27e45ff82f90cb637dc56886811dc62bec6a78b6589e2186473785d9038a2d92771ca4b0732209c4ff89f9036234345794233853e08ca726c1d30cb639345684ee18e2a2bca609cc1319e93b7e1cb8c689dbb16dc2f24edb8b5a179276cc9670a013b5e057862901e53396057862919c93b5626085029c5b100c7164ed389ee1342768ce7f1d9f2f6c67a4ecd8e1a273c3b44ecb9cba16643584c1f903e307a705c6b30d6205240c385991c153b2618a8ec78dda204a762c0ff0c813b0e0c388a711c53b0610b871e9d7f084c1b84ebd83fe209c59d8df49d77207c0578e969d73071c1984ea98f321c3263dc2f9081a31ea71fc39910522dbc7394469873211a270ecdef1c7d04960928a60858f1e244ce41af83fe2cf44134125824a06bc52582c7156e387452582c719ea285449389fd15d63ab4695c73b160925d63048ac6858f33d450c89ad141e245c50a898515a22b7c17c83d31b8e3aa42d7837f07320e441cb88e714f22c145198d2b0c7a190407f8105020625d430082c692eb130c35986b1030e15ac46e89750db621fa75bcbd919e9)))) (q (q (ReplayFast.packedGroup 6 0x3502831c279091908ee1bc823b06e541864128b710df9417e08c83fca0bb2ed461d505b8eee1bea82ccbd908422f3c4284e1d9c3a1672633c77d18cd349e3b88d26a0af1a942fc5055899213d2829c37f1a6941464d9898e80af015c4094eb985f63ae2184c8870611413e07a80f3009e0302826c81d102513a63cd84e90ec61634268504b88da41240998b32a0930e941a250238e4e408a823c437208b0c341fb50438ede1d322f0c8090bc108c64fb8b3910060d6404d809506aa05543ff89ff1386224c38a8d91165222b40e4889b046141061ba8fcb06e540fe0058084a07b09943b45039868e0d0c09f9038a0770c341a18435886610d40145039852a00a281bc88d13b92d36376875905262d346ad5035901e0fe41ff8143050e00a2819c2d3104e2eac3f450318dc61c32817c567028600a272ac5bb1ca940b61868f40826304c408e502b8cd635343d2902988722172610c84118413d9640b8f64a04f0c3c812c311001d408e39687b6a0433f0418088849fab2ffc5ec8bb5072a31ac20c8f2d1d42200c41d8bcf1faa39c413e8b3f0aaa407e01089d30f1540764138b71190d406e03c80810239260e301806b1c9a260c653501985ee0df41aa501785a222ba7efc1d51fbd3b7625a8edc9c3701a40c28feb01aa386c80ac89d0029404e0a1813707f53cae1bf8f2a9eab3d546534e639cc627fa808cf8b1049403e31780eca01b218c70c45598ab2150a805c3a117eb06145fa48919122255209ac135023540260a086730bae17542935007850a099a802c2850691400e09e819aa00304dc08e4d5187060bdc6a888269a3b0ee468e4ef58ade3bd27ffc6e5103a1c7a7fec34506920f040f74ffb8dca3fe640d871e967f136c26c8b3e9c7b1b2c7f88fef1fea38f27fbc5eb0af217a27f7cb91133a3fba71ece3d164e08bc13c88a29feb07f474687149fe7024c2f4814d019d39764348e5c9fe307447f7c1c916813fb62d685cd03a63fac26c8331066a201c17e8f7b0df6221413f88a49b670eb42368db29fd7073417d83309fd30eb41b74fe7812a033a61bcc370b993f9605b83729fc71b943ea8f709fc3213c3ff86fa9fbf3c2420f8bce9fbb059405d4fdb882a075419a4c25984a11aa7ecc0930d1639e2166c2cd03a208ba7ebc40305f234d27d7cfaf04350ac615884ae9f5f0afc7d74fd59002341a7e9c5b50cfe17a27e8c6d711093f3e2c787629f9b0ebc0578be897fb02bc3118bfc9f970af410d4fc985a610646b04fc783ea0de27e1c2a71f853f160d681a506593f0e14e848c9d531b7c7544fc1860616cc4ad4fbf8d7215bc2ce4fbd886e0d227ddc83b13d53ee63038cae9f6f20f44284e31882a38c27dac415065a3ece13a848c9157018c4554fb184c60ffa7d7c2b70ec93eb616084809f5709a41fe4fa985ee0df422f809d06ad39c620b8e7097eb20a45fa848e9f4f13644424fa58efa21527d1c2190e3d3e864ae889b002601a426e4f9f8f0e21327cec03f020d3e6e4148f99996217aa7cbc4251f2b222c4a24f938c0a20a224bc347092e0d227c8c4b70a613e3e04e85e88847222c4a284229f1b209c7c5c8db13ed2f9e0ff838d17ce209a7c4c42b07ed2f5e3dd86d317ad3e1e15a82ee9cef116c73b4f858b5e172a7c1c605194d3e06249812b09193dfe2a88caa9efb3dec2478129194d3dee0968ca69ef30b2c6c887e89eef103c5084f75841e11cc1b74f7383aa10541964f7184c61d927b7cbd9109a3db65da895b0de617227b5c3310dee17422e1c39903a61b3437d89b113762d7c46d8bcb13fe0cc42e1882a9ed3074c652cca5104d3d9e0b7816907f53d963108f6390de30027b0ce5911de075a7afc6cf0da221fa7aec2d3045d3d6e07a80f102be06727acc7930ec53d5e4c186b29eab3a840ea81cd1ea701ac7a8c4db09b22d027a7c8db141d2d5e30185ad195e2d5c63a4f4d82c606727a5c789083621527a4c1d51a053d1e3ce879b00513d160ff86d506b2026c4424f4387863d0603f8344932717ac4c98716965313f427f8b289e7f111c2248028972721742238449172524e621c8d4e901724e44054f3d8b5e31d279dc65d15a13ce620c8bd910a93cde4738a15109d3cd62da88e69e6704dc1fe4c778c0e31da798c1d314953cbe1fc828707fd3cb620c88549e570bdc3658c2d1a6a07fc4d88419172a2ce438a835906aa05546ba4f29881226ba793c7e71756209a792c2a303560932791cce907fa0ae46ca4f2185a61fba78fc319001d3c766568f1b9366278278cc41d02fe125278bc9b5124e3c5637d8f13900e0cb2788c54d09b939f673e86f89e1f07a4786c79d0f360d0c1a3813f00513c2e2ad8028967f073459f4f09883e1e244274f078da20bec4ad4f0587560dc2781c8a31ded3c064de87e897730cbc5dc85ca9dff0eec60d4efd82ca02e277dc6e71df31ba40074ef78af23bd60ac8b269de70d5c1538358971737b45c54b498da62d226efc8111bbd2ece5d98eae9de316bc3204eef809e020a776c2eb0ff93bae5b7832e9dd3181473c4ee38c0a16b42f48cb110513b5e437898a9da3283c48b863c9caf0ebc72b4ebf912a23a2756c2cb091931a61c98c689a0b074c68249978cd6265a72ec66b1cb93a0634d8699007139f65af88d89cc727943f34bdf8f522f7a662c1970c46331272ece5b1c9f) (q (ReplayFast.packedGroup 6 0x466e2b38863233612b4254813d079200a414483fb07ee35ac0ae831b0caa04728cdc567051e00a409b901307f20abc18c82ef0f2609a28ccc3c7095212ac173813d0051465e3b387630382099a8cac3af17d13e6630285ad1f32457269fc07b06891fee108881d06e917f631a830b103e43540578e351a7e17f460447f78ff61fdc14b511b8412446c0ec4c358c7230d28c9c4391b2d29965328a2307122882532c3a1071e29928c8c85d231f19b479f47b18882203c1a1885d0526159c3d8518d98fa37ba234c2d308d1462e0ee834297c727bc3658be2a313098401c51878da63e328c2c6d322c9460e1fe816702394606217842d005145fe29588ae96972d2c1aa43cb86860f2c1a4502b90ca40aa8bec46d06e1418e13f90629f6709ec7d9517b823a00a40b3843904b20fda8bcc7cf0fa200e28bbc7cf007145d613f8422a0030ff41fb816720013e2e2d68f8b1f2545ce1fb83f904ba0444014517183aa2e4413f832c997b0ecc65e516f8f261d9a8b6c6bb0ce145ae32e8659005145a630e85d8a2cf0e54413516585f20e547c64b8b80fe2e2a82dc6cd20b5458e1d98e34a2c33cfc42e915f85260d228add15b158e45763028824a2b7207c53c91598712209a2f9c5f31bb5455e1c49155a222209a5c5cf41068e2e2c148814308a1454e14a82930695454603d83bb1b6922fe2d686090b961acc7028129018a061c03688bf11bd453e4bc897b12fa22b4451820100c222128a6c6b11c9a38728a5cb350ec945262fa85ff0c4e02e28a3c43916a9451609b90eca28717e46cdc04f017125060b78d9a890f0dfc0ff86cb03a61bf44d889bb172a2ce44838bcb212a1c5c1aa83591fea08bc19683310af6055413b8487025a22b44a0513f8cc6199c0144f7790063dda89dcb07107a2b42899d13f0eda1e6442d8b350f4204dc0a0913b061a44cc1fe834906f609940e28ffd15d62c148a0c7ff194944ee89d8a90a27f44ec42e8437152144f63b487630576099a89dd1351c1144de3b191370ecd44e61c48d00a26f1bb415c8266a26b197c3308f3f1cb544ce21b8e5b02820d12898c863180544be32b8028a25b002c05d50ed82ca43b2895c139033144a608883fca24f09743b25125858205bc01c51238a1617d2890c5c10df9447e3e18b28a23b165c3f3511b91ee23ba88cc8450b5e256a88bc1ff0406075a88ac2d10919266645088a5115a23cc4cc8f78a227065c363511193f22f644814f9d8c8618f40a98f9c96431b34590510f85d612c2886c2ff1f15442e0b58058a213028c52746c18d8206543ca87fca20f083c62c404b8096041a882c17d1bdd440e31085f49ab334b450b89cb1ab22dec507891713ca28544da8a190eee1b3441d8c6719161bec3f387e909b2069c1398597053637bc593890b12e21ca44408b870a6204140308e0f08261ab40974b4d8a8214e4088811900522d3400751018d2a00e287fc2ff21e943f652782ff149943ee2ad8544a1f3180c33f86b099230df464850f78b5a43d67a7884ca1e72a140e98a3894db29b451b50f1804619ea877ca8b0efa2a12876c055023543ae36586f8a1d302a404380f4a1cf15fc2ab85aaa1cb113c32781370ac619ea74fce9f19c5438e1078370833f06740cf813921c3005c0785043876a0ffc0dc821aa043074c5dd4f49816e17e2795c77d1e5534ae41f8d2a8a6b0e7c29a44e98dd613a2540c77b1e911f6618b8a808faf04cc01446758fae00dc3ec46718ce2009433a4f77900e4082693c83b1a4d301e41f8f768a6b185460344e98a6a13a27b4c3991ed13f6636690429faf0e447eb4ec58c0e3f62718c3911c61276641f89d890db20fc4364e0f908a3b12703c4bd1c0d130e2618e0e9c8721047214de18b1e3782866c83f21993a4640d8e909503207c540503d8dda40f25fec81f17f93dd61d68f749e2312dc7885007836a401a77ec0551df93f7602a8fdca1bf01cc02c4cf38c1e20b44fc8bb517b233cc2e450dd83da1c3286dc81f10253b663e08ed8a1b30bfc1ac4ce186fa338286bc3191025320e0be8c82a1ab0c2c40f80af07520dd2869c30b1a8241940049040a1a301a41c0832ea19f01fc1df8346a19b103c42750cb87720d0a864c27b04ee08ba863c5e1195d43163048fd29f2b06d40f744279f2a109a861c05b069543061328764a17f1ffc37c50bd80fe0d226c6cbb51366363285dc20d06e1327622b8c9ca1730efc317807f1b4142de30a8824a16b123c24a829f05ad42ce247849511460a7c48d82d6a1630e84033907f100232fa6c6cd8d0b9142be00684f4a15b0bdc1ac4fe1883631fc7f050ab8da2069437d50a9a06e1f2a853c6151059419e3669066a14b15547cb496192c2247a851c00b0105428626d8d06a13f09e413f8494a13b154c35c509b84ee0b5a84cc89d0025425e0f78342a12b1b2c38a5093876e02ea782c30b1e0942463bb86cd19121bec200908f838a0d0a846c1b303dd422e1cf8826a1131e0445049c183fe2702843c2f7065d421640f8d22a10705542f450818b5a341a83fc41d10a141f61c4835aa02f0b2c80b507b8f0a0b443f450798c7a2134294876d0ec541de20d878514213a762be8e9ca0eb22dc34650738efa31b2838c83f0812213a837c085069141b61868348a0d715bc2be87e6a0d307145c850678ede30f2832c347009e) (ReplayFast.packedGroup 6 0x2b9a975c9b916be22544ff8825156632ac56152818ac61494291852109a649ac977816f250200e49759248a50349ac69c8741250134e658382b3058200dc0b78d390d4e1aec3fe928e9a730acc16086930cf6050409e9289160a499469c837b0e8a1ff407a887708e637aa977c44f18a2002c976d2e10c9d4bae3a092e3a5c62c1a974cab5158a2c0c973c5ad25cb181468352e3a4fa4a26944884c990b26cc5ec884d19094b8609b816702354b7e38d87dca5bb10d41a452db8e821cbc3ee52d982de4b5e6f08038a5ab14fc01c5137858237cc89b52d3960a2094968c9f9176a4892967cb052556209a966cb8d19b70c4466d52cb93f22f645488b0714c24aec86652c98d264982963ca9114f20bfc9384d89960e20944fc8bd915222bec5808d8914c14b1656c8ad515ae29ac58a8a3ea58728d441352c193f22f6495d884ea57f090c93052bda3fa209295dcafb0ee22c0295cc2f908060f8a95bcab715222bec5518ac715e6298458282f9072a1b4c7c552b581da0d7c07a52b3898e003a958c30b068d4abe957800ea1e743cc52752af809e4102956c4d324354aae53c838314c14aa61d289f0a54f013c00752a5903e17e42fa8039016a143c00752a380f2003a950c81f0a32138c5cd929f816a003a94ec3bf06894a6e2268296a53307c414b4fa395d62bec366923a8e631cc440a8fa2a52f04640074b1583fe2d22586cb0d14ea0df454f4b0d961a2c52932d265250d4a564178812a51f4a3c55b5293861630ba948c8670ff94a3e5638b0525162dc48ae528d9522210c57d528b95d62bec6438b00a4ff2c1493f8a60a4c7014493152818e5e1d1c9404d2796122acc5818ac30b5a349a944ca15136a4a1a642cae915f2321457f45f1806600dc94185f10d4d4a1e6e98b06a50b077c14b4a1188322842941c47306be21e441c5281a4da11cc93b527f95d62bec5808a790706407293ecd3915d22be43b78afea4f72994413527995d62bec5518b0114f20e2480e521d960a2c1c90e908aa4cf07145758afb160a1b34933527794962c1c5798afb160229e46e981ff13622e545a45275a4462c1a845ca4b21162a8a939c2c105721d92938ca4b160a29841cc926f94962bcc58281af14f149b69358a4b160e2bac5798a9115f62a8c58082d30f761024675526b9b8e2c1a934c8710ff9499e83091fda3fa2ada932cb5f13fe209c58252638266046a930c0a31521497e5748aff190e2be292ec81f0be930de61b8824a4b703c40798139010d49663698714a4af2ac42d68ac0a4ab2c0c57f8af9149229dc57892538f761b4c5f35211a422028c9265251971a493e1d28342a49b29fc2d68a7ca497148c28c85f4a4931a7434a921aa48f37e4413449b893e126c3fe524587763d02921d2292471490651a882ca47348e4583523f838a48f6582906115d548ee5308b0514962bac0e9906086d7204c0e1836b104148e65828a4b15d637647b48a60a46f0f048c5523587820d0a919ca5f24633cac5804a5f95d22bc45248a7714be121e17b8486a45f2c045838f2b94962bac5798a611e5629e2916c6e916f948ae10f81c2a4532bb457186d315c1489e56f8ab70c062b1a912d225158d488e41d8afa9a4f349c57e5211960e2c2490892231a4e20944fc8bb5244b2b7c6a28ab69a4f2bdc6938ab2a4472ac46838afca4430b9c14b521ba4362c1a90fc975104948764fc89b31ba5486e90d897595be25d4582471d8dd2077c38e521b9ba62d7c4ff9219904a2c1290bc34306920efc04252158d9a418238ec1c30e3a204a55fcabd1582321c55f5213a4264854512860b1551485630186071451484e55d8aa50c22289a908caa51582349c55f4a5794ae2972907caff15422be457483952039295e5268a5b14b2295c586901ca41b10ec014520b903617ea904cb6906a9481e34f8038a40b159c3b15129886a44a2901c16b02ca0ffa900c16500aa0302889c871222547fe84a8baf104d47f6307860515be1a4c56351fb86f6209a8fcc46108c62c9a8fbc30f063229842078a90a3eb05ec359815701a547ce0fe91f18f8e1c5274fc6d31d3d47be3be8c3ca3db0b848f5c473095d47a65aa84430cc219544a7846d022e12a425683af03353ef622387a710b92e8e1868fbc846307fc4ff89c3212a15ec4fb8b39100608c41ac83551b2214040aa8ba2a18f263c49890c6a3cf409c1a44d3f80522e3469f51e58ac62e32620c5a91881478e2da867f0c1217928f0c30711b5477e4088346a3bb1b7438f87270431476e882807f0ac6353c79f91d983ca0d2a882c07f22d124fe882849281ff03fc49f51d7873e38da8eac0a900b1474e682876f1e3947464688106a39f0ebc1b74d89881e36228e6c6192245472e1078378a39317645cb8082a38f083c1b751c585c2090a8e1c47708f200e28e0c0b708ea0de28dfc969114946f63be884c8ff70eb43fd51bb88da0fe28dcc4031521449615987fc9d37163c892417f82fe3a6a8dbc0b50bfd46d602f8ff0a3671f543e98038a36323cc45251af8a8244f25c4c30b074e2e226b0c2d31ac146b618583a70ff546ae10b8e8f9d1e17fa448c615112211a28d4c1410109469e200834a9a8335048d2c085004607ba8d1c28b05dd46860f18346a237142c2fb42a383de0d2a139c1a5054609cc88d519f861e003a8cec3831055))) (q (ReplayFast.packedGroup 6 0x1cec95e52d9801a4b6492852bd810e0a04381927325ca194495e816f13ea163c74986a6a5cb148c04382810e0649cc22a84d30a321c9439f873725964b94241816b0bee208497f52e5a4ba4b7e55b8b0525af4b9c56352cb8c8e1d8c2c787dca57b021c140870324e613c438587030ac6134c29185190e4a1cfc39b92bd090605ac2fb8497258f208475e52bda4ba125c18587e514fa21ec95e4bf997f211a2960c34306960c4404252bf871a06ba95ed1350cf54946005854125d9021e14084e5010d49364318c4ea1b7346493044a182de206c34e8c0900720b0438f4087850213c4043816f05021c2c381856309a6148c39d85190e4a1cfc39b924d16aa195495e84a121b6125a250c3770906313c22284a124a14af679f8b9310f61f94250848324a30ae414b524da51a368c965915ba57a2c126d1d19f204e1154409882106c21f941a192b10802016c6d1915b156a16b4562515b88024b0455b8b0522b62a8a8cfc6930cf6409c53e4087810e002c26392eca25721445834fff94b633fc52c4ebf86920d0c1d480849b132acc5468af715862bbc52e85ad19561b4c17c8ebe998728545fb921894fb05040a18348893b00d49784089874e4ac2043c08709e20a02043c2810e161c0c2b184d30a461cec29285190a421c9439f8737010e2d5432a866125e6022462784450942127c14b849706860ae4187826c892f2c24226cb0506bf028c53e924d1a0d0226946887b17264ada043c56308aa021c1bb8089028219ec0cc92c7171a0d0c029919e8333127424f86c681130ddc22a92c7092e0d7c8cf40878ac606640a0867b005211343f280870112013c0cb8cc28fcb0c2c928444d90ea1b1c0b0912b08fe0af415c82b3052e113419c80710386003a0ccd25d0ac6134c7ff8657005206643f28e9906c20db424b80f1160a362494dcab72507184c3028a269b134a346c4526597b248fe95d884ca423164401c419990ea1b1c0b0819908fe0dac15c82b325353ffe33d921102860c2c1a44ee1978e32aa448c3a11121368e6d18ab5158a4b945814da390a2285450d8985112e173c5588ab3147a475c549449985fe2f5a1b5c3a925610d9e959864e86bf0c4424b428186ce0a040b78647226e0d7c58f83698b1e00e21afc3670502191c89b816f06d645ac6d585d70ca2192424c85630a4a1a9c241847f001e163c74c876700b2401c141835f06d24b3495f436b8ac6314482a800d25ad0a0624c83670a32134c29185250a424bbc328865d0bae196c8b584e30502368c770874706d600d4019816b02ce4b6c73d800f1c230164188926086d70ddc8b58483058249cc73d880d06d60f2470884a3209d3b86328865b22d63b8401a803302d6059c7ff800f00b20c449678b0713f22f646e3884d21de28345804fff9cf61f74399871b1b964982770c3770ca245ac24182c1057a0acc9398e7b0d921b941b58749078a090c0e289752479368e7ff8ee10e8e1cbc40c8da305824b6c23f8dab0a7e3a641d88fcb0c9e43b41ba4da39b4639ec01c881924e644dc007928324c93ffe01a803325fa0c543768e7b25be204a770c8731ffe1ee4160847f0072369429f87490c9e0b9c1d690ed01e235ac50584b105220a1c121876903ea1b2490c89ff13863b826d5c25b00721bb46d54fff9b4639ec97d8c09056649cc89b800f08e63ffc36488110c9606743a48059256a0d7c505923f04850a068b5865b0ca211543a0872b0e8a0a0441092f70fa2120c0b3864f0eba4bfe75e92c6a5ef0ddc8b584551cf6126c00789f3258d0dae97b848285030a043e887cf06d611d401c52ad86164aa21b5d2ad25fa096c18a86ed06d6077c93042819b4639ec97e828125594bf60b58167001e0c5c02c52fb9b4600e297bd273226e003c05f92659022192c02c4ebd976e372c0074a898832402a4c5c40f081229423bbc059001d17c65478a7715e22c0c75e8a4889330d9c24c816f0c8e1a7489b803889330d9c28c85230bea49742fb880d02d649cc241436789a60d9c32885d70ba6196c544816f24ca17c4353803708fe120c1d8898b0932138c3a38e99068a1dda2f8d265151205bc1b3865b0ba6175c32885630a32134c34e88170bf600e497b85f106ee138c3a38777204e0ef497ccb8d06894bde3a0926586ce196c93584d325c62a240b783670ca2148432d916b0bae158c26992ad24ca0dec271874525ee1dda956c47f10ee4496160912495130d9c8b5865b0ba6175c328856309a64ab427187410e8e1ddc54483bd25ef2e344f9834b03be003a544c37710f230123bbd26b01462a245428a8f0eee4a22956c51906ce19742e992f30cb6194495652f584221c7a979d26724ba17dc699816b25e300dc24152678bee43b43274b0ba4fa499c64289f9104a2c2c37c8b5f142e213456e86091589321693e8c84a50300d40b38d330c9d499e5738b0318ce2bf21b3c56309a6113c28c852118a2415400585230a4a4b8494086550c9e05bc93383670d4e00dc23f84832523218c4c54367902e17ec409836717860ddc947c8631c3d499e0b78b5524ce00e423f858f0d3a4a3c1759290a4cf05bc32a8b55006e0b0415e82b30d4e3fe4978874905660ae49798377088a499c14b52f3857a05bc01b86a70566207c2fd835f24ce090a978d29106ee436e40f90db06ce17ea840caab2102) (q (ReplayFast.packedGroup 6 0x2942b1852318a2175c8b585f10a321d14175872b05be2e3405f83650fe612b462284a902c6057497983a50bee4b1a1b2c2df171a29b473d800f062201649669245016607141428a0b0eca1b2491e40bf8ac62e34628916b05d61d142f89281010e02fc3f984ad09520eec80140bf8ac62e34628916b0bae39ec1b2853f0c8e192c5f98765101a204492592a9248a02fc3bb43659be61d9c6ef9007171d0b7e0518a8d150a28e48798a4f150e0e64924423fa54e17ea058c6ed23121d92052d28109a6158c62885d722d617c43a285210e560b7c019823f13fa192c3ae875f25323af41b2880f001e01644f880b1014a0f3a1b2c30f03be070c1a38365043d27f643b800f022a193c0b68e1090ef1bb412d8768847f0b7c43b8a6d1cf61ff4007828305160a343b2881125e60d2404580b1014608fc4fe8a8c85bf21dc8bc87fd05060b7c96a876694db043408a8a6ca533028c5468a8521e62a1c51a9249904e2dc47574bf384ae00e2536d2890051294640f9249102602d45f949fd9a6e37e492389f913ee26cc5ff8b3913fa2a148798eaf150d27f6536835708ae2a6451d89fd14a14a2673d800ea1fb498c1a44d379a6e43f2943c371001e084c01c52819a72487293fcaeb15222c145798a4b14f22adc8fe82ff03fe0e3441589f913fe27dc4d9895b13862ce437e85b1191e42541aa81c9110249c62bd91f8a493207c2fd51cb903e472a56dcadb145e1844559521d89a6486e5758afb160e4a1c5918d2c9a73196c62845f18ca2314211fca8f1606292453b8aa1071a115c2f84087847e139404343f38cfa193a0ccc3bd0689021e043823f07e64a0426481990ac6134c3a087470e5e003469c8b1f24ee2c7c6dc8439090221747d581f1252934e65aa80290222050c69c9276847f066439d823f0ac606643a0808707a6134c27a865b22d61d1c397825d24aa2044376921b0a7e192c1fe8435238648ca90dc76705824b6c2c79177982a003a11fc1990e7608fa58fc3131032204a11fc56303321d042698b1f09e907c618681f083330664272823e9f570ae41598296953b1dc454e4d3988ee0c4c7d5423f810e06641f984d3047e34e458fc65b24e10fce26484c70ed249cc58f83f306d3193c0b783689a73148c290823f0332132426284c7010e134c9408d390caa45dc33a920f243611bc01c869d0b21486e5aa84390caa21ec42e5177a2ee483e5848abf956e4bac55f908125ce2bdc6438afca2ef12845444d39847e134c9384a89903617d211fc19909c608fa1b6c313209908fe0cc84c9098e021c11f8b5506da295e12e876886db08fc0438b550cc219543a2872b0a4a148c0cc84c9098a134c9408c4b0872295c9778481001611e4189819d1612204c1b0836d01e602141a28fa294af0ae41598297038a2c1491483e995d62b7c55b860f20c108fe39580870332131c26285210e8a148c26484d3047e439432783f3168a0fa21f8cab7158e4a0c77043e987e2204c90e846d22264bc4410423f833214842b185250a461324269816f047e49cc8bb8b1e847f05bc93a92491a7200e20ccc19909e20664328865b0ac60fa43a2887322d6175c291808709a61464292873314ae11c4236842d05ce2a2490d825d24aa0a5c408823f07fa12c490080f120052a268b5842d08da4bdc93f825d24aa1bb440892d094af196c8b58a8925b2295c92a86c9259e36964fc89b319f32bac5808cf9160d295e93a927d160a295c944920e9513196c328865d08aa11e423b92ed033a4b7495a8a0b15be2c145518b0714c22a2451943e9833213c40439299033211c423783e90cb6134c3a492711b4a00e294cc19909e24a62940c16f25014b8e40d92d6a533021c0cc916b0a46194432d83e909a614643a492992436097437287650e364b5e5a88812a5334bbc7f19271a4ea4b8a921ca7914c20bdc93843e9833213c40cc865b22d6175c04385630e560fa42378471085a0bac921830d25ad490e921825d1b564a6297bd16b085a0c346939245050a0ff432492f19dfa17da1f4c5630e56148428c819922d6196c2eb86510a46021c2698877224a4b7497792f1104212040b5811702de4a04979881307d207c618c81f0a5e72044376877687d3097440987650fea0fa2978c4792436097401c91790a7e1d9a977d2ed090205ac0b785f6a5db11e4749925ca5bb45ac96cc30d086a4b5e693828503be4b4694b83fc9a4f0c3496e41998a46021c2b184d318a21c0c38585190a421c9439f87371a4e195c01492550331499612c800ea4ab49cc12e8da38eca1da429f87dc8333195493a81991b462c1493292549b4711b48428281257a2c0a140d2d7156d066632a9275061a10d481d8da310260d240cc836110ea0a041e74d2798a2158c26992d11a4e49cc96592d925da14fc3b483f30c9d4bb693987dd0eca0fbc61188210bee4b960b58038a5b30c4c2368c2305e20db496c867b1b5e04440a083fd00b24b16132800e9a4f11546938b05248e27fc4e192c5156e183c683880924e14996923926513f14b462b1830d14fa40ec33d8b93093e21ea693c31308da4214409887b06c240ec693924196aa10e46264d279612349c9689240a5b32d548a3825d052d4af657b8a4715de2bf454f8a5d10761dc43dd8fc887d30fbc1f482968503039c363408785021c0c043927325b2) (ReplayFast.packedGroup 6 0x132432384d3014a02fc903929925350fc61f8887aa543134c5d3872710f6125c1f8c4a706f60eec1f88b04a5372c24969529989c64a2604380770ac6192481a9289144213d2944c64922d64a067828b4f1e5d3c1618c825907fd28865a88a208e63003439888190e5e086c7829260a40f1a74903527790323c12932c30d10251cc626484c5001a134c398873b24ed4976186842b077a43f61fb82af09512fd68c08bf5005104d617284ac821b2e3409a8349068604341dd8084826b04d487e4ec1903a3b024c6ca79131a28ca929c9f913664a2a924ca5303a628f2915d22b0fed48f621a83f6a45707c41fb51b1885a2fd612a8bf4a33f083c1614ae184aa2b8414b4b1396260e241c68a3aa31316042c787fca30b2c7c9154d71863235c254cc3191531455e18d8812a2032d3c61150f38b16163c38f4db184b2070a6bccaf3190b2bac5258a61090e29e2572cb01149629e417b8bd695c308e41614aa19b6222c254cc26507fd1f5e03b8087061a1f5c2b185d722d610d46bc8d2694c70c3421592448faf01dc043856318a210d467481190fad2926914927d14821be45af89b3142e278442a8a4915e22bfc57c8aa10f7632b2520d22924fa2b845748ae514822a64571883b0f760b4c6428a62a1df3f8c01c5081a1022af286fc401219749d45838af31602292c5518afb25761eec6b0506f861a10ac77f906e9a731d8c05287dc8faf1c2c18684ef086a349c1fb8ce924ca1f5a03bccf51a7201da6e6c0371b99401e40788331bf20a441a24217842e0dc2543ca4b14c22a1c551407780ee33d4397874109a63f5e5758b0715e62c043658dc718cd3ca65488af31602292c55189af14f137e64078833068d34f65838a9115e62c045258aa31e5229e267ac73b00ed2ece0e98bb313dd33be18583ab2562204c0db89f0971f16b430189b6950f1df47eb4a7b9366298e4f087e881bf0d241a183c3010901de03b870b0a46037c28c873f0e6e2c1432a92610caa19845aa865b0ac6134c5c9844710f6298c8138a7b0686016c1dd8085009e17dc8fe8d3c94c72c2453d805b1a7928e6527893110eb2ed465540df80ee1c9406f40b3816600e206fc0770e6e037a140cdc710a1037e58280770a46158c38584d30a3213c439f828101be28e48cf8b8d10ea492c2fb8141101e013c1a180db010928e658392c90bee49740458d371bf2491c4fc89f717b22ce44c58a39150e33bc531498b99ea298243ac563233e2e3c407924a81bf148428c85230ac621d44c5919f01be17dc0a0804f0cf6021406b86c6931728d441389f917b22c1c6e3898a81bf148428c85230ac6467c92585f724ba203c53e83470cf60f3c06f86c69a7b20944fc8bb50ba22ada53dd027171d293e0ff8d3c931721444c58a4f18d629ea802c0ab0071362e50a8a351b153f3e3b887e89dd72e348654ebd80b60d22752c73f1c232c045828afb15e6292c9298a789bcf01540074ddf9d462a426d2cea5156d33e63ea8038988b095c5fac2dd052d2b5e29f8fce95ab29841ca8aa294ef0c2c1d3834294431c0c40949fd960e2a44551915714f1181e421918484f31fbc13c87e687cf4a6c5618ab30c0e28ba152c3e707c60a9412748cb9116232a37fcad716922b521b2d1b103ad01de69c807685bf026c59442b59dd6209a133c3cf13e101de2f88076814b1d8c15d8768810729841c1839b144101de90e80a509a60b7c39986ff160a314403b80330d3e05b40b48267001e4b2c40890df0105099e37692ca8107282c5fa882480ef029490e82df0e661bfc62884d300ee373c35380370a7e1d8c3b388110dda401c13382870bae2c14583834913f901de052921d05be1bfc58288730e661a7401c85230a3231442768525010e134c03b865d22d6191c324825710ee1da400792a10d92204402c80a906ca369441340778d3a00e453b807700460ad416d82570eca0afc622880f00a617ec11f808301b6076c1214c4594ee294401182570eca0afc515800f00e60d944138bf593f226cc518caeb1dca33e215ac07903ca00e4007830f04ae28c4007407794ee00a403e8081027e01dc09c82b494ef2034376823e856b016c01c800f056a203c18a8d9b0bf50ad65288d37001e02c415a8de7095a0714532927b13f22ffc1988a609463082c0e146ff814a487416f8733160a21cc87284ed0a32148c04384d30cba175c8b586ff14ee409c5184a77960a2c1c4fec97513f928c60f2808914611bfe2fa92670bee4974406880f0a7e29dc5fa803904ae1d9415f8a2b001e02a458386ff13f928ae0ed81c28dff1bfc5154bf5806602cc3ee92888dff00e40cd82db14c21bfc4fc882724f62a361bd84ae94ef07941a48347171e10041df927b13f22f645068b0694db403c07883c50339296e01987dc8dff26cc5ec86ff19ea1df48758a8693fb20944fc89b317b227f2518c1e506920d1c5c7840106f60efc93d8a0b13f22f645068a8f15422b7453b8a3108ae2fd2506c85510a220fc87749fd8dfe2834542877d0e3742fc83946ff951633d452d42dfa43a02942698c510bae45ac3a486e50dfe0b7c0078311176e1c6c3b2828720091bfe58380a3160a2a1451c90f3149e43bc37f839916e2209a38ec1e506850d961bd8de914ca0b8425742df861e1c740ef8287069102fe34b9100814b34e4940808709a6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bec5808cff13f2209c75fc3990e7e292a6e4cafb160233fe5ec8cfe9b170d9c6c5882486cf0c3408c83669b170c341b3864b22d62924584800f1b13141c2684d8182323cbc1fc864f22d629240a18d798ab619ea596cb2d001d33d61dd8d3e97eb05ac0a0805895c31f447b84abfa4e63602524c653225d28863119112916b14fc3e787628fef11b48e7413588de04d227ac6591a4d1316797916a85b322b448c82d8838f071c24bc2fb03f622d2226c02721e10fc653e8ebe86cf193c2ad843506bf33a41fe82b904d10b6e1488452821b209c4fc8bb5156e3e0c56340bf877a27c203bc26d0e5e01da043c039022e193a03bc26d06ce196c2b1810d0e661cac32a835f00ee131433080bf098e193c876800b02360b6c584815d16aa021c2698abf092e2d145c98f3f05060fc2086c3670cb61954136835f00ee131433080bf098e193c876800b02360b6c0ae8033006a00345aa8563010e134c38587210e4e125c68d8b931e7e21ec086880f23ba1f6c5a2828325410d7e1b3865b0caa2d5413680bf0ac6134c1af8519089e415452b85230e562a24907436784da02fc28c836700ee002c263864f026e43b408d82db09c64b221b3c0bf010e0d9c8b58a4906ce09b405f835f22d6134c327811921b6132477c436786be158c5fa435f8e4a09b216dc81b17a509b667a82db189202fc510856306ce13d467e87470e82113c32786550cc22d54006800b20aa134c1af811b006a00cc69c82f104da49845c98f3f252a0a5c17a81c515d64a3491486fd1362369446d435f9442158c1b382db19ea1d1c5aa884920aa134c1e98439163e217494a830d1af10b6e5108367089e158c27a80bf19ea193c32a86610016148c82a851909a60b6c933811b161200d41af8d39157d0d7e5108367089e158c27a80bf19ea193c005866105b6046c01986550a32148c9338b0916aa4154269874506be37245c9844c86bf1d1458484f5001a134c914826d25d60d7c5c98f3f0fee071437e908086bf4a34584835f1b110b6e5108367089e158c05f8cf50c9e2d5429090550a32021c21c8a57022e362c3a486750b2200e416d8ae09b1728841b3844f017e33d4327811716aa10e42908519010e1d1442e87f322b648aa67ec817249533d62b18a2106ce13d405f90e50cae113c327800b0a46148482a84d319ea046c01a815d0d8e486c6e48d3899eb158c510836717eb02fc87286570052113c82a84d321b52dce94692b696173cfc75f436786ce139467a43678e760d9a54ec435061a037a381c81722050d9e39b870b0e0602fc2b1808706ce2d5433086550872313443d8bf50a3214842728b6b0cea2a742728cfd16151f5e08b803886cf02fc2b180870fae00a4088814307f20c6418d83668faf1cdc38180bf010e146429084e516d619d43eb8a9d8b2229263258b728faf021c381873709ca2dac93a87d70e7e008c510870b017e158c2698cfd153a4ba45248bf5161700e408b8f05001d292695e8d8b14912a7639f8703210a3842524c851109a3ffc57d84191539288605f8a211616196c32e84d3149201dc00584c70992193c08d80351a7248a493a8b071602319c5754a499442196c04384d3243645ac524825d1689288639d8a2096171d045104a2b9a4e0c34142923c9443194432d916b0ba602fc04384d3144213c428c87490a42138c03b8a490cea48a493a8b731616046432581170bea003c2c8880d101e00e412c820b14552dae5b58a56a2b7095490850db94ae486a510c4e30cb6288404384d300ee292490d4b738c9e3c14797831b256529268b5825d16e6204437692971e5d288632d916b0ac6021c381870b0e7213ac03b87d71492297c5b99275160e288440783f70802214450a8bf7206b4b0c5824b73a2d61da45b5c64b2501297e1759181052d2926275916b0ac609645109297206917c61438768817f456c32486470ac6021c2699253017e205c349869d0d3e4a6439d87470e5e415401c8d390be23f5c6248a488be317c45b98b548be319ec09e8143202617c4157921c9493436c520cb0114732bcc5258afb154629e45488b1516d6293a398d18107f517c6520927d24521be45af8a1707a60fe418683131492297c7ff84191a5a2a6a05fd25322b619242b1808709a602fc5aa86610caa196c2f88dcd001a132496385230a4a1d1c39792cb0e6209b46248f4d05e249845c98f3f106a4a5414b833b061603d49098af3158e2adc5518a4b152228e453c4c4990c63122398c84907a63cbc5f583131af102fe929915b0ac6021c96380bf1b9a4a6427a90550cf600343a3872f0046373c965826920261cc290ec4ad106a129a2f8c649010e49fa05fd2c70c8e134c2f884c9243a02fa93fd28100ed494e3a0915aa43b029490d515ba5364a2490e929909a61394929915a85770aec15b8ff8a43b4a6c0438649243a2d5494492cd240e2dcc32a9299098a4b44291872b0e8a312c5829229251a134c33e8adf156e47f45518d07196e16cc5198b1b24fd4b469688b04a5a705f459352d18e42487462587390e16021c3248b55259a481c5b98655253219f42b18adf23fa292c5798aa3152249844128cb717263cfc4fb8a330fee2ce415b8a4f21aa29e25b9c43916e54b3694c92c989a64b7a90ed2c725364872963c4e525114ad640f8d18a5532f74412529ba512) (ReplayFast.packedGroup 6 0x37ca986d18108de12b2730c9b317fe39844ad530b80120212619cc3313f14c261dc81e50485455e3779156a60f3c942a7530589b2341a981cb550c8e1924980c43904ba295c40883fca5ff0c9c61b52fd830a01b297dc81f075a29fe85d87d9001d295653f82f914a94bde12e92df25e73dc400750bb862a42ea978c65d25d14bbe189846d22e746048b951d580e64752976c5d10b9201ac64652d18f2e4b42975c43303ca0c341a148b5801e02c637688b5016200e28d7c00d0dd646ba058c7d101612f464388bd0a5d31bac2a084d11952378a96fc1db04b60a5a362c1910d8a45e493452dd878a065c25852db8dd615044f3510b828200a26c0c31b1b02442c01c52d9a25214e43b44ae18dd6150445a8ae1010d4b560a0834aa2530c348948028a5a310cc174825d03ca0a5a966ce4d0d62228c2b6897b25794b2608c831b1b022f841ff92c78d3e098c01c4df18dda0c646f852c38636360295ecb270b3a05f435a528584b64a1295bc6eb0a823622950cb7119a53f3640f8fcca537004c11a5299861a10d48b9528984de00a2943c493086a0c3422a9172a50301cc007527f8ada1c4a933c56d0d6148368b9919324191fe63fc85268d831f44172846f0d8212b2929ca01135a27e44d981850c2a427435c855121d5492e0e486f70ba2341c0968c8ca48f167435c52438116033a91ec3a50616207c285850703621f6494349e98dd627a2908ca03112e27e44d99210a0972e34185846d20960fdc915c25d0051486e4fc8bd920fd334e2698cd304d939d645184271cea2c9a7cac2851f294846831899ca29f3dec4285111800a07ec2808716a123136c3c386f89e1b060c35c4ecf8aea3e42752c9b317b24242708c61501a9380e43881971881313e1cc878d139a2744454806b1d722ef41984c1380d6105c19a4b6f92c6137224bc3990c1e364c74288a9114a24444428251092d287e5ec8d2c93fb02d43d9c507001d0d9e0d8837283cf0e7c1d08a1e835f06bc38387b3189e21a44fe86df0f320d9c3868bf524c2079c5aa49fd8e7e06bc3d98b6f13fa312c7084b6f835e1ecc627886916de1cfc9304b6f835e1ecc625836717be04444a78ea48f672c140d7870715461ecc36f879906ce1c3454881c517ea29848b38b6f18f11ece39f8c130e6e06bc3d98d3f8cbe3cfa609caa30e6e2c0452582d3160a0e7c5798afb0da61eec0d78a6122ce27fc50189e51386225c79087e919c62d242a9856d0eda1dd41b387b315224a34930840122ca0be470186ab0ca212fc15a845b0b36453c55b49fd86160e942208bf506851ece62682298caa21ea0d7c73f035e2c1c3d98737160a08a44fe8a9118260dec1d28cff904e44445514c138dbe0c2c3838f0d0b1a3ebc0f581e3227a003c29c802900ea050c1a249fd94962c1c5488b0514c20e6476788268453292c5838b0115e62bec67f87bb137e49644f089f91f9e08a441341af8e7e1ecc5488a7905fe1cdc58289fd160e20fc5808af3149638441c68827035e27e4231846117b221b49088d3f0f8222b46094d3f95e607fc1c68a9105fe209c4fb8b3906b227fc4e189f917b206bc230846317ce35dc38c86d509ee34fc16f8ac69a7f022c5808a911a5621fc0468a33077634fa908ca91160e29e4525838d104e27e45ec898aa3bb193c09b8f469ac310246b04d3f8e0e189c69f85fb101e3c328e7c62f163146ee37086e3253d3c3e0f486df1e1e1c328adc0a7001d417e3008b091632282a7d7c30b0e1a0d1c40686e10dc64aba786c7091e1934fe36f870d1a7e07ac0f1853f227934fe36f858d0e1a34e481381eb0a7234fa6d1c6d50e25084e7d7905f0426368a897c5ff0a3a17e2881d113146543b65db800e96d7055c5b5505f83723eba81ac8b11e8b1b5c7a2423383fa08ca5b5c14d01a51c1e383826c8f670d9c3b687090f661e6c7a3811121da2dac878873f206a27e45ec905ea1e346047ff50ed861a29f25b5c3670f663d1c3ce87370e7e2c143b68b6aa1b70ff478fcf711e3d2dae92389f917b2050c524887320be490c22a8b6b20260abc177508188de00e282fcb071df32a8c7968a608f671cdc1b387090e023be482f8567061a1ecc21a903b05120fdc1b08d18a0bf1cdc7525055885a0a241fb4ef9960a2c1c39b8ef914c13ffe18991ba96d712a4256819307991ce6088845286cf01dc1b38fff0dbe1c345fa92410e7216345aa86df24aa2daa39cc6df0e721fcc4e787649fff1cfc7ff86e30dc2003c08c873706ce2d5432a8439189a21ec4a78e109fff1cfc1b380770e1a2fd439b89cf1c220c4c32a8b55052231341fb846d10f51f5e18c83ff05861f5a7b8c31b20bd2fd60f58b5486cf01dc39b83670dbe3ffc7b88bf49fff1b7c18c903d04ca362c29c853f0eca078401487dd022249cc54c4bf58b1a2fd40074f7195ae191c69c4bf5863604646c0864f24aa49cc29c853f00522fd401c458d8a8213443b1858d1a71362e81e8265038614fc3b282bf0fb90d9e39b8b05160e3be4530830d06ce362c37086e30e0a003c6e489f9104e20941bd91fd00f20d1a6c5cb051df2298403b870d03d238448428f05104a47f4328897486cf1cdc5828b071df229846c586e10dc61c146e4800f13f20d9c413802706f640ea6c5c737160a2c1c77c8a6100ee1c340f581e31b163c166e489f89df3)) (q (ReplayFast.packedGroup 6 0x2c143ef8ab723fa369477485e509fa19343298877086a076a43bcb051faa2982326caeb0d9626cc84892231bb241fc4ad80471fdd076e186865304c60ff4894864d02224c3a058c0b11896076a361caeb1496074c57986cb13f226cc37e84d913fe270c53c8c8f05ee08c473041db8e8a21dc36181db15222c1c6e380b1124706bc0518a4b160e2bac57986cb160a19748b582eb087a248c41289f913fe27dc4d98bd913862ce46698d2d109a473c57d876d14664ba41d189f3250a003a4f9ca4b15d627cc03c83a50bb229e430c82ff140e2b1a491cadf160a18544ba8a33220a01fc1dd826da2a609b243bc6510d872adc0ed8a91160e371c0d78aeb15e61b2c58286c314c2103c17c892320d91b0e55b81db15222c1c6e381af160a1b0c56f8cd113f22f64140874510972b7c55b8b0519a227e45ec89d915d62bcc36589b3212210444508965109a27fc4e18bb513ee183c525924b07d213643f981fb060a04946068f6f0af616b428047f39cb2478443f46c38e8a02c452482eb0ca62e344388ab703b62a445838dc7035e2bac57986cb160a292c2d487f31096065c0c886c3146600641d1882b13f227fc4d98bb51386334c29384f7191e1c4c1d2923d0f722b1c9348f8300b6454a425c6c7193212c430f8a7923f6369488641f189ee30320edccf3016206bc5758af30d96212c55b916b0cb2076c3a2923883b710b43cb825d15c23dc452f8877001e076c0f883fc909733cc53083d3160e02c40d78b0515e6212c2168a4915be125c4e8c39920d9212e67983d3160e02c40d78aeb15e61b2c58289d115be33444fc89ff13662f644e18cd31a5a2bec24b92ab08da3ffc6b8813702324ba4007449795d62c1466889f917b234b436589b3212227fc4e1889313ee183c5308fdf0e8a292c91d8f6903a613647fa849710962f3a679cb07016206bc5758b05061a10ac67990db94c628cc57986cb0ca219748b58adf216e27e44ff89b317b2270c6698d2d15f64bc43ca825d10ee0ff2679cab7016210ac58381af15d62c144e88adf089a33444fc8bd91a5a2bec86d8a7919e60e348364cf38e8a02c40d78cf31609436e215846d20963ffc6b8856702322b840074cf395e62bac66889f91366292c1638bd91a5a2bec365909113fe270c5da860f08560c7424290db10a2215467988010eda13642e5805b22060d2c1d28a790462323a881c1ef036e06d496c50db87a6108c091879515c2048c979802893a32c1c98a92231bb2213450a8bf70b5220943f9c6010c26440a058c0b10fe627446b94fa388b62c9a6b9c65f0caa3cfc6b949d18162451c3f9c0b10caa1fcc1f8ca9115be2a8c0d78aeb15e61b2c582865b16aa2adc1378cd113f226cc6b983f1191633445018897140226b44ff89c30c1e1f7c3a28a4b073e47cc86d8fa30306101c35c89d1091d3e8e45088a3115a25ec0be92469ae71d1493043f1960a09bc548884915462bcc56f8ab719a2280c44b8a01135a27dc59c89f9176a183c57586cb0fbe1d14525839f149e29e41f884db24a60fa42e88a33038a016c1b543f187e239340c184070d72123c2b7845913a3116c6b943f1861626cc45489d10f1a363437d84d9038a3fc401d83f08fe702c43f98e749cf70bf44424c13960a183c57d882713f226cc5758c8b14c22a0450089ad13fe270c4498bff176a1b2c3ef8ea1182539d657d8aa3035e2bac57986cb160a1f7c32d865f16aa195455b826f15be334430789f913fe28044d98bff1126270c4d68c8b1cea298456a8e8518271d145258fa303a647cc26c90db18261b2c45088a31c7a259443f897b257a1a1c8884e75956e06bc5758b0519a227e44d98c8b1406225c50089ad13fe270c5da860f04de0f4c4248af3063a0c3473d8e7519d20ff422a82851a4e40ec02d837b0b96123c404818514661d141d4926e9ceb2bcc0d78aeb07a62adc1378b050c1e33444fc8bb513fe270c50089ad1366322c18e8e7b0d9603dc18e8cd11406225c50089ad13fe270c307826f07a61f7c3a28a4b073e47cc86d8e75030604bc247805b08aa28aa73ac8a1114639d4456897b02b24af286dc7c50e2615e49664e7b8d961f7c2138e4d1ef604b40c185cb0d7215bc2ce89790e8a259472c911114951fce3c98b551cf61fcc42e40b1835e2bac6bc8a150162436c60a4db1863236c243bc64b023221dc00750db960a2c1c2008c8915f6050c428879515c2436c21a92f38ab645de81e9176a1b7200c5308ad5104e27e45ff832d03a641b63a28a4a816335e450a81af15d62bcc36580b0982b2c1c5518d79142a240c54840b1960e2a8c5758b05182a240c0588a909af34bcc5824c15960e4c4458240b1960e1f7c98a8adf01621db43cb879522d6050455b8cd10c1e27e47ea8c3d14c2071483640b1a62a1f7c5708d7901624c5c007853f182935e608b8d7922d6097486d4d79822e2b7c5838ab719a2183c4fc8fd514c20c3467483fd02d6099400780590c9e05046bc5317816200e400782631ee14c5632b8a490f2a39ec12e8ae10f9e1f447b88039001e045c989c31907f94c469118dd9109a2854979cbf70e8a422a73dc25d15c239ec979512185720fe25e8c2f911b524a63628bd09247074c1cc832d1cc224a449189f916be236c890882aa54312b425486bf032e0dec00c882b2542149a987c7950fa2) (q (ReplayFast.packedGroup 6 0x1bac2a084d109ee1c4c3dc89e722d526664cc8a07a56e003a4cfc6ed04ca0c640e181f5041a1c5453c92ab0f720d5422a8d5a9333046418d91d486571df43078cd120e647bc4fc8801176a2f642e5832b10a913d656f8b0115d62c1c57986cb160a0ee427a8ab7133e28cc30a91ef038a306c4cc499f917e298c4ba89999b8e41ca27ac60f19a241cc8f789f91002371c0e28bb50b9610ac86141db81622c040d78aeb160e1df45828aa303b629848b3826d9e7227e20edc0f515be02c458081af15d62c1c3be8af30d962c143a4822303b628cc30a8185216e0e848f789f913fe27dc5008a03038a26cc5ec89c31856233c44b8cd320e22a441368ac713322adc8398801174a267c02d84f4933f088c06a8fe71fe6005453c889b14ee22b420082cb0929266685b89f913662f640c2877d0742280c44b8fe113ee30ac59c89ff138627945da86cb0c2a47bc0e282230b5a42c484885cb174a3e9465b805b08021a1c1a58999074e29e2136d0b713f226cc5ec81850efa0e8450188971fc228044d688cf13fe279430a86cb0c76176c1368ab70c32176402d80d51f4a494c00a841d03ed09b61d086150efa42c48488cb711422294835899f113e1a4400a91f483b703d456f81af15d62bcc3658b0701622c045828749077e076c4ba882523de27e40e289b3176a2f6466991cf156e36942e58fa500b6469a0edc1db13f2334455b910500fe09b21a7d15322d5076e3be8af30d9626cc5da8bd917e2334c0e29105156e183c7d2884d080220045b3834a81eb2c1407a882703b62984967839b14662ff4563915d15c1076e58280f5104a076c519861315c1076e05881af160a03d44128a7f104e2c1c3a48651156e18145638a07137e0d3c6e381db1dfd0d3e1bd8ac70bfa29e45808aeb160e1df457986cb109a28544da8a3117e2170426c88e703520d3c1818715181a220476c4a7f904e2a8c8ac83a10ca229e45198ab717fa1a363028ac681eb02c458081af15d62c1c3be8b050e9227e45da8bd914fe1a345308ef91a122a3456383c5032e18d400b80f515c2297e02d8f828d1b2c1c0d78aeb15e602c458089f913662fc40e2877d0e92297c53f8ac7160e06bc5758af301622c044fc89b317e207143658a01119e27dc61589ff138627945ec86ab0efa2c143a48223154641c43288a91156e36943029091174a2eb451983a121621a3473c85e50126023c5b5907b0396447a5b5c8a1114622b44bd87c30b363c9a346c6ab0c761a341378a488d1b2284451899f113a1a3400a8b6a975b0efc329903a91e722940d488f303ad29fe0d78aeb15e61b2c4fc89b319a62c1c0588b0113ee2ce45ec877d160a1d245038a61219a2a4477c8d09100649d495b8a7f151b28cc5468ae18ca22ada546c8011b7529fe530861f078a065c00b8bfd01ea03cc53c92ab00b6022c9538357056a47dc13284551afd281e0d780b1160e2bac5798b0113662fc40e2877d0e92281c52fc3b91a12306c6e34a07863a06bc0588aeb15e61b2c4d98cd3160e2c045f88bd90efa1d241118aa320e219443298a91156e10d48488a491f4a3d2c426841d24ea229495b825d11e63dc40eb81a3001d27ce03f91cf04db09b48b54923864e1bf245fd105117e138c81348bfa20a479492248b5903e29fa105c20b2389212e1c187568fa309940e146c38dda070a09dc13902760d121f8c80f1ada409a0edc1e5149102c63a281db1896076c32d81db0caa02c40ed8d7307e102c655181af160a02c40ed865515be292c1cf882723fa2adc5758af30d9627e45ff88490fbe1f44530923b03a63da4361855509b20c4c45a874b1096313c22a9210916b2c14525839f1825212e32f920c8fa3076c058843716aa191c3248e750f4e4c020edc74503b5010e021806e892f16cc03641db960e02c40d78b051496076c6e38a91092e1f444918adf1522371c5828ab719a2212c4fc8bd905011f4657586930d2a1a5c43885a900720b943e888bf0ca22bcc55b91fd1b4a22d441548bf87460e345198a79032e11cc54648b58d9627e44d98bd912b64244875830709b2214c2098fee892f30540edc1af14962c1c058867d15d62bcc3658b0503b627cc56f84970b7e22d4530923903a60e647b48659104e1db43c38789230227e44ff89f700ee26cc4e18c2b0dfa4bc445f8ac712ea3b7482c8d82917f1a7434f9316916b2bac186842b21b5125e1e980b10cfa06bc5758af30d962c1455b91fd19a227e450089b317b226b46698d2d0d662bec45a8a610732125a45accd1140226b44fb8c2b167227fc4e189f9176a0c342158941117e044408c879525d222d245fc30d0856250418e84850cfa3ffc6748a7908aa11bc1c681ff00720d6c34e8149117e2b1a4f9c1db035e2c1c0588b050d2a1a5c43885a900720b943e8865114962bac57991fd13e629841cc8bad18591f46172876d1bb21f4493449f3a3fa1a5434b803908de2bac57986cb061a10ac87e92a123f60e9427b864d93fe270c64741db835e292c58380b10cfa2bac57986cb160a1f7c5518d7921160e7c4d58a1513f227fc4d98bff1386334c16381db15be193465b8a33239e298420c81d310ef0cb44018c6a8c9b19f43658ab723fa424472686b1114625ec2ce857124fd076e582908b13ee30ac4fc8aa3160e194434a869700721a4c5638a4b0cfa) (ReplayFast.packedGroup 6 0x149c29f851686730a4c0ef858d001d0cde2ec807922d619446e5800f0dd6371492885410b1a0cdc19c864f051e20e46b584a710f11c0638287011f5d02fe039873b017d328636f870d0b1a078c87640bf817e2c1a179c81707563be205fc0bf15d5087695389f0817f01cc3a38ed9194202cc03988170c4a17d427b80bf15f6323c6768d2c817f3b640598073102e18942fa912f016e48f493640b380e6205c31285f50a0e142c1f8912f19fa3ce46e588131cea02cc10e92a70eba1d8405f837705860bcc145828d06913ea63198c04994301cc3a38ed91fc23ea40398fe724da18cc43783bd1ec6194c4078a49171a008c8038343051612a4258849d032e06440429263001632827f3c0731db218cc40c8f6324d93f86039874700e63ea476c8fe11e7234f27f0c63310de0ef47b18653101a203c5248b8d06860a14149828b0eca1da425484b1058214fc0c880389f533ea45834fa59f4a2baa7d4ca9115d63b640398fa58d9620fc5808ab71b4a2b1c913877d21ee213417f8a1514f226d44c283ab17e2172c65cc1c500b64ac231bc6371971244e48988e89e732064787c3ab1b960c2c677881320821bac9534ef99c8a434a76cc74100e53a1e3028ab0978f18145e38f829ceb45143274e35812a0e2c1ac4dd58b9633ae0358e3495370b2c3e18cea83c31eac0f0870c940f07ac386490f95360e24538411b806a002c29d811b0c9d02ce89780b3140d051e246848f0536051c4874d7f83ca29da6b9c8df031134be1428b449a4315048ee91ae98f720443828342988b0ee47874c078da63752228c55d050e1142601c3b903ba0d2a539c3b925f124b692b892d14e5108e096842297a314e49024a0585ce129a4cfc2ff081e414a4cec84317a124b617f895a91ef27dc59c89ff138627e41c681ff05fe2812262c77b13390fa632484c487bb1c5c1a988da835f04646908f7082b7008c8b540f9901e0d12058c0a9001d01ce05881af15e601cc3a482231ae62b7c07c848502b6399c5808afb0f762bac3b78b0519a2183c4fc89ff20ce26cc5da89e5138607cc94587e91692136413a82d5034a246448d887f11e23a840eb415b80e632640ad41f3938627943e19095053a1fa20adc0730cb6056c07c8d7315be02c40d78aeb160a01cc3a48ab719a2183c4fc8bb517fe07cc5308a3307362adc0348feb0cbe2d546dd85d1088a09bc6038e5909b62a4463d88a083e7056c07c8d73035e2c1403980b103e61d2211dce590dee17320f9cb0115e6197c5aa844504de0b9c96f82291522300c56f8ab719a227e45da860f14c23a840618a01135a27dc61589ff138626cc03b848515d61b2c0f992ab047617242e584d900b601ac1ee8ac7174a13047008c4f1146228434383d710fe2c9c100909487af1f0c3f083d7164d0f7695b8c45001d08ee00b8da5256e189c0578cbd103e3a6411d41f394c20be456f8ab719a227e45da860f1d422ffc4d98aeb1ce6313c3bf8f6b1142016c0f981cd0dee4bb20f9ca6105f20f1400b8adf156e33444fc8bff15d61b2c1f48d2f1cc213641ee887f117607d4101824314f207cc5a2800f014e24b4075422984ba2ff45a2800e82b703e40d7807301621d24114899e81f335cc56f81af15d62bcc36580b116022c14039874904462a8c43d8d7f15f61dbc3dd80f914c22b548b3901d194a47fc79389f913fe27dc50084d3038a07340ea81f50b26165c5da8bff13ca270c59c88cf0fd2338c16282cb09ee399c111860f1d0e386c51980170486149c1d9862714f23ea456340f996022bec3dd8aeb0ede2c1418e865b156e334430789f913fe280483389b313ca270c9458c8b0fd21f9c6718b4909b20b2c1688597034a075c47788f511ee259443f88ad1152081c28080f902ee117c343809d02b535fe551913515aa32646bf4e3580c62cfa6bfce6715be2bac3078b0115e644d4530916713f22ffc5da89b316aa2eb4742826f152239cc63c8b3f189e07346bcc77f25d935ce32a807289eb05240c4422980e606bc058874909ea08a26b6c5a50a4d33ce4048e70989f1b2c6274c998cc22cd2627cb91167e1be2622c81f062e02d4897864900b130561c4845f1a01304e30a86131551301e12e8b45180d160e87385ab0b061d8a603c2e725ed2ff612e8f70975b197c5a9885c96d72d5442b82e709512b860b686a68477128c11d4a8d938e2dfa4f3c291051a090a114c2292269267e1dc84410cb62d5433081e5258113d600b91350882197c5aa885703ca0b9c9848c450fca4b7c11041db86163a0c40f90d51c6a1a7434f8c0881eb07940144073835e02c43a48b0515e62bac5808b070d961df407a8adf03b613d4530832b156e01cc519839b0c2a391c6528c0713f227fc4fb81c5152226cc4e18b3919a634244019275133e279c0078a8d0cb24602546cf7104ba45aa53fd2b7001e04649648be1133311c48404073835e02c45828aeb16022c1c57986cb01ea2b7c3a481db09ea29841958ab70c5e01cc41292cf12ea3a0c057869d0d3e3dd401c4073835e02c45828aeb16022c1c57986cb01ea2b7c3a481db09ea29841958ab70efa27e44ff89f713662f644e18b3918562fc466990cd038a2a446848801100649d44cf8999158e25d45d289e7001e00ec08c831b00e6016404580a70bd229e434392ab1f3613f45b4835893cf)))) (q (q (ReplayFast.packedGroup 6 0xdcc82183788a8b33ac19642b18066045c327855b1b5e113433d83fd028236041588545001a09a2158c5412589098605986970d2a0ac433e874100722bcc0298ab717ca0ef45638da5160e2bac53c8b010d960bfc3be86330e8e256c46d8e7d1ec6292c4c789bf1362134c406880f17ae3ee46478cc917e22bec51984f70f7207144f4843f1bf20d0c2ae807104c2003a158c3bd10de206476b830b03620dc435f82b100712826548873b15e6298432a8ac717ca33b45044be5907e2c1a504cab70b5a1d045048aa3160e10243a38f39219528265808aa3160e2bac53c84090efa0bfc79b40d381a62c12383ce4d25fa1aca069d1c701a62bcc5308a9100a62c1c3a0873b1f49014e926913100a5034e57980d315210d8e3b791dc81a7034c0598dcd1a8e1d046e78b010e8e028c93b8be5043600240de81b906c6370c03d80dd180a21e4380914b1411034e5638adf23c21c1c3a391c701662adc3a08a611b9a2bac5808aa3149628e406983c31a321db496588110dda1bac4f891e580e2003a069c6030b5a034c51951e18e821d1c69e4cbb995e32ec6494cb5976a2f644ad8cb516cd244e17f8913195d477665689bd1991476e7ec8c8b0a61471e7108b049f5f0ecc8e34e219c422bcc3658e649c432a447108655160e1d04732883f05f2369446d8a0f1f5e4332634caa318d228ca8eac74724c1471663b8a32a38328cc6578a789c432a4418e8747014533861be8ce1065e073471051b79d42313a2b0c5610b5546ae22d92b8a34f38048bd88a3234301ac2e5517b8f0207545c85151863245ea7aac6051ea929b600b8a6c85e719541794b0b86162c2a677c81919dd0c5e0048316a0670e7c81940b5801202d242dc85b1b7110fe21f91508943144c250519b877e476a8a3c5af228d22ae17e88aa994720746514c558cb631528c2c8651f7a353270dc3931c35130630184c0a2f748b48c24d8182323602536c62f14d942c630990b085e7218c17949a386fa268a6b0c83f1ac10c5e8bd8120816b0c5c05a50fd88de43f21afc30d06bd3b863028ee0a01718248054b4d903e46aa42dc85b23351d6e3ad8b4ca2c3009c8b0515180464542791c30d1e45416636b9058a2c711bc92e4a2b804e28aa250c6e70941454e36991f28bfb0ea42fe5147907a190a648c2f7192122ae2d988aa83b70ea40ed514585ce4c2210bc81d042d071e36b81c6a25f0c3c91b4b2f90362cba651c6e9194544a61d691eca23f207c8e05111903e458a75cc3991d7137963768de483c31b8c0f04ecf8a9a3b3a586c31d161944361d29292a1db0c3c8d04f918a9a3e42098c15d026115662638558a05f0a5481750e791462284593905910fd436e76584dea18701ac7c150b78d0e41ee0be86b2a0b31f0c1008714a0a71f0c7e187149e031f0459349378f8e081492c40d3954606145488ddf14f2324c1c38095126224dc4998bb5119e255470080d31efa123c2348f009fe718942fc49fd903218942fc89fd0be93f9e3ce8a489fc307a453b4c958b723252649c2ff070e324a7d7c77d16013ea61be838114453c0600a840503ed39d617f880b149d34fe1de83c724c13286028813301092d9e17a8809017f2d9c1a240b3817e196c0594c4d907212c431c819a96d70eac86947358cbe2d5479f829310b902ce05f8655017e01cc38380b2816b02d482047078e7a498492687350e7a1c1c38089af105e29043cc8ca0935f34fc62647018e0e206438040b3817e1954039874701650bce5aa86610cbe0ed4624844505ce2dac2588475033502ce9308af300e61d1c03980bf150e02cc1798b0100a619544d78817225e189473a85f50996161432f854480a72a1c6248863077a198422087b116aa30d4149915300a60d0a179c0b300e602fc76c82f314123c02179c30b00e60eac40c881305e644bc73a81b7099e087276cc8611f51282619c8ed910322a8c5758ac71496489c55b8afb1e361dbc0e28cad1412278c02d8985194d3c6e57d876f195a3c6c5c84f0180e602fc5438b009db30c2c1d58c490ace40e41498b54816701cc05f8a87016644d4898886116023ce44d7ca9115be2a8c5258aeb135e34661698a791e52293c1c28405080e24d449989e503e625548c68d28935f2bac36587810efe29e452789af126a24dc20389c3135a323c66488a3244e15ec1eb4a8790be3ef45aa47018e7a0eac3808d1880a7014c0424a0987560dac86940bf817e2bca4d1c9a3203102fe039873b00e61d1c05f4337a36e003a05fc0bf1db20cdc5838a9116022bac5258a7914c20dfc50443379db202fc5438073066e3be63198ed6950f2c045838a91150e2baa67ec2bd0441296e01a8a5a99db1b2c575499f8ace1eda382c77d133d1a8e17c8a60866f498405fc0730e7602fa08dc6e30d4502fe0398747017e01cc76c83370f5a01dc0ad8651239e19648b5926d077a2e3408d880f105e0d0c14584a9096205840cd411b817e01cc76c862d066e1eb403b85d900f219648e780190ca2056c93e9229107221e45c68dbd001e046c2d5852709ee132c3278d6b25c248741628b0106723c0438943398f762bea19bced900e60cdc03b84ed09c61edc14a829319b6003c1878dcb106640e219bced9016601cc3168651239e176400c865922d601e419b880d101e20cc19c834320720a1c2c1858d0ed2) (q (ReplayFast.packedGroup 6 0x6ba1e3cc9917590c2640983190636003c42b930307e9034e563874115e61cec18483c7156e2b7c30183bd1046034c186842b068a016c6db81c50a4a329c4c38b5f0ddf2bac5f88b008a4b0c241e38053160d0f1e39d8a8724520f1c93e8adf156e2c1c93a90f70dde213450a89b514c22bac19386fa878f2b7c55b83091046034c4318c4916aa0a3c8f4873b0b5a29845758a7905ee14941bd83c707922cb65259021146514964318c4916aa0a3c8f4843105123dc41498661095212c4238846f0182400c62680390c721d1c406925b22a214945964a878e760c248988ab7160e208c06983d3150e1d1c9184a8795be16b4301881908da0c4c1d88be912ae37148b9808b03ea15245308af315d62c04365877d132613f427f8a87149630b44d889b916be2e546158895142e39e48d08ea110aa1a1c20f90e6950f2fa423690bb001e029c6898a33080231dc60888548ddf180c6538985142a48fa184c309158d17964c288e70a63172418183011f4d0fae26c8f7686132adc6e7873b0bca1bbc54383eb0c760c245798b0724ea16b49148adf0c0614c41e18aeb1bb243dc4268a15136a26146a28e01194e13640208a4b1466019c7f743098bca1bbc54383eb1b9e1cec41180d3061a0f4c1d5834d15be2bac93a9229063a180c6ae8b0721ee213450a89851a8a329c26c805b008227c40d183088a6349d42d692290c062bac6ae8b0721ee32d4426898f1352285450b8985139638046a28ca709b201045518afb14f242dc180888512e614c45bd87c50f8e22c2298c5311d9e2e726e7c7430ddd35766ec8b068ddf0fac39d86ef24fa1d1c5798aa315d62c045838afb14960ce46968d5d19591bbe377882301a617941868437001219845aa81df01bd1bbe1f5873b0bca208c06986ef10f21d1c4de830d0756206482089f1186a41947ee8f951b870d041fe46ef87d61cec41180d30bca0c3421b8dcf0dde370c6ea811101be07bc149885d156e489c78688351bb53c3639d83eb1b86208c06985e5061a373c37784371baa044406f8ab7038a33bc02d92271602329c4c38b5f15e62bac57d876f1721370e41180d31b8617926e7c82301a6179421b83eb061a373c08c8f7110260d7c791828510ba20c41a14dcf9046034c2f2843707d61cec1868dcf163e2adc6ea811101be07bc149885d15be180c18688131062376e4f8805b194e2c044c08af315f629e45258b9516293756186835f07fa009c0118f951539373e41180d31b8710dc1868dcf2469362e08c81af1e3a193a1f5c74107d52b5e3598aa3131b061451943eb8e76208c06985e5061a0fac40686eb0dda1f7456f8879001e2adc08c86030e8e3ce461a8ad7131a362c0d78ce91b9a25042404d8b82320c3421a833f0a7201646ed864e931b16b48ef903b00b614e4653864f130219f44c64ad79f2a07bc1488f708fbb10dc5aa8bfd001d0fae39d882301a6179418683eb04ca1f746c581c315ae3ce410f82bd057e356a56bc82301a60c3481792348fbb208c06985e50e760fac3ee81dd03be267c88147dd84ca00241868437208e44bc1fe8111166a037c92a910287d7208c06985e5061a370c6ea83eb15ae0d0c1a483c319420ff4674825d04c612047868035001e1f7403a8f2597a200a256bc435086614e4786800f0232267c3278ad71a710fae41180d3061a0fac0f78f9505260a4492a83f687d7208c069830d07820794786800f133e4b641f58ad70d4e34e44a08f1d8a7210d21f5c119061a4b0c32783eb0a72442c1a24f0d933e16362a0858d014a4b2c8724dd5861a10dc89a8dd50686397e41888129bab0c346e781ef052649548c94dcf83ca2d526e1c8191cbe368e6e2800e937b2bcc5518b0716022bec53c8a4b25760ce458a89bd1959351e36f879b0a72029469c92cb09d245da68cc30d086a40ec1a281eb00f600a2613c0770e192ef6797826894630b4c525497188ba0b2c249495790320c4c1b8489b89fa368a0e7c89b1142004c0e782348bcb1cec2f249278fd2255c24a45e594c22bac2f28aa2908f060435945e5958e2bcc56f8e51156e28c441180d30e8e180c42483d30c76292c1c882d3124e25544d589e312e21d2c2f286850d0e2ef43e18b27108e309c3bf87810fc233b678688a2984f0b4c1c886030d9616b46168d29136226e435688db112a12541928ca6977b0b4c1c88b470fde1db435684950926100422a8d7104522d522f2c39105a6249c4d581d30b5a180c4c18bbd0f861f042f28c2d1c2a45ec3f088a325a61ada2f2c9b1137630ac48385e50e2208ba5dec98307220b4c49389e303a61b2c2d68603168e39b43f78d0b0f02165c27e88a3114222744768bbd11fe263c4df8ff5046a39e4593809300252ef64ad8f071779249e0e985ad0c0626d44c28901124e38547f691a7046a01a484c49c993662ed48d3497193c60ce473689c90d9616b43018afb0ede25c25a3cf1d185928c65188a6092e31fa43f382d10596165c4b886871306342c454802109fa24444bb85310ea2093479280010e2a309c62749718b2e1eec36586030b5a2c9c6f7890b12e201ac4c191a1168e3b3c4c08751172a3c945a44be58a82021a5ebc6cb0e2639b427e84dc94632c1c3a08af3156e36949138aa315d62c0420c877d10aa28544da8985146237545f8444d889a267a35fc8190626) (ReplayFast.packedGroup 6 0x18840598655016a21bc70f8ed70dde0ac205ac053014e1a4c05988170e0619543a080b5061a204c2668747061226f41868b9c816b014c05386930166195440b86210bf21c0c05a8ab714c2142c28381db0cea455c0078319102607040de9203007208fc23b8b7a847f0c643eb83f707fe0a3439c41db81161d5c0ed800f254e29e4964831b023202a46c08fa905ee11545b28357080224c45ff8c68816b1a4c3818621102e3044226850713fa440415840a780a6029c7108a0914c21cec13040a78e82014c053886f0e8e02d41868db708560ef48b191a30e7612c41a28f95032e32841fe40b580a6029c32a86331dae1d1c39d83b4814f1d0402980a70e8e08fc3a180b50caa26f205ac0530b1a268c05a8653086a1edc0118bfd12ad02d618680b50dda1bac00781191b161a5434b80391f5a0ae45fc8b6493471b7c7f380b48e871d1c05380530e862a1c32984348e8708fc3a380a700a619543a189bc930f1b4c3a747439a8e4a6211fc747014e0c340298ed907561cec79c927d160e2bcc5808aa315d6292c57d8339195a3a944f040b5a4aa2922053c0b5014e115402986550e8e2c1c5798b01154629e45308a4b08320b4c0ff89a284273c7c5b240b5814e014c40c847908ee1d1c11f8655042600e434a80b5130d084e02986550e8e20642929275160e2bcc5808aa314c2292c95d82128a4b0c4c611423f80a61d1c053847708f21cec31b886100721a5405a927d24ea2bcc5808aa3160e2984525821386723f2205ac81903b5029e053873b07a6014c32a8747245d029e39d805310321d1c05a80a7130e0c4c40c82631b8a0ffc08c867a814f0c4c40c8637076e21841b8837312a60adc053800f07ee371486f40b58e8e0c4c40c82130caa02d401c869525861d0a109c7470626206431b83b710c20dc41b980b5043606ec053823f037a100408885250426432a54ec5ad1f712a1e1868ce907ee044408c8f9501bd255e1498a9c8e872c7c05d8379037a086a130c26115211afe16e930c8be71b7c12e8f470ed1163643083c685e72bec5728a6084bf0bdc868423f86260ffc12f81b90d7e424c4ab41db862637143ab800f02324b0c327853f238506be069811725862a6400740d3806600d45f240b5822e0c4c23c8f2f1491014e06982f301661a7c34e81af102e08fc31287410e7648a4029803924fa1eb469f874700ee1d0c0ed80b508e600644a9800f0a0e149c2af85aa80a706bc179805323a908fe06982f301661a7c34e81af102e44c431287410e7634fc3a385f324c22c1c6e58dc70b1a37144f8823f09ee28665808aeb1a2a323a4e0cb010fb31df4575458d90220c442c6800e8be700e423987d912a6003c375858c876b0f4c91742f38be60ed43a382f30e821cec914927d0e8749d45808b07109a2bcc5258a79142a0ce44e045f38e82034c0d783b50e8e1bbc2f982f307a6205c3ab800f1b8a4adc39d830d09a648ca377c625102e17d42fc850b0a0e1d5c00792a7259211bc6c0467b8eae003a2f9c69f0d3a420496443b58e8e0bcc0d780d3102e218c898924d10b6387c8ab847108de18947498a8687631bbc57943818702332a179c1af08da0bcc42d83130762034c759801912ae1f6440b8b1f037a003c10d8dc50992133415b927507ee100456f8ab70c4a27f4293867d0b262c1c4288a19135a1ac43088a3285e7034c0d7881707622fa405b846d0fb20c4c75983b50fba42ec01c800f0a76143c327811105e619ec2af85630b2227a43a18674835f1d040d74059861a204c3ab800f0232362c34f85f30072016419f8b6498231b8c86b4b65a2420ff2226c5f90bea02a42838b6508992fe678e87668613205c186881306120eac05a90d3036e003c3708cef1f2a32846e14b9d9b96204c6c5800e8eaf0c6476343b5902e0ed43ee92068e0316c476f85d0856317d42fc82b10a161d5a0d7c1af0e021d1c5ce8adf1522377c5798aa3160229e45258a3317f2293a5cec7470e0206bc06988170c522a449308af315462c0453c8a4b1e5228e439d8a4f070a0b4c0ff84011b962bac49889350d9626cc44989c319a61c5c11792b709ee071411f91e68e0306bc06988170e8e076c930830b0756434c3808813016a33bc0db91a483b7189440b80af03b6147c2fd41db902e076c05783b7016a496a5bdc74713791d5e77e8363a1f6193a0d7c1af0e7648a43ab874706c52dae3088e1a950f17e41588efd0172193c01a90fa8eaf1d5c39d81af01a6205c3a3898795e62a8c5758b0114962bec19c91d31e3629840e28b6a8fbb0c4c23b90e28eaf06bc39d922901a61d1c184836395d62bcc5518b0114f2292c57d833906c50fd63b78cac86fb0df43ab42b18bea17e42658efd0c9d06be0698817035e0c346e58c23102637143ee800f259204646c58be10d3e470c01c8fad04c63dc421a84330a72267c3b341af8e760f4c06981af10921d1c15886eb0dda0fd400742b18e7606bc42480d30562261c00780d3102e435a4c3c73b130e06ba158c31b0561113686b800e87eb4b2408c8be1238648c2158d2c902322f841fa811917c20ac46d7844d157e00e24c3c8490b1b11342c64525852a114a1fac69f0072098c9398f71052a267a0d7c0d3035e2c1a184c3131c8a0edc759869d238506be40b83c706120f1c4088c57023221645f083fd258e))) (q (ReplayFast.packedGroup 6 0x16ac946890f1f8228cc4238ff080772bac57d906703a207240e2876f156e2b7c23e8561121e28cc42388a1114a3fc472c83eb007641bc946490f8a1a189c74883bb0a4e03641a5490d9a0a12863998a4a853319f4584882513f227dc4d98bb518562c2453c8afb15d62adc6d28ac72516419c73c91c1038a026c14c8a611dfe4a3454882ff1b010a668618b3e84e72c14580890f09422c1c13986970d2a1a4c355863b15e629e457d8aa3158e1b4c19c8baf22b219444fc89ff13ee0a6455b91fd13ca270c59c8c2b07a636b448642738de219f443d865b248226bc9468afb1a6e2c3c13987bb104e461c36989ff14022dcc55b8a7915be47f44e189ad0bb62ec46bb8d00921f2c142508b01160e48a448786930cb62bac33e8af314f22a8c8fe8ac7104a0ce45d7838913ee47fc59c8c2b17c9243e32d8a79121e176c914867d15e62adc57d8aa315d62b7c93c91fd19a20ce45d88b7b09b613644ff8a010b2e27944d685011b5a39348df490f96122bcc55b8afb15be23c456344a196022c1c2508ae3121d2eb62b5874c921f2c1432d86f10e1e09cc4d7887b0d561a4c34a869705334a3433e8ab714f2377c57d8aa3152247f46d28ac700720e248ac82ff19763e2c14c89f913ee280c5da8b39112e3df41ab809b013a243a139d28d1a6e2c3c41389f913ee280c5ff89211672225c53c8ddf15462a44530827306a92b8e25092410d7621ea538d0170fe1243e4138a03112e27dc6158b3913fe27944fc8bb50db61b646a0888511ba22c40c487bd182a427c6e844a196022c1c70d865509422bac487831d15f62c143b786cd251a19f455b8a7915462b7c93c8a9123fa334426d84d920ce27e44fb8a0114062ce44d688971c9a328a487cafb15d62c143b78b0f203a243c55191b914c1128643d84a11759243e6e68aaf15ee29c44878ae314b2354417b8dda9b9b2bac58286cd161e209c65289f917fe2adc53c8a6119d6421a250c64916aa40bc14483fd1ece0fec5a884810942373270dc65b160d28be1c38a2e9ba318146e888a115ea0c0c43f4dd19efe3c9c2aa8ee086a718141c4907706a528ee488824c86a7181458b89f718562ce44ff89c313f22f641c489ed06a5288e51d83a3144530568358d490fcd0d4e5ec907f0c0a16b44528c151eee201c27e835287d726cc6e883eb1b012436369871509fa13fc2d6893717ca2434401913908be41d2486c9c712b63ddc4868973260d2ebe3898baf22b1376e67582b4982b16b43028f8b0daa1b5c57a802d182922be2d68383233a27e44fb89b3176a2ffc6159171218638045b68d13115d037e53e80de9bab0c341a24c1389a61742547cc13144a183c5144a8b815a3a5a542ca8b150a41cc5474545976a2ffc2a285c886bb0bfc6bb889b192a350443f820508c2026c1ae4d5f8f86357a6e7d27d18d9370e3c2841f10a93606366901098770e0c6c04af5914a22844428d4101363bca496d22915ea24b461d4961904a27fc4e18a67126e258249fcf81127d34fe1428268995f07a4608c3bf06852db627f8d3e91e320944ff89e50f7616b436989f71856270c5d2889b169227e4689820516da2c9c77488f1195e1dbc83389c9182125ae4b588f49b5b0b443ba87e89b171fa43f38f7f202d360617b8f8a9abf081484a4bf9861602ac5fc4d47859e1fa26a0c8ad10fe026c7fb4273880631e4716827307c134fe3428eda9a2f016c5d14d158016141c8a443539f360d4c38b4d138d0e3e3a588c389162132be343888d12c6436c9734be589fa13fc5f28b6d0bd1321e20288a2984f0b4c94d41cb8c0616b466889f913fe27dc5008d07176a270c61589ad1dba2bfc6538ee91db632bc70286b3013a13fc0948ec30396416470941cb813613fc27e809d16d233444ff89c313f22ed430185ad0d9638040e587c321292f5e3cc8c26925b2a2c421892c92c31eec55588250ede419c4fc89ff136627944e18c870fd22d245eb8275044a258416a4d018b621ca44b38e230a012f962dc880907122f9468041cb89fa027404d90e716521e040e58c3c994726cc1c482ff08ae3f044ad83551f663fc48558f6081cf12b407384a89933005c807436386c6193a586c72b00e50b8e171919e94bb40bc8af4585961a2c3c52e43638b0a132c1b14c77878a36b262bc1e320612f0638681c50ea72f0441347518ea21d4a626c17b1bdd2e167888b851f21312693e89b317b2213492f41c18382204a57fc5510d612bc657f8af115d21eec5bd4c118f762d243f48275222d2ff60f58e6e97f30ea41b94be588be2da25dec82516e243aa08ac11506c51d463ff8750973b29944144b7b8ede398c41242618dce098401c4b2b831a345a58fc41905692c660c1848e95cb0c346938433050a0ff241dc9b517e1067609e819c869f20ec3dd8d5e80ef01fc1e1834f0c6201dc58c4a87909a282650a8bd91322431c2f649fd87824baa4decd4113e1268e3ea876a92af04ec0ce431b8066003c18d87d68fb70a0c13447d7977a0ffa3dbc73915451d0e20c8aa28e732c046568a4a8e072adc8e28ac68ddf045c1b1462184ba1e5c3b2458d8a7e1f4c5c045118b121614651444d84b20ff21dac89706132a8c71b8a4a85632d946c0428d85821f6a130c511165508fe8e98aea83b71cbc05340b596022bac3b78afa814f014c05388170d26) (q (ReplayFast.packedGroup 6 0x113c073c0730d49037628385050d4d02a600b83c5004a03c4038807f06822b4c0078c4301521424029874501b9014e029807281bb009400b83c501e201c403f834115a6003c63b818d0a0a00e47ba82e10a0e14242208c4301ba3024251846f1a3a1d1c1218e5b038a2bac584892d15f503760128c77002e0f14078807100fe0d04569800f031a141401c8f7505c2133428385090882039c431882101ba0cec40940dd802e0f1401280f100e201fc1a08ad3001e141c6218c77031a141401c82e10882039c4318b0902622fac2848f75099a132c27b8485242e090c39f82f5057e0adc3b5928d15f62c0457589611c3e360474f8aee8153005c1e2802501e201c403f834115a6003c2208c430bee38b401481e5228a485c40882e70fca1ccc11082b70e8a0a5c00b8221057e0adc01b914b0ac2335c39f8747241d00961e2801701ba1ccc3a38073076222fc05480af015a0d04012844115a6003c28384c907e245246178343101a035c0f2823d0052129c270823904d6149a264c0dd0e661d1c03983b1117e0d0401280a915a6003c2838441015a02bc00b844f00721a94170886925b9113e01b85810442149c8a284e100510d3e2b38672804b00941a78239876202b405487330e8e01cc06e8341023a02bc1e28017089e0b8415e8243228a0774014800f09c214dc283823909a1113e01c84830a1610ac18683fd04ba0994014800f09c236a21a7c02501ba1d1c39983b10e7e22fc05680a900e61d141e280170f5a0d3c0078a8503ba134c2908519089e082c01c8ab7160a44ec33a85910d322b7c6688c4913f10d3e06e8341076202bc399874700e6005c0068507047209ac29384e1171a00a40f291451f5608821a0c3c500f60b0e0c98da084d7148426885570afe151a11cc3b10a0e02b405787330e8e01cc06e8017101a20442648d150a4e160460491450d4a169467a40258e8e1ccc1d880af0e7e22fc05680a900e61d1406e83c5002e29cc542800d0a0e149c2c98ab9004a009c2d2859f0aae047401c84d105c220343758d15166649f4135867d0472368425384010682090c0fa82c3141a28546638bf7069e1ad466886ff15b11ad657e8aef16922bda1a7caad15620d3c55742c396062ad456e8af90c1e2bc211cc8110d9205cc06b91df068a071411c840105861ee435a89b317b21bec5068ae88d6b26a44f087e70d6a2b6255cc0dd078a2ae46d081931ba12ae61e2807b01ae2b22542d027001e077410580390a16149c2cf8b8d068529ce1d880ad015e02a439987450e7e0f1400b8a7301ae064c54280391ba2138400781dd04152a162698037150a00342708221228a00a2542c00f180610ac7eb4a73876222fc39f851909a61d1c39980730e8a03741e280171b42016c03d8ac909c24a9c0d18ab7160a44ec595887315be12ac3078cd1085630dc5428c3913ee20142d785b1142a2b3c56587f31a550ec6399874700e60f141d880ab061629cc55c805b00f6035c5628cb118a2134c55b8b05158e181470f8c36996316842d2803908e62b22628c01701ba0ec41858a730e8e022c7228526958b0ec41858a730e661d1c039808b1cc52ae61d8830b14e61ccc3a380730e8a1cfc06e808b078a005c6d0910d02e6065c140c281156a2c245558ab315622a9c41e907294e7037403f85d90ac629ca1d8c0dd076242e403f818d0bb203042b18e1a87631ccc3a380730e8a1cfc06e808b078a005c628904f018205cc0cb80d706222c246178adf05022a945598aa71fa632c4412428196122b7c1408acd158619fc6788fd2850320944fc89f717b230ac14083b11ad22b1455c8e6f907a46f26b4c825140226b44fc8bb51f3213dc6a28d690d71398e5848ab7160a2b1c6fb882519623ba2628c74701ba022c1e28017031a368403d8c511c8b13dc71bcab7160a3e645634aa98b962ed44fc921892c32c245528ab3155a2ac44b08aa898a305ac5648c51254e38b62708e2298a305ac564873f18a2388e2af85269c43387c2e54c51801a314270fc5af0b5a2ae2595c5a518a2149a569c1dd061e110490b4ac9971a281401440dd8e6603721d8cacb15b23f4c560428195922b4c7e98abc81bb0f1406e86270c5e18e41d8834b080211042158ac7156e2c148ae89f917b20a0458343b183d20714313862f0c720ec470f862701ba110488680c102d608f45954e1f83d20714313862f01ba18e41e28311185e0ec63a28ac7156e2c148ae89f913660ec45834e1b862229ca6e8cb8d23b200a2496cb0520ce24b26e6c39b05fa01741984d259a4a30f26cfc5af15a13556220886310b93506430885d0cd23cfa697c80906060c042f58d131651340632d81da99771aac2ed8df719ed328e407881125e9305636f8f470e1a07ac0f18f0b22792dce69791ae961f1b746cf4ae394962bcc369833917cd243e06c85f6921b3dec197403b807623c6392807287d736946898ac685330ce47134273829605241ab403b960a2c1c139865500762c04575865b090a48a45798a7915f62b7c55b91fd06722f9c3b78cd1176223c48338b7b13f227fc2cb89b313ca07cc94587e909b209d416a8d550a0100ee139865b16020a6434e869f0cfa29e457d8aeb15be2adc8fe803920ce1b3466881c513f228044d989ad2516322c26984d9121a29842208733149600ec5aa865f2362) (ReplayFast.packedGroup 6 0x2161de8bbe80e33d0c0388081010a00d40cd80be810b1c3c0388d4f004e01e47a185ab01be003c04283430e3a0a4c00c885d0b3e284a042c0710102021206fcf43001a44bc28b80190bae149a05fc0711a9e01e40278037017e003c89781df06860ef417880df10ba0a5c41881c081bf1c3c3d08a40817f013c24e80370e1e01c40408d4f010a0d0c38e91a30526129c42e882f1b8a2902042c70f009e0ef41e088351cb62902038c3451a9e20d48b0404f886e0c3456c8085009e01e45734055806e1202027c35f10be2b6456680551a020214004886310c201c4186843713fa32840278b65017e11ec06f87ad090225047f947ad80e22b6443080851a0201541af89fd0012328405f870f0f59037e3878ac701be1eb63a38f3888f7206440b883686bf3404042800915b2218418687ad06be02fc36f929486bf2b6421b830d010a014457340bf886e11ec1af4055861a02fc40b881300aa1b745794055817e205c1868085102634040048ad910c201c421b805513fa328403a8ad306be1b945794ad3804e19ca4fecd01010a002456c8861061a10dc7fe847b804e008c339405590be021440b8d0115b2218c430830d086e01e466d861b0e8e11ec6778f9509020ff401b805520ad02fe05f8ac68f5b021421b8cdb03d6353a05fcad910c234046fb808500e20c3421b8acd15be2b4451985b5030a182c3d68ab719ee1acc53c89ab0756261405f47ad8c1601e41a283ab0f59217e0428009061a10dc5f5805114563ff241bcac701bf37dc37f921315be29e467b8a32810b2b6442f886310c201c418684371a0240040428d4f0cde27f4336828504b200641a18a29001e0eac41b883115a6204c01a84cd0b56149a042c0df036a003c042814115ba0d143708e5e810b0214573c83506892b665738d0115b12b9e21b885d0ace18a4186800915ba396c0148f2300a2458256ec02302823ff256cc43710ba159c314830d20020a246a7802901be05040da8ffc95a70c3408e8b65090233a24abc30d086e255a038c747061a10dc1e1834500e240b40ed834320021cec7ca4acd90c62a8a4abd183208d18a6186843710ba2e9c5ef87ab026e29f40f1835e8a3f18a44ab80af0a3e17da565c44710b92b26198832d025a09fc7cb4ac58ffe200c5e786fb20c20cc4096827f214927ae42089ea95871e6436f8ecc88c30e344fb8b3903fe37d4230846305fe30ac5cf903511ed08ce4fb8b3903fe0e344ff89c30e2a201c1ac835502aa1b5438c81251126025404d8b2910fe38fc1194ab98cfa32da28cc519057d2ad62d78bba85f30be45f14ab38b52149a557c02304ba452a554c8671b4d2a9e3ce91268db316dc36c895a954b187c28685f6952f0e2473f4a8580ce172a541c81719a9255e1e1830b19ca3acc0b0895694e711043d1886710b928a62b1834914fa175c3394a2799f63342506c05b00fe172c55b49fb97ba209a263d02f02861bac26345f1a05e050c375870d098f158c26385f10051274e275902f0e1908f64158b7120b508e61dc92ea80072f645da883d0b5e3edc42685c904fe04b42aa88a111160084461896313a6000c0368325047208f44ad4003800601047b784de84732ed42e485551d4208e443f49e9907a000c01f91471de215d62ba8532937b101c64349618b6a32ea496ca9714d628a46498a828f6727c402789bc8f5b33dc53c478b87fa0fdc0b38fac8dff1bfc70f8aa48dff387c6b146b5944e2aec6668a948d4f3a8c6fa4675886a13b4882444d863211322cfc4cd2529164638e80288ac302543058fd28aaf27a465492da8a8f2b4489d8f348a431dfc84445198f423532284ca7915e607fc85644c983d600a2227c1d30efa3c5a1d8c4b50a010d065c887e9215609d4112836485c31a6488d42bf90ba10e46a64221815e0c4c1d4843710ba43541a283430d7601c40d9822085032ffc4ad8f07066a0bf4135c87f082e228211ecf5f0db21e2a11ccf0705f61e2c105c6db12b503ae817919081d321647a140a999721732029cab71b4a1732012c7330152014c313862f0c720f1400b80250882148c28e80eb1ba200a403880e903ca45145698ac914ee33f2075c441078a03ac6178c030622003c2ad813081d701cc30080ea8263204426840eb80b62adc70f8aa881bb13448f24025804a0f1406e805b01d605cc39f80530c72189c31a86010e8a01cc56f8131104a28044d68df70d6504c656f8afd159a2c0c5738ac30efa19fc7198d7a81cf1b2c61e40dd80a6189c31786390c022adc5828ac70b5a31c441240a9804a0f1403d819301d5014e01283c5002e03c46218c7700b601fc0388173031a02a406e820b01ce088439980530e8e04c2110c7b30bed082e06e802522361ccc00b83c5004a03c403f8c4300a61d1c054802518ee05cc00b83c501e201fc02d8c4302632c2439f874505022b7c098882513f227dc4fd8bb5185638845528aa70bc6478a098cb0915662b345618e210cfe3d5a06ec025002e0f14078807f00b6310c06e858b0b021ccc3a380730a4e134c5828ab715be183c6cf8c3681bb009463b818d002e0f14078807118861a9c07387b3002e009463b818d18860372073c1dd041600e206ec6a7241617ec40b80e68153009463b818d002e0f14078807100fe0d046218ad3001e02a406e8e2d0052079458587330e8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4772528ce9914a11a9e1a686a6843b409c10e46038c062db218dc11306352586308884686bf0c2c601412186262c0a087c30b06bd003e087800e80a30144007400b8016048208ec00b023902f600580bc8013002408e40b9801202e205dc0090175030600480c092af0e747ae479b8a16189c2fb4461908a11823c8c01716391d0e345809d1dd1015e02b80bc8e47182c61c4709976e368a207cac715be29e4551896114650ace25882b30955046e7a3811b15ce1c8c08dc11b00e50aee27292b68237255c2078fe702321e7408d870905762c12384cb0909e2417a15dc799023249ac3b68c6c82371b7c08d85411a42144c90382bb1345046e36f881b1026046c812440f82322a443cc8fe7081e1e743cd90230145103e3cc8fe702321e74384916b0eda2c1c5488adf156e29842078a268e13367c0538b0487df1a4c59741cb8b5a18146188f9282331e7408c916b03b504663ce8a49160a367c4ab87910e1204647a3879b0eda1b7c55b81cb144e2b7a0e5c1cb255604448788ad48397044409181cb21e21d0c53041cb96ae05bc200867d07de2d9401c8be103950fbe323867d07de072c3b582c1240d2d5e200867d07f6098c90381cb961220a44fc89f714022ed461589ad1602298456f8a79158e0fac20c81cb16ae061a5c0ca991d362e026cfc79d22d5255e3cc8b0682333d1c088811902862b62158c829160904667a38111179a2d443ce87990232003c817814105611c267a3830d0e1229f208cc53f0c9e04dc08c802909d2003a170c61f05c101e60a08d4f0cb601e414289569b37202430785ca827b11b4218813d10b935a628686271d2a00ec5444d459002213209ec567095612a409e828f0051061e3048edb1a8a0a943588edd030e15b446e89650a05358e406881106ea06f482042b38566468a6aacd911161350609582a486d701fc1b54d1f85ee1b2c1bf8e389a3b10ac60d9163234612c233ac30d0cea3d025a0c6410c7a049c25b8b4093e727cc0534925872238c449282cc96df001c5b74939927233f63378e5a99ef0bdc0e98e5299e320f44c08985122e285431e86411f6e152c083841b1d4d2e1e4ae8963121222b443f8021170e1a0c2de8e0e99df01fc7ad4ce589da10d266dcd01160d335e4088d1f1df5045608a864f2566472208ac00b006a0452188c3112351058625884a902c2400a66ac5f91e9a03b2666ccb91a0249d265dcd4f0f5640a265ccafb10822b4210fc2bd043d113e1c88b310832113c50a4cb18a5a45fa33dc4570cf532a60b68d9b0bb1327e56385b515a1321e5308aeb15222a8c5258af31c120be262fce55114906fe09b901307f206fc13446a38d462a42596cb2d14c131466cf8ab682670c3421b8ba307fa01440998956989b065c43884b097df0c2c1b98bef02be04ea42dc567205e216a177c313094e0bbc14183f685df0c4c17782af07ed110e6a68443221d312617291ea866b1b5c4ad81ad0e2d09ae7f58fdb04d60cd2621c6e520992f5e36f8ea917ae28a261cc67f19ed26be43d89ae97c71acc62686b0869f0d3c42e4ae988922ba23d0c8630882355472d87a117c5305605f902f1a81302e03d8eb4980701ec1d48344972718a43cc8ba71726050c60a407580ea003a5f6c4c906852fa625584b105660bba5f1c141077a1d1c6da4b4f8ab6158c561421384262d940df8b4e90f320e43a0887892c32b44305896097bb3f6c1988feb066a0bf420b8f50977f229462f8f5085030e440e986cb13662ffc61686fd1fb60cc42aa84d9100620241404bbb902e07d40ff8a79076e02bc1ba8e990a0e2c6a31bc8610c6d2e863e0927f0fcd2df63ef8739149615c46944055806a0152497caeb15e629e4525837f05ee30b44978b5a90170c341fe467b85fe202c6fa461b8eca16243b441678fa62e8202cc30d00b2059c3728b7c80b3205c186803704c62d941fb847705823bf433d8349068a1d5c409805903de27f4375861b004e37cc0ed854280b300dc1868757102617ec0f789fd0dd6016401385431be519ee1868b65102e01446e2867a82cf0c345dd8343068a3e541fb83fd02ce2efc01c4bbb9776205c18683ab15e23e54132834910261bac00792a700a20fe45ee803902de3fca5eec03509012efe40b80510266328408e861b0d3a3c3c8a14bbb902e0c346db842b077a3e541a283f7106e0ff4236846f0072328477e861b0a1617ea5b8cbf118163d72595c3ad17d10cfe21a833f1617158c2ec4b0388ee3ec257ed2db22d52be61e48bbe95ef013c5484341a2f61e041a04af187fa0fdc0b3848095df26cc5da91b695d311f442e4ae78cba029a42dc3f920aa04dc014479f886236e4431885b0f3e466256ed18107f12b6e21883f687030bdc1c041c183822c9a0cdcaf3154629e45258a4f152104ee09d819a95b309949894ad39da235ea566c6d51c812a3e5828a330c262ada509ca8f15b527f614981ee9217327c7c2485f901e0d0a41bc47107ed20c640886e70dd24794617438f94660e3c53c482f8a1a17fa3d6c3b91bda2e342c8471d909a2c1a2d5cbf712ea20a22cfd13f156d145e8c08471095911ee0cb863518ed0f063b6877d1b722c1a1afc3a91d6508660d98218833f005c74180af197a058c0cf42f1878a2fb2152c6090d6507064858881020a0a9206fc07f200e44fa05fc66b1cb5) (ReplayFast.packedGroup 6 0x292c5838705160e0c7439d92308fd71d943b485890a851ede3a0824b14c21fac39d87b68fd7382489d8a9110c224e23dbc665089d1ec66288c868c631944053452f8cb6029a24cd1c307ed0f660ed913a87570bdc46d42f39c0e18f2125c499047e298457d8b01075628544da8d051cc908fe1d58a0f122e285c4e589e5142a26d457d8b0118c633341ec874714961cec575876f16fe3f6411f8b070c6e416c6e981c50392074425b854d1b6e2a44124824b15be3f3c3f3859705e616fc5c2851f970e3c42179cadf160e1b343b78ab71ab21cbc0538ad118a21a0c610424b8c663d8a11fc23f009e1d1c1ec8ed90c661cbc318423f809e2a446668c6315f60eac50b89cb16021cec5758b7f048e34045688fd90a5e14ac12580ff0e8e0f645078917047e16fc2d78ef11bee1894042872f0a3e0bca31bcb01195a2a8a1ecc3ab142a331c57d8b01102a20645798a79162a12621d5c3ab1e162c1a1d5c3d90756199455b46319ec629021ecc73b07562bec11f8f01160d08fe55b872f047e0f6424cc74714950f6657d8af31a02318c1ec8c9f044618c457d8c6309322c045518e650c621dbc5a38ae714c229e418580e918090f665798b01251e2a8c39d8aeb0ede2d1c5738a6114f22a0c18580e8847f2adc3978af318c62c0457d8a330e8e292c31b83d9158e205c62387b714c21ec439d823f15451ede5798b0114962b7c57d8c63009e02145518a39073a061439d8aeb0ede1fa449389e3080226d48348c9a87b334043a3801914962b4456f85db0cfe16d431687b714c2013c1ec9291010a1104407807087b32a446318a3315be182c5808afb0da6342c27b8ccd15460e740c2873b15d61dbc3f489270fd627841ec8a8c8f6f2c045258afb18c61cec575876f14f630b231bc2c50e5e2bcc6808ad1156e2bec580822305a62a8c31b87b10b6a18b424cd29109311ec65308af3156e311c9488a79162a26fc68f8e648c6f218c1de844102c1126653c8afb1602333424c8a4a85e72bcc6668a41009e0bca1d5c5bf03b62bec31b873b15d62c043b785bf18c63334628884d160e1d1c52583ab14f21cbc579849985e6126457b43ab903216fc6288aeb16021dbc3978af30f62298402783ab1522147c431890113a5147e1d58a4b1032314456886cd16021dbc5518cad13c6277c4da8c210df619f46fb81c50a3e434a3d8ca4b15d62b7c61689b9136622544f08c75146624043db46378b7e3c2c66d8b0715a2314439d8aeb18c62c043d88ef914c22bec3b78aa3199a1cbc3a38af314960bcc616839103a618dc4d889bb146627145e580691fb22edc297852b04d53be6027872f0e8e3b6451c47b18e761d1c57d8aeb0d9a2c043b78ccd14963be453c8cf70c661ec45304f0b95f62c043b88ccd10993c066968aea9dff194456848759db621d44c74e35a5460d125f7cac71c6a29e2054c9b3176a02a437e419d8c62067494080ec93a70c2c5f789d308ea04ea77dcb011ddb0ce45794c6396020ce46314587862602bc75990411ac609948e1879b1d36161c3b5451990c2146239ac7cd0ec91abe39a86af14c11cd637885bf0fbe1214411840115220c3432a8b550cbe2b7c43d8acb19a2458439a9039051227e402d83fd176a3e0c6508ac7077e036c74887488d5f1dbc3668417072a329459f865515be183c742441f883e1abc78949e7836200e4502820f13cd3b464f58bc493a71104159834291070d1c4e9834a84eb1f9c3f882750542220a767cdcb0e11274e40889d3204d07866a7844703c12be63718af883c319bc6a78bdf03d607841a48ecd9022409c275c4eb0e1907866a781eb0cde2f7c2eb870d03c22be2763c7810df5165634085950d613ad601387a921b9113e5838aa315d62c042278a4a9d4f1b949714ea38f863c0274fc2c125c91fae4738e7d13c6134c6b387ea9d2f07fc33d45e98b6a1a2c04985e899df0efc6774e95903e1a6c7a44e938e2e0aa43894d4187523d021edc67f13f227dc5008bd9185626b4428827f127a18242da85e91a820a944ad86410292011c45083db23a1398e776913e8a2b206c28a4e5f822e2cca729c8d51f39082e180820a9c8b134c6ee436786160d9a720c1b1021d06564388b8d095612a40ca82eb005138fe17f838d1641059671f8165001138fe6f3816502392c5e3028b168a2b185c28a85f499db1ac4359855319050f5e3e087e119da0f5a719c82517b6364a619cc33105538b63118b1a87070e0c21089fa85e3065c43882f09c433e0c2e48ea11ea5387e6c890a88e4716d439140bb82d602ea70dcdcb254537ce286869315112be637092a281d703ac67e49859a5e0d623d8c8611ec60ef43d849018c722be22f2c611073a261448085e51c02172c1668067114936e60e68ba11e0d36d640090a0921b200c035890c9b5315f415088ac9b4f43545ab820f1d01368e6948f192319367e2d7883d0c8218f44f48107005a14ca690c69b015a2a9261cc067197d30c63c0841503aa3c52601c3951663209c5ed8b3097c3058c01c4003976a000c7c2419f8766189c0cf4bb785fa018c1984ba1900220144048e60927f0b4c63e8f81127e22b42908d2896db1b9c37492a695431d443aa87bf0f7a2a8235fc663227e1aec35e86be96af188c74148af8c0a22ba1a0c01f06812c764038f4496071b2c5d04ae78d96)) (q (ReplayFast.packedGroup 6 0x3a626c8bdd10fe3e82059c1d313662ffc6168eaf1c2a45ec1e084d91ea22a8c035826a810b292c575804f14c21cbc55b80a718a2037c0388b070e822c0403b881904962b7c59683b712022a8c6288adf156e2cb45258a6100ee2bcc36581d324c2236c73085871362269c47e898f137e2b1c9138df7185a45ec7fa8ba519d901de57986cb03a629e407d82f703fe398467b88fd045e26fc3f18cc880e3029c5688af303a6394402cc39d1cdd013e3978aeb01be2b7c5258af30d9601dc551804f06160c3453c819b1bbe07fc1c289351266279444989c312aa0b3438b8cc90af60e143a08b011abe24fa027c07715462bac57986cb01be2b7c52581f914f207fc1c28071010a28cc027819b1bbe24cc4aa874108d22c02027c0b301be2bac57986cb00ee07e453c8a4b03fe2a8c1c28071010a189440b804f10f203a419f805881d31d0411f40b381be2bac57986cb00ee07e453c8a4b03fe2a8c1c28071010a28cc56f8ab7014e314456881db1522013c583913b0bca28546968fb715f6100402c40858c4a205c55183c31506021443c80e9009e314410e407180ee2a8c52581f914f20e1457981ff15d61b2c06f8071010a327c059804f043b2a440edce090cf502ce64f8df715a20f0c31c8aa3070a2bac3658adf160e44ec74b8a9101662adc9138cb5156e2b1c4c789a907d639e487c8e4d0d66022c04d8cf102e6283407740b380fe3d0467285d8810b0f0c053916b00fe30a47a04071958e01dc5518a4b03f229e45798aeb01be2b7c519840f014e01c45838e51012a182c1c281ff05a61df41d58b7115ce277c4a881d10f86368a038c62d03f201dc57980df0e82013c03884011e5101de05983511496037c57580770c4a205c0428741049e00645808b070efa092c1de8af30d960f640ed8dcb043a26fc4d98d0919a629fc6e3421d902e372c3658717212a13dc3dc85fb15fa08721eccb070efa1b2c568913b1cde319c87a8a1509a631446638b970e2e19dc27b855f1b7d0d4657580770c4a205c042874116022c1c3be824b077a2bcc40180b306a234244df40b395e602cc525439d907628521a8c2f515d61b2c38b84f7102637142fd86ed0439093e3a08b010c4a205c0428b070efa0ef42ed8af30d962eec45f89f307b2093c55b8c51109a2e5446d8c67142a1c5c84a84d9136a15ec5f88501038a07244b38db711020c1c548407795e6292c03b80b383fe0d4203bc0df15d62bcc36580b30e82092c3d08b071602093c5ca8717212a1f0c03b835183f229e203bcadf0d962c1c3a08b010efa0f6403b8c2b158e0e741f283511a5d0f666e38a6307b101de56390f711b62adc03b8c9e87cb2c1c56392270bba298c548926b21fd0e7659c8ac7090a2b7c1ce92270bbe298c1ac82ff15210e7659c85e109fe30ac36583ab1a26026c4538b2912960c0446d8355107e119a127c77d15e626c450790eb1af6134c56891cf014d02ce56383bd15d62bcc3658a4b01be2b7c519860b03f229e41c5809503fe093c0598741101e2c0412587a1160e0e741d589b117e207141a1865917190eae5ca8b391856357c4c240b381be2bac5258af30d9628cc0fc8a79071607fc127862d158e2b7c3a080851602092c583877d073a372c1d5867d016645ac2158db713fa08a21d5c1ff012a0e2c3058dc1150d0e765638adf0c162b446fb8a091cdd093e563809515be182c1de8af3156e369405389931bee431c6e08bb512b6244c5b3842b152107e63a08f390495066652b916a82eb07fc1bf81d31a3e07e207dc3ab14f1037e39780df10c203ec318913a81f7037c4358b010e762bac4308b070efa31943978af30e76037c435886110de113c5308a4b0d562bac5838aa31602092c3a580fb061a1df43658bf1058e1be40e28175109e100441a834282eb0c345258b0115460b4c583877d04962bcc50b8a1b13ca225c31b87f116fa1ee43e185510b3625e44bd88ad114605140918175083a1254248837b073a0e1422a8347146629e493b8df100fe479410d80a7023a048207dc2d30efa1b2c548926b081241c46b08a9b142a285c50787c1136a279449d8bf1058e1be43f881c90aa2166c4bc897b121222b4451824f08b603ec1f240df8e5e2bcc525873b15d61b2c31987411602092c28c8a61180a29e40ff8c15160e1df43828c01077a3d944078ac703322a4493582ff01be029c628854711b6285442989b10802423c5f840df81be28cc5f7893112b6194464f41998c66300440783bd1b6e10ac68e8f950332202c41b81971942194480d47058e822c0439d8aeb0a3229841258c15160e1df4525872f15e618cc6028a7903fe2a8c69e838515ce2dc43dc81c50e0a20344198df92076217c09f855d04ca198c5838a7904962c045798a4b15d61b2c053913b0f6228cc6338a1923ca134c27b853709a11c165838a4b15e6301453c81ff15d62c04551838516e207143be8ae70f7234f41258c35107228cc38280a70f632adc1c282d3160e1df4365913b18a21c7463390f5142a286c26d84d9060626d444b8f191fdd1c161868dc50a5e1c241328df1043e070a297c30d0dda0cfc95183488a331d04125873b0e5e2bcc18e8705089e14bc28c87b70f61113e5258aa307222c045758b07089e1df420c88031a691c163a0824b0c66397476b8a7916021cec575872f15e6) (q (ReplayFast.packedGroup 6 0x360417a82ff060a0c1c1a4834714f22204200837b074e0c240ce8b7d1f45054607d8a91154621ec5828b0115be29849308ad50d46054455b882713f22ffc63c81db19fa31542258aeb0cb62c145518adf104e27dc4fc893d140226b45ff8c7908060cbc0e681d50e96016c50188971cee27fc4e1892115a2382411f821d0cfa37dc3408d0d15e61b2c5669053038108fe5828adf0c0218544ba85d91466131c6a7866f205e005c14380710fd602c44068cd4843b2b4402d821d158e18642ec84c71a9e40bc3598cb7050e05cc51980710162326210ecc2b0b6a478c70288db03f3130c31e41db95f603ec9468adf14c249845828ad50d46054455b8a911546100c58081db15d6209c80e86cd056a27e4269895b00b6196c2ec8619193d076e11186f10cb62b443938afb08062bcc77691670c0e27e44ff85bd0b762ffc4f289c31b5a49647e2887c839f23d40ec415195222a8c2018b051cfe27e45ff832f00c605440d1c73f15d50676501889717ee0b2c7e184590f7e092446b417591021ca4717415195462a445828e7f13f22ffc7398c791366183c5808c31039a2cfc5da8d791b1904be3998af281f72c140978aeb01f62bec56f887b078e24e455b860f18a2341c66889f9176a05d42e58151100644cc530854519d6100466e914082a321ec07d8afb078e24e46288ab715be2c14307812f16022bac66889f9176a172c0ce805b02ea27dc59c89ff13ca24f45688aa302a20104031805f007e236c7b68a6114661904365830d086e0d141d483bf0d061a0453c87391ef242a20cec939156e048c0358e5b086e29820bacaa306f62b541d0830d086e0d14519807b069d05461e3893918a22bac55b8adf0c1e341c56883d3104e27e450189b3176a2ffc49e88971c0232fc02d8151080221741a7813715b205d46188db901d905d620083d310922984213830d17462fac13b89fd08aa124c94e898c82a3314455b8adf0c1e32fc02d88271406225c4fc89b31a0e05445308437174621741a781c50eda04dc37d8beb0da2115488a8f5082a32ffc5da89b31862151440482fb1ea21722097c0fb15f621ec5d38b9316a6156c2b1873f158503ee56f887b07a62a8c5828b010e9603ec5759241197618a45688cb9156e31445308ad50c1e39fc7428cbf13f227dc0358bb5127a17240978325082a390c46d86db01da221c2a68e52825f32ec55b8adf0c1e49046288aa30c522b5473f89f9176a1724501889713fe279449e8a61197e01ac742874b19722b441e9812f16a615240a880ed0db60bec80841518e960a646d6412f938e490465d8c510e9632e45688aa315be21741a7876d0f5604dc09782f513d6389a097c74b07f22d941fe845504d20914246848f03460b2c168817d19622a8207dc74b15462c0437880fb14c20c3421b8ae910ba159c014829314ba0a2481d8133208e0ff41bd865b08aa209c80e8ca1140605441df83b481f71b343b7874b072a209c80e8ca513f227fc5008a0317fe271c4f28897025e03ec65c8151065e196c6758ab682a30f4c3578e6681f70e5441389f70d9a0f4c46d80fb0b7a16cc095ce6715a103ee1ca901d0d9a209c4fb88db097227fc4f289f9138e2ffc3b78ca5039a075444480071222258c07d812b1ce2137207dcecb0a9a03ea097c1cd03aa1b343b783d310060bd417b82fd064e0c8c097812b1d96135c2a687bf111228ec3aa412f8d9a1dbc1e98183091e12540978455059603dc0a883ff08d609144a68aa10e9e15dc018412b8d9a22a44528911110a12dc7ec80fb8eaa1efc12640ed9116229446a8885096e3e72074c1d3073203a476382771ebe073a074c8a9114a251c44f8c270849037e35885971c2e18f2059d13b2255029e40e8217200a0dca04fc12b025a0352042d2810bb101de4c58a9080e3003437687ea80b3146c076404f8e761d0402c8aa300e218b4575872f15e6292c0278a6103a62c04125844f05a601dc4dd8eaf09a6027c548808502ea29e2042c8191a9e10e4042409f809e037c0514085862609746e28d2307fa1bb402885d880ef292c575804f14c21cbc579807100b22a8c125844f16020b4c1c881d301be2b7c4838bcb112e3d7411a89ef03fe00445488a7912720c4c40c8dc51a9e216412e91931a460ff422a84790dda379c234819d146501660388741049601648068b0680b3013c53080710e82092c580872f15e6292c57581d30efa2fc402c8b5f15a2285c8668a911e56196497740718e5e029c62880df15be2b4455b8aeb15e61b2c525804f14c2074c0388b070e822c04125808500ee200c7049261165a2ad431c80b3154603a41a68819076e161c56392271bee2e3c4c184db013e30b469a8aef1372105447f88951d422efa04fc2d303a61e0429088a3118e2274009823511fe23f44828bb5185626b47508fd3216e027a074ca4b05a6200c5758a6103a629e464281ff16ea136c117892511fe24144d98281135a30b42e383d681671d041258b010e5e013c5308aeb25221e7c1e08455125d02161bf8391072e29e45518a331032240203bca4b01be2bac0278a610e5e01c4583874104962c040538c51156e2bcc03b80850d460bf417d80b311fe03a4551846d0f3d03a655b86cb03a60b4c7ae823501f626dc26d84d901d221fc4958fa118dd03ee55b8adf0c02489c3088bbb1465) (ReplayFast.packedGroup 6 0x25411341c3960e1df430c817523de1be40e284d30cb245ac83987e51b8e488c1868c1b04ba4adc53f92990a5e4b8c0e18eeb043d04c65828adf0c2a25d445f8a3281bf16fc580800700ee03344fc8bff17b226cc583877d160a298409880df149639ac7b483990ffe1b3c20f8f9f1b0504c6210885481bf2c1c3be8bd91af62b44097870f00e503365828adf104a209c66886010c2a25d455b8a33117e298496783991a9602bc60f8a4b0a16005c65e8f7517c101de5838007160a2c0456f8aeb02624aec066873f149601dc5fb8825104e18544ba8399146622fc53040778dbe1db4478872515e613c4386873f160e285406f8619172e19dc013855b00ee078c127407780ee40f40f640dfa2762b445838b0515be2b1c6fb8c9f12ea354c412899b13561e143b8878307b61b5406f424f8c3244142ec8b9700324a8c01485071c4503365758b0702622c043c28783160a2b7c55b860f049e26ac4f18a15019a33444fc89ff176a270c39288f115e62b4462880b31f0a1a0c2e4812d114a228c4af8ea30565093e1368ade819b2b7c5808b0502622adc1848bb5000e2c1c95d860f15d61b7c3c287830d621acc3f08173104a27fc4fb89e513862ce41278a6104d628cc4b08be3114a257c15992250b92174440480c5019a3bcc95a8a7885672bac86d8725097612d43898af284d72f645da800702622c1c95d8adf160a2adc3078aeb0dbe1db44398025077609ac269870d11e20acc20080b284d72adc91285c90ba2189c628805b01de0aec87680b0849f2b7c55b860f0d662f645da8aeb0dbe121418e839104d60d1c03b8e0b1c1a48940a5884b049d0d1e1c88a33068e22944af860f090a137c66885b113ee28042e58b39185626b402d84c10d66382c56381731c1a189c72b814b072f212c53c43918c1e391c034839b13f232fc5da826b0e010dfe23780a50a7245ca1a8c4b70a650d1e307826b061327e4668426b976a2f646c988012341093e8428a7882632bac56f8131156e2c1c582824f19a104c65758131160e06745688d7b142a2fdc1354299911e35ea135cb0515be209c412861512ea28cc8828ebf14c106764788aea82a320945d587f08263134c5838b0515be04c450a884d100213c455b860f1a0d04c62788bf715be334455b40079602001c0988151033a09aa136cbf719a109ae5758b07160a2094127c9f917b235ec4788ad0833b2c04003813102a22c1c5518b0515be20944fc89ff1402280c5da8bd913ca233c4d6889720e235ec5488ad1033a41cc6928f2d10aa200491181c514c2100420e830d049e2adc75e85ca849f0c3426991cf068628cc1a4837b030a32dc02d86b920d6033c2a8916b02ae009c80b9286833b2c1c582882513f226cc38d41758ffe41ca0a8cb07160a2b7c30a860f12ea28cc55b815115d605d426984ed09c6093c813819d06f619d45c5419d904e0674592424f9546298456a8b31104e06763ff8b6082eb2a8c8828a6115aa09b44134151954613c48b4910500b6298456a8b1f0832200c4fd4131800e2c1c5518b0516022b7c3be92bb15d604c430a860f12ea28cc55b84f10e4a44140398a6115aa44ec20c89fa82632c1c3be8aeb0dbe1e143c18aa3160a04c44788ab7160e2a8c568913b18a220949548d0713f2102420e8bb5127a22844528f8511a2257c7ce84b709bd04c6583877d15d61e143c1876d160a2b7c27887250e7e1c345798a4b00e60714412839f05a62b4489d89ff140227ec4f28893135a107411783d703fa3c842cb8def0d0633b207fd13515a103ee18280fe800f054407d8a9110f62c145808adf02ea38240038aeb17262bec0f08ab718a204c43078cd10da60ce468389ff13ee236c5d889e5060a0c1c25a8ecb1c2504c67138aea800f03ec54881751c120544551887b160a2b7c0038ab701d604c45af89ff2116209430a8975233628ca098cab70de22c1456f928b09a604c430a8975220a28ca098c6f12516134c57d8ab7160a2c045688adf104a08744fc89ff13ee280449e89c7185626b4098870f033a2b1c6fb91e315fe3b74125c5031c5613720ced1051a1a2ae451941319386279457d86cd16021dbc5798eed1bae49640f98e6d16fe36b43f484b71e2242ac5c34007960a2c0407d8a9102ea38245688151063a2a8c56f860f19a216bc4fc89ff13ee28046838bb5127a270c4d684d90b96067457d81db02620bd440382ff060e1fcc53c8007110222f44b6823f0e0e19fc34081f9164e310c7498af2847f1a0c83d41f98a0215cc2bc863c82632c0458280fb152205440ba8e0915be2b4430785af1a0e33444fc8bb50b96067457d84d313ee30ac59c893d10f6256c36486cb15e604c45688adf158e37dc8f18e0503f104c6551850d1036204c185902714f2377c6fe813107120d5479f81f510ba1d6438f41db8da2070618288da82eb054418e80fb15222124551887b160a2c0456f89af226a196c575928d15f62adc3b786cd0c1e334461e89f913fe27dc4d989c713864a2c0ce81c11b02369410e8175034a07245a4812f149505d62d984d915f605d472c800711de25dc0ed421d8b2e1ef45bd41db89b22bec3668b010ede2c1431d8f9123b6375c3aa87bf1ad2091c5938a3303ae116c44841c199a227e45da8d9a833b1364501889713fe27943b786cd187a0714551805b0b8a)))) (q (q (ReplayFast.packedGroup 6 0x56c58681ae83f704940fd8c0d0af61402144cfbf0d6508a61dd8c4c835f07cc5758849044e2c14580807720e6194455b8605158e0fbc136417b95be183c55b415b9092371c911913b06fe0f040ad83bd16a205ec81e82291491056e4248dc724460dfc89d81af02b640bc6b8846f00721634136415ba05e21241138b052276488c08d8aeb1b8e0dfc1e087950eda06bc0ad8ab70ffe0a241e18313061a298496792ab13f232944d98bb50df2134c95b8f55158d0f0e52492db20aa11bc01c87d304d90a265a8929707fa0a244cf43c18cae44ea114c42d045106be34b8471035d0ef6375854114ae29221bfc8492276089c586807682f714e41de918100520dfc0bd8dab045106661dc8c1a82b7371c911884922760664113865102b61e5403b419983321bb432c916b230208a21dec6eb0dda4a5c40887610a7246041fe4199877a0dfc0cc85390a7e46040bd8038877b2d442a08198876f2144426841d0f0e22a21dac1e5227d0eae40f8ac6873b3adc54843918c6a03ba1a3c6e50e690c4625c8e8a85cb21a470c42d585ca21c40cb8c4d095e40bc89242bb956e2c1c03b87df00050a8e01380230cf1070e25d863d1db61534261857309be38ac281404f838644ec0278b07160a0a8c20089fa854744fc55b834d03862bcc56882a3158e188c15d834b068a0b540f743099672066a16ac30d227e0fc435e916d0e6e2fa469e42bb8282479401485630ab6157c283852709a2036440685fa8547013c5828a4b0c0a2f1c415805b08c2375454841c3809e2c14525837b07320e341d18a6114f228cc0e1840105660a8c0598a1517ee487a151ca4b009e2c141cc8a61071a0e8c1cf8aa303862e3433182a3156d0ace18590d51f963aca151c04f160a29e451982a3080244ec0278b07198621420e1ca4b009e2c141c68a790732298418583a314660e7c5518d41156e19c462881c30546417450642a38c0a17f456341c39496013c582837b073229840e182a284eb339c582426d844e01ca135c4e321461762121cdc52545089e3a3804e83e71c9403981f3009d08963e28cc8843f184c51941f38e7a01ca0f6c04f14960e6458241c386f60d141a5830b03d2069e53c838d1495060679f834306920dec02d8c3282f7045c5b141778e5a01ca06fc5970d021ac2068c30b1885023e423808f21cd033640f8b9a817322344d2869080632c145808825140226b44fc8bb513661bc403b8849000e2b7c37d86f9038a134c05c80310b26165c0668a610882034451981810d6619f40bb8c3f0c32037a0bbcb05104a28044d68adf000e01dc42489f9176a11040688a3303021acc33e8123119e1bc455b80670b963694960837b0772033c3a4808b02eb206c41740df87e20d0c1dc80190a4e14343a440d187760d2c1a1885f00fe283418590271b4a314495b85070c4e00ec2fa40cd89a6071458288251402233c4fc8bb515be074c0e68a4b019a16fc26c90c319d6172c7508881158e314444e801501be28cc00b80d081bf06040ba40cd94960c7409184d3104a28044d688cf13fe270c56f8ab71dce18ec06686190bb2353c336805b05ce037c5198eef0302211c1cd8ba90d060354579801503e61eba06fc0df002e13dc80440cd8c7600744128a01135a27dc61589ff15be2b1c6fb91e31dba0a9412584dd02ee07cc71d4031960a2c0441289ff13ca1f9c0a882a1003627e44d986fb038a28044d68bb5090a1ae4358818102ee41ac5198031164e247c16a8f690392298422083bb069601fc5068729156d02e65808b05104a27e44d986fb038a1be450089ad13ee2ce44ff89e5000e121456f80b9003e152426b85511cda2bfc35c815120d605341508ec3116200c448f82d51ed207241d1822514c222143f28a79060602341ac40b9960a2c0441289f913661be437d81c513fe27945da8077000e121456f80b903a607340ea8a4b04ea2284452889f002a033455b8ceb1cb2172a0bac39b01a9034631385270a1a01ca066c8a512be134c41289f7185627fc4e185bf09ba12d4068805b019a28cc06f82e71a9d037e1e2801704861ccc0fa8c0d15e503364128a01119e27dc61589ff07360332068c65b15a2478c56386190bb1033606880d5011605ec3568def1dba07cc5638ba915e502e6582882513f226cc37d81c50df227dc61589ff13861bc403b800714c21104066813114f2037c25984b9096a409c8f3924506864a8c51983b9191e02e46408ac6817334345d4816d0171037e2df80df1b0504c6185924e81bf09bc6a740cd80ee2984003844116022c1441289f913661bec0e280cd03a2292c1dc802506960c441a140cd904a27e44d986f9156e136453084410df607144ff89e5124221242428adf1142229445488a3128e10a406680df12b616cc72c8ff1034e292c13a83b914ee165c60d8a79152247e41f040df85ea3ddc1a183a514f103362208ab7019a20944fc8bb51002172a066c1c500b60d2c1dc83bb149646d45194077800e12145828b0115be2c1c03b877d019a27e45da8bd901be2adc38e860f144e351469287ff107e36d413d85cb0656108a06fcb07160201dc3be8007019a27e45ec8d7b15a2280446789f7167226cc58280df0262070c0ba877d23de1be426991cf146641cc0e28ac71006371c215830d18360d241bd83b9074a016c5258a7917de) (q (ReplayFast.packedGroup 6 0xf743eb81630626196c02b818d022a180431680e301062c12071d2750561015e2388e5f022e058c32c873122d60a0c1ee80350c9e34cc216838b001a00cc3eb8313101e20440b884a701c6045430c805681c7038c06d85d882c70e2c00683dd08e2045c01987d71022397c0f9865b22d6197432c8647085a1cc4141827502c50ac658380d7142a2fdc15842758ba61474268416382c6129c1bd8275079209aa13ad275160e376413a43dd88e2045c32c916b04ba1cc21eacb0515d647fc579438b8716045c8b5825d16a23cbc2388421205e0f544068479044e19441ee92e300e50f764108347000d0f565a882270716204c1ddc6e500e50e2e5a880350dde05bc1f4435b84ca1b0a07cce990522077c0f283a923ca456c07c9040869f060c0be88ca862335dc5948c0e85bb201c4fb8b39071a08cc58e8d5485770f742f542af925a2aea151c17d01410a3e20b8b18851b361455641b7a22e1bf20b2c09507160d6a086c42b106d035e6ec884c81770dd405d837080632bcc57586cb0061013e40d816719f100ee027803b0c4e035c6f9849d0776067422887250a8d035e41180730776013c01d819d093a114406b842b02ca1aec086419d8c4e11a2086c10d0a8d059624e8197117e00941dd846a821b189c1f884e081af114453c804f117e00ec24e842901ae2e343138025104e0594086867d07e213842a3416593f62c1a086c9f9127a292c5688a9115e6314432082ff07aa4afa06bc451009e22fc01d849d0852065c58380271046189c01283bb13f610045f4916d07e213843a440c1a04e030201dc04f01ae00ec45f867081cb42bc0f740dd82ca17ea06cc9f917b2357438e40d790462c34086803b809e189c01283bb1046036406e803b01ae3a44039403b98961104424834b01f230bc5fa8dbd204e0fc47ca89fd168a00ea06ec04f0c4e0eec41180e5185e0fc433080dc81cb013c411807b01ba11041dd862707e20d0c4118b5503be47942838a8900e50376625844110920eec01d9207166a0abc5aa864705ba44dc25340d98882013c45f8025062200940278a7908a20a3c06c8441009e189c01283bb104630bc1a180e501ae037401b850b0f3608642c0858f0a4e1c2c3a488311ff1037606c83bb185e035c2208343031a0094027862708a21a942fb84f70a1a141c0ce91e481b3037406c419d83c6193441340dd8776009442b819c81b3009402788bf088229e422883bb10460a3c617834300f619cc013855f0ac6156c06c828d01ba06dc8f286e103dd03760278451004a208c41389ff1386037427b850723ca078c64740dd8e92078c06e428d888200941dd88310e4a143440d908d1f2a1c7c3b48f87051a129a06cc627006e142c10c852701b21e6c2c782a303de1d240db8ff88547078c63d8ddd23c90a3e313881105ea203c186830f204e0fc428388270bf627dc04580ad16720d6435281f51bc243cc0d7cafb15c62c020cec44117d20a3c56540c1a3ca0d12059ce871581013e059804f0c5e45ac21e8518809f02cc027845110462c2401283bb1b4a153441389f9176a067457d80c1035e4a320cec44107762834617834b061a0c3c8138bf513fa2dca060cab708820eec4118b6716420672059c04f08a2030c41180c105462c240598ad1069e0aec5e2434f804a0c464338a73087e0d3a059c82316121004220882913f22f6405942a38c5e01fc28c8b0b1719061e31785188183013c53c8451004a03041dd80c3090a208c37f8827161227e45da810d030e06be1868a0d185d061e4138a01135a27dc61589f9127a2ed44118b090dfe37dc5258adf15a22adc5638a911c1e344c2308186821b208c03b40c18776208c317807f092230bc03b404f94f2114431a81af093a0a8c2a4804f10e2030424884c281830c74242882706220f4c41389f917b22ed489d8b07156e2b1c38e89fb0c0a146a027c49d0546009c0d7819714f2114401283bb0cc6013c5f4882708560c42027c3bb035e127415185a50cc6065c31a86c7004e29e422880250e56043402d80ef02da0304027449d90d212ea151c635171a14640d78a7908a20eec2a885a9093a0a8c1868cf48aa30eec41383111a32151e89d8b0716022c94575431193f22b1c5ec913b15a22c1c55b8b0115223edc4f68ee110da2c9417f841306223b7a0d7c5470caa380c0d781970c6a009422886510ca62e341dd8d190aa2016c0864551861a0d2c0778f9524020ff22a6c15b160d06be93581af160d151e1dd88230d2a1a5c01c854702b600ec72e8b06855f11bc82282af094d151e2d482d48a373dec8ba45198922491225dc441004a0eec0cb84ba8a0716bc3078cbe89c30eec1a1834503d6078c8f28cf50dc2138428384d78ab61342261d245087a44fa25dd18509750f06813862f07811146228838d14f112ee42e828f89620a3c5f4449d8c6a065c4389113095611a424e816f0d51124681383c180fe0f02235c2a317d111a62d4911305aa3a02228c02514950f9660f83e50a0e3a62227c55d04ca1142042c6e30dc20212214ca91143a21145674421806600d424c8af0883f110442e41f783ee0052207c43115510fbe218880f10b621721f2c0af222203346a5858b03610f661da90ce87af0c4c8be43c7861611049274287850e35321e1c0b723650f0627185d886ff0c2c824415b844e) (ReplayFast.packedGroup 6 0x105c32d8ad11a9e10e41748afb19720914366895b0b7a395463088a50ef21d522acc8270dc50fc6519916907e2138c5a843f1946645a42718b0714660c5c8b484d30cde0214580826f0e6e0d3481583d301621ddc5d4811315e629b4642426f8e6e2bac1a6902b18ba1b8c1869105086e19ec03f83170cb619b46a7866f09a628a48458f9515ca28ac0e289f90f16108402a89b3023a156437e86370e562bb2042ca330c3a2c1c37187df0e1629e41f88a6105ee4aac1378aeb04e2016c03e8bdf0bae02145e043f1844e298c1f8470b844e02bc40f919507e31994003426f844e298437186f10fbe28cc58383d30b7e0bdc332865b1a9e001c568826f090a03bc4138afb097627e43b786cd1c86134c6529169039a016c15a83f11972256a1f8c5bd1caa21fc4a1895d084a007426e433b8802071409840e3a04e0fc428380e31735090e19d82428e0f2a24071920a848f1d3c123874c836b06d469f4705927221646a7825d07f5037612e83f707f620445a88a57168a132c06e47018ace156c3b344538286114a2cac6ed0b291bfe1898dc50eae4a7a37acbd91af50fb61f687768ddf0c4c621421b84c6086a371c227160916ee525872d13ee16ec77288da8b77280c44b89f917fe16bc72a85bb0b7a247444388c315222a8c20190b5065e06140c1806e887310e436dc25d05d1162655f87690eca2bc42c484988d870e547b942e985d20a5a2c8c7c12239115e37690c086372074189908518861ba4373831b253e2d341bc403d808200f21afc30b1e7e0d7c2c8434f87520c2c79f835f17d909c630c8eaa808b0bfc22b89f913ee280c4908b39112e32741f083e3091e12341388045069d02e62b780b88d7b201437a8c368d5f3d4468346ad82fa0df424746a98a1600e2245c2890026122c11a467b80fe4a7233acaff09b913ae37084ea8ce31c5438c86d50a01197666889ff1386357c457464d9a2a02c231cc42b061a0d241a283b903dd18de4058767001e1e52319c159115904ee18583a5103e043c5ea84a7016e04ea318c441155118b61d2830b06e10c5e33783168c53207c2c3462584ba3532308c1e51a9915760bc8091019d0df60aa81591dd1053e7bf81508213115c20182f713f227dc5ff8921167239c46488d3b065e3f141f18063029e04244ad88d30b622212062c9f716720df417b8a03112e27e45ff840116a6123c19785770a920314094855c8c174a0495183d08c131e1c451418b84e6062a2fdc8691cba107c14987b482bf0e9418581b1094e04ec0af803306ce0dbc40e81b28bcb0c2c2efc6630f5917763318b8d030d1246012862f092111860c684608ba73a045ab45d185da31322e3c45f164d17162fe803a8b57017c2e645a393ee30ac4ff89e51d3a41ac6a48f268b2f02741ab81591dc5165618c87d08b1b3a743df8b2687bb1b2c6068e9307b9161e372926483cf079c5114583840a11741aa45779406225c4fb8b3908be09cc247414b891a052c24a455f873e07fc4138b3b20f915764518d728aa31e14864884e8957065c1d4842b08da12ac43882ee854b19fc152454d85ee3bca2a3c01f0b2a39b43bf859902a21ac435c82a10d0606146ab451f8a5618f228ec3a50b4e168c0d881948a37418c7d980e68a3329640348a2c807b00f41ab44f383a60e02270c5331f39133e01f8127020d13262f3810689471fcc4bc4139827206821adc20d06b5127e81f895886c73d7c37e41b38366086a0b6cb13104d021e37292d70a8205b44d1808685cb24dc59442c3846620aa099ce19061a196c6a7825d232604cc24f8079185d03be70c861d10ae0b9416184311a9e19b432d807104ba0d8c5a8928101620fdc251849f01dd0d8e30e84e30a0e1bac26191690b060d8c4878526858718741618a908987143c6b242c38cb60b9426183c5002e0b0c59a807109921bac94080b101e1132633680710b0613248b480f109c602c2264d2810a0e4022261c2e501450b0e03e82c289772bac57d901d16010c5e3368d4f0cb62d4c18b844c80e319b46a7865b04b601c2235c39908d50b0e1e282c2893b2b1c3048ade8923005c1df8c0b19dd11ae0e987528833106443b446990821eec60389871cda147c3f4446181561e42228c3b31b41113e376844e8893132c224430f8dc61b7418744498a1e34e221fc30d1f1110a60a0844906890f7645888fb040d0aee4048803172a30ac15d43c9988a13cc3d64315888a4882123c249048e32c205dc31501750e2e74c929f20810d8e7b386a4861f1b848ad8d6285630c3c374881285070c2c6a042758dca05b63e9876a82c3353c175816082c713243f2411581022be4503802881c705b45e140d9a48617e2069c49304ee109a041c6ed0ed100de01b83ad03623072039c1dd0331015e01981170ca207cc1c5800d01a6015c18687d702de05ac8b5864f06c6196c32c8433099e49d4572880b10261754142822710be17dc1bd8b0701c62c1202bc65b044e034c02b81f30716045c0198083240e193c1b184cf210a036440d807281b300cc903927517a617d40568601160a03645ce40d38716034c2a086eb22d6097452b82951ecd020e1c5800d022e00cc041831308f21f5a041c65103e6015c04140e381ae16ac50a4083960e3764582858524ea25d45308a111545015e1c5800d03e6045c01984711cbe))) (q (ReplayFast.packedGroup 6 0x22ba1dbc83d076d012e404804a8577201c15d452f8dd614ba177c46d05dd192e19586b481c7186407141438046050a210c8410841145634c851482cf206c0b345f3804617ca31dc63b0ced192631d86a48c8f18ec33c46378c7619ca005c63b0015002631d8008823b18ec08e45438c76150a08fc63b023d187631d86a08c174a5c568458f8c8e2b4229dc53b15a1162e32c8ad08b0b198456845658c962b42088c11115a1045e08b8ad08abb197c56845578d3e2b422a2c69715a1150634a8ad08a7f1a4c56845398cae2b4228fc65515a113a63298ad0899b14fc56844cb8d3a2b42263c54115a1130e29c8ad0896b212402b8d928933212402b8b248903212402b8c6a814b201c05243db907a0f6a123c841048d07ee00281fa88a715145dc444f9092373a025c80300950b0e1c682c285df0ebc17742218c4e0882071c3c101c511264218e3e88870eb44f34395872a30c20dfc6131871050e0a181be8873015c38e44218b5e147a1c3c3870ab90e2e40f838a862b009c18a424b896a092a159c3a905650ffe41b842087f721a422143f3804e2b921f8d08b0dc50d7e239910686b70ea41af431986320d6a1f4c6eb0985013e372804e821b0c3408643e7862612621b3c3a506cd059e372816687ab0ee46e8431786320c5a1bad2ab0dc50b0656a86e2857344cc02b420f8c9e2b420d5c0af16ae38b4740820f1f5e06ac15c82c110223a64265876a8357207c05783b306e9051e0d5814686e30dc41d283ad0145089e113860a87a3089c1ea4267844e099a003c227000d01de11380768063089c01843cf844e2a3a1e6c22714250f2e1138e36877b089c96743bb844e0f9a1cbc22707950da611389748657089c5054311844e0f3a174c227148d0b7e1138a9e85b7089c43d4295844e0f32136c22714e9098611388728427089c41041f389a643aa0a9ce1d1a1d012e31e864302a6012a0dbc7870dea2b4c4d4854b0d6105de7a58b23058d05ae6fd85b5008e239447489150c8103f627e80fd1135056e1018d771a8615ec3e4411b8b7a16bc17b8d51039a395448e90b5030606146704119830a0a2207ece930f91029636786d115e901861138a6514ea28bc54f405780ae49d2026c9b3040a080c40188010ffe029416f84ff09fa2234456896312fe23bc2cd87e704f214840db80fd09ba018402640a59abe0c42043d0370f91020e4018389167a456202bd13b24d6015c08b808716a24a5c13286ed01061dac6ad84570eb614fc4cc91c30901020e9358057010e4a5c132864b0106089c08d926b00ae045c8bc87b9010e4a5c5a88b07205e267c6b882930dc6056c7d6859506b62a8c0fa821514960e7c1ea4087844e49ac02b811702221ffc0528aeb0dc62c1c043816b104a27e44d981770f7245e45808077077a1df408c86f915e6134c3ea826082ef1bac96d8f2482331db42a086eb0ffe27fc08c89c300521c4c2b28ed282d7089c9358057022e05ac96d91790dc601dc3288ab70c0a2b1c597826c82d7089c2a086eb24d6015c08b8111005229248b585630ace2f4458484d122f2144c22440878c92015e9358057179a1b8c0b5916b23fa021a0b5cbcd0a820a52043cb070dc607cc575926b010e0c4c18692ab105627e453087ff149245ac56f8ab702b60cac7ea8aa2810f089c04380570dc615045e6867d0dd649ac40087ff07fe0fe479783e904c6131c8178a4923fa481c268876300ee2b1c27b87b90f9a342c579408780ae1b8c2a08bcd0dd649ac4008e9b02de1dac4fa826323fa2adc01c8e451a0d015e583815b044e49ac5a8805707fa097456c8a4915be45ac1fc821310021b8c0f98077156e2a8c57587df0c1e209468389f91402136c5da8bd9135a172c7a5805b0eee05ac01c85690a7e0fcc8a64057844e015c9358087086a0eec5e8408780ae2c1c0ad80870286113a043cb0714c249ac02b815b010e1b8c2008b511006114c817836904ba3cbc02d876708aa1ddc29f88270116480c4fb8039167204841cb4087960e1b8c043815b15a9021e11386e324d610ac2198aa3073e292c524817700ed015e113926b16a2200c3dc82e90a7214fc3ae875f0eb20ffc1fe927308aa266474f8e9b080210d401c805708f216140a1845305b6021c3bb805b06d31b8c15a8a60810f089c2c2926b1b6207d41b481f307aa206c0434369844e16144018a790dc62adc5638aa314c22c5c30289f7179e2ce45a542e98c9e089c9358b5105d220042c78b81149245ac74d83ff07f2098c9038b05093a2b843bb805b160e056c55b8daf154632fc8f2833f874228ca174cf2f05820da214ad2db0b1e1bac12e8a57052a0fec7b38b7882331ffc4fc89ff1366270c37c84d30aad029608b81110a821bac08c85f3014a00a4274803882ef089c0bb913a85c7098c23b82e2856f184c2e485cb00ce3d420deca3315462c1c3328cb715bd044e219825510150216842881f062606f43bb9297022600e423b837306f2472c15b8499010a18642fc4085844e00e435286170d7e0cfc1e8407d960e28cc0428b01205601f453c83131a96307c057881f210a162c26681bd25021ddc32d81130d4906f618981bd04df470c1bc407d960e02145808c5d154628cc37183890e6e2bac1378a6105ee15644fc8bff138e1b0c1f8805b00fa11ac1988feb065e1e9452581c50802) (q (ReplayFast.packedGroup 6 0x105c45141bd801619941608aeb0ab228044d689f7185627e449e8bff1366001c3ef8adf15461b8c53085bf093a2b1c77385b50066083457d89390f26099c18986ef15e61b2c5cf81bd10061b0c13a8a330c5e336471c8d4f10b2071436d8a4a84eb28044d6818524a6211c70e86b6837b002c160855913f224f40de426780662b1c37191e30b6a29e417b86c3054a02f40c1856d1c3a2bfc2a58553217e18f2106c6e323c616d449e87df15d61b344208f0712b60bf41068af3173e13f4440887f12f6257435886750b3a1de43d5420d90821c3c17941bd9272353c42c864104ba03dc1fe41a184ba19b4557916f101a1bac8e6854282bb0d34371861518e6280c44b818515d60f4c33e868301622bcc92980eb184a1f1c08fc2a707a103ae249828f114236a4456829d07a102c684286e9103e421418d86e708ee11e494f8e8e80f31bac29b876280e31d5c08b917880b31994003405588f205c2008c0231a9d002e8c7800b078219ec03c807f03c20d247ca862f050603ac371820d0cca3b9c6a7866f0cda215c16d81df0bb201542718347002202c43bb8693023e17dc0ae805880231274184882c80171b8c33280790016353c6bf80eb10ae01c43378ee7010a192a005c07903c2353c0088267101e409c071800a802301e4075885700e24a8c2ea85d700b61994371820d05b6002c28381a100221fe20d0c8271402233c56f8aa31466061470840d98a2209d203cc6e3041a212403c80c300fe0a0c31783c10cca19ec85e81e1038a353c0ef85d909a6138c06c80b1175201f40cd8b3b0ab1036624e80d882d311548238dde80f301e433281e11dce353c0d086190bb2138c813834904ce077c40f929f019a17e43bb850b02d219220d0cd4f1dce01e433286e30f360cac77386e3041a1ebc41489f714022ce44d682af0c3a2a8c519872314f1036657d921515d501e610686e30cca068403c88271402233c40f861900b6212456f8aa3146606f40c286150cfa0362184c30913ed01e633281e11dce001c39592290dc6083403c928d1bbe2b7c5518afb146629e45488af30ab232dc17f89f913ee1a0c340895b1c862ce42de9208889b096422683ff00110686371866503423b9c6a7879b9afe192e56f8aa31466292c01985348c3b2aec019864a8343199419586e3173a199419589f714022ce44d68ee703420abc0198ad6834319940038079861a01e43a28396817b00cc3584055861a464c12e83f307fe015408e85430f35002e3328ee70c3a353c33780eb05b61ed40d081e10f3e02f41bb800b02e11ed637591791bc6452c29e8bf284cf0d240ef82668f5f07843368d4f062e1eba3d8cb691a85099e13383488f5f0c34693826783ca099a019c67f158d00360068f23023a00cc6ca83fe8f572bac5de8af2810b0c2c40f86191b8a386c528929f0a1602143bb86930bf11e866e28e1b06911e7e3c9807101d621646a7830d25a20e5c03c82668f3745e48b7433f867e2a8a106c66d04190e7e551839f14950836371879b06160dec79f8283068a0d0c040802903ca079a05dc20d0175111e2238d7e8f371b8c3bacaa305bf0e2453c426d84da2c4c16f4321936a2fdc47386fb0642209a0acc15921051dae10a80ba807b00f403745c788ba171a217c00d16a23794132842f1e651d8636f86ed212d12c627486b5171a0bac3cb86c509611d7e813918b25451d7640886ed0dd638d23adc4c30ed10f260f48ecd07911d66215871b1fc6266401c811719d11d5e088818d1bca182a0c6c4c70dd61d8a056c18d01591d4e3a7861b0e611d3e40886eb0c160ff2397c627002e43a4397473b9c9e1cea398c25d14ae26642b287308e93065c3a389990d6a10b45024747899a17cc35a474196a22b7238dc6e50fa61c6a39ec7390ec51cee43492dd05ce3532310c7630c421ce626180288e6b16bc668860f18e102b6056872f8c4e31da38fc6271b411c7631a81411b411c6e26687628e2b10b489f45ed9cb230da125c74b140226b44fb8c2b13f226cc2df8aeb14c201dc0038adf2516419c220821d09a607140c38131146629e438a8aff049617b45638619175232a4686471595be19f46868ac70cfe3b9a047c67f011d0e661cc8a4a8e1726641fc46f99f0a147a37ac3a91a3107060e087f28dbb009c01186468d7f1b9c28984d08d6b13a429c8028842308447f446a5971a169c51046a18da639d2113ce99044e4aba34fc345069207a4188469d8dc2367234bc58507250db636e836c8c9b3a0c2fc8a8b0c9912a63ba877311410f5e23683f707ae43f425481bb0fb50e4e2ae8028836b202c5b281b4856300cc0da83fe82eb10dc8238beb19420d141a483a71f29044e40d830d0562204c2c2855d0dce00a430583f302262db42ab8174847701a41c98e7119963fac11d88a08aaf155c26580388d2b21742ae8444883f219c20f469382d2047a33cc4fd09b221d207dc93d12b603ec778467780be3d4224fc3a7061629dc1a2842903ba07946a7849e8ce721645b346618a1617fa32fc8411b01196e280865992ce25b444090591119195e3698fc323e119562d78bd9127a41e21c2c60518d90b7604e82dc85d316bc7a78fb684db2c44136838505d1194e3f485530fdd194630f8e81224600e215ed0d5057a043a1a0ca0f2199029640280a48037006c1a0464f85ee) (ReplayFast.packedGroup 6 0x1aac0838af30f861b8c5638ab70c0a20944fb8c2b1b4a3a7450088cf13fe27944fc8bff116222b444f80150a22136c1958e7302fe2984519814f8cd20d6a083c6e3158e2adc302882513ee30ac6d28e9d1406225c4fc8bb50e961c3c3998a4b05a6041c85487cb08b6052c4eb89d51efa26f4290814e820f1b8c5638ab70c0a20944fc8bff13de29841858a03112e27fc44981bd1d1a10040e2834900b62f1a04cca910dc618145518ddf14f23df417f854b0b2e364428d8246809b2a8c371804d05820e7c1c48437059a29e2026c3d30dc6002c5758b01158e2adc30288251406225c4fb8c2b13fe270c4f289f9176a26cc6d28aa301b61d2c3558099009a041c57983d10d962e9400d820714960b4c0fe82930bae0aa2103c6e3158e2adc302882513fe27944fc89b3003627dc61589c30d9636945d28a7907a6280c44b8bff176a1aac424822307ea29841a3844d055236d448688a3114223e447682070d163b147f58ee31466016c0458635076643821a3c2cb1f86105c14942a9984a3df412341078dc6002c5808ab70c0a2094501889713ee30ac4ff89e513f22ed455186ab0a3e0aa418d810707821a240e5856d1e421282083c6e3053a1ccc518404d8016036c5518b0115d602643718ac7156e181441289f718562ce44ff89c313ca27e45ff8bb513663694355810715e60f443658c0f1136357c6bb8ba517ca006c1d888031b6a165c57a9075121a0132083c3d30dc6002c5808ab70c0a20944fb8c2b13fe27944fc893d176a2a8c355851f0e860c6c15483c10d12168c7fb81cb0a42026c2b988d1020e18fa154c6e500162adc3718123166a3e0c2ea806b14c102661e986e3158e2adc30288251406225c4fb8c2b13fe224c4f289f9176a36943a586ab10923a741a38a7905522bcc3e1809914c2147c1fa831b14960b4c14e88ad184a3df419540998f861b2c3718ac7156e181441289f71856369474e8a03112e27e45ff8bb513660e54226890d1b6a091c45088ed0d160a7477187e30132313a226c6e3158e2adc30288251406225c4fb8c2b13f22ed44d98da51f163c1c312892300a50fd621b82cd8c2229da154c3d30dc618143a588490e1e147c399831b14960b4c14e90a905560aa47468f7d23ae0b340e98426853b0df414e8492868f30ac59c8bff176a26cc37186050d560d1c57986cb0f860ec44018db50b2e22b4195890d1efa298422a830d232635321d8cc2b0dc618147c58fc106020aec59487430a3d0d1e1e986050e962124387851f0e860c6c85482cb08ba0aa46c8848d1f024064403842704f63b1a168c2cb12e23e0427a42bf8f020a4e3298346848f2c9c45688a30a42136c87541a58aaa32aa0a8c1ad040d036e00580db02a21b8c9468aa315f62adc5808aeb15221dbc3668247034a1a8c53082c1080612ec6ed8ca4834b2a8c18e829315d62c0457d85db034a209c4ff89e507ea1282123cb0115f62a8c3558eed0f7a1ccc525839f15d62c0457d86cd0ede12ec4138ca509b2136c4ff89f713ca072469484a30b35075e7408b2e82a3036c946800b02a21b8c57d8ab715d6369456386a30c0a36020a8c0db251a1aac005831d0dc62a8c57d8ab716022bac6d28ac715221dbc366860522ba419c6c089f913fe27dc18289b3138e27949458c8b09b21fcc477897902a2166c3de8bac82a3054469482d103ad036e355800b089a176c3718afb156e2c04575876f0d9a036c53082c11ed2209c25d8a4b13fe136c39989e513863bb457987e70e262c0c12340db95461b8c22685db00160c7406d81a505270e7c1d083891466369c53c41a595e62c047768afb15d61b343b786e3104e329425d83d113f227fc0d289b313ca270c00d83f50e262c0c0eb896b076108ee3bf87810c2608ec4048dba848f0ec42cd896912f9036e21b830d057e11f41498ba30686091c06d8e9085270afc23e8437061a06d414982b10a3e002439981ee82eb0c340ba42bf857e1aec597444d8016113405a86e315f62adc5758ac714c20b0436684bb194a33ac5e3462589b2181417e820d1ea222c42ebc37d1ef91136371800b15f62adc5808aeb158e18148338825038a27e45d18bb514bd003621b830d1a9a147c52e844d001a4794123432b92f20caa2eac30d086e18942c445879036161a2ddcb431311152e1c482ff1b22165c8544511956e369468343ff8a8a00e21e0cd8b202e1e041a3ce290fdd0cae29082f2863716bc70042f38b3629c216dcb350e790abe1328d8e853b1a2c147c1491dc505d6087817484eb21044148a03112e27dc6158b3913f22ffc17b87430416390c7da8af484cf353437c81eb1a2d091e9858ca11e45016636f8aaf1a9d002e005873700b1017602e808d019d083617d8e7a8207211408191aa837b1164756402b80561efc12341a1916e1a3a0aec1cd20c1046e41489ff138627e417b8acd202216f432d87b081d7060c152400b81d62bac00586a3058229845488aa30cca15644fc8bff0dc631e40e686c3000e1f7c930822315be3b9c42285ba81d7002c332884914c21b8c55182c1000e2b7c2ac87df037a19b430c807d16a6030c7738d4f0cde32dc135867d01d62d4457d825d03420ffc8bc40eb830a1864501889713f22ffc4d986e315d619f434186811a1a2bcc9298a8101d6057453c82f71a3e171c72189eb0236))))) (q (q (q (ReplayFast.packedGroup 6 0x292c0a8809911f2298417e8880813310dc7f0401b802a006c39f826c80371b8c00a800b00362adc5638f9313ee2ce4392873f0335006e00a801b0dbe1e643a586f10d56002c424851f0baa013c5798aa3156e2c045638a7914c2209c30282f713f227fc4fb8bb517fe279459c8c2b1ce2165c2c18b9f115a25e44e680830f72362c0d2878f0b3609e2041c6df155e3532027c7250029006e55186ab0016006c9468ddf15f62adc5808da5158e29e454886051f260bfc4fc89ff13ee280c8c388db0db22ed410589e5167230ac44b8f7d193a34ec64985970136020c442888110fe238447c84a905a232b4104401b80162bec55b8b01158e29e47c989f913fe27dc4e18c2b00363bb457986d319c624dc6bb851f10821d0c7e08b288037002c55b8ac71f2627dc61589f9127a2ffc3028a791b4a2c0457d83d30e1e147c42087430416006c53082f7187639c472180830132013c29686891fee191404d84c8809f117402785c681333e4c4fc8bff05ee39c4420820b13ee30ac3a18a03112e2ce44ff89e5138e24f45da8605109609d47da809b0ee614ac2108f7f0ea21a2426a829b0fd9020e3df8e9d0b1a013e458888112d2026c76a85ea8037002c55b8ac71f2627e45da860504ce00563718aa30036005406d83a1009e0e7c0d58a32809f0b7c00dcaa301b60054005882713fe270c580861f009e2adc57580a9103e020c579809907a2303c27b801b018b14fc2fa401b83ea27fc4f289f91366006c3658a91176a27dc42285af03b6256c351830721aa0adc519409981b60054054808315e6013c5488aeb00162adc580851f108a16bc3e186cb1522209c4fb89f90bb61aac06281db12b629841838107028a0264519810f057a11fa04cc45b104e280c44b89f9176a26cc30981790636146c249848f0fc60b4c20383651721020e041814b013102a60278a9115d6002c55b80db002a209c4fb8b3913fe270c4fc861f14f20bfc64e8d3b011607d40a480a915e61b2c60784f70bee446429f40a9954a02a40a5c7d51d01052606d80150016209c4fb8b39009e2a4453c8d3b03ea2bac55b87b901522bcc365820715220bfc4fc895b01ab16bc28f40a98a1a3fea04cc08307862a92041c6e50131013e06d801500162c0428f8ab70b5e013c04180d507a207d40548a61024f049c6dd8a32824f0c4c40f80af05c209ba06acaf315d62adc28f83d3104e280c44b8a01119e27fc44989e513f22ffc5da89b30d5621243e087c3015229841ca80c5100639c412380d514960b4c1408e150296018c03480e881ab088c0d58a330c2605e403480d5063607da062c7c30d9616bc4138a03112e27e42ed86ab12b636e417e8107012e28cc0d58a4b05a60a04192814a812f16bc6dd408395d6013c57986cb01b6005428f800b156e16bc41389f7167227fc4e189e513f22ffc4d98b010d5629e46af808307a233246bb801b1496049c401814914c239c40a68293048e0b140a2845f06ae0314045809705c23d4462780390dfa1db413181c5052e35320a6c82713fe270c6078d7713ca27e45ff8bb5160613ec3bf8b4317f61bdc2e7414980162adc5da830d086e18445d1834300b60efc51986130df1049e52589ff13ca27e44d9801b0d9616bc5da895b1f820bd417b82b714c228cc21b86111821020e57580db002a002c41389ff13862c040278af314f2357c55b851f1406225c4fb8b3913ca27e45ff89b30bb61aac3dc87c1024e200c0a4824708be09cc2bb808306ae124c13b8203012e1f8c7a890ea8293200c0058ab70c3e048c7388b3514c2115c2ea8437057220346a686bb0bf209743268efd1015049e41389ff1386357c36585af1406225c4fc86ab12b63f0417a82f706022984083845f024e292c169855f0292124a093c4371402233c3088ba30686016c1df8a330c260e1a083c7c10b5e27fc4f289f9127a2ed44d98ea30342091c44084d90c82049c2e7404f95d6002c55b80db002a209c4ff889313ca27e45ff8bb51602143437285870e66298452581d31eba07d47fc87b9009e32b4690823b146502a640f817508f211dc32840998a1a3b040eb404d8926426c24740158dc62a8c00a82c1073e0e841c48a33029e29e200ac04d0dc6002c5758b01158e2adc302882513ee30ac4ff89c313ca369455180db013200540548f2114961ccc57986cb174902a62b6856f0395005606d8aeb009a026454886e300162c045638ab70c0a209450188971402233c4fb8b3913fe270c4f289f917fe2ed46d28aa30d56053400a845b1efa041c525873315e60f44365889b0a3602a43518a611f16100c7e28db50b7502a61d382a90151041e81982d3057d005637186050d56041c7398d071efa04a453084d308aa116416988b11496227c5c4801515e605fc6078a3309ee18d41ad80171ad9053654886e30c0a2a8c6ef8a791efa0bfc2cb810787821dfc6c5409995221b8c0058b01158e2adc30288251406225c4fb8c2b167227fc4f289f9176a26cc6d28aa30e961aac74e8099020e2bcc3e181bd14960b4c094824708b6124c0a6828e8253101c24a8129178d091e4568247003e0caa0deca91020e2bcc3718ac7156e18144128a03112e27e45da89f71b4a06f422d8f7d0a360b343518a610806114a166c6cb0c0a0e9c05484d90553136c45081c1040f211428f41bd8446) (q (ReplayFast.packedGroup 6 0x40c53c80cf191e292c2bc92bf03fe171c0b48729048a072445d40cf861a10dc1df929d068601ec2ae80f481730f4c18e85db13f226cc55b8aeb15e6322c33e8a03112e2804467860f1092061405c881f02ea047c23c847700ce00e4067808b0cc102e65758af3030a05e44fc89b31916280c44b89ff138628043078a79126e02e40a488a304464afc77b8c8e82f3280c44b89f9136606aa05cc185135a233c03386b9070e02e20a4c4272165038606e89f913662adc57d8aeb15e6322c33e8a03112e27fc4e18bb50c1e1b344ad80e1020628cc0c28a85023e2a44183830502920e9c0bc8a4a82932ed4339411f863a21241e9817508aa047a070caeb0d9a27e44ad89b315e6322c33e8a01135a27fc4e18bb50c1e29e47e0820b126e069451981490c4e323c52584f70af213142fb8c831a0e19cc35c84d301c2359a0d2ca03112e27e44d98185034a06ae3bd8c7f172106965da82b6834327e44d9800b156e2bac5798bb5002a2b7c30786cd1b4a2b1c4ad8687029e05640a88ad514c236e45408e2082a3002c55b801515be27dc6158af30c0627e45da860f154602a4424831d01ba05441cf83a1029228ca0acc6cd0c1e053c4fb8c2b0c0627e44ad89ff1386271c5da89b3060e0c140ac8f991d260f746988179898a0ada0acc4fd1652221412487c712e6153a0a8c9f913662bac5798c8b1406225c4fb8c2b13fe270c5da80990a363df421388a10cae22b20a7c9f912b627fc4e189f705763f0410582e4829b183c4fc8bb5100238044018a01135a27fc4498bff010611ac0e98021114a01a45e7897f113e122a087c6cd0ef6043a0a5c72b015105261df867281a70614069900a825314b42ce806d118a25fa093c93d0b96133c778411f8a36109c247411d884e1ab2087c1d10df5040e40f90d5015e07d40f885fe8183322c06040dd9f7a1a5a054c015000d020e67991a0809f16142ae8b531cb5007e21b885c802b1b8c05480150016020c8c2804f15d62a8c55b8a6101ba1814309872b003e2b1c5198af31522147c0d585af108a0be452540dd810600540278aeb230a2984160800b156e2a8c3a580a90fbe212441589f9176a2ffc00f8a910d46100c73989ef18d21b0c525872d03562bcc5638aef034a392a04cc159184a0aac08f404f809e147a041c0150e6e002c55b8aa3002a2bac0418af301ba40ac9468a91230a298404c8a4b1766170417c40dd80162adc00a8afb15d6007c946918515221b3416086a314c220ac4fc89b317fe256c6dc8c8b150239cc64640db83a621042d786cd10562c844fc82fb05fa26cc5da8a810dfa02fc7a840c19502228205fc5af234102a600a800b0182461406d851f009e2a8c55b8af314c22bac2d7902b1522211417c80a8809f46143c9886520561b7c5d380bf0896013c6a640db802a03043c987cd0dca1d9405fc865050e02fa060c00b003e4a34041851f15462adc53c8afb15222bcc2d786a10153292c04cc7450029020e3958014809f0a4430d87690be2150a00fd02b0029006e2d78448802b1b8c00d80150016007c041804f0e4a026436f851f256a2adc51a8b010b5e2a8c5798a4b15221a8c530916705a6100c42282b522ca27e44ff806b00c61b5c36a8bff124227945e4888102063a8c3294099802a1c94027801f0016026455b8a3516022a8c57d8af314962a4477d86a314c2459c30382d308060ad44fc89ff0b6216cc0358bff13ca194c5e44099809e006c041881f0c3e0054005830b161e2c0404c81e700322a8c55b8afb15e6292c77d8a330da6209c30989ff1762279427b8f21018a164c2d784f90a4d02661a782b30f5213bc62b40978a7e2d5a041c015003e1c9439f826d0612209a027c73f0029007e00d8015003e1e6436f804f0baa020c52d8097210a3eb204bc73f0a3e1e6430f80971a9a19ac8c9880f01b9025e36f8b53087613bc75a80091531007e00a80a9012e026400f8a348133005400d861f015203041898b0f0016026455b8b0115f62bcc53085af104e27fc4e18b4903ea049a04cc097002a006c0548313161e002c5518ab71602292c77d882713f227fc5da89e5195a1db4110821f04cd025e00a801b0c3e02a4060800b0132032455b8a61012e28ca064c313222211dc2e940c1903e14fc84291bb0bf102a600a87250e7e06bc53c401b802a006c371873f073d007e189837b086e02641a2834303ce01ec0da81e30562030408e851e80371b8c00a86ab00162a8c55b8b01158e18147c989ff13ee280c4f28c2b112e006c548872515e6147c5cf873f14960b4c00f8129053a32b479086530526418c2cd8459166d007e3e186051f2627dc6158b9f1406225c4ff889313ca27e45da82d302520a7445688dd12f202a400f840505e6125413e8189046a255c06487111f3102a64508107034a34a200dc00b156e2b1c7c989f7185627fc4e189e513f22ffc5da860516022a8c00d80150de21aac424851f01521d2c027826715e6020c5308b9f0f72226c39f8a4b05a632b479086530b3625ec4be8995041a38c43c740a9956e3694563851f1f2627dc61589ff138627944fc860516021aac57d836d1df62bcc4f5889b16922e7c6d680a901b5041e7bf8e2881b73e4c501889713ee30ac4ff89e513f22ed430286530fde0a4c2cd8f7d12f20df415388ac815306b41a682cb05a6) (ReplayFast.packedGroup 6 0x494c5194127904a28044d68e4d24ce04762c2855d2512042645688bd0c1e20a44fc8bb51d1222848509253092d034639680d1014503d63c980710aba0c4c5a983fd04ba16140144083802a002c0bd8082819f299c3078a6a810701143a580a90fbe0054005884915462adc56f8aeb14f20e2454b89f913ee280c5da8b39112e033c57986cb0106377c548851b05fe1a9c52782030216034c08484031002114a069c0d31c0203d2085c183080e123a07ac3651c96039a069c6cb1cb23d844e680e720c2136c3c640838d962a5c50089ad13f22ffc5da89b307121d2c3ef884907a6034c53082f7010645c40858fc11b72404407a8c4f0e52392c2a985c70d6215e42be8bae821723ac6da88a881eb0e2417b8a9713ee2ce41aa820316b60d5c2c1864f13f226cc5ff9171176a020c3658a01135a233c7e09011189e1ca4725909d11922dac15140cf8152005439680cf24c2011405487930f9a1b942c2862081c3202429840d38f2601c421b880b0b0a157491540cf815201143c980150f9a1b9438d8f59031a1d9426190271e7e16142c7856505b6188412d828504ae0ddc1a4803923ca4a9c09c8170808f16bc5da8126808b011439b80a8808b1b8c00a800b156e2b7c307882500162adc00a8adf0c1e2bac57d86cd154602a44fc89ff1402280c4d98bb517fe24f444989c3135a225c02288410b5e0c6c4ad85c90b9613640238ad514c2020c060404780822b7c551860f047e16bc42087df063a011c7268ccf0c7a04a4358404780822bac56f8aa30fbe00cc340872b15e6011c1cf83a10712033c519404780b6024c71e8047149605cc0c28a33077e1c7a049c183025a0a2424a848f12f20a7c45640478d9a1ae470e877b18fe1bea022ca01135a27e44d9800b156e005456f860f15d62bec55180a90fbe0114726804715aa298454080930181033e0cf8a78818326cc0608a81176a1b346dc80e0812705348364047808a27fc4e189f9176a26cc0058ab7002a2b7c3078aeb15f61b3455180a90fbe03d40238801251a210c700814b15e6034c5638093030a28cc0678103149629e4262915319921f1464140d395d62bcc30789f9176a380418e8a01135a3934501889713ee30ac4ff89c31366212430180d31466033c52584c522a6228421386ad1159034e4fb8c2b15e6180c3078aeb13f22ed47008a01135a39345018897153a026406940f5815202e63a2839e808f002c55b8aa3002a2b7c3078a01135a01147268a03112e27dc59c89ff138627e44d98aeb15f602a40a58af31916011c07a8a91021602e4519810314f2377c353851b04063232085c9ff138627e4366895b05fe29e405c8a330207040c15e855681eb0f4c2ed89f913662adc5758c8b0c1e28044d68e4d13fe270c4e386cd0fbe024c0be81851466033c52584c522a62284456890912ca1f140fd8bb1049a15cc5bb409387a627e44d98ab715d6322c18e860f140226b47268a03112e27fc4e186cd10921adc0bc811f029238741128a78808f27e40058ab715d62bcc551801515be183c50089ad1c9a27dc3668da5158e256c771804701262a440ac81db02fa05e4357409395e600540058ab7039613f4771804715be27dc615860313f226cc5758c8b063a2a8c3078a01135a3934501889713fe270c449884907a6024c51980cf1496131408e8e3c812727dc615800b156e2a740498150817328044d68cce808b280c44b8a01119e27fc4e189f917fe2ed44d9800b156e005456f860f15d62bec3668aa301521f7c0a58af319160114946884301722b54530808315020304454814d123e292c5b58a3301ea2b1c0cf8a79126e0b5c63e88ad0f8a15e45d740f593f226cc3078bb517fe020c06088d11502322c45289ff1386280c366868701ea042c3e38e9323fe226c2f182011156221205cc01515be2a8c054800b01720e7c1d080cf146502e655b8aeb0c1e2004421880313f226cc5798c8b0cfa27fc4e187df017228cc0678a4b098a454c07a8ac7020629e46479305046103d650089ad13ee30ac3438603111a320c4bf828881730c744fc89b3156e2bac5798c8b1406225c4ff89c3176a183c4248185150a02e40bc842711462b1c32b8eb12015011657589f917fe2ed44d9800b156e005456f860f15f61b34551804515aa29846dc808315020304070ce5912b60bf47a885cd064e4852022cafb029606845758af30cfa27fc4e18aa3008a0e841c48a33020629e2022cafb029606842ed89f91366002c55b8aeb15e6322c33e89f7167227fc4e1801515be2a8c05480e10b6603d454881751466040c53c8c9d008a055c05089bd119105d657d814b0342002c00a80a915462b7c07080f5152220242ed89f913662adc5758af31916280c44b8a01135a233c4ff89c317ee183c366818502f205d45259153034a101c0bf80670d72125424788b3045608b477a83df11721ca20d2c9ff138622844b281fb1cb105d6005801515462bec575814b15e62b7c0c281790186068405480e101ea2a444fc89b3156e322c5018897140226b44ff89c30c1e1f7c1118175034a101c35c8657216a123c2b786331231069640f82231152247c85a8401093d05d65488a03112e27fc4e18aa314f2377c49b8045009a26f448d40f590122bac579867d13fe270c4fc86cd002a2b7c0058ab7154602a43ef80b91466))) (q (ReplayFast.packedGroup 6 0x49e1d2830b023e06c40af82172345047e3728f950c3603644fe411d801611b456d410b811607d43fb40ad815e042c0568f750d51042e3138b1a8213002c236894f0626464c08883928023002c00886190362353c285802304d62942008c00b075a186445a801104d5040e189800b08da464c6a740ff966a002c372871b0aba1cc401440f98dca206c4099027098e144c35f85230e0d035600584311ae2002c1868b332326328431c40d1801610c42c2855d166a00a412e82e725be1d4a058c81b0dca3a9c40985130e0d0296005866d003f1eb440780e2801b002c4cb8b01001a002c5758665156e184c3028a33158e1714530801f1f9a331435180171cba292c57d928d0ede170a00fc00b1cba00343328ab70c2628cc00f8a4b0c0a2b1c00585c514c229e417b8aeb16022bec3b785c31082147a00fc73b0015003600589970016397400f8665001621a40068ab716022bac57d86cd014a2984058882b01aa0342058c1ed073602c451940a58ede1b3455b800b0882147c1e383a5108216bc0e280a51a0502c60cb91290ba5003600f8665156e2c045758afb0ede02c457980f914f22adc005851f001a16bc54882ff13d627e42e2838f105502c65758b0115f61dbc53c8665156e02c407cc37514c220ac4fc89b3176a4a2c6818ceb0df102c655b851f001a16bc54884490941010600584851092018c5db832f04f6109200fc00b1cba007c332800b10d248a455b8ac71b4a2bac5798afb0082298405880d1105607b41cd873b14650346580800b13f227dc4d9899d1a0a2a4452583ad027902c65308aeb16022bec3b78a7901a24672020c665156e2c043b7800b0882147c4208041078e0e940e28b91014b26c44dc88db112a2d9a020c84114f200ec1c7882b13ee01046158742803f1994005801f014a2b1c6d28e5d16022bac5308665156e002c4348afb0d9a1dbc069882b06f604f454886a3251a267473e89b1130202c2069c6cd13f227dc4d9899d1a0a2a446d98a4a814b002c72e80d2802b20ac4fb8c2b0e8627e45da80bf06362ce449e8bff05ee256c6dc86cf014a07541968331176e102c442801511a625cc34484e081cf16bc6cc40d39602007c1ba8665156e2bec5638aeb14c21dbc41580d193f226cc5da928b01633d54681401f8016007c2fd83c6803f002c72e8665007600349468a9115f629e46d28aeb071e0bfc590400d8cd6002c72e8869001a007a054c997001502862da8b208127220404180878d0609cc359408391922c9c050854c808f2b347e8895a808b2d0c35e833080831b4c0a7403f886e0c3400f87a514fa04dc0da401d950a19da005c00b0dc500565da8ea1008d002e00a800b02f600fc00a8083003a02a4022800b10921cdc56a882913f22ed455b8adf14c23cf451985af0b92140c03180bf140226b4551823f13fe270c4498bff13661d2c3ef8aeb063633ac26c8c791522010402387ff100630f43618e4a808f2ed42d785c909b23c1c2f3804680832adc5308adf15aa140c031867d00661a04058819f15e638f4525403f8dc602a405c80a90e6e00740058ab7002a2b7c0bd85af154639fc4fc8bb50b9228044d6893d13ee140c18e80450e9602a45758e0109b2021c548884503b6010431e8ef10d6215ac299803f1bfd010642285af1cfe27e45da85c909b2380450089ad047e280c44b89f70a061f7c340872b01262bcc36590110382010445e8979023201b2043c00b002a05ec00e8ab70b5e2b7c5518e7f13f22ed45758e011406225c281805b01060c2c0228437068a0ea41d3864b146618a40c28a85023e2bca041c0a90e6e00740548045002a002c424808701061b8c4228ab715d629e40bd85af05fe4044365872b15e5021e37183750e961f7c5518ab715be2bac53c817b14c215642d7850305ee27e4035806308a6341c59f841509b6392c4508f5f1879020e3718a91003a011400a800b086e0c340418aa3156e2b7c53c817b0b5e32dc1c48cbf1466016c5d1929d1f2a0ff43c581370e0218da041c0a9008a0c3421b801d0e961f7c00a800b10922a8c55b8adf15d629e40bd85af00661a043418389152e341c65f85871402280c26d805b15e626b444b8ba3068a024c0e280e71c96146c84f8169030a3e541df8a32803b02a439b86e3154602a4022808301ea1d2c3ef80150016212455b8adf15d605ec54880d119a22bcc4fc89b3176a2ffc00e8ad524c21a8c53086c31ce2100c1978c6900c6313c7258e01033e369200ec01515be002c55b804515d6334450089ad13fe270c054808301ea2a440688af302f60c7407c80d308b6116400e8e4d024e04743588571181d007607a8a9108b2116c18e8aeb19a228044d689ff13862bcc3a587df010e303c2bc88ad023a25e400e81830511021e2be808681f3020c1cf83a1146615741ad40d3861603fc55b8aeb19a228044d689ff138627e45da8af301a621646678a330752040c1a28a5f158d034e5758cd11406225c579851b01ea2a44085831d13fe270c4fc8bb50f261d2c3ef884901f20f4460784f70af216142ae8029021204740fe820101a5042633e81450d0e1ed4563881f1b960cda07cc30b01fe3344501889715e61d2c3dc818d0b0a157442c802902120a84249818514660ea407c8342821315f418e8cd113fe270c08487c90d0e275c56388a30206) (q (ReplayFast.packedGroup 6 0x2c1dc84410d2e16142ae81e507aa0d0c813803b207d0056008800b07722bac220800d15be005455b817b0b5e334439a89f900b62ed46178b67061a2a444228f6d029d005653c8011001a2b7c00a8011001611040c3401594660e3c85389f7185615840528ac6802300340088015005649840a5802b002a00349308313023a273c5308399104e27e45da800b0862004456f8041156e05ec2d78f3d1a0e28cc26983af061e0bbc386819317bd01060158015001a4984189811d139e09145808a610732209c4ff89c313f2271c49e800b129e03dc236801115be052457d884106da2bcc77d898716921db40fa84eb062e379c60b83ab06f1005600a8afb14f20dd40088b010056292c41389ff13862c54713401586ea0044006800b0f321b7c0159261104e04f44fc8bb5002a2adc0bd85af0b92134c7548ac3139e156c30d86371332404a00ac00d0056292c0089261002a29e400580ef00b2127456387b90e4a0b0c579402b8e7e004200ac0110dbe1e6453c8a61001a2b7c0058a330c2a391c4fc8bb517fe04e455b8ee70e7e498414a84311a9e19b412e85f30c3626642a1870509d635ac14584a6802329840068adf1602002c5758015002200ac55b817b19a227e44d9804115f61dbc6828031149602b46d280d280832bac0068adf00562adc66889f9127a2ffc4d9817b00220054530800b090a21240208a4b01460e6493081d30212253c7e68ac501ee305c563404196022bac0068adf00562adc0bd800b002a00440618a61090a02b43998ac71b4a2bcc66889f71856180c4fc89b322f61b2c5da8e01218628044d689ff13863a8468384c109b21a1c873402b802200545808aeb14c20034005802b15f61b343b78f6914960f94399849d006100ae773800d00160044077849d104a28044d689f718562b1c00a8adf218a022c0159261086211b41899195023a1fdc6b8881d043500ae0068adf0c5e1e440b982a480232bac530800d15be2c0451986151c8e27e44d9801115f61dbc68284a1006100460068adf14c228cc72389f9176a004455b8f3d17fe0e6c30a801515d6042493086a3029900460068adf14c228cc7238a01135a27fc4f289f913660e6c30a801516022bac00585bf00222bec25d876f1a0a419c01881cd01a620240374011801a2b7c00a8aeb1602040c93086a31dce29845198e47140226b44fb8c2b13fe270c4f289f917fe26cc1cd86150016088c0088547158e16d42f491e3218a13dc045802b15e61b2c8b88ba509fa023a015c7fb1946084423a91b2802b2c045758a61001a29e41ba83bd13f227fc4fb8a011366279459c89ad002a2bec25d876f1a0a292c020802b02f6053a015c0c315d62bec4d9876f1a0607346828a4b09a62a0436689c7127a2ffc17b8adf109216fc041860106d2176403e805b1dce2a44399832f1c861034579802b0b2211a2041c0c31dce08744d9876f1a06073417b8e430cbe16d42de809280832984575801515f62c0400683bd13f226cc3b78d03039a34141ba84bb1402233c5ff8bb514f20bdc56f8a330c2a020c55b825f0082468404f8729202901064d98c8b15022ffc060888b167e210c4a28040810728cc5308aeb002a2bec580800d077a27e44d9876f1a0607341ba84bb1a0a28044d689ff13ca29e417b8adf0b7e01be77386151c86151c32f85bd16dd00565808aeb14c200341de89ff112627e45ff89b314f20bdc1ba88490162030c0378ab7002a292c05181d308d638541968bb700d603a200ac00d15d602c4037817b156e00545808a61077a28044d689f7167227fc4e189f917fe26cc53c82f706ea2b7c00580d101062b1c32e812e8107005c5488e73078a0bdc5808aeb15be189c3998af3006245c46af877f0a42228c041805b1b4203c40b9808b10961acc77a86b881072fec7f586f70bd901be773801581862c04530800d077a27fc44989f917fe2ed44d98a7905ee0dd442480151496028c0e9846b065a04b40378ab702f60c6c5db80e880df00345308a7905ee0054525846b06ea0ef44fc8bff03a60cb409680a3018627dc61589b315be002c24288490b7e03bc24e8ac700662b142da8e0520223c1c03786cf066500563a58b0114c200341de8a01135a27dc59c89f917fe2ed44d98a7905ee0dd456f800b090a21240798ab702f602fc2d7873500c6341c04380df167e020c5638015108a2b12041c0c30bb61ccc04189c915e503ce00583c5001a0ef450089ad13ee30ac56f80ef093a2b1c01990c5011618bc00b80f302e61aca058caeb14c20ef44fc8bff14f228cc058811b149613cc095411b801a2b7c519861515d629841de89f917fe2ed453c82f706ea046c55b814d829a053e3998030829b01a47b5411b9dce02c65198aeb14c200341de8a01135a27dc6158b3913fe27944fc8bff176a0dd453c8adf0ac23cf45638ab70236292c93086190162347c579411b801a2b7c30a82f716022bac11185470e662bcc01886cb029a2a44422808701be046a0a6c76d0016121442483d3159207146a7825d062904f63cc800b0d2e157409e414b8016253c189811d022e1a5c2b2825504b200e430585050d3905262788ea8827301a409c8380827b1b7c39884cd0be504e60e28c131d5103fe2c280fe82533e548f281ef0dd6009c3b48637098d047e15e81b321a9029e08f81b1014d) (ReplayFast.packedGroup 6 0x209c4fc89b317b23adc6dc90911e12364c54888a11cb2256c17b82fd14f23d440648f310df901f653089d10e5600540058af3158e1b2c3028057905627e46dc805680d729840048b0714660e6c3098063801620944fc8db900ae20144038f6e80af002c41289f917b23c244d98e332122228472c901105fa3d4497f90608037006c4124041a0c243ac13e88f2807f002c0e98e2513f226cc5ec8bff1b723c246c98f9f176e22847a883628037000c4fc401580122c1a006c009160e2bac5258afb03a608f2005c0570013002c054800880171b8c004800b230a0032005c6e30036002c00a403187322982005c00b0062397400440318dc601040188aeb1496298401f8afb05ee00c41cc884100fa2ada01fc03114c20e6455b8afb1082298400480db0c2628cc81580090016065c0358063007e01f43028d3714aa0ebc0ce406b8016065c03180db007f00fc53340638016065c526803f875e0fea004c6e30012006e0058c5d001900460e4822e80131b8c005800d002229cc00580090022013c006803f0c6201040188a4b15d629e455b8afb00362a42027c03b079900fe005863110ce00fa008c6e30016003462e800b001a219c00887a300c600c4884800d00d60046006800b18ba05ec00680110062020c930800b10ce013a041c00906ea00c4005848510922bac53c8a6114962adc57d82f703a620b436689f913ee26cc5ff8ba1133a322c56486fa80230044395800c80232b7c00687df00120dd4018884900221d2c041860f019e294c5558a3d051a2ab417b80a3104e3da492481ff090e11ac4ff8d510aaa224c864812d1c95020e0048375001a2b7c008874b00621f7c424882b13f226cc5da8bff15d629e45308a4b156e2bcc17b80bf063630b48b88e4a802300c45758afb14c2292c0088ab680fb16bc0e986cd1132036a004c01500120c2c00583a500fa002c43380dd083e10a42b3863680fb002c2208867248a0582004c6e30016005443380090f46018c0189109002a002c0048c5d00d501be369812518c21d32035c06f0016219c3d18063008200c4390806a80df002c4338031174e2d3c222406b87322bec3518ab715e605ec2d78ed080c735f4005400980160054433806300de01ac218846d129e0c4c08e8fcd008235ac09a84ad05d609a40dd911f02860022037c0150016103c035c03124c1018e005801510ce018c035843108da253c189811d07de01bc1d78fdd1ad60de409a84ad03720bac134406b80fa018c3718031251a12745758ac715f629840f686a30141018e371800b002a3174041840f01ce12740188aeb158e2b7c53081ed156e292c54886a30cfe074c4168ee1108a2f1c4fc89f700d6018c49e8e611eda30ac57781c28107005401880f524c101f6020801480df002c21883d680b3064423a84ae8083002c43386950f4e1a5a018c745002b003437140118c1e036a006c00b001a2b7c008801500622adc020910d078e016c0f587350d2d0106018800d02f62c040208a4b104a27fc4e18015001600442208a7900b201bc5798b1515f61a5c5fe81eb09ca409c5eb406f8e4a005202cc041149629e41c68031001a05ec5808825140226b44fb8b3913fe270c44989f9127a2ed455b801500222b7c00585af0e6a341c269872515e607fc58a8afb1d5207145cc822f00760b3c5198a85018e017c065835921b21ae440183010b3203b2020c73f002900c600a81e10021005600580110882003456f8b0115d6005488683c7074a016c0e28041156e05ec668873520ce27e457d8bb500b201bc018876d0d2e161465381df158e04a481f838a80df0e9418580a7024d016600584411afe1a5a020c00b078e07141d2910d08822b7c1418081146618548338afb0eba2cd46a78447050a00ae145861b02bd00565808aeb0022003453c801514960e3441389ff1126270c0158ab702f6010402c8af300621b2c58a81ff0eda2f9c57d87b90fc615740c6822f204e071437b818080b30104006802b02f62adc5758a79002a292c1c68827140226b44fb8c2b167227e45da89b31602004456f800b007628cc02c8afb09761b34833821d1916043c26c81c900de176c0898a91251a0bfc2248fc10e523fc44d091f912c239a4348406f95d6072455b8ac71b4a0fac5428af506063fc202cc00b002200ec519870f00820034015817b156e2bac53c801514960e3441389f718562ce44fc8bb513662c0456f80ff01f22a445638da507d60bfc54e809516ba380454286851f323bcc4588f0312d2074476a8ec680830034015817b156e2bac53c801514960e344138a01135a27fc4e1889313ca27e45da89b313ee2c040088adf001616bc39a831b1a0e037c01d84d914662a1402f8ff120ce010457980311abe38f43c0868317c5010657d8a79185628cc2b08ac7176a2adc2d78a8500b6037c59c8a4b15d61c3c0208a91108a0bfc7b681db010e19dc70f8d468083002c06a8ba3133211bc10c816680573b9c5758a79002a292c1c6882713ee2ce44ff89c313f22c04008800b00562bcc64786cb162a07fc5f38afb0f8204cc01d8a911466211417f88f71bea4364566850108c6023432c402b80160044220802b030e28ca015c70f14f20054525838d001a209c4fb8c2b00220c7456f8b010c2a1584563881b0496038c57d86e51d9d005600880151dce)))) (q (q (ReplayFast.packedGroup 6 0x2ce44678dc300ca292c53c850903fe0bdc95f8149011605546ba8cc9024a1c6436a84f7025606f42fb88a111be1804311887f031601745194065836e209c4fc8bd91b8627dc59c89ff13862ffc0d0818100160034378822314f20bdc0a4806503763bfc5198ab7070204ac0de88a90122073a032c17f1b91002e57981811f9a068400681b7104e27e44ff8bd91386370c0d58069096a02545258a330016207c292400b938e05fc77d92bb15f6049400582fd00c901a60d081b7030206ac41389f917b2370c5ff8fcd1dfe292c5198ab700d204ac25a8eb91142396466041bd9b8604ac25a88a28357209c4fc8bd91b8627fc4e18bb5103e3f342368313001a4bec62c835f012601bc25981f51d022adc2878b49025612d42fa8601114a08340d581bd0e8e14620c0ca610302209a0dec3ad08da22d403786e10a76143c60984d083770f143a441b5878a065c0da41b782fe2c020dac71d0e5d06be45488a511ea07646e688848123080c6bb835901223a8a0d5ce850089068601f817f82fe1b8a0cfc5070a1606c497d417f94c227440bf419188f23f920c7c76d02a102ae0c888710b521a6c30f86c680ab048401c8545031e02ac02a419d80e2083c26384cd16a21c2a0c9c9f917b20f6c6bd41839e7600a20bfc73702fd06061ce89f882ff00343714093812611b4037850f25f505f62368cde81d32334074406f8626207c595835f18a5002e005806e808f002c0234179801607020bac00b0641002600486dc81f7002c07d417380160ba20b8c00b0ca905ae005838482d3002431d41678012191a0b0c00b036d057e005816a82bb002c2a841598016082a06bc00b01ad055e00581da82a3002c673414f801607e2076c00b01d90536005914e8297002c954414980160e0a0a1c00b168104fe0058acc827b002c19a4139801210e209ac00b202104ce00589fa825f00246ae412b801627b2094c00b06a5049e005844e823b002c47b411b8016486a089c00b230d04260058f9c8207002c7c540ff801641fa07cc00b20ed03d6005907281e7002c7e040f180163e32077c00b1edd03a600588d881c7002c46d40df8016256a06ec00b0c81036e005875481a7002c31e40b18016190a054c00b0c89029e00583e281070024130407d80160f8203bc00b109901ae005885280871e24304400d95d6002403580770012003441389f917b202c4583400d8012002c0358063002e005405486cb104e27e44d98bd9015a298456f84b5019e22840068369158e010c6ae86fb109e073404140439152276c452882713ee30ac4ff89c313f21b2c3ef85bf0e9601f4005895b174a03f4106400d819e209c4fc8bd9096a3adc54886cb136602b44fb8b3913fe270c449800d0086034c52580d514f211b440f8313014e316457d81f50f8e47fa06acd91040a0f42069c6cb03a63fd2021c00b0d96209c4fc895b13662f6405684b5019e22a44ed894d122222944af88a11d6e16fc0218dd309721372021c00b0d96209c4fc895b0bb6230454889f7167227fc4e18bff13661f7c2df874b04a2010c52580a714f2034c22a899906aa212c2b4820300921f246c3888481a71214069846706aa212c10180491caa2214038858b09661d02069c74b12d21b2c3ef802d0f921c4c25f8500814f11b440f8b2b016e45e4053400d85ee003453c861501a33f3451940cf80161e1c673400d85ee29e423682f5104e27fc4e188930d96229445488a3041a276c25992fb149600340e98ff50966207c41389ff1386033c59384fb1a86303c0fa87b906f237c494f40cf8e96207c3ef8145005a45e43e48df107a24a7c7e34043901211ac0678042814f0eb417188b500721bac29e83e9014e1d8a067c1d3038e3abc6e684b910fd032e03883f916ca2664064c557018f133410740c18bc2350a035c01500d6126458040bf904e27e45ec80b194c21204551406b8e8a01aa056c00b0f12213c13d86fa80cb2ffc7dd806518bd024e30b881f06260d7c04940a980c62bca053c76d03e501ae53080a7002a018c00b882713f22f645ff8a4b03a601ac41389f913662bcc52581d317e22c0475b8a91014b21c405240a7802a018c5308dd92452209c7b489f9143e290a052d13f0cc61e5c17580a30d8a145c8bc40a38b52398a050c5b51579018e0048063160e027e24c8aea812b002c3c18ce681273a042fa40878e3643ba041c323192a256a035c4191545018e3958b0080af21c43608e80802f005c3714045801616bc023403f801201da00bc009008a01dc55b8aeb008a005c0058a61002a2c046018aa2806f0e641cd80871465005e01f8a61002e015c575401794c20dd41cc839b146618d40cb80ad08c211ec00b8451158e022c02d85ad0c0a0f2c61b84f709a6149c2d085a50072110c014813f006d015e00a80630c2618145198083158d00fe5308057007e2baa02bc733073100fe5308045002a1264399803f14890116371804513a22982022cab715d601ac022860f15bd011641489f917fe2f645da8a61002a3f7c049804500ad024e40380578016015a022c8050da21b3c7008044811f21c40cb8c490ba501ae03586e2811b002c4854087815e3dd42e9406b80d62ada03ec5b70b720084450896310fe13740ae406b80d62baa038c1110f2a01c2035c72b14c201ac03e801513a2020e57986cb0016) (q (ReplayFast.packedGroup 6 0x4744d98bd901be2ce452580ad0182080c64a88ef222e2fc43a28b00803b2bac5798a9100221b2c41389f913ee26cc5ec80ad158e00746d28ab702ae038c4ec8605060e1aba00ec00100222b1c41389f913662f6436583a506163a9457d801d00562c043be8bf1067601aa015c001074a0c2c6f688710a3a1e540158059013900ae175913e803b0004185882713f20e947528afb1bda00fc56f8795019e064c2c58b8d0f5a1f9401482830eba3e54015401195d6007400a80491bbe00445798ab715222a8c53c86cb08120bfc0b9882713f227dc501811b13662f6449080f31672225c0568c8900fa029c0a38df480932bac024801d00222bcc55b8a9114f21b2c0a882ff104e1df44fc8b0101be16bc027408f806e3edc2118f84809f000429f8dd910e2187c2d480ab0d8e028c25284b08093000400e8011009e2bac41489f7167227fc4e189f917b226cc00e801115e62adc01f8a9114f21b2c69687df13b2033c17f80ad0042228406a80df13ba056c72c401d802a01745758af300020e9400e80110d96209c4fc89f713662ed45ec80ad156e2a440a8877d1602012404785af1466055c06f8307056d02a6000851d10e20e9402c80a38eda376404ed1790ff9026e000881f0c3e3a5491e80c4809300046ec83a510e212c200ec01515d600dc024882713f226cc5ec8bb513ee00442ed8af3156e2a440bd8a4b058e1b2c84889d911160694461815701be32fc6838307003a01b2041c001074a207c185818d07161bb43b18765099a06e40d8837080931d1401f40118022005201ec0010c2e3a5401e81b108e61a64952913f0cc6077c3f2403d80020e940ca801f804e44fa008c03d104e27e44ff89f71366224c4e18b39003e2bcc0cd8a7915222bac5258c8f0932121417f86cb03fe0b1c5ad80d506b2332406f84630af612fc02482d911620044442401f904e27e400f8a9115d612645808cff00022bac30b8e950616199c1d288711d4a2bec3ca9179014500f601e801480d30ed4000403d803e2a4441389f917b22bac24c8b0100d2000441389f917b20bb401e406992062a8a023c5e5000100f689f815101ae10f43b68928803f00f400a801f104e27e44d989f7167227fc4e18bd915222bcc53c8aeb1496323c36582ff019e27641638cc916b6228c938401f808e00f45488aa3003e2bac41389f913ee2ce44ff89c317b204cc208841315e629e401f86cb05fe1f7c0678d2d01aa037c45288a91caa276c0ad401f800200f42c5801e807b0054023803d104e27e440f806315450196000811f06d5018e000830b074a018c000830b1d92371495192ac80c72bac0008ea515f500f601e805d9546011e8aa8a90807b00042488619074e207c18587ad1bda067c01e84ed019a17d405b86490b0237a43a285270106090462d8132807b000430c881f06160d7c0cf85570be900de18e80018dc6000400a82c1017d00c62168d9680030004371402d8dbe1ad401385f30f3a13343984001805a00c43998000805f15d46cf402d80021c94031401783fe27e44fb823301be2ce43e082dd06b1000600a8af300022982006cd2b01ba041443f4001836e00041ba83990736003400b80d1158e16d40d186cb0efa05d450a806b063e0ca4074401780020e6439f81a1036e00041ba8037001a2b1c2da8a910d462bac365877d01c60d02006c00107321cfc0d08eff002d00060008a6080171e143f4827700d50006579800b03020f4c00686f1036e0684242882713f227fc4fb8bd917fe24f44e18b391b8600bc04a84b500d22284452805d12de2b1c2da889b041a011c08980df005a1cfc0008b1d14f1000600088a5041a222c46188a911ea228c4a48a3703b201940d7809b17f600f4779846680bb00bc0d08181001606dc5638069104e27e45ec84b5012a370c4fb8b3911463a8c02e8a79149602742844069890a1aac00683d3104e27e45ec84b5012a370c4fb8c2b13fe270c4f2893d069a0c4c2368ac70b6a228c45088a5129224244b7805d149601a444d8125041a22140898253005a11940548689164e0b240fe82ac815316d40548b9f09fe183438c85ef021628ca054cb2705920a4a016c5b5005a1a2c0808533015101a63dc83391d461b7c3458d5b02e209742cf405d8e7e0032017c1b7104e27dc59c800b03020f4c242805d14962b1c0178a790a120bdc119809d1aea4afa017c00b158e017452581b7104e27e45ec8dc313fe270c5da8181001a1bc40d0831308da00bc55b84b502561814010896300d2049444d8b4309be014a034c7b906721b7c6ad825d0d6901760d081b7001a06040058ac70446209c4fc8bd91b8627fc4e18bff176a1bc40178ab70256181402e889b029a019645488a511ea083408186d716860764198405d867206ec381402f9dfe0682005caf30342060402e800b0bb60f4c0db8485104e02544fc89ff13ee2f644e18b391b8612d40328a4b0a1229e40ff88a305ee0d544a4896702aa119c6ba802f0ce1019641389f917b212d46e189f7167227fc4e18bff012a0034378822314f20bdc09f8069146606d438a806480d30bdc4518091035d01962df82230de2030c032845514f222a444582f711ea230c1aa803d040607645fd4065832e0f14502913e80bb2bcc0d0853f0302002c1e981b70d56121441389f913fe27dc5008bd91386) (ReplayFast.packedGroup 6 0x30f48a98f910392013a019c0090092008c31a8745003e00cc5898aeb14960fc45518ab714f227e44ff860513662f644e18ac701fe1cac29f8af3191e07fc36582c709ee0f4484885f70af6228c04585c70abd00ce00480490046025c3468ab680471d1400f87df018600245758a4b07e22a8c1cf8adf13f227fc50080cf17b224f444989ad00b20124011849d158e00cc7a580bd0b6a03ac069856b1c39016656f80cf156e05ec09c8f4b026603fc02188a1113a25ec24586f7039239646834023800201fc88284ed01ae10d40b48d27004604dc56c81ee809f093406d4049800201fc31785d91e76162c27180291a4e077c30583f28077000496886b4804b00040ee8318803f0004004830d0856007c657803b007e1cdc00fc001004a002400f803b895600ea01ecbb517b2023a00fc03f002a000400480250fbe298c21580c300763f34255849d104a27e45ec801f1ffe01c406b401f80362ada006c00108560c340654009801a007c1cf801f001a0cfc00f800d0eea1ccc39f80010092088c0048a91156e00f46d38ac70c0a0162024c0010616007c00483d9000d007e006801f013a007c00681a7002a01ac03d8063007a013c5638ab722ba27e45da8bd9009213a203dc0010616058c0118cf480d7007c006809d003e00340d3803d0012018c0278015158e2bac55b8b010c0a03d2031c01f001a02740048001030e10f489f803e803f1ccc00680dd0e7e007a01accfb1049007e01e822300122a440128a33003e2adc3098035158e016600a80370b5a20944fc8bd9176a26cc4fb814d15e62bac5808bf10d963804056815706c900d6000830b103e0d7c07480350ca1011e00084cd0a7213a4060820e803f000418587ad003e00f601f80098e56002405c800c801300540068047034e011c006809d000202ec01e80630bba039c0cb804710e200341bd8c410e6e19f45798a9114962b1c5758ab70d96181433c800900b215240358413082203ec450898f02f2057c4d88fee80d71814365806b011a285450789b51322245c0ab82c721d6057c0a140598002065c5c6816700f60e441a5808b038a37ec82886fa80130004006837b00b21774004819710e21cdc624876d025e03442ad87f5232d01660cb88711882312402c8c4d007240bc8c440d180021774004830b171a06540b38761036201ec30d8f95069502ee0238063001a027400084e90d6a2e341758228810715041ff4047808e00341c780010076011e39f82ed007a018c0548ac7008e01960b58ab6807b003403281a700ca018c006804f01390066000804f003200f430f80ab247a2acc0048563171a059c07292d480cb018c006837b00ca0e3c00082f10ba2020c0b78483171a169c16a408380021a942e8406580020bb40318871001a0dec185881f00b20d7c32840638002020c03280630e6e12745798adf158e2bac36580330b6a20940b0819280c701940688737152212745798a4b104a27e45ec89d913ee2ed44d9800d074628cc57580630d960b1c6d28ab7244a02ec09a406380022f64031828306d620342008b8d1f2a01ac3b6875b025d034639f8065093a2bcc5758a91158e1b2c41289f913ee26cc5da8bd913b202b401280d11466369455b922502ae19dc7c14025804a0002068c0010616162c3d6406580020194041c0d50019019606887df001a1d14041882513f20274061806500062ada04eca330746292a041c74501a22a44006837b013a1cdc000881f061620944fc8bd900c603c426580d70f9e1334041820f026e1e52078c367036203a44a987b2813b000404e8e4081d3000440f8c5306cd0346068800d01bb000406ac03b071d03463a2800d01aa034451940d58746185451f40d180ca05ea006c00d002901267db84010091033633e8ac71b4a4702062c81b16b1030665083d4817f346c00040bb82ae0c1c7a840b796021f6403b40818bbe0002006c00d0e4a020404fc09f1601029e40e876a813b132c75d409b8eda01da048cbdb00ed0206395800c80fb27e45ec80d680bb00041d380ba80a7000403f862f1d55011600d8ab08057006c512400d801a005200bc2e11811003602e800d0029004636f802a801b00445798a9100a6020401f8b01104e27e404a8bb517b224f443680750e96005c55b85af1a563edc4ec896f080222940248a7905fe04fc07880450dae04140068575228d0126000837f00b63e147c18613158e013c519401780ea2bcc5808827007e0124525807d14f20bfc00e8ac70b6a005a00ec01f003901d6782882680a72a4457980811602209c4fc89ff13ee2f644e18b39185621b40298a7905fe027455b89d9025634ac4518075158e18142cb8ea306b901d60408a9115e62c0441389f917b20044029809d156e2764436812b114a228c6958a7905fe27dc59c89ff13862ed401f86f10002257c2e28a330c26024472c80f10daa137c2d5888480a70044040809d156e00fc5808a91104e27e45ec89d910da04ac452809b158e18144af8bb509d200043788b8d02c61f941bf81e300b601d402984b309bd027677f803e81031cdc008407d80020c2c1d28ded0cc6058a027c5fd0001007600084f1003a09c2024c001077207a444180811e8e0f22015d2b5000100760c781148023005402e801515d600dc00e801115e62b1c5488a790d960bfc41389f913ee))) (q (ReplayFast.packedGroup 6 0x2b7c53c8f4b0d96424407f814b030a2294454840101c2247c1fc858308aa0132012c06d0046207c0c88121019200e200dc0170026006c1dd8025008f01f44124025801200f4009801700360eec55b848500da20944fb8c2b006e009401f80830d6a011c4cc8030806f20944fc8bd9006e01da012c00900260eec02c8071033a3ffc066401b802e2adc00d80130e8a28cc30981268037002400d8025008b004c022403d88de098c0874025802e2adc2428013004a087c01bc5af00120f4c412814b1a0e27e413f855500790096004800d1381006e069806f08da4bec2b183e8802f006c00b80368037002403680e501d2006c00b858b227e127414c401b802e004c0128017002600240228105103e11b400d8237022901161c78150806f004c012c33f02a1007e03081508037016423680930225005e3ec89c11bb2004c00b801b008a0cfa00dc0130012006c00f8060802f2bcc00b882713fe270c4fb8c2b004a011455189f913662f646ec874b0b7e088c0098ac715d628cc30685b50f121e1c36583b7173e038c4ed80fd023622947248036808b376400480d50eda004c036805900660bb403980e9020a047409c8137024a139c29b807909a2084c5c18fff015235ac05640259bb2006c0048dd9104e28044d680d500262a8c5758a330f0e04cc20e8043227e25ec56f86150231007e0368023004a421440f86ff0dd604e41b9811f07d9006e00480d500da0164019807301d2047409c813709ce14dc6c440179bb2270400480d50b16060a009c015003e006c024801302d62a4c00b804514cd012600b801b027e007c004806d021604b2009c0170036004c00f8a9514d201161c48150802f006c009801700c9006e024813f003e00240ad804502aa1c9c589882713f22f6449e804f003e2c4c00d8013158e16d43c287830ee22adc302806b1f6d013e03f913f004e013c068401b80a6007c0488b1302a2056c09f801b003e014c048816d13f2280c44b8bd91626002402486ab01861db43c187851546292c95d80ff05a613a4043888b017a051408b88e3015e06246884091809202fc0048049103a036c029801f003602d404883f080a71ccc024c0530092004c032c065158d014e0298049002e050a029c73f027e0024036810b0026007c029815b158e2adc551812915e5014e0ad813f001201b408582230092004c355801f158e2adc302915d006a27e44ff8bb513ca270c7bd805315d62a8c5798b030836122408387f080a7007c0098ac722ba27e45ec812b0092181401a8bb51ef6280c44b89f7185626cc2d6800907a6168c5758aa315e602643658bf10a36040c0d480dc8093004c029801f008a056c5518af314f22adc0948ac6808b014c0248155001204c42a48149008a1dc43c2801301ce007c55b839f158e4574099860502ad0116009801b018602cc02241498012055409884e9027d014e029815480931cfc0aa4017809204fa009c009027e005c009801f02b204b2009c013029200240368b0e8027002400f813f002e030c0ac8b130266209c4ff889304fe056c3c18a7902be1074452889f00262bcc6598a4a82bf007c551415b80362c020acc73f029305240aa801f028d055e4fc893d00d5055600d89c0829304fc00b8008828f1dd40a84143803e04b65898150816b1db404380b481b711e406d406b818632fc0968021114a25dc46089e900d504fe00d803e80831bb43a74037806e0102000c75900010216042800082771e8400041398eba000209bc75f000104d634f800082631bd4000412f8e120002092c2430001047e70d8000823b18e400041158c5a0002089c13b000101ce0398000821f10fc000410d849e0002085c3d9000104160cc8000820304c400040fb821a000207ac52f000103ce951800081e3335c00040eb90160002074c7ad0001039611c800081bf1ecc00040dd806e0d9206dcbf900010356968800081a7412c000408981120002068cd270001033e1cb8000819746b400040c797120002060c03722e902f621a8000817727c400040b99ade0002057cce9000102b660c8000812f0e94000407f80fe0002046cb330001022e1a1800080f70d14000406d861a0002035c03700d9018e219800080b310ac0004055867a0002027c1eb000100ce1dc800080470e9c000401b8e6e00543a2801f0fbe030c00483d30066013c589802315d60fc45518ab7003627e44ff85af0c0a2f6449e89c31e96054407f872b0f0e010c5798c8f1116259c36588d5029e037c25e804a804700043a2801f009e2c4c01980230fbe002403f872b104e27e44ff8aeb14962a8c53c8af313662f6444989c30d960b1c6648c8f076e15ec4ed86631a5a349c3e481c51fe9013e01980230fbe030c0048049002e2b1c55b86050035005e00083a9061a435440f8eb3015e064400b404980020dac1418291227d00ce00080230e8a007c00480490066013c589882913f22f645258aa3156e29e407f805500e213a435a843504ba202a02acaeb17b226cc6ec8afb1ba63514366810f02b203cc7a8404f8066002402480230e8a007c04b872b104a27e44ff89f713662ed45ec89c318562bac5258aa3156e36945638af301fe380436582c7004222a45d289771222013c03880550a82031a027c82513f226cc57582c70d9627fc4e189c700120f4c6ec8afb1ba6) (q (ReplayFast.packedGroup 6 0x29e4579882713fe224c4fc8bd9176a0f4c24280b9149600740ff8ab7009e057404740078dbe01b401686b500c609743c58aa6800b000c41389ff13ca27e45ec8bb5002600440039283000a2b1c0a685ad257600fc5808efb1e4e168c355800b020d00160088013000e4a0c41389f9176a16fc00189f7185624f45ec800100120f4c3a5800515e628cc01f8ac71b4a2c0455190b1025603e445088d112de005c7c28b9f192e0d44084401780020024274801708ee11e43a38038802f02f40368018800f000c03a80110006209c4fb8c2b13fe27940008013000a001c5518af314662adc5638b010d563bfc3068b9f0bd203e400b8095202e228c7518292803302bc1fb81112455001600480b9000900460008011001f000c03a400d9f6e100409a805b009e3e12002c009007a01640098101012e11b47ff81b31fba0dba001c73700030054009800d079e20944fc8bd901ae004c00683cf0e96006c009800d079e20944fc8bd900ee003c0008013000a006418881e700060024036876d016a3f8c08b813308022bc44a0825d00f6083c0a087388033002437780028003004c001800d079e20944fc8bd90012026c000400f8e66000a006c01f001a37640098009001e007c0068dd90026006200fc00d1bb2000c00980250046007c00480e5227e0082011c013001201b4011881d0196031c02e8479225a03cc044807b080200d4034849c804b00346ec800300260024012801f00da0164019807301d203c403d80f309ce144c26b40258006206c002800900da008c3ee81910072145401f400d8006004c0138025001a002403680c50dca004c40e812f04ca085405380d90b2a01541f340278012000c0098021004a009c377801e804f01b40404025800a2702010c005007d005e20e8132800b1cac001c0051bb2000c00980170033079c0a84017801200146ec80030026003e00b800d9bd60542002c0130e9628cc007800d156e184c002400d801e004c0068a33000600640f38aa3104e27e44ff89f7140626cc4f28c2b112e0084563860d0bd2292c5758af313822c0416982c7195a02547518f19114500860068019001e009c0034019801a000c0098009002e37ac04f400f801a004c519800f156e184c012400f801a003c77f8006801f0024001806d00b2005c022858b0eda3cec014803104ba2664020861a801b003c006801900260eec0018ab714962bac5798a33013a2b1c7708bc7105a1b2c26d84d900ce017c4fc89ff13ee3fc44d98893138630ac37d8ff51d8a2e7c0218b26803300240388021003200240388013001a000c02c8fff011a37ac22a882713ee29e45258af314662b1c59c81ff02c90036007874b001a013c00d400d801201c400680218d6a018c12e80ea801b003400cc0030026079c41389f9140226b45ec800f0fbe0f345258aeb15e628cc56f8aa302ee14d40c2925301fe1ae42b78e1c801b0024006800f0e96000c010802b0026209c1bd80191bd500ae004805900061d2c007800d0042015c438803d002601b44fc8bd900ee02ac2d4861f22f200e405186c7085e0b8425280de8043004c1e6801b800a2ada007c01b0042002400d800f000600ac00981e7104e2bcc01789f9136624f4036815102661db4200862b227e09742c483e707fa1b2437586ed027203d43e780f700a207143b385d90a52134c05886fd014100be001801303ce209c50089ad02a218745758adf0d961e1c1ed402b80da162c03880bd01d60fe47ca80cf01160d8409d40278cce0084009881f1d920212007c01b0006003c010c00300260c440f3800900da0544099876d080204e455f8af11f2a033a007c0090042004c036881f1d921bfc6e282270eee003c04240218b1601c405e80eb04ba060a00dc0130006002400b8deb007a0164036801b042637140109179007205443b6845701e604ec05d811d1f2a00c43b3857f0935008602c80fb08e20aba00dc0030026002400b8deb090a0f4c006815102661db40528aeb0f0e03040918169004e156c2b1903d0219005e02c817d1f2a0402002c5af00120f4c41280370296341c4fc841d08362ed45ec893d1f0a01dc2aa8021111625dc46a8109096e00ba001c003002e004c00d80050776011a00dc0031bb2006c0a340058006005c02480468007005c009800307760014012c0251049001600d801700061d2c3ef8ab70076004c1dd882513f227fc4e1893d17b22ed400483d31546039c7c28fb715e600ac07f841b0b9201dc02f855501da407c010888b000a04f4077897711aa367c2bc804a8077005c00d801300060eec41289f90fbe2adc50089ad13ee30ac4ff89c317b22ed4004803b1b4a2bac5798a33158e0cfc5518adf244a32fc0df8f4b1c0219dc3688ba502a5000e00d801300060cfc04f402593f22f6405b40038bb61d2c00d801700261f7c012804d24f627e44ff8bb517b224f44e18ab70b5e3edc03b827f009e000c01b8f85192e03fc02f8555203e0adc45280ef0de613640d689690602053c38b8a6e809f2adc009821e809b009400b800900da008c024882513f22ed45ec8ab71f0a3edc02d840100f5012e299804a80930024011881f0fba01b40c880130ca20f32012c7df0012006c00b8223002601b4038803b079a20944fc89f7140626cc5da8bd91672225c0128061156e2bac5798a331546) (ReplayFast.packedGroup 2 0xdc6005400180010026001439f81e6800b000c0008013001202e404e400380021c9400780050002002403680030426308a001c003007e001441389f917b22ed40008013001201b4003800b0022003455b4011800600fc00e80008017000c58080090002001401f8007012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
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
  intro h58 h59 h63 h64 h100 h105 h110 h116 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2924 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z911,Z3863,Z911,Z911⟩,Z1481,Z2223⟩,⟨⟨Z466,Z3319,Z466,Z466⟩,⟨Z1079,Z4081,Z1079,Z1079⟩,(R Z1585 u127 127),Z2384⟩,⟨⟨Z593,Z3510,Z593,Z593⟩,⟨(R u57 Z1231 57),(R (R Z4164 u63 63) u127 127),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R Z1768 u3 3) u36 36),(R u116 Z2568 116)⟩,⟨⟨Z752,Z3707,Z752,Z752⟩,Z1378,(R u71 Z1993 71),Z2766⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z3050 u127 127),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z950 u67 67),Z4017,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1500,Z2255⟩,⟨⟨(R Z496 u3 3),Z3372,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1120 7),Z4100,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1622,(R Z2429 u127 127)⟩,⟨⟨(R Z631 u69 69),Z3559,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1271,(R u116 (R u100 Z1837 100) 116),(R u116 Z2674 116)⟩,⟨⟨(R Z791 u72 72),Z3752,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1394,(R u100 Z2042 100),Z2788⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u57 Z3122 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u116 Z996 116),Z4041,(R u116 Z996 116),(R u116 Z996 116)⟩,Z1520,(R Z2299 u46 46)⟩,⟨⟨(R Z526 u67 67),Z3415,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R u71 Z1156 71),Z4128,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u1 Z1656 1),Z2470⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3598,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1312,Z1895,(R u116 (R u100 Z2690 100) 116)⟩,⟨⟨(R u65 Z837 65),Z3787,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1416,Z2119,Z2812⟩⟩,⟨⟨⟨Z428,Z3302,Z428,Z428⟩,⟨Z1043,(R (R Z4062 u63 63) u127 127),Z1043,Z1043⟩,Z1545,(R u110 Z2365 110)⟩,⟨⟨Z561,Z3471,Z561,Z561⟩,⟨Z1194,Z4147,Z1194,Z1194⟩,(R u100 Z1720 100),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z720 71),Z3639,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1355,(R u70 Z1947 70),Z2745⟩,⟨⟨Z878,Z3827,Z878,Z878⟩,Z1450,Z2185,Z2862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2928 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z921 u3 3),Z3867,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1485,Z2229⟩,⟨⟨(R Z473 u66 66),Z3325,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u70 Z1093 70),Z4085,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1598,Z2393⟩,⟨⟨(R Z602 u5 5),Z3517,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1237,(R u100 Z1775 100),(R u116 Z2580 116)⟩,⟨⟨(R Z761 u8 8),Z3713,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1382,(R u71 Z2000 71),Z2771⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z956,Z4024,Z956,Z956⟩,Z1507,Z2259⟩,⟨⟨Z504,Z3378,Z504,Z504⟩,⟨(R u7 Z1129 7),Z4115,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1635,(R Z2434 u127 127)⟩,⟨⟨(R u6 Z644 6),Z3568,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1280,Z1852,(R u116 Z2678 116)⟩,⟨⟨(R u1 Z800 1),Z3759,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1404,(R u100 Z2054 100),Z2796⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3158,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1526,(R u110 Z2306 110)⟩,⟨⟨Z532,Z3424,Z532,Z532⟩,⟨Z1170,Z4133,Z1170,Z1170⟩,(R u65 Z1676 65),Z2488⟩,⟨⟨(R u7 Z691 7),Z3608,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1320 u122 122),Z1905,(R u116 Z2695 116)⟩,⟨⟨Z849,Z3805,Z849,Z849⟩,Z1420,(R (R Z2138 u46 46) u58 58),(R Z2830 u63 63)⟩⟩,⟨⟨⟨Z437,Z3306,Z437,Z437⟩,⟨(R Z1053 u69 69),Z4067,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1559 u63 63),(R u110 Z2369 110)⟩,⟨⟨Z566,Z3479,Z566,Z566⟩,⟨Z1202,Z4151,Z1202,Z1202⟩,Z1725,(R u121 Z2529 121)⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1365,Z1958,(R Z2751 u125 125)⟩,⟨⟨Z886,Z3833,Z886,Z886⟩,Z1455,(R Z2193 u59 59),(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u121 Z2943 121),Z141,Z141⟩,⟨Z933,Z3874,Z933,Z933⟩,Z1490,Z2236⟩,⟨⟨Z480,Z3333,Z480,Z480⟩,⟨(R u70 Z1100 70),(R (R Z4089 u63 63) u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1611 u64 64),(R Z2408 u63 63)⟩,⟨⟨Z616,Z3524,Z616,Z616⟩,(R u121 Z1252 121),Z1784,Z2613⟩,⟨⟨Z775,Z3719,Z775,Z775⟩,Z1386,Z2005,Z2780⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3085,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z975 u52 52),Z4030,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1511,Z2265⟩,⟨⟨Z512,Z3385,Z512,Z512⟩,⟨(R u71 Z1142 71),Z4119,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1639,(R (R Z2456 u46 46) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3574,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1293 u58 58),(R Z1874 u5 5),(R u116 Z2682 116)⟩,⟨⟨Z814,Z3775,Z814,Z814⟩,Z1408,(R u57 Z2072 57),Z2802⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1028 u5 5),Z4050,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1531,(R u110 Z2356 110)⟩,⟨⟨Z551,Z3441,Z551,Z551⟩,⟨Z1178,(R (R Z4139 u63 63) u127 127),Z1178,Z1178⟩,(R Z1687 u105 105),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z700 7),Z3614,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1325,(R u6 Z1918 6),Z2723⟩,⟨⟨Z858,Z3816,Z858,Z858⟩,Z1427,(R (R Z2143 u46 46) u58 58),Z2836⟩⟩,⟨⟨⟨Z450,Z3310,Z450,Z450⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1563,(R u110 Z2376 110)⟩,⟨⟨Z577,Z3489,Z577,Z577⟩,⟨(R Z1214 u72 72),Z4156,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u100 Z1733 100),Z2541⟩,⟨⟨Z735,Z3663,Z735,Z735⟩,Z1370,(R u7 Z1968 7),Z2755⟩,⟨⟨(R Z895 u66 66),Z3840,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1466,Z2203,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z3029 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z945 u67 67),Z3878,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1494,(R u100 Z2251 100)⟩,⟨⟨Z487,Z3341,Z487,Z487⟩,⟨Z1110,Z4095,Z1110,Z1110⟩,Z1617,Z2413⟩,⟨⟨Z625,Z3545,Z625,Z625⟩,(R u121 Z1260 121),(R u116 (R u100 Z1828 100) 116),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z786 u72 72),Z3735,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1390,Z2025,Z2784⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z3101 u122 122),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u116 Z981 116),Z4034,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1516,(R u100 Z2269 100)⟩,⟨⟨(R Z521 u67 67),Z3403,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u71 Z1150 71),Z4123,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1649 1),(R (R Z2461 u46 46) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3579,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1301,Z1886,(R u116 Z2686 116)⟩,⟨⟨(R u65 Z830 65),Z3782,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1412,(R u57 Z2080 57),Z2806⟩⟩,⟨⟨⟨(R Z417 u105 105),(R u110 Z3200 110),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1035,Z4058,Z1035,Z1035⟩,Z1536,(R u110 Z2360 110)⟩,⟨⟨Z555,Z3456,Z555,Z555⟩,⟨(R Z1187 u8 8),Z4143,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1701,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z706 7),Z3619,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1346 u59 59),(R u70 Z1938 70),Z2729⟩,⟨⟨(R Z868 u2 2),Z3823,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1433,(R (R Z2167 u105 105) u122 122),(R Z2854 u127 127)⟩⟩,⟨⟨⟨Z457,(R Z3314 u127 127),Z457,Z457⟩,⟨(R u6 Z1073 6),(R (R Z4076 u63 63) u127 127),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1572,(R u110 Z2380 110)⟩,⟨⟨Z581,Z3500,Z581,Z581⟩,⟨(R u57 Z1223 57),Z4160,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1757,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z745,Z3689,Z745,Z745⟩,Z1374,(R u7 Z1976 7),Z2759⟩,⟨⟨Z900,Z3859,Z900,Z900⟩,(R Z1477 u125 125),(R Z2219 u105 105),(R u116 Z2902 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2925 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z913,Z3864,Z913,Z913⟩,Z1482,Z2224⟩,⟨⟨(R Z468 u66 66),Z3320,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1586 u127 127),Z2386⟩,⟨⟨Z596,Z3512,Z596,Z596⟩,⟨(R u57 Z1232 57),Z4165,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z1769 u3 3) u36 36),(R u116 Z2570 116)⟩,⟨⟨Z755,Z3708,Z755,Z755⟩,Z1379,(R u71 Z1994 71),Z2767⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z4019,Z951,Z951⟩,Z1502,Z2256⟩,⟨⟨(R Z500 u3 3),Z3373,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u7 Z1122 7),(R (R Z4101 u63 63) u127 127),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1623,(R Z2431 u127 127)⟩,⟨⟨Z633,Z3563,Z633,Z633⟩,Z1274,(R u116 (R u100 Z1839 100) 116),(R u116 Z2675 116)⟩,⟨⟨Z792,Z3756,Z792,Z792⟩,Z1395,Z2045,Z2790⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z3123 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z998,Z4043,Z998,Z998⟩,Z1522,(R Z2301 u46 46)⟩,⟨⟨Z527,Z3417,Z527,Z527⟩,⟨Z1158,Z4129,Z1158,Z1158⟩,(R u1 Z1659 1),(R u110 Z2474 110)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3601,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R Z1317 u122 122),(R Z1900 u69 69),(R u116 Z2691 116)⟩,⟨⟨Z840,Z3789,Z840,Z840⟩,Z1417,Z2121,Z2813⟩⟩,⟨⟨⟨Z431,Z3303,Z431,Z431⟩,⟨Z1045,Z4063,Z1045,Z1045⟩,Z1546,(R u110 Z2366 110)⟩,⟨⟨Z563,Z3472,Z563,Z563⟩,⟨Z1196,Z4148,Z1196,Z1196⟩,(R u100 Z1721 100),(R u121 Z2523 121)⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1356,(R u110 (R u70 Z1949 70) 110),(R Z2747 u125 125)⟩,⟨⟨Z880,Z3828,Z880,Z880⟩,Z1451,Z2188,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3868,Z925,Z925⟩,Z1486,Z2230⟩,⟨⟨Z474,Z3327,Z474,Z474⟩,⟨(R u70 Z1095 70),Z4086,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1601,Z2395⟩,⟨⟨(R Z604 u5 5),Z3519,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u121 Z1246 121),(R u100 Z1777 100),(R u116 Z2583 116)⟩,⟨⟨(R Z763 u8 8),Z3715,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1383,(R u71 Z2002 71),Z2776⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3076 u52 52) u58 58) u59 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z957,Z4025,Z957,Z957⟩,Z1508,(R u100 Z2260 100)⟩,⟨⟨Z506,Z3380,Z506,Z506⟩,⟨(R u7 Z1130 7),Z4116,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1636,Z2435⟩,⟨⟨(R u6 Z647 6),Z3569,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1286,Z1860,(R u116 (R u100 Z2679 100) 116)⟩,⟨⟨(R u1 Z804 1),Z3760,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1405,(R Z2061 u72 72),Z2797⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3167,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1022,(R (R Z4047 u63 63) u127 127),Z1022,Z1022⟩,Z1528,(R u110 Z2311 110)⟩,⟨⟨Z538,Z3425,Z538,Z538⟩,⟨Z1172,Z4136,Z1172,Z1172⟩,(R u65 Z1679 65),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z694 7),Z3610,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1321 u122 122),(R u6 Z1909 6),Z2700⟩,⟨⟨Z852,Z3806,Z852,Z852⟩,Z1423,(R (R Z2140 u46 46) u58 58),(R Z2832 u63 63)⟩⟩,⟨⟨⟨Z440,Z3307,Z440,Z440⟩,⟨(R Z1055 u69 69),Z4069,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1560 u63 63),(R u110 Z2371 110)⟩,⟨⟨Z574,Z3483,Z574,Z574⟩,⟨Z1204,(R (R Z4152 u63 63) u127 127),Z1204,Z1204⟩,Z1727,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z729 71),Z3649,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1366,(R u7 Z1962 7),(R Z2752 u125 125)⟩,⟨⟨Z889,Z3835,Z889,Z889⟩,Z1456,(R Z2194 u59 59),(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z935,Z3875,Z935,Z935⟩,Z1491,Z2239⟩,⟨⟨Z481,Z3335,Z481,Z481⟩,⟨(R u70 Z1102 70),Z4091,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1612 u64 64),Z2409⟩,⟨⟨Z618,Z3531,Z618,Z618⟩,(R u121 Z1255 121),Z1786,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z777,Z3721,Z777,Z777⟩,Z1387,Z2011,Z2781⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u116 Z3087 116),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z976 u52 52),(R (R Z4031 u63 63) u127 127),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1512,(R u100 Z2266 100)⟩,⟨⟨Z513,Z3386,Z513,Z513⟩,⟨(R u71 Z1144 71),Z4120,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1640,(R (R Z2458 u46 46) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3575,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1294 u58 58),(R Z1875 u5 5),(R u116 (R u100 Z2683 100) 116)⟩,⟨⟨(R u65 Z821 65),Z3776,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1409,(R u57 Z2074 57),Z2803⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z3183 u46 46) u58 58),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1029 u5 5),Z4052,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1533,(R u110 Z2357 110)⟩,⟨⟨Z552,Z3445,Z552,Z552⟩,⟨Z1181,Z4140,Z1181,Z1181⟩,Z1693,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z701 7),Z3615,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1336,(R u6 Z1921 6),Z2724⟩,⟨⟨Z860,Z3817,Z860,Z860⟩,Z1428,(R u110 Z2154 110),Z2844⟩⟩,⟨⟨⟨Z451,(R Z3311 u127 127),Z451,Z451⟩,⟨(R u6 Z1063 6),Z4073,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1565,(R u110 Z2377 110)⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,⟨(R Z1215 u72 72),(R (R Z4157 u63 63) u127 127),(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1736,Z2547⟩,⟨⟨Z739,Z3665,Z739,Z739⟩,Z1371,(R u7 Z1971 7),Z2756⟩,⟨⟨(R Z896 u66 66),Z3841,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1468,Z2214,(R u116 Z2890 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R u121 Z3039 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z947 u67 67),Z3879,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1496,Z2252⟩,⟨⟨Z490,Z3351,Z490,Z490⟩,⟨(R u7 Z1113 7),Z4097,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1618,Z2415⟩,⟨⟨(R Z627 u69 69),Z3546,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u121 Z1261 121),(R u100 Z1829 100),(R u116 Z2625 116)⟩,⟨⟨(R Z787 u72 72),Z3737,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1391,(R (R Z2033 u8 8) u36 36),Z2785⟩⟩,⟨⟨⟨Z368,(R u57 Z3110 57),Z368,Z368⟩,⟨(R u116 Z986 116),Z4035,(R u116 Z986 116),(R u116 Z986 116)⟩,Z1517,Z2276⟩,⟨⟨(R Z522 u67 67),Z3410,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u71 Z1152 71),Z4124,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u1 Z1650 1),(R u110 Z2464 110)⟩,⟨⟨(R u70 Z673 70),Z3589,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1303,Z1889,(R u116 (R u100 Z2687 100) 116)⟩,⟨⟨(R u65 Z832 65),Z3783,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1413,(R u57 Z2081 57),Z2807⟩⟩,⟨⟨⟨Z421,(R u110 Z3204 110),Z421,Z421⟩,⟨Z1037,Z4059,Z1037,Z1037⟩,Z1537,(R u110 Z2361 110)⟩,⟨⟨Z556,Z3465,Z556,Z556⟩,⟨Z1190,Z4144,Z1190,Z1190⟩,Z1710,(R u57 Z2506 57)⟩,⟨⟨Z709,Z3620,Z709,Z709⟩,(R Z1347 u59 59),(R u110 (R u70 Z1940 70) 110),Z2736⟩,⟨⟨Z872,Z3824,Z872,Z872⟩,Z1434,Z2170,(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z459,(R Z3315 u127 127),Z459,Z459⟩,⟨(R u6 Z1074 6),Z4077,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1582 u127 127),(R u110 Z2381 110)⟩,⟨⟨Z583,Z3501,Z583,Z583⟩,⟨(R u57 Z1225 57),(R (R Z4161 u63 63) u127 127),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1758,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z746,Z3690,Z746,Z746⟩,Z1375,(R u7 Z1977 7),Z2760⟩,⟨⟨Z902,Z3860,Z902,Z902⟩,(R Z1478 u125 125),(R Z2220 u105 105),(R u116 Z2903 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2926 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z916,Z3865,Z916,Z916⟩,Z1483,Z2226⟩,⟨⟨(R Z469 u66 66),Z3321,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1587,Z2387⟩,⟨⟨Z599,Z3514,Z599,Z599⟩,⟨(R u57 Z1234 57),(R (R Z4166 u63 63) u127 127),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1773 100),(R u116 Z2571 116)⟩,⟨⟨Z758,Z3710,Z758,Z758⟩,Z1380,(R u71 Z1997 71),Z2768⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z952,Z4021,Z952,Z952⟩,Z1505,(R u100 Z2257 100)⟩,⟨⟨Z501,Z3375,Z501,Z501⟩,⟨(R u7 Z1124 7),Z4113,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1630,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z635 6),Z3564,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1275,(R u116 (R u100 Z1841 100) 116),(R u116 (R u100 Z2676 100) 116)⟩,⟨⟨(R u1 Z795 1),Z3757,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1402,(R u100 Z2048 100),Z2793⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z3124 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1004,Z4044,Z1004,Z1004⟩,Z1523,Z2302⟩,⟨⟨Z528,Z3420,Z528,Z528⟩,⟨Z1163,Z4130,Z1163,Z1163⟩,(R u65 Z1670 65),(R u110 Z2476 110)⟩,⟨⟨Z686,Z3602,Z686,Z686⟩,(R Z1318 u122 122),(R Z1901 u69 69),(R u116 (R u100 Z2692 100) 116)⟩,⟨⟨Z845,Z3801,Z845,Z845⟩,Z1418,Z2126,Z2818⟩⟩,⟨⟨⟨Z433,Z3304,Z433,Z433⟩,⟨Z1048,Z4064,Z1048,Z1048⟩,(R Z1557 u63 63),(R u110 Z2367 110)⟩,⟨⟨Z564,Z3473,Z564,Z564⟩,⟨Z1198,Z4149,Z1198,Z1198⟩,(R u100 Z1722 100),(R u121 Z2525 121)⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1357,(R u70 Z1950 70),(R Z2748 u125 125)⟩,⟨⟨Z882,Z3829,Z882,Z882⟩,Z1452,(R Z2191 u59 59),Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2936 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3871,Z926,Z926⟩,Z1487,Z2233⟩,⟨⟨Z477,Z3328,Z477,Z477⟩,⟨(R u70 Z1097 70),Z4087,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1609 u64 64),(R Z2406 u63 63)⟩,⟨⟨Z610,Z3521,Z610,Z610⟩,(R u121 Z1249 121),(R u100 Z1780 100),(R Z2592 u122 122)⟩,⟨⟨Z771,Z3716,Z771,Z771⟩,Z1384,(R u71 Z2003 71),Z2777⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R Z3078 u52 52) u58 58) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z963,Z4027,Z963,Z963⟩,Z1509,(R u100 Z2263 100)⟩,⟨⟨Z507,Z3382,Z507,Z507⟩,⟨Z1132,Z4117,Z1132,Z1132⟩,Z1637,Z2444⟩,⟨⟨(R u6 Z650 6),Z3570,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1291 u58 58),Z1866,(R u116 Z2680 116)⟩,⟨⟨(R u1 Z806 1),Z3762,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1406,(R u57 Z2067 57),Z2800⟩⟩,⟨⟨⟨Z391,(R (R (R Z3179 u46 46) u58 58) u64 64),Z391,Z391⟩,⟨(R Z1025 u5 5),Z4048,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1529,Z2317⟩,⟨⟨Z539,Z3427,Z539,Z539⟩,⟨Z1174,Z4137,Z1174,Z1174⟩,(R u65 Z1682 65),(R u57 Z2493 57)⟩,⟨⟨(R u7 Z695 7),Z3611,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1322,(R u6 Z1912 6),Z2721⟩,⟨⟨Z854,Z3810,Z854,Z854⟩,Z1425,(R Z2141 u58 58),Z2833⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3308,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R Z1056 u69 69),Z4070,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1561,(R u110 Z2372 110)⟩,⟨⟨Z575,Z3486,Z575,Z575⟩,⟨Z1207,Z4153,Z1207,Z1207⟩,(R u100 Z1730 100),(R u121 Z2532 121)⟩,⟨⟨(R u71 Z730 71),Z3651,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1367,(R u7 Z1965 7),Z2753⟩,⟨⟨(R Z892 u66 66),Z3837,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1457,(R Z2195 u59 59),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R u121 Z3027 121),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z939,Z3876,Z939,Z939⟩,Z1492,Z2242⟩,⟨⟨Z484,Z3337,Z484,Z484⟩,⟨(R u70 Z1103 70),Z4092,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1613 u64 64),Z2410⟩,⟨⟨Z619,Z3539,Z619,Z619⟩,(R u121 Z1257 121),Z1789,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z781,Z3722,Z781,Z781⟩,Z1388,Z2013,Z2782⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u116 Z3096 116),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z977 u52 52),Z4032,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1513,(R u100 Z2267 100)⟩,⟨⟨Z516,Z3388,Z516,Z516⟩,⟨(R u71 Z1146 71),Z4121,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1644 1),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3577,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1295 u58 58),Z1879,(R u116 Z2684 116)⟩,⟨⟨(R u65 Z824 65),Z3778,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1410,(R u57 Z2076 57),Z2804⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1032,Z4053,Z1032,Z1032⟩,Z1534,(R u110 Z2358 110)⟩,⟨⟨Z553,Z3446,Z553,Z553⟩,⟨(R Z1184 u8 8),Z4141,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1698,(R u57 Z2502 57)⟩,⟨⟨(R u7 Z703 7),Z3616,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1344 u59 59),(R u6 Z1924 6),Z2725⟩,⟨⟨Z863,Z3818,Z863,Z863⟩,Z1431,(R u110 Z2156 110),Z2845⟩⟩,⟨⟨⟨Z453,(R Z3312 u127 127),Z453,Z453⟩,⟨(R u6 Z1069 6),Z4074,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1566,(R u110 Z2378 110)⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,⟨Z1216,Z4158,Z1216,Z1216⟩,(R Z1744 u66 66),Z2551⟩,⟨⟨Z742,Z3666,Z742,Z742⟩,Z1372,(R u7 Z1973 7),Z2757⟩,⟨⟨Z898,Z3854,Z898,Z898⟩,Z1471,(R Z2217 u105 105),(R u116 Z2892 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u121 Z3040 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z948 u67 67),Z3881,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1497,Z2253⟩,⟨⟨Z493,Z3352,Z493,Z493⟩,⟨(R u7 Z1116 7),Z4098,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1619,Z2419⟩,⟨⟨(R Z628 u69 69),Z3547,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1269,(R u116 (R u100 Z1833 100) 116),(R u116 Z2629 116)⟩,⟨⟨(R Z789 u72 72),Z3739,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1392,(R (R Z2034 u8 8) u36 36),Z2786⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z3111 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u116 Z990 116),Z4037,(R u116 Z990 116),(R u116 Z990 116)⟩,Z1518,(R Z2297 u46 46)⟩,⟨⟨(R Z524 u67 67),Z3412,(R Z524 u67 67),(R Z524 u67 67)⟩,⟨(R u71 Z1153 71),Z4125,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u1 Z1653 1),(R u110 Z2465 110)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3591,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1306,Z1890,(R u116 Z2688 116)⟩,⟨⟨(R u65 Z834 65),Z3784,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1414,(R u57 Z2083 57),Z2809⟩⟩,⟨⟨⟨Z424,(R (R Z3206 u122 122) u125 125),Z424,Z424⟩,⟨Z1039,Z4060,Z1039,Z1039⟩,Z1539,(R u110 Z2362 110)⟩,⟨⟨Z557,Z3469,Z557,Z557⟩,⟨Z1191,Z4145,Z1191,Z1191⟩,(R (R Z1715 u2 2) u36 36),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z714 71),Z3632,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1348 u59 59),(R u70 Z1941 70),Z2738⟩,⟨⟨Z873,Z3825,Z873,Z873⟩,Z1437,Z2172,(R Z2857 u127 127)⟩⟩,⟨⟨⟨Z460,Z3317,Z460,Z460⟩,⟨(R u6 Z1076 6),Z4079,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1583 u127 127),Z2382⟩,⟨⟨Z587,Z3508,Z587,Z587⟩,⟨(R u57 Z1226 57),Z4162,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1760,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z749,Z3691,Z749,Z749⟩,Z1376,(R u7 Z1978 7),Z2764⟩,⟨⟨Z905,Z3861,Z905,Z905⟩,(R Z1479 u125 125),Z2221,Z2909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z2927 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z919 u3 3),Z3866,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1484,Z2227⟩,⟨⟨(R Z472 u66 66),Z3323,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u70 Z1091 70),Z4084,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1589,Z2389⟩,⟨⟨(R Z601 u5 5),Z3515,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),(R (R Z4167 u63 63) u127 127),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1774 100),(R u116 Z2579 116)⟩,⟨⟨(R Z760 u8 8),Z3712,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1381,(R u71 Z1999 71),Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z954,Z4022,Z954,Z954⟩,Z1506,(R u100 Z2258 100)⟩,⟨⟨Z503,Z3376,Z503,Z503⟩,⟨(R u7 Z1127 7),Z4114,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1634,(R Z2433 u127 127)⟩,⟨⟨(R u6 Z638 6),Z3566,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1277,(R u100 Z1847 100),(R u116 Z2677 116)⟩,⟨⟨(R u1 Z798 1),Z3758,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1403,Z2051,Z2794⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z3129 u63 63),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1013,Z4045,Z1013,Z1013⟩,Z1525,(R u110 Z2304 110)⟩,⟨⟨Z529,Z3422,Z529,Z529⟩,⟨Z1168,(R (R Z4131 u63 63) u127 127),Z1168,Z1168⟩,(R u65 Z1673 65),Z2486⟩,⟨⟨(R u7 Z688 7),Z3603,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1319 u122 122),(R Z1902 u69 69),(R u116 (R u100 Z2693 100) 116)⟩,⟨⟨Z847,Z3803,Z847,Z847⟩,Z1419,Z2132,Z2819⟩⟩,⟨⟨⟨Z434,Z3305,Z434,Z434⟩,⟨(R Z1051 u69 69),Z4066,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1558 u63 63),(R u110 Z2368 110)⟩,⟨⟨Z565,Z3477,Z565,Z565⟩,⟨Z1200,Z4150,Z1200,Z1200⟩,Z1724,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1360,(R u110 (R u70 Z1951 70) 110),(R Z2750 u125 125)⟩,⟨⟨Z884,Z3830,Z884,Z884⟩,Z1453,Z2192,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u121 Z2938 121),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z929,Z3873,Z929,Z929⟩,Z1488,Z2235⟩,⟨⟨Z478,Z3331,Z478,Z478⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1610 u64 64),(R Z2407 u63 63)⟩,⟨⟨Z612,Z3522,Z612,Z612⟩,(R u121 Z1251 121),Z1783,Z2594⟩,⟨⟨Z772,Z3718,Z772,Z772⟩,Z1385,(R u71 Z2004 71),Z2778⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u116 Z3083 116),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z973 u52 52),Z4029,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1510,(R u100 Z2264 100)⟩,⟨⟨Z510,Z3384,Z510,Z510⟩,⟨(R u71 Z1139 71),Z4118,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1638,Z2453⟩,⟨⟨(R Z656 u46 46),Z3572,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1292 u58 58),Z1869,(R u116 (R u100 Z2681 100) 116)⟩,⟨⟨(R u1 Z811 1),Z3763,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1407,(R u57 Z2070 57),Z2801⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3180 u58 58) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1027 u5 5),Z4049,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1530,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z550,Z3437,Z550,Z550⟩,⟨Z1176,Z4138,Z1176,Z1176⟩,(R u65 Z1685 65),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1324,(R u6 Z1915 6),Z2722⟩,⟨⟨Z856,Z3811,Z856,Z856⟩,Z1426,(R (R Z2142 u46 46) u58 58),Z2835⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3309,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,Z1562,(R u110 Z2374 110)⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,⟨(R Z1212 u72 72),Z4155,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u100 Z1731 100),Z2537⟩,⟨⟨(R u71 Z732 71),Z3661,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1369,(R u7 Z1967 7),Z2754⟩,⟨⟨(R Z894 u66 66),Z3839,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1465,(R Z2196 u59 59),(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R u121 Z3028 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z942,Z3877,Z942,Z942⟩,Z1493,Z2250⟩,⟨⟨Z486,Z3339,Z486,Z486⟩,⟨Z1105,Z4094,Z1105,Z1105⟩,Z1614,Z2412⟩,⟨⟨Z622,Z3540,Z622,Z622⟩,(R u121 Z1258 121),(R Z1798 u67 67),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z784,Z3733,Z784,Z784⟩,Z1389,Z2019,Z2783⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3097,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z978,Z4033,Z978,Z978⟩,Z1514,Z2268⟩,⟨⟨Z519,Z3390,Z519,Z519⟩,⟨(R u71 Z1148 71),(R (R Z4122 u63 63) u127 127),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1647 1),(R Z2460 u64 64)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3578,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1298,Z1884,(R u116 (R u100 Z2685 100) 116)⟩,⟨⟨(R u65 Z828 65),Z3780,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1411,(R u57 Z2078 57),Z2805⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u110 Z3198 110),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1034,Z4056,Z1034,Z1034⟩,Z1535,(R u110 Z2359 110)⟩,⟨⟨Z554,Z3454,Z554,Z554⟩,⟨(R Z1186 u8 8),Z4142,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1699,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z704 7),Z3617,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1345 u59 59),(R u70 Z1935 70),Z2726⟩,⟨⟨(R Z866 u2 2),Z3820,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1432,(R u110 Z2161 110),(R Z2853 u127 127)⟩⟩,⟨⟨⟨Z454,(R Z3313 u127 127),Z454,Z454⟩,⟨(R u6 Z1071 6),Z4075,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1571,(R u110 Z2379 110)⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,⟨(R u57 Z1220 57),Z4159,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1746,Z2560⟩,⟨⟨Z743,Z3670,Z743,Z743⟩,Z1373,(R u7 Z1974 7),Z2758⟩,⟨⟨Z899,Z3858,Z899,Z899⟩,(R Z1476 u125 125),(R Z2218 u105 105),(R u116 Z2896 116)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u121 Z3041 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z949 u67 67),Z4015,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1499,(R u100 Z2254 100)⟩,⟨⟨(R Z495 u3 3),Z3353,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1118 7),Z4099,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1620,Z2421⟩,⟨⟨(R Z630 u69 69),Z3550,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1270,(R u116 (R u100 Z1835 100) 116),Z2646⟩,⟨⟨(R Z790 u72 72),Z3750,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1393,(R u100 Z2038 100),Z2787⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z3112 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u116 Z992 116),Z4040,(R u116 Z992 116),(R u116 Z992 116)⟩,Z1519,(R Z2298 u46 46)⟩,⟨⟨(R Z525 u67 67),Z3413,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R u71 Z1155 71),Z4127,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u1 Z1655 1),Z2468⟩,⟨⟨(R u70 Z676 70),Z3593,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1307,Z1892,(R u116 (R u100 Z2689 100) 116)⟩,⟨⟨(R u65 Z835 65),Z3786,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1415,Z2117,Z2810⟩⟩,⟨⟨⟨Z425,Z3301,Z425,Z425⟩,⟨Z1041,Z4061,Z1041,Z1041⟩,Z1540,(R u110 Z2363 110)⟩,⟨⟨Z559,Z3470,Z559,Z559⟩,⟨Z1193,(R (R Z4146 u63 63) u127 127),Z1193,Z1193⟩,(R (R Z1716 u2 2) u36 36),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z717 71),Z3635,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1354,(R u110 (R u70 Z1946 70) 110),Z2742⟩,⟨⟨Z876,Z3826,Z876,Z876⟩,Z1442,Z2179,Z2859⟩⟩,⟨⟨⟨Z463,Z3318,Z463,Z463⟩,⟨(R u6 Z1077 6),Z4080,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1584 u127 127),Z2383⟩,⟨⟨Z590,Z3509,Z590,Z590⟩,⟨(R u57 Z1229 57),Z4163,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1763,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z751,Z3696,Z751,Z751⟩,Z1377,(R u71 Z1988 71),Z2765⟩,⟨⟨Z907,Z3862,Z907,Z907⟩,(R Z1480 u125 125),(R Z2222 u105 105),(R u57 Z2923 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)

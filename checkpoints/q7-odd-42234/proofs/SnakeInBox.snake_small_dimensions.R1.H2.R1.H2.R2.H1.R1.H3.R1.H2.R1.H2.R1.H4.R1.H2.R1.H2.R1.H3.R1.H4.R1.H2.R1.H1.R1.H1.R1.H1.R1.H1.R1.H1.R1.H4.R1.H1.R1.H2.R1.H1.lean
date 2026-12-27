import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2476683 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136905708339416) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 17046683653) (lf 99517413531813) (lf 99517413531813)) (lf 8523358271) (lf 68725718556701)) (node (node (lf 1695903) (lf 3416479) (lf 1695903) (lf 1695903)) (node (lf 7315234859) (lf 105563317338136) (lf 7315234859) (lf 7315234859)) (lf 11953868503918561476612) (lf 141302345474257)) (node (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 417827) (lf 16643981398) (lf 417827) (lf 417827)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 12819095707) (lf 3457393) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 12544200349672429617172) (lf 139104127590573))) (node (node (node (lf 1089541) (lf 140754468700348) (lf 1089541) (lf 1089541)) (node (lf 6912598055) (lf 1106004) (lf 6912598055) (lf 6912598055)) (lf 140200551866527) (lf 53332690034767)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 15906218149) (lf 123156577386536) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 6913024035)) (node (node (lf 102815008792731) (lf 3178833) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074917) (lf 138553766936676) (lf 4094074917) (lf 4094074917)) (lf 7449731147) (lf 57731273498665)) (node (node (lf 123708011454623) (lf 3187075) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844221082) (lf 66526963769431) (lf 8523735087))) (node (node (node (lf 1630343) (lf 140204310388927) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 17046757502) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 140202833862875)) (node (node (lf 46731190509587) (lf 3440927) (lf 46731190509587) (lf 46731190509587)) (node (lf 16040468655) (lf 139650057355316) (lf 16040468655) (lf 16040468655)) (lf 15638077577) (lf 13134568224772871192612)) (node (node (lf 6241361947) (lf 3391835) (lf 6241361947) (lf 6241361947)) (lf 516135) (lf 6510223439) (lf 136904835899561)) (node (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 12765570287955625001034) (lf 7449747505))) (node (node (node (lf 1417373) (lf 141304224555201) (lf 1417373) (lf 1417373)) (node (lf 32438747488291) (lf 14630920282) (lf 32438747488291) (lf 32438747488291)) (lf 5570617411) (lf 53332689952801)) (node (node (lf 5838675991) (lf 3522861) (lf 5838675991) (lf 5838675991)) (node (lf 4362477609) (lf 126456722931776) (lf 4362477609) (lf 4362477609)) (lf 120410416439491) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 3408231) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 991257) (lf 6107586627) (lf 1941613)) (node (node (lf 55528088969251) (lf 688133) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 999919527894007962) (lf 1728691)))) (node (node (node (node (lf 548899) (lf 208915598770268) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 1187975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 123709890977949)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 123155503644696) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 8302034753247350751392)) (node (node (lf 972865490711117960) (lf 3293509) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12550840499) (lf 125358956118106) (lf 12550840499) (lf 12550840499)) (lf 15906513101) (lf 135805726941351)) (node (node (lf 14966841503) (lf 3391859) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 52232641470535) (lf 138554371571884))) (node (node (node (lf 565253) (lf 210015244632158) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 14630838362) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287591070) (lf 69825498701911)) (node (node (lf 10134659219) (lf 3522835) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 138549740404776) (lf 3288719403) (lf 3288719403)) (lf 13356277897) (lf 15369789635)) (node (node (lf 120409073885339) (lf 3342673) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996995749) (lf 139653412798566) (lf 103915996995749) (lf 103915996995749)) (lf 14027448523) (lf 8121032805)) (node (node (lf 123708011454617) (lf 3416479) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 53332287332377) (lf 8523735087))) (node (node (node (lf 237585) (lf 1153061708850118846) (lf 237585) (lf 237585)) (node (lf 128104447385737) (lf 11275477032) (lf 128104447385737) (lf 128104447385737)) (lf 141300197630113) (lf 140202699612367)) (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 119859250413626) (lf 12819226791) (lf 12819226791)) (lf 1044949476048404616) (lf 128108474425509)) (node (node (lf 6241624093) (lf 3318163) (lf 6241624093) (lf 6241624093)) (lf 3422871575) (lf 123709085573325) (lf 7449976931)) (node (node (lf 11208532131) (lf 1089553) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919687724) (lf 122610379350171) (lf 1657385143260282928))) (node (node (node (lf 253969) (lf 1157564759124213952) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 15302008932) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 12986944728738600517664)) (node (node (lf 87421443301523) (lf 3244337) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 704596) (lf 106114751783081) (lf 106114751783081)) (lf 5436448843) (lf 13208364209916567371846)) (node (node (lf 4228128799) (lf 3178857) (lf 4228128799) (lf 4228128799)) (lf 3557105689) (lf 119860928987282) (lf 892973)) (node (node (lf 55528894308389) (lf 14630469637) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971885) (lf 53332555816989) (lf 17114783975)))) (node (node (node (node (lf 1597573) (lf 1711436585126035516) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 11275395112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8523341871) (lf 139103322218653)) (node (node (lf 1187977) (lf 3244301) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 138548666662936) (lf 11879686315) (lf 11879686315)) (lf 47834057990211) (lf 9445746396616225063072)) (node (node (lf 32437539397651) (lf 3227975) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824083) (lf 139652607492186) (lf 12550824083) (lf 12550824083)) (lf 8707854109071898132676) (lf 9076870068535266394278)) (node (node (lf 53330676293663) (lf 3539315) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 12617996333166656897046) (lf 909415))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 15301927012) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 4362592289) (lf 52232909938767)) (node (node (lf 10403111059) (lf 3277077) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 12080283700) (lf 4228243499) (lf 4228243499)) (lf 15638143175) (lf 1035953273856082082)) (node (node (lf 120409073868947) (lf 3473749) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 13893198023) (lf 13282196222757368004648)) (node (node (lf 8265006124671624741008) (lf 3539325) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723839311931) (lf 15101272217) (lf 140203773452463))) (node (node (node (lf 630829) (lf 141304359002361) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 12483436602) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595480224) (lf 1144037465621479582)) (node (node (lf 99516339626131) (lf 3326245) (lf 99516339626131) (lf 99516339626131)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 130307766132901)) (node (node (lf 12684861595) (lf 3490145) (lf 12684861595) (lf 12684861595)) (lf 434217) (lf 1728595) (lf 7449894987)) (node (node (lf 12013854883) (lf 11274616837) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 122610245066955) (lf 811059))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 95669055742114) (lf 16644186232) (lf 95669055742114) (lf 95669055742114)) (lf 14161600707) (lf 141302345490653)) (node (node (lf 1253401) (lf 3424567) (lf 1253401) (lf 1253401)) (node (lf 864788446912512144) (lf 15435874388) (lf 864788446912512144) (lf 864788446912512144)) (lf 5436448837) (lf 13208364209366475784230)) (node (node (lf 4228112407) (lf 3441003) (lf 4228112407) (lf 4228112407)) (lf 8120705065) (lf 51132995624981) (lf 8389501029)) (node (node (lf 88255274414891845003001860) (lf 15301640197) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 9298023808194401697948) (lf 68725718605901) (lf 206716307046488)))) (node (node (node (node (lf 1335443) (lf 141304224522429) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 1135028616763637916)) (node (node (lf 1204243) (lf 3162383) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 105564391079976) (lf 11879686309) (lf 11879686309)) (lf 12027736546106338197510) (lf 6778806339)) (node (node (lf 50031738740763) (lf 3195211) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187605) (lf 138553498501216) (lf 3557187605) (lf 3557187605)) (lf 6376005711) (lf 9076870067985174806694)) (node (node (lf 87045020344130017658339344) (lf 3424633) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911276699) (lf 1777753) (lf 8523735143))) (node (node (node (lf 581639) (lf 141304358953151) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 16644104312) (lf 3288670245) (lf 3288670245)) (lf 106115691421857) (lf 69825364451359)) (node (node (lf 14161240211) (lf 3244315) (lf 14161240211) (lf 14161240211)) (node (lf 91277957943850287122169894) (lf 125356405981236) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14564237449) (lf 55531981545509)) (node (node (lf 1286173) (lf 3424599) (lf 1286173) (lf 1286173)) (lf 846776247694688404) (lf 16040714439) (lf 16712016103)) (node (node (lf 2885984291) (lf 3441023) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 1794139) (lf 139654017433774))) (node (node (node (lf 1679505) (lf 141304358969537) (lf 1679505) (lf 1679505)) (node (lf 1400875) (lf 1187924) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 53332690051153)) (node (node (lf 810733705035423876) (lf 3244331) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4362477615) (lf 12885606464) (lf 4362477615) (lf 4362477615)) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 532505) (lf 5704933395) (lf 13355938164704931299370)) (node (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021045) (lf 999920078253867210) (lf 2023635))) (node (node (node (lf 1302663) (lf 3260675) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 17046839422) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 123710025113761)) (node (node (lf 119307817394327) (lf 3440955) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959857203) (lf 14630469718) (lf 3959857203) (lf 3959857203)) (lf 7315497029) (lf 135805726957799)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 34638710399019) (lf 12544200349672429731908) (lf 8389500973)) (node (node (lf 125905424130211) (lf 16643981317) (lf 125905424130211) (lf 125905424130211)) (lf 4362592315) (lf 53332555767837) (lf 141303956185305))))) (node (node (node (node (node (lf 548869) (lf 1153058410315186392) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 17046741118) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 105180088500219139439820828)) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 3288703013) (lf 10201235480) (lf 3288703013) (lf 3288703013)) (lf 11953940561512599404548) (lf 141302345474209)) (node (node (lf 972865490711134356) (lf 3178821) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 417811) (lf 16912449622) (lf 417811) (lf 417811)) (lf 15906480331) (lf 131407143526599)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (lf 32439015923739) (lf 52232775721031) (lf 138554371768524))) (node (node (node (lf 73733) (lf 139104060407996) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 704519) (lf 96218610196643) (lf 96218610196643)) (lf 864796144299262110) (lf 69825498701915)) (node (node (lf 3422740499) (lf 3326223) (lf 3422740499) (lf 3422740499)) (node (lf 15906349229) (lf 125355600674856) (lf 15906349229) (lf 15906349229)) (lf 1035941177349128326) (lf 811075)) (node (node (lf 120407194837147) (lf 3211601) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074901) (lf 139653278580836) (lf 4094074901) (lf 4094074901)) (lf 6375989319) (lf 8121032807)) (node (node (lf 106113677893785) (lf 3219847) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 53332287348761) (lf 8523735143))) (node (node (node (lf 9739988966106397196292) (lf 140204310257855) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104984289447) (lf 10200743953) (lf 128104984289447) (lf 128104984289447)) (lf 106115557105825) (lf 123710025195679)) (node (node (lf 46732801122323) (lf 3178785) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (lf 15638143113) (lf 13134568226422339960868)) (node (node (lf 2214830101) (lf 3440987) (lf 2214830101) (lf 2214830101)) (lf 516119) (lf 6510223437) (lf 15638241449)) (node (node (lf 3422904355) (lf 1089543) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 12765570287955625000986) (lf 7047094321))) (node (node (node (lf 1679517) (lf 141303956119745) (lf 1679517) (lf 1679517)) (node (lf 3154468899) (lf 15033171985) (lf 3154468899) (lf 3154468899)) (lf 6644359235) (lf 53332555800657)) (node (node (lf 47830836371475) (lf 3408175) (lf 47830836371475) (lf 47830836371475)) (node (lf 91880723694654925561987088) (lf 136352327729216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 113263389532354) (lf 57731273482311)) (node (node (lf 1302559) (lf 3424615) (lf 1302559) (lf 1302559)) (lf 4362510377) (lf 6107586579) (lf 893029)) (node (node (lf 55528357404707) (lf 1089620) (lf 55528357404707) (lf 55528357404707)) (lf 139101174472885) (lf 1810525) (lf 135255098540210)))) (node (node (node (node (lf 9518817198302440767492) (lf 208915598770236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 10200743943) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341883) (lf 139103053766861)) (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 7315365933) (lf 125354526933016) (lf 7315365933) (lf 7315365933)) (lf 15369609413) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 126458467762266) (lf 12148170915) (lf 12148170915)) (lf 14832738501) (lf 131407143297191)) (node (node (lf 8191210140627843104918) (lf 3424627) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 52232641372183) (lf 1135037413527748780))) (node (node (node (lf 1122437) (lf 210015244632126) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 15033171975) (lf 783718705347707014) (lf 783718705347707014)) (lf 1144019321196232862) (lf 53332690001951)) (node (node (lf 10403094675) (lf 3178773) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 139649252048936) (lf 3288719399) (lf 3288719399)) (lf 14564335815) (lf 15369789603)) (node (node (lf 102815008776339) (lf 3375445) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995733) (lf 138555109113976) (lf 103915996995733) (lf 103915996995733)) (lf 14027448519) (lf 7047258153)) (node (node (lf 7084274890716363292816) (lf 3441021) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738222026805) (lf 66526426865689) (lf 69826438291535))) (node (node (node (lf 368657) (lf 1153061708849987774) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 12080021521) (lf 128104984289417) (lf 128104984289417)) (lf 869299194305052832) (lf 140202699612319)) (node (node (lf 83417800140907063963435012) (lf 3195173) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (lf 1044953874094915720) (lf 130307497681093)) (node (node (lf 85837127663781805736280084) (lf 3375457) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4228177943) (lf 15101206735) (lf 7449976875)) (node (node (lf 11476967587) (lf 1187973) (lf 11476967587) (lf 11476967587)) (lf 95509714830349899919687708) (lf 121510733439179) (lf 1657385142991847472))) (node (node (node (lf 385041) (lf 1157564758855778496) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 15435874321) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 12986944728738332016672)) (node (node (lf 83573018345606) (lf 3309873) (lf 83573018345606) (lf 83573018345606)) (node (lf 106114751766697) (lf 14630469716) (lf 106114751766697) (lf 106114751766697)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 2080595991) (lf 3211625) (lf 2080595991) (lf 2080595991)) (lf 8120606761) (lf 51133264076883) (lf 8389501029)) (node (node (lf 55528894341157) (lf 14630821978) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 51133398294605) (lf 139654621749478)))) (node (node (node (node (lf 1204359) (lf 1711436585126035516) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 12080021511) (lf 1368103) (lf 1368103)) (lf 8523341855) (lf 1135030266232520908)) (node (node (lf 1319057) (lf 3260685) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 139648178307096) (lf 11611234469) (lf 11611234469)) (lf 56630687883331) (lf 1859683)) (node (node (lf 50029725442067) (lf 3293511) (lf 50029725442067) (lf 50029725442067)) (node (lf 837768498751226002) (lf 125359358771296) (lf 837768498751226002) (lf 837768498751226002)) (lf 1695823) (lf 8781695141208057757862)) (node (node (lf 53328528777241) (lf 3252619) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 12617969311018801217558) (lf 1040495))) (node (node (node (lf 73735) (lf 1720444884026638398) (lf 73735) (lf 73735)) (node (lf 1384489) (lf 15435874311) (lf 1384489) (lf 1384489)) (lf 4362575921) (lf 69825364451415)) (node (node (lf 12013723795) (lf 3326229) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 12080300084) (lf 7449468971) (lf 7449468971)) (lf 14564253833) (lf 1876069)) (node (node (lf 837756402579759250) (lf 3490133) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366241173668) (lf 14966972619) (lf 136904835916005)) (node (node (lf 8265006124671490523280) (lf 3359103) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 33539064504365) (lf 136904298930329) (lf 139654017630414))) (node (node (node (lf 9887797121271134814212) (lf 141304359002337) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044928033423917192) (lf 12885426193) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1153027620231053472) (lf 1144037465621381278)) (node (node (lf 99516339658901) (lf 3424553) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941189365801) (lf 138550948364346) (lf 26941189365801) (lf 26941189365801)) (lf 6107537483) (lf 128108474179749)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (lf 434201) (lf 5839167571) (lf 7449894955)) (node (node (lf 15235080355) (lf 11275378728) (lf 15235080355) (lf 15235080355)) (lf 139101174472891) (lf 122610245066907) (lf 679987))) (node (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 102266259734699) (lf 16912449553) (lf 102266259734699) (lf 102266259734699)) (lf 15235342531) (lf 141302345490649)) (node (node (lf 18143619768341) (lf 3522871) (lf 18143619768341) (lf 18143619768341)) (node (lf 864788446778294416) (lf 16643981396) (lf 864788446778294416) (lf 864788446778294416)) (lf 6241787981) (lf 131407277777123)) (node (node (lf 6375858207) (lf 3457387) (lf 6375858207) (lf 6375858207)) (lf 8120705049) (lf 46734814781461) (lf 7315693645)) (node (node (lf 88255274414894044026257412) (lf 15301910628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9298023808194401632412) (lf 68725718605853) (lf 141303956300009)))) (node (node (node (node (lf 1597587) (lf 139104127525053) (lf 1597587) (lf 1597587)) (node (lf 6912548903) (lf 12885426183) (lf 6912548903) (lf 6912548903)) (lf 140200686117039) (lf 1135030266232406172)) (node (node (lf 1543675923) (lf 3211535) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 11274977320) (lf 12685025453) (lf 12685025453)) (lf 13893165251) (lf 6778806307)) (node (node (lf 50031738707987) (lf 3244363) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 139653010145376) (lf 33538661834789) (lf 33538661834789)) (lf 7449747535) (lf 1908841)) (node (node (lf 123705863954589) (lf 3449251) (lf 123705863954589) (lf 123705863954589)) (lf 105015911211163) (lf 53332287348821) (lf 7449927759))) (node (node (node (lf 1122439) (lf 141304358887647) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 16912449543) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197744829) (lf 69825364418639)) (node (node (lf 7748434236364146507923) (lf 3277083) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 15637979273) (lf 13134568226422340206660)) (node (node (lf 2214830107) (lf 3473751) (lf 2214830107) (lf 2214830107)) (lf 103366241058964) (lf 16040845519) (lf 136904835915945)) (node (node (lf 3422855203) (lf 3473791) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 52233044189259) (lf 7449976937))) (node (node (node (lf 1286277) (lf 141304358772929) (lf 1286277) (lf 1286277)) (node (lf 3154485291) (lf 704529) (lf 3154485291) (lf 3154485291)) (lf 5033730115) (lf 53332690051105)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 119859653066816) (lf 35737416605737) (lf 35737416605737)) (lf 113813212455107) (lf 1044961022799544484)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 991297) (lf 6107619411) (lf 1630363545496010794)) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (lf 139100906021037) (lf 999920078253867162) (lf 2023603))) (node (node (node (lf 1433735) (lf 3293443) (lf 1433735) (lf 1433735)) (node (lf 3288703019) (lf 92369177608216) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 141302345490593)) (node (node (lf 119307817394325) (lf 3522875) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 15033172054) (lf 3557187619) (lf 3557187619)) (lf 7315628109) (lf 131407277777095)) (node (node (lf 12819112095) (lf 3375473) (lf 12819112095) (lf 12819112095)) (lf 33539064487979) (lf 12544200349672429731860) (lf 68726792429645)) (node (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (lf 35738356244527) (lf 68725987057741) (lf 1153058410315186392))))) (node (node (node (node (node (lf 286739) (lf 140754200363224) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 1187847) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 123709890977997)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094042157) (lf 10201251864) (lf 4094042157) (lf 4094042157)) (lf 13758931139) (lf 141302345375905)) (node (node (lf 972861642219094152) (lf 3195205) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3959840803) (lf 17046683734) (lf 3959840803) (lf 3959840803)) (lf 14027432133) (lf 131407143526567)) (node (node (lf 12819095703) (lf 3506545) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 52232775720983) (lf 138554371768492))) (node (node (node (lf 172037) (lf 1153060608667254972) (lf 172037) (lf 172037)) (node (lf 127004935774371) (lf 1106006) (lf 127004935774371) (lf 127004935774371)) (lf 1144019871287689390) (lf 53332690034719)) (node (node (lf 3422773267) (lf 3358995) (lf 3422773267) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 126455112319016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14564253893) (lf 811043)) (node (node (lf 102814874558611) (lf 3244369) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557072917) (lf 136354877866086) (lf 3557072917) (lf 3557072917)) (lf 7449731143) (lf 7047274537)) (node (node (lf 123705863938201) (lf 3375485) (lf 123705863938201) (lf 123705863938201)) (lf 846779546229620890) (lf 66526426882073) (lf 7449927727))) (node (node (node (lf 11342651529) (lf 140203773386943) (lf 11342651529) (lf 11342651529)) (node (lf 97318121808009) (lf 10201735192) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728433) (lf 140202833862863)) (node (node (lf 46731190542357) (lf 3277089) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 12482936890) (lf 12819226795) (lf 12819226795)) (lf 1044953874766020804) (lf 130307766132963)) (node (node (lf 4093911069) (lf 3490139) (lf 4093911069) (lf 4093911069)) (lf 4228276263) (lf 12396644407632502292496) (lf 16712016041)) (node (node (lf 6644129827) (lf 1106053) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 12765561280206010400794) (lf 1657385143260479568))) (node (node (node (lf 1679533) (lf 1157564759124410592) (lf 1679533) (lf 1679533)) (node (lf 3959808043) (lf 15033573472) (lf 3959808043) (lf 3959808043)) (lf 5570650179) (lf 12986944728738600517712)) (node (node (lf 5838659603) (lf 3178801) (lf 5838659603) (lf 5838659603)) (node (lf 97318524526761) (lf 138551351017536) (lf 97318524526761) (lf 97318524526761)) (lf 119860593524939) (lf 61029808365639)) (node (node (lf 2214846491) (lf 3457383) (lf 2214846491) (lf 2214846491)) (lf 4362510361) (lf 14698569923) (lf 1024109)) (node (node (lf 55528894275619) (lf 704517) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 53332555817045) (lf 17114800375)))) (node (node (node (node (lf 1204357) (lf 208915598639164) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 10201653272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216705583) (lf 139103053766813)) (node (node (lf 401425) (lf 3178765) (lf 401425) (lf 401425)) (node (lf 90673421238059478307651620) (lf 126454038577176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026932878448541828) (lf 9445746397716005126304)) (node (node (lf 32437673631771) (lf 3162439) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 136354072559706) (lf 12148170899) (lf 12148170899)) (lf 15906480325) (lf 135805189808295)) (node (node (lf 1318945) (lf 3473779) (lf 1318945) (lf 1318945)) (lf 105016045559987) (lf 12617996333166656897094) (lf 1135037413527748780))) (node (node (node (lf 1220741) (lf 210015244501054) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 15033491552) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1581121) (lf 69825498701903)) (node (node (lf 12013707411) (lf 3195157) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 102266661453876) (lf 4228259887) (lf 4228259887)) (lf 15638077639) (lf 15504007363)) (node (node (lf 120407194820755) (lf 3391829) (lf 120407194820755) (lf 120407194820755)) (node (lf 99517816152213) (lf 139654620758136) (lf 99517816152213) (lf 99517816152213)) (lf 14966989007) (lf 66527500738601)) (node (node (lf 8264866511433774596240) (lf 3473789) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026797) (lf 66526963769369) (lf 69826438291503))) (node (node (node (lf 630801) (lf 1153061708313116862) (lf 630801) (lf 630801)) (node (lf 792726454291169416) (lf 12080783412) (lf 792726454291169416) (lf 792726454291169416)) (lf 1153027620231151792) (lf 1144037465621479630)) (node (node (lf 86321931657363) (lf 3227941) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (lf 1044953874766020744) (lf 125909316706469)) (node (node (lf 10805813403) (lf 3408225) (lf 10805813403) (lf 10805813403)) (lf 1396149972701069334) (lf 15101206733) (lf 7315677259)) (node (node (lf 15235063971) (lf 10200743941) (lf 15235063971) (lf 15235063971)) (lf 106115557187765) (lf 121510733439131) (lf 1657384043480219696))) (node (node (node (lf 647185) (lf 1157563659344150720) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 15436226662) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 12986944727638820388896)) (node (node (lf 86871620378758) (lf 3326257) (lf 86871620378758) (lf 86871620378758)) (node (lf 797232803100295312) (lf 15033172052) (lf 797232803100295312) (lf 797232803100295312)) (lf 6241755211) (lf 13208337187768711561254)) (node (node (lf 4228112411) (lf 3359083) (lf 4228112411) (lf 4228112411)) (lf 8120606745) (lf 48933972369477) (lf 7315693645)) (node (node (lf 88253503491431971867082756) (lf 15033171973) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084401006900703232156) (lf 68725718605909) (lf 2039929)))) (node (node (node (node (lf 1335431) (lf 141304224653533) (lf 1335431) (lf 1335431)) (node (lf 56627600613411) (lf 12080701492) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 1008927827197264028)) (node (node (lf 1450129) (lf 3293453) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 98967321215016) (lf 12684992683) (lf 12684992683)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 50031738724379) (lf 3342663) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 126458870415456) (lf 1482805) (lf 1482805)) (lf 5436465227) (lf 9076843046387410583718)) (node (node (lf 53330676293661) (lf 3375481) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 12617996333166656798742) (lf 909391))) (node (node (node (lf 188423) (lf 141304358953199) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 15436144742) (lf 26940786663461) (lf 26940786663461)) (lf 4362575905) (lf 52232909938719)) (node (node (lf 14161207443) (lf 3162395) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 119858847760436) (lf 4228243495) (lf 4228243495)) (lf 15638077637) (lf 57731139264581)) (node (node (lf 981871590655615122) (lf 3359063) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366241173652) (lf 16040714443) (lf 15638257893)) (node (node (lf 1335331) (lf 3383707) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 16711884953) (lf 139654017630382))) (node (node (node (lf 1286289) (lf 141304359002305) (lf 1286289) (lf 1286289)) (node (lf 1044931881915957384) (lf 12886089792) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1153027620096835744) (lf 1144036915530023070)) (node (node (lf 702645114753925252) (lf 3162411) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719405) (lf 139650460008506) (lf 3288719405) (lf 3288719405)) (lf 6107553867) (lf 130307497435301)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 991285) (lf 6107603027) (lf 1630363545496207434)) (node (node (lf 12013887651) (lf 12080021509) (lf 12013887651) (lf 12013887651)) (lf 103916399665325) (lf 122610245001371) (lf 203416228479026))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 102266125508770) (lf 16912621692) (lf 102266125508770) (lf 102266125508770)) (lf 14161633475) (lf 123710025179297)) (node (node (lf 88520954929301) (lf 3359035) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 16912449620) (lf 1466419) (lf 1466419)) (lf 7315529805) (lf 128108608643271)) (node (node (lf 86441664369572614550798358) (lf 3506539) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8120508441) (lf 51133264076869) (lf 7315693613)) (node (node (lf 95119098552483) (lf 15435874309) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808193998979228) (lf 53332555767885) (lf 141303956299993)))) (node (node (node (node (lf 1597603) (lf 140754468831452) (lf 1597603) (lf 1597603)) (node (lf 56628003266595) (lf 12886007872) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117023) (lf 1826911)) (node (node (lf 1812111379) (lf 3244303) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 11274993704) (lf 15906250925) (lf 15906250925)) (lf 15503777987) (lf 843875)) (node (node (lf 10404224882845128286226) (lf 3293515) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 126459138850916) (lf 33538661834773) (lf 33538661834773)) (lf 5302214727) (lf 7047274597)) (node (node (lf 106113677910169) (lf 3473785) (lf 106113677910169) (lf 106113677910169)) (lf 7010609527555859234970) (lf 66526426882133) (lf 7449927727))) (node (node (node (lf 1237127) (lf 141304358887615) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 16912539772) (lf 97318121824421) (lf 97318121824421)) (lf 106115691323553) (lf 69825364418591)) (node (node (lf 1220629) (lf 3375389) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 136351522422836) (lf 11879702695) (lf 11879702695)) (lf 15638143185) (lf 13134568226422340206628)) (node (node (lf 1946378261) (lf 3490135) (lf 1946378261) (lf 1946378261)) (lf 417831) (lf 8781650092566125297862) (lf 15638257833)) (node (node (lf 6644080675) (lf 3506559) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 52232909905995) (lf 7449976913))) (node (node (node (lf 1417349) (lf 141304224751841) (lf 1417349) (lf 1417349)) (node (lf 3020251171) (lf 1187926) (lf 3020251171) (lf 3020251171)) (lf 6644342851) (lf 53332690018385)) (node (node (lf 47830433718291) (lf 3326251) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703017) (lf 123158187999296) (lf 3288703017) (lf 3288703017)) (lf 120410416455883) (lf 1062975421309026468)) (node (node (lf 14832345237) (lf 3506533) (lf 14832345237) (lf 14832345237)) (lf 335897) (lf 5839151171) (lf 1630362445313294378)) (node (node (lf 24741763391523) (lf 12885426181) (lf 24741763391523) (lf 24741763391523)) (lf 139100906021021) (lf 999920078253801626) (lf 1859795))) (node (node (node (lf 1695879) (lf 3326211) (lf 1695879) (lf 1695879)) (node (lf 3020251173) (lf 98966247473176) (lf 3020251173) (lf 3020251173)) (lf 55531042021443) (lf 141302345474265)) (node (node (lf 119307280490633) (lf 3277117) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187603) (lf 15301640278) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 131407277777063)) (node (node (lf 14966595743) (lf 3408241) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 12544182333624451366932) (lf 68726792429613)) (node (node (lf 125905692565667) (lf 16912449541) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244511) (lf 68725987057693) (lf 140754200477928))))) (node (node (node (node (node (lf 548883) (lf 2072701) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 1105937) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 139103322218715)) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 119856968712216) (lf 7315267629) (lf 7315267629)) (lf 15369543875) (lf 9445746397716005191888)) (node (node (lf 972865490711134344) (lf 3227973) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3959840787) (lf 123159932829786) (lf 3959840787) (lf 3959840787)) (lf 14832771277) (lf 127008828350631)) (node (node (lf 14966579351) (lf 3359091) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 48934106488855) (lf 130307430383788))) (node (node (node (lf 303109) (lf 2089087) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 14630469639) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689374) (lf 53332690001999)) (node (node (lf 82814444134824463330082835) (lf 3490067) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433647) (lf 136350717116456) (lf 1433647) (lf 1433647)) (lf 15637995717) (lf 15504023779)) (node (node (lf 120407060603027) (lf 3293521) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 138553901154406) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449862223) (lf 66527500754985)) (node (node (lf 123708011454621) (lf 3391869) (lf 123708011454621) (lf 123708011454621)) (lf 855786745484361882) (lf 66526963769429) (lf 8523735119))) (node (node (node (lf 6198790635083801870468) (lf 1153061708850118878) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 11274616849) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728417) (lf 140202833862815)) (node (node (lf 46732801155093) (lf 3457315) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 12482953274) (lf 16040452267) (lf 16040452267)) (lf 972891882010476680) (lf 128108474425541)) (node (node (lf 4093878293) (lf 3277149) (lf 4093878293) (lf 4093878293)) (lf 4228276247) (lf 14027448525) (lf 1117020816129425576)) (node (node (lf 87650737709102135901454371) (lf 1187845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95507501207548606221221916) (lf 122610379350227) (lf 1657385143260479536))) (node (node (node (lf 918828892453732484) (lf 1157564759124410560) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3959775267) (lf 15301640209) (lf 3959775267) (lf 3959775267)) (lf 6644392003) (lf 106389051217826615441096736)) (node (node (lf 5838725143) (lf 3211569) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 56631493189671)) (node (node (lf 2214846487) (lf 3506535) (lf 2214846487) (lf 2214846487)) (lf 8120705077) (lf 14698569875) (lf 893005)) (node (node (lf 55528357437477) (lf 1089622) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472861) (lf 68725987057755) (lf 16712130791)))) (node (node (node (node (lf 1335429) (lf 1711436585126035516) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705567) (lf 139103322218701)) (node (node (lf 663569) (lf 3195149) (lf 663569) (lf 663569)) (node (lf 97318390292645) (lf 136349643374616) (lf 97318390292645) (lf 97318390292645)) (lf 1630279) (lf 9445746397715736690848)) (node (node (lf 50029859676187) (lf 3211591) (lf 50029859676187) (lf 50029859676187)) (node (lf 12550824099) (lf 138553095848026) (lf 12550824099) (lf 12550824099)) (lf 15906611405) (lf 9076870068535266394310)) (node (node (lf 53328528793625) (lf 3506547) (lf 53328528793625) (lf 53328528793625)) (lf 105016045559979) (lf 103366625961301253300994070) (lf 1957999))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 15301640199) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 4362592317) (lf 69825498701855)) (node (node (lf 14161191059) (lf 3227925) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 105565196386356) (lf 3154468903) (lf 3154468903)) (lf 14027382921) (lf 15504007331)) (node (node (lf 120409073901723) (lf 3424597) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 139654889193596) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 8121032745)) (node (node (lf 8265006124671624773776) (lf 3506557) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026781) (lf 16711950553) (lf 140203773452495))) (node (node (node (lf 368669) (lf 1148553160883421374) (lf 368669) (lf 368669)) (node (lf 1044931881915957412) (lf 12482723857) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1153027620231151776) (lf 1008928926708908190)) (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 126456320278586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766004360) (lf 130307766132933)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (lf 532533) (lf 1008921229322190992) (lf 7315677227)) (node (node (lf 11476983971) (lf 10201636888) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 121510733373595) (lf 811091))) (node (node (node (lf 647215) (lf 3162371) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 16643981329) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 123710025212121)) (node (node (lf 86871553228934) (lf 3424565) (lf 86871553228934) (lf 86871553228934)) (node (lf 864788446912544912) (lf 15301640276) (lf 864788446912544912) (lf 864788446912544912)) (lf 7315497035) (lf 13208364209916567142438)) (node (node (lf 6375596059) (lf 3391851) (lf 6375596059) (lf 6375596059)) (lf 4362412057) (lf 51132995625029) (lf 7315693613)) (node (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697964) (lf 51133398294557) (lf 8121032793)))) (node (node (node (node (lf 1597575) (lf 141304224653501) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 12482723847) (lf 3154452519) (lf 3154452519)) (lf 106115691405471) (lf 1135030266232520860)) (node (node (lf 1712273) (lf 3326221) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 102265856147496) (lf 15906218155) (lf 15906218155)) (lf 12027664488512300269574) (lf 827491)) (node (node (lf 32437673615379) (lf 3162443) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187621) (lf 136354475212896) (lf 3557187621) (lf 3557187621)) (lf 5436465223) (lf 9076870068535266164902)) (node (node (lf 53330676293657) (lf 3408249) (lf 53330676293657) (lf 53330676293657)) (lf 105015911276715) (lf 12617996332616565440534) (lf 909359))) (node (node (node (lf 319495) (lf 141304358953183) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 16643981319) (lf 3288670247) (lf 3288670247)) (lf 106115691421873) (lf 69825364451407)) (node (node (lf 12013756563) (lf 3195163) (lf 12013756563) (lf 12013756563)) (node (lf 7449600047) (lf 123157382692916) (lf 7449600047) (lf 7449600047)) (lf 15638143173) (lf 59930162520133)) (node (node (lf 981886983818403986) (lf 3408215) (lf 981886983818403986) (lf 981886983818403986)) (lf 99517749035156) (lf 14966972615) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3408255) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 136354476007576) (lf 131407076245678))) (node (node (node (lf 1417361) (lf 141304358969569) (lf 1417361) (lf 1417361)) (node (lf 1044931881915941000) (lf 688145) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1597507) (lf 1843297)) (node (node (lf 810733704834072708) (lf 3195179) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3288719401) (lf 12885590080) (lf 3288719401) (lf 3288719401)) (lf 6107521091) (lf 1062977070778040516)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (lf 532521) (lf 5704933443) (lf 1630363545496207402)) (node (node (lf 15235113123) (lf 12080685108) (lf 15235113123) (lf 15235113123)) (lf 103916399665309) (lf 120410684874907) (lf 2023651))) (node (node (node (lf 1695889) (lf 3227907) (lf 1695889) (lf 1695889)) (node (lf 102266259726498) (lf 17046683665) (lf 102266259726498) (lf 102266259726498)) (lf 8338874188302428700867) (lf 141302345490641)) (node (node (lf 119307280507029) (lf 3391803) (lf 119307280507029) (lf 119307280507029)) (node (lf 434227) (lf 17046683732) (lf 434227) (lf 434227)) (lf 6241755205) (lf 128108608643239)) (node (node (lf 10805829787) (lf 3539307) (lf 10805829787) (lf 10805829787)) (lf 1531963) (lf 51132995510293) (lf 8389501005)) (node (node (lf 99517145063587) (lf 15436128358) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 68725987057749) (lf 136905775456473)))) (node (node (node (node (lf 873787397950718084) (lf 140754468831420) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912532515) (lf 688135) (lf 6912532515) (lf 6912532515)) (lf 140200551866543) (lf 53332690034775)) (node (node (lf 3422724115) (lf 3260687) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 119858042454056) (lf 12684992677) (lf 12684992677)) (lf 15503843527) (lf 6913024067)) (node (node (lf 10404368998033204142098) (lf 3342667) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 136354743648356) (lf 29140480991253) (lf 29140480991253)) (lf 6375989323) (lf 66527500755045)) (node (node (lf 123705863954585) (lf 3506553) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844221098) (lf 48934106603545) (lf 8523735119))) (node (node (node (lf 1368199) (lf 141304358756543) (lf 1368199) (lf 1368199)) (node (lf 92919941079177) (lf 17046683655) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 123710025195727)) (node (node (lf 46730922074131) (lf 3490077) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819243183) (lf 138550545711156) (lf 12819243183) (lf 12819243183)) (lf 14564335753) (lf 13134550210374361710628)) (node (node (lf 4093878299) (lf 3359067) (lf 4093878299) (lf 4093878299)) (lf 417815) (lf 1712209) (lf 16712016101)) (node (node (lf 2886000675) (lf 3539327) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 52232909840411) (lf 7449944145))) (node (node (node (lf 1679493) (lf 141304224751809) (lf 1679493) (lf 1679493)) (node (lf 3959791659) (lf 14630469649) (lf 3959791659) (lf 3959791659)) (lf 5033746499) (lf 53332690018337)) (node (node (lf 47830836387863) (lf 3457325) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362477613) (lf 125357211287616) (lf 4362477613) (lf 4362477613)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 14832607389) (lf 3359079) (lf 14832607389) (lf 14832607389)) (lf 991273) (lf 5839151123) (lf 1630363544824922154)) (node (node (lf 29139809902627) (lf 12885991488) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 990912328639266970) (lf 1859763))) (node (node (node (lf 1433759) (lf 3350935) (lf 1433759) (lf 1433759)) (node (lf 4094009387) (lf 102264782405656) (lf 4094009387) (lf 4094009387)) (lf 55531042086981) (lf 123709890961569)) (node (node (lf 720660063086346376) (lf 3350935) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 483379) (lf 15435874390) (lf 483379) (lf 483379)) (lf 13758980293) (lf 135805324288167)) (node (node (lf 10671579287) (lf 3441009) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 12544200348022960848916) (lf 139104127590605)) (node (node (lf 125906229436579) (lf 16912523388) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956091) (lf 68725718556749) (lf 140754200477912))))))
set_option maxRecDepth 524288 in
private def p2476683 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d3c4cc4ce58b3216d452e8a4519c7154c670c0c70af5337e1b98a5499bb20ac1fb839e99b716bc5384bf797ee1aea66cc58d0afa335e2478cd096d721c45b54cd58ed62022669c3bd1019334623c84c8999f2fd42bc4ccd84be099c2e185c1022a046c26b84d316d120be1ff882e99972d8426c49179342245a1f8c46b09fe12321f7c3f100c20fba664c80d198f2694662c88913662d725fec3e717f9330e28485050dad33061148710997b32f465fc60f0efe207265ecc15103a207c3088bfc8f17143c03386110f1532ee2d78afa9973142c2464cb795fa1c7457f4cb3995e1dfc3c08cb2996b1a9c36d4cb396ee019c658c3e7104132be40e881f07ca2dde3068b76995b06a40834cab87c60cd2654c49f0e1d329e24386da994b2e543f84ca38b3a3082650c881129a19a264fc9b9193b30cc3f84c9b8ec21b5a64cc045020d325e30f8668992b102c61f4c7d97e6265a63bc29f00cd319e022810498631004415458593f230c463e8c6706861f9450087e713ea2794014802513c2154c2c2857d18ee24c22c2c58518de324e4aa8799111226cc4194c6798ce31ec4e64c7d98ce320c4e64c77910a256c6374c75901231c65f689a4986327e461887d90fce1f943f987f513ca28044f08c7113ba218c4f686290b3631f2638c9e50aa6319c4e680db138200a40128c7706ae16142cd89d1191a27b44d9804510ba222408389fd12561a0c63a857e986327e46498c3113ba216450083430e7231bc63889f4986327e464987f9186131be38d873f0e7231ba618c3571861324e6338c791399324639f8800991f18a4646c4011059322e61f8c8997ae1632643c99b127132161028252990716d44024c819702163263fc9b5126931f63f389f513c21e646108b79105131ee2da87fe98ef319c4e68c7714021f9463cc5b5100131de63389cd080231dc40087e713ea2784610892b111226cc5e74c778b6627844f68c2116f230fa63ac5ed13d2041c33d86850bb21334267846b0a62128a639cbbd12a931be63789f498e31e644ad882b110a26ea637cbe113e131b61d88c6b8eca202a28dc5190a3530460148025182131a618483cd0665228e038887f1145319e07089e498cb0edc1c34c6398a220a2630c55b0c3e170a62fc889136631763c9882898b704c42f04c59925a26a44a64c578c3a19aa62ac131074d314e1f188208f571eac41448d39336234a628cbed12a9313e2cc8c0297c300a40138be0989b2d344974c4b8f32312634a86e8988f1a543764c458d3a1baa621cc2113c1310634a87990e3a1baa61fc629105930f63d7884698772fb44a5493385920212443c933101a221c4d74b7996f226ca61cc57f13c1146e28d8828986f26a44ab4c3597aa20aa378c7a30de130ce4418998916b268445a4c3198062742617c7a7105522de4d188b6985b1dc438e8b9a985718a4614c7a31051309e2c68525105130963cf882898470f641d04c218052009460d4c1f8b5e1ffa60ec5af0d1d306e2a9857c98330ec44064c178e7e1fea60ac78100cd304e39d87fc982317dc2c04c0f911226cc414428f86120f34225839d06660a3c15d8c0d839609c2605c997181326a44d34bc9805200945e44c0788322d7a602c88112c1300e3a28800980322244d9882a97ff1d143fe4bfd87ca019a5fdc88712652fe642f87fe97ef15f45fac95b130624c25f9c9a912592fc6102824e97df26545f6c9b513652fae3b889f097d31ba45f3cbbd13292f964cc899b12fd2f8e3ef833297c31a5435f48f5911223d25efc2f50fa92f7642a881c97b712542c685270dd12f664198bd792722f564cd89b89223264c4884bd39112261c5e8c69d0fa92f3e3d1882a979b156c31884950b192f2e24786e8979315542be4bc78d4e1cd438a4bc587c611525e1c85517830f8c40f4bbf8d3e15743ea4bbd936a257a5ddc50b00cd2e6e34a86bc90eb1f9442b85b30ffd07be2808b9a837b06f444c889b10e221d4464887303de1a640054bb9855209a25dbc45b09d613642418bb5922e26844814ba58a722e925d9c7b10a7202125d8c6970ec61d5a5d7c2250e761c525d6c7e70fc52eae34b876b0ea92ea64d2896d936a25b25d3c535174b0b340424ba38d5e007a5d0c21303b12e7e13783a6973b1e4458a4b9b8a0620725ccc7e10726176a5cbc26b07452e564ab89a9132d2e4e07380e517192e4654480c7156d2e3e4c18964971b087c1108b5396a6002a5c5c0bd0af52e2609885da970f123c29e4b85910a256a5c1c5b515112e065bc893496ff14ec2ec4b7d903e20d43f14b7b8c9619240424b79911224aa5b3c00b03d62d9a5bbc60b00cd2dd61878311003d2dce3f2885110952dc644d8b6f80a6223e43a888e96db1e443754b6b90de002a5b4c00b16cf014c43789a111192d9639486bc96c724d444489950fe12d8648b89a112412d7e18483cd07412d76205882a96b71dc45acc3bd10152d5e24d8b5589c211da5a9c07110e6268c44d4b51913601c25a7c809169b220c4d54b4b83ee0cda5a4c35b15c22d1e39187f0968b081436d4b438e462aea59fcb3f16752d063918af0967f2cf41af835b040a2a6259ec33316770d541ad8aae96732ce458f871d16492ce6394872316392cde57e85a116252cc65988b3596662ba42d08aec9667169c2ce8afa96632bcc580859b162d) (ReplayFast.packedGroup 6 0x29d4444892b134a34dc6a78d6187522032640cc811a6d34862cf8d209abf03840cb85911abb24d4444894b0cd1356e2cd85531a4135660cb86689aaf03bc05481089aab024c04880731412355408480ec9aab01cc50480a901dd354e63f89949aa3123c2634d4f817a031c19a8a4c99cb171c02c80550c2a19bc30c807300ee195442985e319c935362cf8d398aa6350a672c7d914b229742a9861d0126024469c8a451a9e29c42ce8d4d017a34dc49581071112036c6724d4d812602440398a091a99353e3ec87fe9a9b040405a80ee9a730d843ff8a709a43031c69b8d19925603844448ce5926a16425efc2e10f8d220e6908a7906ea220a3fbc3750fee29e42d78a65110718a46a347f786ea1a5c3fb8a750ed61af44ac8883135616bc68c8a5892b7190434647f786ea1a5c69d87f71a4122162a985788fef1fe402b86b300b21e1c40e865714b2178c4ad88851262255444489870fee1fe466f86970d6601dc03a805900ae01544e585530c2a1ce43a28ce50f6e29344238bdf066e171c10581cd0fc533661ba86970d66166402c80570b5e29645328d3919b21fe43b186bd12b622144988d370bc617dc53a8d4b8f0e207269cc71b19b333643f287fd0ec6214469c8a7499b316bc5328a590b3229e43148cd918b935262b3813299b3154c04b8091136626e44448883125624e466c4d478d2e1d8c631c79318c61af26a2cc510d79350e070859099bf337c6a0ca450b6a34fe53883750b3234f639486970fe2265c44089571a771d8c35e4cdf817a1d8c66f8a7506c229c469cc5af14ca34d452e8599101226ac441892f14b234de2a9857a9a6b17dc52c4d2b80a6136448b888c9a4f329435e4cdf8d66337c6938d2b1a630d845384d2b80b2015c4288787103d349e1ba87631a4e1a5c0788cdf1a5634c44108d3380b2015430a4d318d2e0dd40788cdf0ec6349c695807700e6016402a89cb01aa006c05780ab09c6194c2f04d2b9a562984697c607104134ae2dc8a79017a1acc2cc80970126024403b807300b201544e58a5901aa155400d848d14ba1954319868d0bc615ec49589311112221449a895b0b1a1af4247871b0991349e66f86b300b2015c02a8d271a561e1c30a88229a57016402b867d1a55349e66f86b300b2015c69386071a571e1c4114d2794f2337c07886b30b3201dc03a805900ae01544e58a6506c229c442f878714aa1e4c41181970bc6036406a8019003602bc18680ab04e2138c1d285e114a218743348c3b105d343e27185e099bf349c5388d0f0ed629d466f8d271a5629c2687cd2714e20dd46878d2b86da2932687c3a90d2e0cbc69586bd12b2220c4d58d0f19bf0f8c66f4d2b812a024438d872d04ae2922693ca5d0ec634841d48d2701e20dd434b8095012201544e58d2f0ff234ac4d9888912aa1af43958a4904ae0cbc06c4d2f86ea1a5c697871b0d7a2554444895f0e361d1439c8a4914da1e4467b4d2f8d66025c04880771412016402a89cb01aa006c3fe848d0fce128c2644d2d8f461ba2695c85114f234a63c98d1a9a4f02f42cc8a750ed616bc5328d1314b1346e31488289a27154c2fb8d250af50dd61ba888112c2315c5388d1b1a25349662688109a271a5c0ed8d1314aa348e1ab8a489a4316bc5324d1f969a343268dcc5714e20dd4440896103b61a5c6898a490e56076c34b83751102258462b8a711a2629240f48a4d18d226dc68d8d1d10c621645328a790f2620a43148a5c9a3b0254049807500e61ff422987e50855346e0ed869706ea22044b08c5714e2344c52481e9149a025404987f908aa0f8c53a873906ea22044be896114da1dac52486970f221bac68ac2350f8d344e04a8091049a095c109871b0e762db45364b4d969a256262bc59906ea22044cb8c569a171c7c3f84cfb8f461baa62bc1db012a024462b8a4919f61fc262bc72d0fe1271e2ae8b6a90df18742ec43759a1629c452e8c5714921cb40f48a4d03c2079c4c48957125a29643b6886f14ca16c41ba8a4490e30ea4686486f8d2e29642a98bdf03b616644378d130af521be34b855317be166450289c7010e17dc2fc8a7500a62234438886f1a2a0ccc23e83d90016294418387d49a33299468bc5f710111db634b876d08fe1aea688c05513960ccc19d830d01a9342e62b8a4903d229344d38989125a076c6858d109a2b1a5c2a98bdf0afa344e05e83369a23296452e85530d2e16642be8bdf017a0ce41d48d0714a20f64687ca751a1b1dac4054d0b98ae29240f081e7131224b434b8599140a271c0438a5d0b5e16d452c8a65148a11fc23e85531a1215ec2fc8053111a21c4437800b06061f52684ca05138e021c05f80c516d1341e17f87d49a0b0ea41994d0390a22072680c48f099133e634b87630e521aea62bccf918ad21ce4d1887298af29b40ed8095012234023e0c78f0f82315c4274b7196e201c2680c73d04ad33fe070859290ff237426c887f123d33e634b87630f221c744ab81db0b32025404886bb19f229c43f889951112257c3758cfd8426093267cc4790dc2025c04a809100ee01d4504874504a233e4264475f8ebe1d5c27784d899f71c6c12b4c1b818e306a67cc231003a128a67bc21b0dd533d63d18c3099a3123c66886ba99e722340294cf186aa29c2677c85508a933b65388ceb86aa2932674c76519cf)) (q (ReplayFast.packedGroup 6 0x1fc21241459356253c2fe880d028a19a271fc4130c7a20b26d4cda916b938263e88e09105538f661a89629c77183c30880669c73018c03283ec9c6f166c4424e35866e0ccc0ad80d49c6700c436d498993121f52718c1f90db124ce01f89329c5f28e40424d75803600746f944758bb6177423a84e29a0f341c6ba8d429133268444c4e2d88d6138a715c6e918e61aea6d6c7d51aea16326abc84f108e1064436492d9b5a1fc2379c7f714e229a439487f714e21bcc3038a6514ba29642a98b31012e02442f18d871bb624b44ca8479148a16dc4da84c7126a315e2478cfe925b29743798a590aa61fdc3038b3114ca29c404b80930122178c6c38ddb132e265423c89a9136a255c49689350af602f462b84c7020224be247892e98af1fdc62b8a70983b15e45fa86be925f036c2c947f78fee29743798c1d14b2181c53285e31aae29e4314892f18b9355e4288df09367355c08347f78bc6195452e87f7183a1bcc3038a651c562962497c5530b36024c04889b91366266c4da892f1272252c2bd85910cd202f407980db01fe2912715c5530b3629b403a80770f6e1e447138a790c5220a44dc89b3133626d449789391296164433485b5148a38a60798d369c4f21443f288469c4b0b843e64e238d762d3e5a789589c4326ac4044e1f8e3a1aea70ec7e514f1307653a8655012e024c02a80590c3630743fb8a6d012e024450480770bc619f442b8a791c3a29a434a87710e3a3834404848f1356131c4cd847912b21aea70ec73f099e133424384a29c3320246a7cc4d0af133ae4cd892e8fef1ce43fb4ba397ea1aea3fbc7e710021f9c52e86f30caa33ac3ee87df17461a9c5348cdf0fee386466c87fd14b2024c048881901fe353c52247f799d61a9c53487f714b9386602a80591c31386e4cd895899d7016467580551c3316bc30d4e17927a254c4de882899d729743798a5919d6154c3038a650b321f9c03a80771c2e214453c87b90c521e4c3878829091e322270bca5d0fce1ff4675c73319d52e8e03b80591bf62e8a704ce091375385642c87fe9c270d4c5224e1186b22952707c793111220aa706c771189636ac4044e0b8d3a1e8c67b48f3920223ca704cb8f0dd1381e3948c569c0b08141264e0380e60154700c0b7026533a667487f09bff0fdc4154dfd81620e826fdc01b0162343a6eec1970cd91bce32a80970126015402c86f30c2a18643478ddd10c236d26fcc58d0dd237de5c7893a9beb1fc45f788289be70c4c3f14df18fca1ffa5eac7990faa20a45ea898a9bdf1c746258d6b105937b66b588289bd71f9c6f4c7391001379e11287109bcb1e4c4154de3891e16326f0c9bb0f96377e4c189809bbb21743474ddb8fe231f42bc4dd98e6a1b5a6ebc30d0fc534ce35382050e6e1b6a66dc3ff10551bce69986f319b537563b18dd2978b02540498bc48ad3006400e856898af1d8c62b8dd38d2e1af26e8c7370dad227644e80709b9f339c3f846f39a66015402c86190cfa0d543798a4c9b9b350c5224dcb987619a26e4c66d12a3254c4a848819102269c6c94dc797521d5a6e2c2710745370e24e84769b831dc435d4dbf803604c46874dbd84e20e7a6ddc7650f8d36e61db880c9b6f178c6c94db59ad229c26d9c35b14e136c644089a7101136be63f894a9b5b1dc46734dab977a26926d4c7c51b4f26cc6d2c9b512f5368e4048c5f1349368618483a09b3f0c3c1384d9d98e220326cdc8091b3331c44144d9798ba22264d988891b2b26946c9c76510113646334880d1b1f30244a64d8d8f221a743744d8b8f221ba26b9cd730fc536260f48b9a9b0f169c3f84d85840a095a6c1c7610d7536065de892a9aff169c5a34d7d8b5235626bdc69519ed35e63a28a48980b086c3ea86eb180a26226bbc99b11e135ae4dc8d679336258a677c9bd17f615e2379c09501260d6c5e28a548cab01dc03986551ace194a32ac05900aa195430d86410c31195632a87e5106e210c53880950126114c6b4465580e6359c32a8a090de635ac53885b719da0c340778095012602441ad80ff14aa0cac6774d7187560e1a6b5c8510ffa297439f8ceb8fee29a2672c73f0ff91bce67287e300e601dc6b3864f0b92195430e85e3012a024c6b888550de635ac6bb8a7108aa0f8c6754d7790aa025404984550ffa0f8c3a08a4d06a229226b5ca5d0caa29a46b58d770fee29c26bbcd670caa1fb42db8a690126024466f8d731aee03fa4c3c889130e1f526bbc073141203ba6b9c01900361ac2379c8550fc61a4c52c8a5d14ca166c2a986a7174629a466f80bb01b635cc3798849083229442c88d071aeb24dc4d489889ae7215402c80570f0e207c1f18a4d0ffa33c26b8c7e314ba29546b48a7110a235c43538a690ffa1fde38d87f69ae3296452e8a650b36154c03b8a091ae21aa42518097012216d439f8a450992065c23c8579194332844964d718b6a35ac5228d6f8e8a35b61b78a489ad7025c0488d6b08e711cc23684c89ad7025c0488077141201644e584a3091a13226b4c35b14a92e8e50489cb0d5a2e8a6b3c66f0ca9358e23c84c68cab19546aaca711aaa358c6b2c3611489358e0498091020d195603b807300b2015432a86710ca6214430d465594b202446aa8093020e29143ff8a5d0b3e154c30e85e300ee01cc3ed87e50ca619546a18607126a) (ReplayFast.packedGroup 6 0x278c72d8af71d5e39762d881a9021239742274ed58e8a16d44014ed3849611341e68ab11d223b463a28c789d9f02ac0a780d69d97072c10748e9808a03fa125c8e915e6092c749caef0f833a3473d424b91d22bcc7418ae911d22bcc1258e6f0fe226644cd89b90f8201147388aed1d263b1a764c29304e13a4e42a87e915ea2bc43b88e9a91d31f041258ae904661f9c3f287f30fea2bc457b88e915de3a345588ec916f73a345588e791d1a28844f18045020a3b0412b8155088e07e406b801b1d251f0612587c116f62bbc7468ab11d963a42766c1d1039e0e7a765ce8d15623b262248ec11cf13b1625c86da96f71f045748ec515e62dec7414eaf8f263aba5bdcae904961f047628af31cde1fc44cc899b13720ba41688e7115da2dec763cd2915ed3a4e5ba8e93003d3b16168885910be218c57b8af515da1dc43c98ec39a36369c3e34ec1808a16d40834b7b933a260c4c089971352269c5108a5910aa2bd43b887c70f1e213c5bd8aeb1d7f179c4044eb7808a2a0a3e0c7c11d1a2ac47488eb58e8639fa4b2c5b51cf11f0657787c112ca0f342238ab11cfe1e163c28af29d6303845414e7f98f239e24b2caef0f82092c574896515e639bc3f88e7f04ae076c7588af70fe226644cd89b91d0639c46948aec9d63265c4d4895710aa2bd4740c7711ba5259657787c115d208cc5108a5913c621644318c7915ee2bb4474862915e239844b24e7597ae350a730ce990fbe1f845ba8801093a12e438a870f08ee089c29a87b892cb2bbc12b81db1a8d1f06125874515e639bc3f889971352269c7308ae90e8a2bcc1258e6f0fe226744c189650e7a2bc473f87c115ee39241098eb48f83112c0c6885510b62bd457689971352255c3b88b9b03b61a5435d89991336253c4ce898312ca26045108a5713c229641268e8104261e3c3e086ed109e1f34249861d0a8619a424085fd0bce241c575899316f622441618053073e07ac1848ab0849728841258eb10fb63afc17482eb088a39d475b4ebf8fae3a345588743144229644f18dfd07a20f3c033848b19860d541a98af315061fd475cc045099d3ac61258e8d15621d0c5108eb105d20bac2228e751d7203aa758c24b1d1a2ac43a18ae91d2228847588af510b2218c4008af715da16d431480ed02f2112c1d48ebd8eca303662e828f98e2202a125ca21051e0ba417584451cea03bc0bf824b0fb60e82125c28f05d20bac2228a211cea03bc0bf8c0d156203ac577824b1d7331e47484c0d86120e746068c689d672dd424e870e9ceb006418880b104e20e72147caef04963acc57b8e7515e23ae43f3828e9d732bcc5108ae91d622bd44f1877110ca3ae454180ed0b4a05e43f8844b132e3aee1d489a9134e202a75cc0450b6206a4084844b1cbb02a472e4eb187a637f62258dfd02f203ba147ca2118f22a0c07580ed016205e4147835315613a8e2cc88009ceb2bbc34a86e104962ba41198a210f3223a45798eaf1d622a0c07580ed0b4a006403f87f1046226745c28ea291d31e642168a5713c2217c4318af515da1dc468d89b9136e26ec73a899b1352260c483895912c6269c4c089931736392440587c711d2088414482e29d672bbc125885910aa216c5798af516621dc43f889971352255c34b86bd03b6095c73fc0451d05092e5748a210e7a1d145788e7f088a090c1258eb515ee3acc6fe87db1d6f03bc0bf83a09d6b2bcc3cc895f1d5e1fc44308e810ee22bd2759caf31442215442d8dfd15ea2cc407787710fe2061c740878f109d39fe3a28af30e7a2bc434a8eb315ee215442d8af516621dc43f889971352255c73f4eb38e8a2bcc39e8af115d21e647578e830e8a2bcc758c1a90f093abe5798aed166218a46fa4ead8cf6112a755c21f0d421baa754ce7307413a9e1b08af29d4b188c6144ea395de093c0ed8d3a9d43188c6fa4e9f861e0e8c149820e9d3b1d8c3e34e9b8f223a0274cc3a11ce6112a74bc309073d3a563cc86950466265c4ce8e811352260c3b9877512ae26044b28e491896084c110848f049a076c35f847908b2120426389070a7e264c3e588e905c53a4e05583a09d230d545794e8f890e1b5a746c20518d13a2e1d4844c9bfb0c446fe4e89839e08c2743c7631d013a1622683cd1cf53a0e1b08a829d031a544cb899d1352260c4ab898112ca33f635e87c70dd6076c67e4e7f8d7a076c73ecc691cf70d545584cfd85a233f273cc353150539de2478e689ceb1e6434a89b91376266c4c1895912c6260435d8c4b0f8a13c422c84809ce705dc0a681ac9ce301140d485b1020d39be5798ae90b322cc42d28a83008a32b2736c2591761257e34a879915e62ba42cc8b310b4a21845418af5008a1dc44af8c4b091e160c41489b91376266c4c1895913021aec3e28e6b88f239a629f84c692bf25844af89a9136a255c4bd86bd1ccf1f1c0ed8e6585a20932731c7410ff939861d483d31a1a2bd272fc7711cad36966d2895e9cbb0f341e880d69cb72124425853b030e021272cc55b15d5395e3e38e559016394e604897c9ca3122c36b4e4f937220a23c2c35515620f3422547838f0601943c24d73817235ca726c8e5121b26844864e4b8d7a1b0c34c84809c931a5467d4e478e562f7a722c2ff08160e1a721c06300c21e1a720c5d9054605440f78066884f127c38a4425884e))) (q (q (ReplayFast.packedGroup 6 0x2564216823314ae27843c28aef0e823a344b288048feb048420c8af707ee09243f38af10f322ba431488311376260c4c089b71352269c4dc899b12c625645108417085a08cc52b89e10fea110442f8af50f0a2bbc7468ab106a626665418045136523c63c98dfe849323c4579824914b2278c190897395ea39ec4afc3d31d1a207c4108c691c86143c100806686432bcc090841915ee0fdc216837706423a4a49ccda71055200e2d7880291e309245ff47c186da2a0a124c24915e61f04090824915e6106457b83f7085a0ddc57788f115da218457a83218ee21ca452b89e10f2620ac4dc89b71376266c4d4898312b2269c4c08809064213cc3e248f18492048420c8af707ee23c2483cd43150523c632b8af30e521e4c41589b9111b266c4cc84c396621fc2124c2490e762dec4318aed0242106457b885f15ea09245108a59082a105c0428aef0ee21cec1fb8ae90c5230fc4dc89b7133626a44788939134e20242f185e715d6200424f83f7144229642cc85b5150603846a185510fa60d341098717174e2dfa190c7711012202c0a487c7050a014c449889112f2264c47e8907078e0c847254249911a2bcc7498af10242106457b8799111a2bcc21f83f7049230d438f89631c92084c1b08eb704a90926578812108322bdc3cc888d15e61c7c124859909863a1c3f84249911a2bcc73d8af1111a2bcc38f8121087e106457b842d14ae2784634824104923a544af8d0a911b2bc4090841915ee0fdc216823314ae278442f8af50f3220ac4dc89b71376266c4d4898312b2258c4d389810f0a2bbc3a08b7a8f0b1e6438e8e490d2a1dc45cd8c4b04421aec40582891cdd06f64c18972824306f40908785177e3bc45794785911a111c2228785111a0f345588121037a1c6c3f38e7e911b22347794bd1882220aa446c121037a1c6c42c885f10c61f9c57a888d16f73a3475a488d95ee3a145768a59144206f438d812115d2346c4dd8983130226dc4d489a71372266c49c86290fce278c5778771111a0b4417482eb10121f2433188010b6a2a0c6a185511d120c244b2c965156124d60228108911b1f9c2258ed11cc239cc74c825716be3a7a090c1bd024222341e68bd11561223649a812195e206f40908eef15e504865788121037a216438e8aef16f60ba43da4121911a04841e68ab11b7a3a443f38ed51cf136f61e68ab1111a06f45e8cb4115e62dd674e8e78824322340de871b144229644f18b7505d20bac49a8eb307420e7c5df8af30e522bbc3538271044a07e43898cb5093e122c042812100cd2efe3f38c12926b06f438d8a5915e22d0438e8af315de398c74e88050fb616bc49a4b75889a22364468ef292df122c65a488d93c628840de871b111a3acc771844505d60ba452c87e71b7a3b4a446cee3088a2dd457b82d11d0a06f452b89e115e22d0438e8af315de217c4318e8d15ea2bb45748ab11a360bdc4dc89b71376266c4d489831316269c4b78981177e1d9434e8bd11b263b7c3e487550ab617ec4468541122e1362477c99b11dd3b4e38882271da53b8e7718ef395e606f4778c7291d253bbe38f8e929dd726a44b74ee390c606f438d8a2114b2278c5bd8aef0e3a2bc43f38eb31da23a641e68eb59cfe2ac25bdc85915ee217c57a886315da3a145748d1b136e26a44d38b7b1bfb0ea46354b7b9d1a2ac40de871b144237f475a87f516f53a160de878f1dc63a147754eed829a113a742c78f1dca3a12775caf316823a14773c7e910913b963f288489d671f7c3ed8eb29dc71e3c77284451dc53b4e388870f1d9a127c24e8ed29dcb3b942238ee71d093ba624586de9dcf21643c24ee58f1e3b8e7428b75837a1c6c5108a5913c621645798b410e521fa4577884f0d4e1c443878227093e12740428b7503060e8244cc89900e13b8614b82709dbf202c40483c5078617ec0294edd882618bc4164ed3810a2dd476983a0912b014c4a488949db718cc76cc55b0b193b5e3e786ba9da704ac00f4ea98bce2baa753cc09126d3a6e1d48e569cab39543e24e899b7a1f8a742c79315ed36f63578dbc9cfb1a545774e6f88b239ba439c873001539be3e387c505c613c44758481121325244844e5d8bc6176272dc5e71b25334657889578f462bda447c2e300a6223c473424b9326241a0dec1bd1d1a2ac41258e78913701fc138424b837a3a34558824b1d3a3a420dec1bd1506226c75349059346241244dc1bd1cb61f6c577824b15d2288452c89e30fce1f943a2880515e22bdc2d78aed11360b4476387991d8524d6754844e9137113422983cd07a20f3c73981ad074e01fc7658e89049d06f672d8aef04962ba41198a5713c2287c4f180451d3a2bcc74282d11d8e39bc73e8e5d15da1fc474d8997133a26543f489a9130626d457b8957130224d431487c70f9a1e7c3d0853f0a86334407380e500e2226c4d189051c96076c1298c690e1a2ac426481eb08f206f435d4cd18b2216543e78cd09cbb011472e8e709d372bc474d87f09cfb092c74e8e8515e6091c73e4e6f808a278c5988e5d1cdd3b1e3b0877115ea3abe1e9881e9d0b092c74e8e8515e53a763a28c829cb7396c5418ea704962ffa72dcaef04962ba476982d105d23b545798e5b1ce239bc57687f1133a26644c1899b130226e476388490f1e3a7272dc24b1daa01145748a2114b2) (ReplayFast.packedGroup 6 0x2bac30f8ae89c972cc475a8ec715e627e458b8aa7146e2c7c5868ad116022af42f2855505f20d8c72589b9136e26f467588a911c625447718d369de3179469b4eef965a2aac1b58ac09dc71a6434d85c30cd2027409e80c716d6046476fc8c303313b562aa85e50cca19a428d8893118a066409d81430b8615ec67589429da71a5c4c348b7916e2d42750c36b15622adc55c8ab50e5a17942aa8d871d42265c4ca899f17e6238c63f8bed12a2170c4168119081a2ac455b8a1314962ad455985e50aaa16342bd86690b8616442928143013a03cc767cb51115a032a765cecb06e20d9c54a4ecb95320dac5574ec786be0d5454a4eb59d6a3adc583863315f53ade311862915f13ad658d8b050c3e2c42759cb170bce2c3274fc52d0a6e133274cc72b15313a562a1854116e13a4e57f87910ead3a461ad898c9d13302c6864e8781c21652742c36106be29ea73fcb1b0bce2c42739c17d035939be16382cb03b1398611487189c972b445d28b2c9c9314dc29984769c672e9453f4e2d8a6e128a67dc69d19f535ce5d28d729b7f36fc715c76b164538365948dff8f221d526fdc183026536fe65e8b229b7b01dc039865299bf337c5344d898d2e37026b9cc8d1585344e4a08cbd8d2e1aea625c02f1c652e96205882c9483102c1c24a3d80fe194a51cc02f005a0cda328c30b0fc5193632880810c9928d603e80790ca527ae50889ea9463061c0774a2d8d5a1c3a514c72b0e5e2c7a512c30b0fc607341994a21866a0cec185820a943b0d5c50cc35914f52856006800f062528465088afb0b4a2a22508c5a10b5a2a12506c9891413168400f4a07924e179c4c449ff9b7220243b88ab893d72c5c58085a3151d272e55b8ab30b422af24e4c06302652716017802d06752706020803f0e31268e0e589a2936b1c7455249a9866e0cd414f820a93470a4c10449a183ce2e6a4afc2f712bd266e2cd8d129327218465e49918e3a312a00fc9e7003d263e4f18990931b277c4c7498b93fe26324c4c9ef1315260e4fd898892f3280c4c1495393ae25e24a4c9cf12a525164fb8948928327cc4a2493f93a6250249ec9db127d249e4f5893c80871f9c02140859396021248ec9cb124d23fe4e4891c807700ac01d4089804223fa023c02f174900ce0158046804702240198022810b27140424017802e021200ac0150109004e0098084803f289400f49919442007a4c7ca1d003d263651e801e931728b400f49899472007a4c1ca41003d25e650a801e92a7283400f4949946a007a4a2ca31003d2506508801e927f286400f493d9452007a493ca09003d2476503801e80f701ec00f407980f2007a020c041003d00fe01f801e807700ec00f48ff9382007a03ec07d003d00f601e801e80a723fc029400b91fe002a476c8ff11d9237647f88dc91a323fc46848b391fe22ca038c94900e121ee4a4887a92332524493491392922472480c9491225224e4bc889290fb25e443e487992f221e243bc99310ed23364c988cc915f264c45748fb9346246246bc9a311ad232e4d188ca915b268c45648d593422352454c99b115123de4d4898891c726a44a048e1935223da44bc9b5112d237e4da893e851b240414640a79202029a463c90111f522864a988a0913f254c44f48c192a6251245fc953127922964c188a4838f260c0e347d593221f5245ec98f0fa922a64c587d4914f26343ea42b991c60ae2146c8e10519229646f828c838f231c0e34175918205d20a5c8bd0295228645f814a814f22a4053489f914e029a44bc8a5014d01c645080709127227c0384053912e014a448c89100a521f64498052801721f4005487b90f6002a43cc879001521de43b800a99731c747064c358d2a38aa5c9c03517252e3601b8b8c984702dc6b94bc58ace37ea5dcc5671b7d1bc634e86f0976f0c246114bb38e4236225d7c04117650666045819885c7023417141f3804e07ca0f6c02703d907c601381f0892f00e424b449980721262241c02909052e9e0148bb6890300a42404545811e1512021c6af175d008e0118042819700940654ba585263b2a5bfc85f1d5d2dee42f8bc496eb00c465c44a38082128a2a7c0970a9d035601680d481af00b406b42ed812a0bb2178c09505e10bce04a82f28357024c0d541b1812606c2023c03b008d06ce04981b2936709ec5dc41ad812606b24d3c041174903b601e80ec81d700f4075422f807e08ba115c03f045503be01e80ee81b300b406c42ef812a0bba108c02f042106be04981ae845b00fc1164231807e08c2246c0310919083e017820e841700bc105420d805e0832104c02f041126660168ece930313fc71643f180620fc24b9c741100125960fb820104e1258e2d28d4292bf1f4418081ed0d7925662cc861f0ab6350c2da8a828643057c30d824980ca0fd2090c12104922bcc52c89e312e60924190412184922bcc090841915ee105c1fb844112b23a4c39487f10feb30cc3fa495995d228842cc85a513311fd64dc8de48f0b0f4c69742498f0a2bb443182490fce2bc4090841915ee1e641fb882b1372266c4ac896304921f9c5788e8d18d22bbc0ed871d0d2a3b1c35e47858fea1e1457a47f58fea29644f1895f12c72dd455847858fea048420c8af707ee09243f38af10f322ba431488311376260c4c089b71352269c4dc899b12c6)) (q (ReplayFast.packedGroup 6 0x1f9c3fe4f4b84361bc27a4c34f15313d1e73a8ba497ab1a745ea4f45936e20a27a1c6a70e661f9c3874f4186d62aa279ec3511e793cfe1b58b169e7b3b1c5534f3b8d4e1b5a0e3c64d06ee071a79cc40f081a2dc279bca9d06a22aca780c87911613bde1698ba49d430d8c57343819a862a4a16ac40b187e0b4e4dc82b985fe22a212dc11b16d1085e047808b0cd5071e1c083f71d42071c54b8acd155a2b4c10b836b15a1085e1fb8697158a2b242aa821705ee23da10bce270d2e1e3c5648acb158e187c562859b0aaa179449b894d0b1a1644332866905ee059c28b8ac51592155456585e5149e285c4ec8987117a24ac46085790af6170c23f847d0192030c09d88b91176244443b887d11263c0410f825b05aa0ae20e3c1c71de63c0c10b8ef71e220b4c30f8b0106d62a72781cb131da72bf430f8b08842f1f9477b82f9042e3c0c57c8afb0aaa3b4a781ced50c3e3c0a76ac3511541298653080170026005449341c7838e3b54791cb1f15460dac55c4f1f92a2163478ec9590cc93b565988ed515362ac41b58af29dab3b5478dcb01153a0dac5594ed58aa60b4c76a8a95157a2ad43968d87132e26544cf8bf318fe25442c68f1d0b213c4654f836b16193b561a88355154d0b4e5508b1706d62ada0e3c1c7042f16646f841c785a62bbc5518b1315722bf458485e505f2154c0e38bf311c623dc2bd85790b82119c06184eb042d098e34e8b1c842f28bc4f886a503bf120c005890a838f154c17c85e514ce28bc4f88937129a16342c886650cd2145c0b38ed5130e229c495857b0af2030c22c84f10906240c44c8b6b042e077c13181c69dab17943328a2f13e2256449588df0b86170408d869d08c627c43528f0c92b3118c28b857b0af2030c2788f1e85a71f941698aed15d62ba4558855b05f21a5c45e88bf12b21ffa169c7e505a62be45598afb0aaa0be4769c5e51daa3b4c4954ed58af6031c63d8a8485a70b4c1c1ca9f06a22ad2169c5530fca3c1c7888a95157e389c3c7869705a60df617f88f685a7292c50989d50bca154c49b894d12c216342c886650cd2145c0b38f1b125624c45fd88df0b86170408a811b08be13a445e830506fa0e0c439887716a2224416981e71da93c6e50989d50af615e404d80f3028611f453e80cb0b6a22ac3fd890d16d61c6c75584989e2317942a987e505f20d4434b88bd17f6154c2bd80c718f629ea783caa106a22ada750ceb51e223c1c5988eef105a26e44db89bd19d6321c4a88f1b1e463cdc79c855b0b1a164478e8a9b1d422bca78ec8e3179217942bd85c10af2199433481430136117c275808f1e393ce65988b011d422a7279bcb31163e3a845514f1d80723c747878a951e6b0be447b4f2396622a7c7508b0c9c9730842a98e4a9e372cc45508ea1162d3c4675a8acb158a2b544ec8a17159a2ab45648ac70bca166c4168f230aaa26e45f988e3190e38dc69b85c30b8211f406480c31e4d3c1e75a8f0715ee2bbc5758ae9156220b42ad8f109e0f3ad478d8afd160a2be4559882d0aaa3c1c4db4f338fce1ffa78dc5531e362c445848ab51e2220b2797c9b91e431a5c4544f1b8aa63c6c4f88a2f16262ae459185e50b360be441689b9136e33ac64388a911c615e469b858d08c6170427580c31e413c6e2a98f2f0b363c6c55b4f2f8aa63cbc5608a95156e27545098a4b105a17944dc89b7137a33ac64388e312a215e469b858d0b221704334847f08fa050c04d8f1c9e5f3cbc4168f3186a22aaa797c5531e233c444db4e4b8bca170428e8f0a8703392c1c08f2d8fca212a795cabf1e530d4455448b791be25b4666875687033ad41c08acb158a2b544ec8a17149e2b345568ac9158e17942aa859b1e462fcc47185791a6e170c2e0847d0192030c79388bf18fe26f44a5882d105219a40b48521056e22dc08e4f278b1a1644787816b11ee047417d8f2590ee22e2791cac51596166c56485550bca293c50b8937129a26dc2c685910cca19a441688290a2e059c15b88a31126245445d813b0b86250c67587991e0104ee0b380a102760472780cac51592155456585e50af211f424c4ed58ede22921c0ceb51daa2b045588a95156e2ae44ea8a1314962ad455985e50aaa166c7808bf311c615e42e185c108fe11f408c811502363c742c688bf137a20b4414840d070214845a888f70d3621ca78ecc371e1e23dc18288771e1a2244390876f13413c3e34a869b1e193b5617c8eb51daa2bdc5778ae915d6156c7878f009dab0be475a8f1d13e228bc5338b1316462bf458485e50ab6166c7808bf311c623dc2bc8d370b86170422e80c7018604642758ed50b1a3c8628e8f1f8906240c4868b6b0d42126276ac8bf18fe26f44a5882d081a0ffc76a4f1d85f23ad4781855506a22aac78088f70d2a3c145524f1b8b320be42cd8b1b0ffe1f9c58a8695174a3c6647b89b69e2f07bc23b850d0a162072785c69b0d321a5401c8d3701863c2a78ac1991e2721f44624f1185f23c3e34b88f69e1b00e428e8f0b89323c2600589149e0f0be447b869515fe3c163f387390ff93c0e1a88a9e9e0326dc5d24eff8bea11fc2bc4e4b9c9621343c78ec715e62a9c58f8b0d15a22af42aa82f910961fa459286950e42301277eca9706d62ab277dc69d11ed3be643b891a9def2adc77acab50c3e2aca779caed1dc7) (ReplayFast.packedGroup 6 0x3d4e7a98a94a01b3cc4459500b8eea1f1a10ac6a1042a1baa804c2dd200f1da43e34f319fc63cc2802cfad1b71400e2a184f90f8940062aa85789fff1a8c43b4ffd8d2a2ca2204c40916a13fee2a287c89ff316d46484de38aa6378a7f1cfe31fef102c7facde51fe70edc7f8c9b71fdf30246354fed8e7e1b627f5c55d0b193fa616e87790f8d3f9e6dc8d8f0cc93f961db8c6a9d2b023c74a4fe386a2071c79e8aa910be3d227f0c21318813f7e06d8a409fbb154c2c64fdb921e125a6f4c5b51bd13f6623184989faf0ffc4164fd5891e11da7e9cdfb0bbd3b5676a85d89fa315545ea4fcf8aa62f527e6c5430cc93f1e1b18ae28bd317a47e34fcb8d2e2c7a789c6690cca059c0cc85431e253f2635188f69f8f04542e14fbf8f462c9a76ac1830bbd23160cc88931189071e76a81c715823efc55842818772202c140838493431df44d04fc58c522aca7e1c82d081a103c40688090cca1b8c1dc84f516e13efe54a835d156e17dc52589d5152a0d5c7e189b9136e26f46758c8718122544406880907720eec55986290b36154c7df4fc3956e102c61f8ab29f8329340098017002a254a7dfce370b2219a427c887d118a059c0cc4fbd81e619a27ddc5a116093aa62fb8ea89f731d3c4544fb7842e1b8c3348edf9132050c76f4fb58bce188c6dc816b98e220b2050c16b0142047a4a3c6950e421afa301c60310fa251a76aced506a22a6a7d9c35314f53ec600a893e9f5f00544c14fad935e25443344fab8136157c2c847a78f4e22627d4c55f0142164276aced51e6105a60b486689e9f1cfc36d4ed5838e102c7a78ed48e970e143a5882a9e9f17dc6dc89a517da30fc7a74fa581920c9a7cfc559018615ea7cbcb8f114d309e31d8c269f1718ec64487aa8dc718b47c541c7838e1b8c5608abf152a3b1c55e840b1f3e2ae47d28f53149a275c65787610f2620ac4dc89bb1c36377c7cb8fa784721f1a7d2c71b0e421ff43f38aba9f471f9c38c4fa18f322aea7cfc9d7149a32cc7a94f9d9042207c3c08b769f3723ec5a84f998d361a644394f97949a275c6598ab9195e1d846e94f298c522902371c1c70dc62c645768aa11e523e4e1b18adc9e5329944f782f919662c4c0f48caf0ec21cac34b86bd12aa261c2a98afa8dc71b8c7944f738aae156443946e39ee6071c17c86e315560d8c7c98ae6982f16d460b4f939f263e562a98b049f272aac53c8a03196632bc591876103d21cac34b8f91930e255435e46e38dc63cf27c7c7a316493e3644c8b5119e63da423f85809f17146c33246e386a21b8a7c4c5b515153e1e5f68d729f0b1e645704f838c1a32c27c0c5b51e653df63e387c505ae3a526a3c5570d4622a2371c6e30c522a72371c7930dc529062a985908dc720a44db88e105f21b8c1d9825f14811b8e41489b9190e0be46a3871b0ffa20143f38599154a2a742a988a90dc616326a3c829137233ac4e98a4905f2351c2fc80c9069e2a646598aa31efa3ccc5528695153a3dfe2a988a89efb166469b8a9c9a8f274c5248f7d069e2a646598d469efb20a44dd8ddf13720be47be8f489a8f351c5514f7d941e274c4e88a49148e32cc55181e51ef233cc7b08f209ef7005c009803e9ef31dcc2a187c49eef07a43614f73838e3dcc7944f7581c22a427b9caf715363dcc3148ae89c83208440e8e410bb53dce4f18a591ee62bbc659836315ad3dce0f4872b1a8d3dc62998980937f26fc1c34f6f8f262d724dfc8c7137d3db63cc8b149ed733ac23c857c9ed317e42fa8b6e9ecf1e645ae4f65891e26427b1c1cb0db93d862ab855916d533862d48ce09ebf103c4164f5d94d628cc5b84f5b8d4615862b088f69eab14fc3324f3f9e7a22ca78fc6db0dae0a841044f1d86c62a9a78dc90d120504662b1856102322d4a16dc91719e5071e16d81c69e232e94452c59b0aa626e44de8ceb190e3c7c45442db85b63bbc16d8f1b05b62294459ca9506be2af2452ceb505b62cc478888a51e7e2a82452c2f90d662e942ad89b9137a33ac64388a912a2163401c88b306d62a6c4e888a4916700e457989f9114b179478e42db9d6a0b6c58d8b0515ee2c44560859b0bca154c17c873f114a1a746d688f7130e123c49b894d1256164433286690af615e429f80f308f213142da8a92914b3d34594474d91f2250c666838485b73ad44598ae9153a279452d8a2315f22acc57d855505f2179439f8bd515fe1f9c3fd8599174a26e44db89bb137a33ac45488e312a215ec2bc86a30d4a33342e085c30cd2032406380c308f221e45b584d30e9a046465a88c519e6076c0cc83b305b62292459c6b31d6a1cfc7aa8ab1156e2ad42a9859b0bca2e944dc89b7137a33ac64388e312a215ec2bc858d0b2217042e1866901361164269811501e6120c06588b312153d5675a82f91eaa16647998f5b0aa6166c5ea8b149eb72bac5788f598ab62f527aac2f91d6a3d642ad8f5517aa3d3458a4f5985f22bac2a98bd51e9a2c2a7aac2f91d6a156c5ea8f549eaf057c30a4f559d6a3d5445f89bd17493d563598f550fce1a9c2ad82f90fda16342c8848f0b0a3d0c38a878f059620a44dc88a908c608ac1658039036a0394439890f0f72144c24c4f558ab627d45d28c8900720be457885e5174a26e44de8ceb1152254478e4f5386ae2aba7a8c35115313d3e1a88a9c9e9b)))) (q (q (q (ReplayFast.packedGroup 6 0x187c501892710a2389c4258fb7059a427c2108399010a14d42f0509f8fb62144425909f1c4e428e1668423214302043db509f8832285484489c4a13b008402d805f100e186a84dc8591319426620c885910953ede3ed87e10022017c30e86291406211c42587af0f62138c04281810bc1270e7cf81eb03ca0324189c47f08fa2da2010c9ef001a003c008802113160c4c4ef89e713c617dc2a982f5138626ac4548fb70d2e27ca7dbc7df006200bc7a749c38022003c0068c19127a0c2466989528627278c006800f002200844c589ef0bee279c3ef89c3006200bc216831310b2280c7db880921271d843b886dd13e53ede31485f70b36154c4d589a5135e33ac6438bed12a234dc6a18e3f1a361e847db431393ce278c006800f002200844c589ef0bee154c3ed82f506260ea43fe8011001e003439f873913e6251434a880d2123261c4d243138bee279c3ed802d00560044007800d138a254c18990911406106442588490c3a28c429d8d5b139e03fc226819d05820212848c9e70c5217dc6ad89cf0fb631ea010c02110be423c4104021a126280c4f38011001e0034848802112a542464f789e30b3618a44ef8359139e016c016802b0022003c00683091ae626e44de8c8712a2290406d80ff031a426433485e5124d00868498a0313ce27bc4f182f513be0d644e7805b0022003c0068021124e426484887e1146203bc0bf85daa1331f840d781772116176a725c5171e150086314859b0aa6270c01085e5191e22944dc89b719d6321c45488e31c96163284bc69d1bf142561608452a127214441087db00b60044007800d211e277c844838d109628c4845909106b22522848c02d005642362da8100a113423c3ed805b0022003c0069089211a2522847c00f001a0f8c1e98312a11b28544e283e306b2277a844c851005a00ac0068875211228c407f908b82fa06ba844ce2710960b34211818502f603fa843c9c510421fdc5bb508585420cca6e9c1eb1ba5420e2c98df70dd94206249849516a541fe1f483eb00cd2eee40f881d07d20fac5dd4c77903e207436c815f18ed41f62aa907b8bca338283cc8a91356202a83bc469094541d6588855b115141ce2d186271d0d41c64b086eaa0df123c265506d8b3e338a835cae707f22b52834c7db07420e9c14a83f4a0cf0e8414a83a6a0cb2b9c1ab8aaaa0c70abc0df8268a0c336841d282c51dc1417e10286d8a0bb0b8439787caa0b71cac34b87930d764166723901f986e25f26eac697203e375282bc80b10120f041df84f3202520be4178da71c8d34560be81aa997313ac2404c35a03e1aea5b3ca65002a004c4c449058d360bec454451b83ca2d9a1a2c3c30efa202a15ac7710d2a1c743cc8d1510520ad43748c35197225846b3802909ee30dc604897f1736202c80d87c502920a24029851b0cb224a42a242b58f32345441588290e3a1a543b880390a460ad44bf897d1c36359c6048b9b0d762f84620880908b2241448784970b120d12482c4f7036e241443984810ab20d161a288a8856b1e6468a88290a4600e441582b502e61c7434a877120361f1444c88a31242245482b86bb170a26b440484f30cb2151282bc52308b213c424b86290a8934563cc871d0d2a1dc44dc89b71376386c6b38c091bbe2e6c35d8be118823454404880b20361f1c14481b709ee0aac0a48b6f112a239c46782e316b207b215ac7990e3a1dc415a82ad188236943e350558f5e213a829c52320a305cc5a8504f8e86413602284ca96db1a745b6504b8da21b4c2885049802a005c01e504783520422822c6371051410e3198afca08315542e14d399fee34e281fc59d148140f63948aa2980330044d241418282180a81dc7651cad1d2e47c89b90e9540e63b887c4a06f17c42f98f389e93269446f85c09e7b231c4d84d3980463cf41a88aa91a7216bc7a4503597f622f27a4cf490c3a21741a98a7b03522a7434586330c0e2a7a69ccc5d1372321c81a85990b6629ec54d8d39153940d617c8a9d10ba1ffc3f38aa517aa40ce2a98a9aa0630a8c1f6502f90c61ffa815d02b16a140b63958dd4a0573e644c350298c222082658c8630b5e195439f87fb0fae312c4c986111961409e4908544a04b33e4811cc5118b9408605e857ca03f2e14453501d9bbe1f1280dc08f011a1f2a206c40d20331e844154c158efe305280bcf9911ed195680b8093012e195434850178126025c3474dd583d2375280ac039006a164a809c54500a624a27d2c2f9076a3e92806c47f0ee63dda7e3c9b718b93f1634b8f318ec61aea4ffc36b1f8d234e4ca8bed1edd222e37487cf0b19008e7988ac1156e3f1401147bb8476071c67985fb0eee20220e3c5fd07762032011c1c71e6240345608ab700462a5211dc3b903e71de440540239496284c4ea840b105a26e44db89bb1c3633ac4698d771ace30246ef87930f763fa417f89ff1576085410d8d150dde1bac1a6846306ba2acc07380e5092a21ec43988cf11162d440f9802305ae08ea714cc8719d638a45204d1598821dc468a8b9a93ff1ce455885f7101227fc3b086a70dae2acc23c8e368f771c9455d87e70e562ae47fc8c91156229f42cc8ab30bee1eec4148fbd937226f43dfcceb190e254469b8fbd14811eee3df87bb0cca40466c78808a01f0ee440541c79e62071c55f900d10be) (ReplayFast.packedGroup 6 0x10041aa893d131a254c18483d319b939a60068729008200ec4dc89bb1c3630cc6ef86bb0fe21f1423c85991cd13996006910d00f224743f082f5061224f42058e65182a04cc88789410a061a5c3c985df1056249c4dc88a90aaa263a732c00d061224f420587db0fbe209c3b0803f00f600ec03e87b91c861e4c4e0882b128a26ec391835f1bbe24fc3e382051cc944360068827007e010403d807d0a1e44343ef82f50fb6443c308860d131e262449385550c462f544a287b90e31443e006803f0076247403382a1053a0d7c126893ea21b003440d850f123a44348428066a21b206c885c15d06693376006807b1dc23372884c63d080a20c2883c6290cc94416429881ca2070ef4409451b88fe11f428d51018b26148c2c850ff83ce07845b44f338b5e3cca87ecc7d0af943ee3be83bf101543e63198c5ca1ef037c31a8a40a1eb1e8c66d47ab8c761eaa879c865089d43ae2ad90eaa1e3123c877c53f099143b61098252a1d718cc2c850e98e721322873c633105943962ad861f0b21438e29c884ca1c317dc44250df90be1ff286ec48f0b5e132a86dc5f7101943662a98592a1af14d427150d585c20ef472b50d383421a22868c7910f8d42fe3a186dea16b0c0c2ac88f6a1670f6419c50a59df6265a68cc59f1a85003600690be99c717b440649df8aaa17b42bd400d801a0d3c4ef49fb9372323a4f7c41f073d273e2f6863302d6334a017c73b100100ae23e8876804321cc82940118ee2204a007c5550b3e338c3198d18801b273c006800f002200844fd802f18d2254c4f7802b06a625224f7c00f001a00440178c6912a60d4c4f740858e720212838c21b20e1275e1a8893e8663218c016c5af100900864e78021005a00bc1aa89d7079a0cc2823c7931761354e115871883e70f0c0f949db9aa6164a4e9c623105a170c1fb810b0741273e4ed89cf0022003c0068983131642d485349cf801a003c00889db131642d44a9885f06a60d444e78e9d13a528e634a8dac805700b4015800d021204140ce80ee93df16d44e749db93b627bc85f4a038bfe20224f7c02d00560d4c1aa89cf13f616cc82349dba166280c4ed840b0022003c00689ef1472254c8528db9134a2fb461f801ea19f1484866c45b09b1432e3948d86a18f244424c50b3a166003c00680111472431c4a950c98fb2211a863c35506a227ec4e990c58fca2ffa859c00f001a004442c90b282d318ac0b450c381ce1642860c5f7125b1ca449650bf9472275a1e3c87d11fa0f1a85ec5f71b2537563958dd49473008451c50a180fe4282857c725215d42ee4c38994942b28544a950b3a166260a85cc419216f0f4c1cf50b5804200b401783e3067142ce01083551472275a858c3cd073d42be3c8869d180942b616082eca15715542bd50a98b3a34da847c4f109e622124e2c149028e34da018c79f0c5a20a2010c0310022003c0068021130642b41aa898d13ae423c4e24031801a0044007898b006242a449e4a098fb6106442d89f38c82212a018ca0913de00c44f989971812202c1d490aa93e7003c008800d215a2634010898313e600b401583610fe2273c2cc9046941300c4008800f001a00844c189f3141242946e74c9d993a26aa849c861104127ce008800f001a00844c187df0e361ca44f940318fbe00c40179092a15b0044007800d00420d6c4c150ab876e27144eb50a98042260c18490a786aa254a504c011001e00340108a0913054296008800f001a427e2fb898ea13b2fb461846b798121adc4044c4b8ade23da35bcbf311ee1adc2bc49f3989627ca844c1a908a53ede30d85d8942b0d544c149f78312060c1d149e781b6063407f49e39ec223240f641798d321a6c5b5405f84a6095c15e82ee80bb1e6472b405b90c6200a010c05f00421f6c02e805b02f2275c18489c507e60e364318c1e82f30034007801100be262c01087db005a00ac1a989cf10ea16cc0848a03100206a44ef836313a61d0439d89f3010b0ad44a2405f80421f6c42e8c1e8043279c3ed805b005a00ac008800f001a27bc01085e3213a262c7db805f0ffe217c40c89e313be27144a99087139e04240828179035d017e4f38085140627bc006800f002242744c580210bc6016c02f89e30c2a0e344fb8fb70bc61f6c008800f001a37a439c89490ffa217c40c89df138a421c4a9438d93de0044007800d13c616647db85b512920e3439f89f30d2a2852843c59b032e32846714a158aa60bd447b89371a850e363ef8c4b13e61a544f7859b0aa61f8402d80310056017c00687990e3a37e424784c90a7e153c2948665010214b44a785e119d604cc671830913ad02164f38a15004200340078011213a262c1c68a3110a227bc7db800f001a004418489530bc627bc3ed805b005a00ac02f89e30c2a356c324864b0b92273c04280ff083e06bc42483d3058e0e8a50ac00d001e004484e898b00420e3402d805f142a192c30a4a1580220034007909d13160e3442887db210e212429d864f10a2017450a5087804200340078011213a262c1c6885100ba062484f864f142b28548449086a13f016c02f86490c293d3e39c8710871b21443ef805d0062017c017838d1e9e422440f87870e661b6a7a7d09f071b1f6c428884b0fbe0174018805f005e0e3440f8f4f0f0d3ede3ed87e10022003c006861d0c52)) (q (ReplayFast.packedGroup 6 0x1ce486f4a51904e01dc03a8073230e295415a8a7516f63f0442f8095012611541e98a511a3a1d1469c51a19b3a20aa8cfc6290aa617dc2c6919d9d4e20228cdc6950dd5466610881d8a32f17943344f298b363ca28cac76b0d2e343435e83a92327076c199519188021a54390821b1c7a1baa8c7c9b9190e290249cc7931272391a48ec5670aca24728c6c25704aa0724107518b8c4632328c4c5f71831461e6d98a590caa299452e86290aa6166c8a88a451a8627ee64389faa2a316d48a851858b761d528c1c5f30be22dba8c0c82d02e216426aac5531bb5195632a85b11aa945fe1e0917d8c0220326aacd550caa16cc8a840558126024402a8109020e02a406b517b8b621a227f5c2d91fd545e63bc82df0f8d195652286551a6145de39987fc9acb1adc24146558caa29146b28a7110c638428bac0d5066945ce2d78800a2e31e845e8516f850a1f328b6c0df0c7a1642613cc7f17da309a5c4c567171145ae23c86d6a2d31e644448828a2cb26e44db8ceb181215e4701c809193711e464d4d3f86ea176c3f183091c05149e1d8880a8a33146429387c48d9b076c5cd46558b5e19521bacd3f06ea1b345345163866e02a471a418f831e19a28afc7f1172a1afa6c5c48f1b15457609883a4949b168452e43758d560dd453886a7012a024403a823106be0d545248e051499456e102874304ad45663b58d269c331ca45384dbd8ed61ca46934d6d905226e46198b469a7f0dd46aa46f58bda365a366c3751a7d1b2e3b88e2286eb025c04880770fee1bd42cc837514d21a9c35485af0e7e296452e84a314ca154c26484790d961b346de8d0314ea337e2fb8cd88d9b0dd453486a70e7e025c04886a900ee1bd425184c90d961b3423c8a5d0fee1f7452c85530b5e29942da8a4500b2138c2cc809500ea01cc2ec8a610bca336453a881d10be095c6b68a5499b31d9470c48838bda20221bac6b3012e0254048805906ea1c6c38e872b14da29248b384c90e0e09521baca5d19b2293435986f50fee1f7c349805700b21e1c66f83350752220c1ba8b85135a34346818a749a771fe412b437586ea34ea66cc6f514b216d452e8a45018e336237ac6f514b1453e0cb8dca8deb458c02c915d22ce29a48ac87f7012e024426784c70e361d1437a848f149229b48a78a7910a2215c53a8a650bee456c4b0879122bd456e3ef8693186e302435e8bb31026076c8ad514fa29e45945c789bb18b9459e236848ca2cb025c04884cf098e1bd4247899114d9453e8a78a5ca2c745743b18a68a2c304c42ef515f8d261c94374515d8fae32428adcd05149945663eb87fea2af30dc49b51558ab63c6487351539d9a08aa8a8c093012201cc8a647178fae1c5a8a7c09701261874314868914c945360838109015203ba8a5c4cd20ee133a8a4c40110613a5e1ec8e96a28f1d8c3aa51459c162b5289ec3370666056c89e514386120ccc8a0c3d507ae019a89fc30b0d560cdc19986d90db6056c286913d8546019a80cc7290fe10ab61569018a27720244068777077633ca14ac7db07420e9c0af829500cd222e5de8c7f111544e617e8b68a26f00cc264513597ca1f1a899c50f02be019a290c14d026905b647185c1208220b4290816d013a04f415b8893113a2d4445d88771f32047418288f6a263127438a512f883a212a896c8550f62106c424512b90b22efa894c029004e1b0a893c49d0081449685a830110ed448e2cd80c9032a316469b5121948a005400b8013129128e617b8a38a23f150c2fa9106832b06542fc8668a23b0cdc0578e349fd70b7c5b84bbb88b23faa006c00d177541fe006907ea09300348244c15801a305263bc00d18ed39060068e409f3b00347ce4caf801a32ba7bdc00d1ef501ee006807a946b003451a4079801a01e201ec00d007901f6006807c807f003401f4041801a01024e0c00d138138ee0068e3a9c6b003471a478b801a1e2a659c00d1965264e006899297fb00345fe4b77801a2dda033c00d00cd446e0af81530745270e4e18d36a03b40744ce51158c6620a285dd0bb0fe1444614d82ee9ccb00343ed87df007e010438d87231cc9432e0a881329cd31a744544cdd8ee22e6a493c00d222221544bc885f130621841f1807900f601f4493893d0856337441185e30f721e4c5ae89b919d630cc73487df066a007c50680bd1a6e263a734c00d1312260c01f80411cd21fac389873d21570d7c49f4e69801a00fc0208719128a35fc4c74e658e2a251266ed11110aa25e442f898307c63994199800d222221544bc885f13060f8c03d891d1cca0a8419a8e691282081460a82ed02aa112a493c00d222221544bc885f130621844c483e3123a0c24634833519ba26e46758c33124e208c830814f182a4452493c0bd0bc6432c493898f0b4e42aa865c00d123a2ddc103898f2196250266ec30919ba208c006891d0f263174415862307ee249c1cf829316ed3376184879319b94446006911107c601ec48e8c53103e0a7428782ed00ce1e1c0ae9119840a0cea88bc507099144567348940a2230f8c410800d07c6115448e9111007e00ec40f8c150a1e1e1c150824d06660cec49f87db01aa03ec3ff835f1305444e3ca889ca2230f8c22a83e302b22082887c159035944360a98134a0a314648284e698f261d8435986970f0639a43c9882b0816) (ReplayFast.packedGroup 6 0x47062cd861f0cc946fe5708add15be2b5c56c91bd8d2a46ee2fb87712373154c8dbd091101146d61a88a96a36717842ec8153026546c6030861aa35f01fc3db51ad8ee22b328d5c0b1026546a655791a786b229f2824c011002641225e9c2f717a5469655d91a3869e2b828b5c6951c3d456e55d8ae106ca2a328a8c7911575451e55c8adf224b0d9454550ff9d522bb42f68b06895f12a42578510a1ef076c840c21305a2093a82dc50109c5414e137839ea0a33f8c2f085d902a64036283861a9fc714a427e854e9f2f0fc42f085d902a6142c30d4f7b86c62aa27aecf971b19319e2d48197194233820d8c1af036205546334a3985ee166c2a9871d0d2a28e445388f7092a124c5c7893714822e4c3c8919a9e4f0b343db4f138b5e1d142624f0f869e2b92786c011002a005c009898a9daf128c730c4cb099a14142464e298836292270ec2bf04a9386623c84ca9c272b641b18a9c9c23011412b4e07808a09526f4c2cb00e9374e1b28a8480eb004403a4dcd9d5220226dac363154934b680a8db492b31f3c4ac4ced8ec6416a3dac8271a591ece18a8cec8edf1dbc6e947178022053c03347138e2e1c4a30bc7b301061ed2309c61300c6185a6dacfa91e4d36ce10b8f129b631f448924d8b804e43fa28dc0270a3534fe01c90809a73167c7144d2d862a34e2676c8271fc5231604588c4997327d47ae4ca98d2e451a607c59f21ed2dee395900c94f3117c7864a7588ce3c3a538c69d1a5929a6047905094cb00e48294a5d8fce37a252cc6af1cc1295622d8cb89493004400a8013002e2512499c5370e721c3a48ec011002a004c00b898c8fef32a404b465580221ebc5d780770e29025e0088013002e00544e04077802224ca03ac0151ef501ce57a8b2f1e522c0a008c07700ea01cc0088fc11c26025c8a88a7086eb0f4c410409780ee01d4039801119b90256313858c812326543cc8c0e80ab26545f68d28802301545388a49002229a404a809122b501560088a690caa29941ba87f70e7e29746768a5516f629d402a8a790ec224ac36c8c7f03fe24740088a6914b229742a9873f1a7e025c048858d091e13342da8dcc923b18a470e891c9b0b0bfc77d4d79817a0cd26b7c69d0dd9352e2fb8e3694f329e452c4d3f8caa299452c859b14b929e60088a690caa29941ba80550bee1d848b58e3694db00640ff8e34948b17dc2a99164925f0c3c3f1491d8caa299403a807300ee187430f8a61123a34fa049c9ab1b25015652e805514e219545328a590b36154c2fb80970126024440489ab19d6321c6198e370af61fc423c80bd06c21c6c4978a4480ab297452c865514ca166c2a985f7002229a41ba80550fce1f945368a790f321cfc8b28d1a80ab297402a8a590caa29942cd85f7002229a47fc873f148a1ff442c8a79101218a43dfc9ab0f7e26ba691cb6f20a1015602a8a551b662954676cd4b1a450156676807700ea01cc7e0835300aa29126b4c0db1e5124be07f892f09911b963728d1a9a9700445348741012a02446c24d418752204a69dc3b7101534d610283329a231fa43f14a4986be2922043c7350e21015e39987e7100100460438a7900ae34443f28801002235e2698cb85135a3352008c057010e29e4008885114ea19545328a590bee1d8c6988db112f934c602b808714f2004442c8a550fca344440087631c8e1ce43c88a6c8023021c53c80570fca004463d8a449a2300446a040558b6a0152684c5a121c929360e5820a80af021c53c8057149a21546da4cf187b2208a5e5cbcb098d293653a87711c3229c452687f1132e3024678405794e21ca453880950126015c53a876b149a35a422a83a9193b32744054a4d8caa293453246f397e630dc76b40598032035a02bc6b30de6015c02c8d4a99bb0d547e0401199ba29d43b58011170a26b4678cd09101133760438a790d661bcc6888011170a26746788a6d0caa299466e8d6f14e134460088b85133a33c4536808714f219545328cdd14e221647084d098caa34d45324cdd8b5a342a4d0c419109100466788a6d0d2a381c53a87710e3a1aec23c8cdd03b6195404b80910022268452a886d06ae29246848745099d342604a80911a752686008808714f22164698401199e229b40088d8b14e100466788a6d1c0e29d43b8808714f201d403980770fca00447e08bb317fe2922008ccf114da1a547038a750ee21c7435d8cdd03b6468c52489a103c2021c53c87e501e2195453287ff0b32297452c8d1108fe11f42fb83a91a1234dc6268010a347021c8628a789c0f381c538808714f21acc37988511adf208442887e50ffa468c6b78a54a34701d4039807707c60d4c7e0518790aa314a703ccf114da362e38e8695012e02446c587630d7611e47034d8b8caa29946788a6d0b5a342c4ce8b8f0e3a1a546c54e079c0e131a76bced70af13b7e34d81b70d7933c60438a7906b20d741b08a55149244ac5384a0591ee24da043c07700ea01cc5028fc1010e33c2502ca59140a29d432a8a65010e29c4528c5a7218128168c38a5507c61acc37988230d66015c02c8786921324244754087810e29620b4cd6b1061021e8c3865514ca28140438a5114ea1dac2fb8809135626944d78ceb17da254452e86290b3630fc68d8d370cd21b8c0b482b71c523b7a528ca5114da461c52a8d1d8fce))) (q (q (ReplayFast.packedGroup 6 0x3bc08092f5966247a497c92f525d22caa97ac76525e94be64cb87f125ef0d4c54752f598124bce5ac880915ae4bc62fb8adca5df07dc1878332987b1fa461e52ed8c92007441e83f125d7123428284a70a794ba61b38ae4a5cf137400e92e5891a1cfc92d8866a5c70a1430152e1856a25028fed14123f94b7e1648428a5bb05fc05880eea0532c9c2f68b0a881316745824407880e10224c9c8612052264a957c015255d3d7634e8f5ca1670c2485952db910a15e42aa8af8a5b3121426484fd08ed4b5e03383df08614b560fb91d4a5a7156c30f85a10b194b461838986a59f1f8c185830d00814b363ef8336a5671a9c11292b2a5971a9c38787190e6e08aa964c4791a654b1e100833aa58b1a9c39b871084b7045412d52c387e2132292ec6a724b94b06816876320b14afe1db8d3b1e7b3cf41c352bd97ba4aee41083e718294ae639e92b4a56f0ba412652b58f5e4902959c7370e294ac64888890a55f004c00b8978a55b233444852aba3b20e7a954c2e11cad4a9e0098040a54b055c0d552a3802e004c00a801ea5430f840d6529f8e5e2a9294ec15d01a94a6e12a825305320bba94cc6af0d5a00f294bc29905d94a560ff8336a527302c60c52918f5e1ec4824504b866e0cd44d4904b07bd4a3e103913d0db94a365948aab158234cc591528b861a0c2c4bc52898aa636b284bcb0915de2c7457e8b230aaa1e6484b4d9f90be1134287829d00ce054c88d83a10576367a3d4c44d089e0bac0ac80668f4f1ea43d35287883a21224edc59d0aa6276c91d443181a60cd2217c5a10bee10c44068629085e10d4942cdcb187d10c62fb8629134a26bc5f68951187e10c43345283a4762bf2940c35b15bd17162f685c4a4ff1e0c15243df87c20f7c033527d8a1a019a93dc5650ace251293cc36106b62a0268ac6911a2a1a1a93bc3e30fb60ccc40f8c530542143c3c3518383f21b6a6f6c7a31bda33ea7dccfb9070941160fb8332a06f26e44db8eeb115230be1bd8756881f265c4ca8c0917da1034617840f0f3e4112207c40f047640dc44c913a985f26545f6840d132e302411d882d185e18e444c8b51230644ea93ac033098d49ce6c28996a4e32a74937c36f150949b617f8986a4d70d5455952698fc207ec1f48338a4cf1f64932c7b11091498e1d281810269498642787350f6d497e1e883cf00cd497639a87f6a4b7208c92cc3dd24af0f6c033525590422074929c3dd182949462698b70a49f100456c524d8d2e34343b58dc6a4971f643ee87af109e14dc38c50558fb2191482a524984da0e7a923c84910960b1c29d80128e5b0cdc76347278e5a2a8c3938b1c8e5b1c7c3968aa4a48b2c843968aa8a2672c5c2f28b0c80230044899429580220a5289ec0112279450e0089142a26f004489b513f802244fa006c011001941fe008907e982b004460a4c77802231da720c0111c813e760088f9c995f0044657401580220052009c0110025005e00880169c77004471d478b80221e2a659c0111965264e008899297fb00445fe4b7780222dda5d7c011175d00ce0088032934f00444d340678022019a921c28b078d44361d2839f030244328fdc5570ab22e32599c599166616ac8fd8a849d5f21547575241893e1c4a91fc01100ea004c00b801500821c4a91ec6950e3e1aea159c2d905661f2291dc59d0fe148e614f820ea46f1abc3568982a46b1aa43558982a467004483f881f24630a8419c4faf8022005c7d74e2f802219243258e2ea45f0044102905f0db6143489e522d84362c528a0c011228148ae0af83f2a4530a8c150833aa44f034c51052258bee3352911c5f70cc22024910c1910c563eb290fc0110e72132426285b500654876008856500ce2ddc26f85d89f63004400b8fb092b717b42fb8a9f12b62a8290dc599169148661ad8ae0a42f081419b4e539ca61f1290ac1532355484e20f839f058e213a908c7db0fbe1c54516920f859608aa906c01b00321234032820ea41718743248169165d48264188d6b233505a63cc81691881402e16f900aa11f004400a8013002e24f23d5c9b9129e18a468d85f71dba1eac3d68665028a20344048b51211e0a2c5b74a45a40e2b040178abb0f32482c3eb8ab30e8a2014431885f24122adc55f82b515722ac42cd8a44a41700bc55d920715821ffc4b9885f23ed00be3f3802ea413218c68d8ab6a40f1f9470a41118fce1cec38840a796de21cc0608111014d48160fc8e6ea4070c441878952a4031ec442751ab82fe46aa8ffc1890302176a8fec129074947ee0d491f9808a45328fbcab9056a2afa8fac36114f947ce19f88a89917154c64551f18762338a780cf010195087e10d821f03d947be43d88cea3db06a434751eb808a16da8f4cb3b1579479e02284c6a3cb107420d8fc0a3c726dc5ae51e188160bfc1a651df81d201e28eec80918e232328edcd390cd1476612c8756a13b42744d251d799b631c429351d5844a094a8e9c40b23a323dc4db88329143366466a46618bee33544d681bd17622eac4d288df1bbe26ac70d89af0ed61a5c365876d0d7a1f143e3847d037209f42a082a91d2a2d4446b88fb1ee621cc4d984d9023603042f483bb0cc222828cfc59b233d473e3c98ac09e430bfc79089aaa39b149c8e5cc711fad47263d19190a38f11a45ba51c585fe46da8e1c2ff1559) (ReplayFast.packedGroup 6 0x177c3ec8a590ca64d948178424a6cf2aac5978b2316522b5457382e10f220ec472f5365a6ca208c40e88610e8e07dc71c536583b60fdc38d936384c64cdc7c793618c3a1afc8af895517da20b4204c40915ed4cde99b8b2ca6bf2aac573837116593e3e5778afd16463e3c2ce933692b7006409985dd002a0b3438d841b107e210c32085df146229640d78551103a256c06b821102021d1497a495b83b61c6c0fb874718f6098c4ad8ad316424d6e3b1935a92b7407c131876525fa256c9ad935d95862a5c1b78a7e92b72bbc58e879112b54d6e17f8c34a6af4d5c9acc189030217729abc019002a01dc09982c50bbe1f840ec53558102020c2155353829e04ca9a3ccf916414d0617c8c649eef1d9469d8a971eee2b3299fc7e90e3207443f1405580aa020c04084790e364cfc35586d32682134429485331fda12dc25d87350e8610ac9a3868710b6108a9a8cb25154e2b8c595903b85c21e4481d50fda1fa1fc29a3d34717ba108a0aac105020e055406b5347803203bc1179349268e1f8417a830b0bb626640828b91269a2bcc9a7c35f15354d362a9926b16012e46598931d0fe2265c5f988f72696337c5c8857ca6971a7457853478032076412c827300c204cc2ed8551268d4d26595835f15514d1e598931d0fe2265c775934919be4d1c58a534995e24d1e34e87650eb94d169168aa0a68301540408083268210aa9a1cac70aa62b129a0d33f0da61aac02a808301020064324933b0bb204cc3f080610e6a1d0c13992faa67f01540418081003a006424683f100c604cc99d842aa67b1aec4049307a60e2bba99dc6490bb94ce6041808108514cde58f8b2516562f3c6288d88a66b2cb45978fbb0fe22e546df532fa66a20aa7c7c263265e4cd48af8f8ea66b1e8c58e5333965a2cbc57b931b16354cc63f88b24a65f20ac4dc8e1b18661afc3f88b1ea65b1d0497d532b843637b2994c21b24114bfe5978b030c522c626bccd7915f9482e58a862915fd22ce5558351158105a63578bac80ab015439f8168871f2b84552836f151905a602a88b3061e00741fb84790e3612341f8806300ca141425b84bb094e1ce43a293170c3a18fc90587dd04c64bfc9908b7f19e2208c108838f03b2084c7508169264f37b458e416982d24c8e5708ced15493a865558ea115814c865978b0316422c643b186bb2633314469452ff84c6187499142638d2e098a905c63f0c3a0fdc2ef839b07224c640ed821119e24bfc5908b271552086c90552ff8eca4bfc0e9882d1372386c6b386c326414c6630e830f0106006498c869310464c9c06a901f06724c8c55f8b0316422bd454887630aa6031c5fb5327810602042148a3118d2035c082532596362bdc2cd8b04a6471d941fb92ff03a620b44dc8e1b1ace1aec990cb1d1c162a8a98fc2b515714c6618792fb845e0762973cc5d03a74c7c582405583a61aac459830f07ee11e438d92e70c7e4b7c39a80550aa24c2a973c1d30d5622cc1fb84790e364bec25b84a7096a1cd498b93190aa24b9c02acb3126422cbc5958b03163201543f8532196624bf498e87f1132e26545f98bed263e20ac61f8b9ca63f2c6c6a58af6a63b2bcc66f8b16a63717dc6ed5319861e4c2a98bc6170a794c560ec8743045d4b9e343868908824b9a7a0cf41157d4c4e5808629162d4c4615a8ae0a61f2fb462e8dbe9f772c6c7dd8b2ca61b327c41647ab9376377c3c987c68dff25545c28bed133a1fc46f28b2c83a722cc00e8479091a0fc403284a703a61f742a887d90dfe18742e9863f0a761eac96fc823103a0f4c43547aba6062cc4980808107ee1c6c96f92ff19b21eac2fb8dbf25d72c4c15a8b14a5bf0c3c1fb871b0e7a1c640e783a525be0f3497f85790bee3c1a37fc47911660fc400e848d00ca12dc0e985510fba1414187871b25f61774975839b07221e3c30b873d0dfa07640ed82110dfe1a1c344844110cd1bfe59886ff26132cac982cd3d16411bfe59883f725fa4c144aa86ff17da2bdc68d8aeca60b1d949828dbf0d8635e63148b128dff25745fd8d7883a717642ef863f07360e4437f88230c3a4c0c187871b03a6073498541d38c3a4c04598830f2612074c985c7eb0fc54c263b2830f07ee076434992ff0f56488c35d8885260f17dc58947ab970a386c4ce89ad0fe227e451b8a6f164a2cb458087ab162d1bfe30e830f07ee1c6c39e86ff03b608446789303260b2cc4980876525fe35e43e785531602349c57e4d799af215f237fc6af061e076437f87e2a6072cbc595902516414c065778af7204a2bca97fc92b12622fb45c2882d1b7d488e5808cf915f922ce32492fb11661cfc00e864925f622cc3f283f125d612dc41e87fea03f407c9118a830b462bb2911c59b0b3e2a2280fcafb15d216a4542495ba44633642fb895b16262b74723901f128d488e5708a6b146627d458a922316394bf657d8cdf15d14bee97684dd24b54bb62ee8391104522ce97686d30d5619241878083116630f43a1822f03b20e6c2ee85db0a6a4322459c6d30d56192420c830f010621b441c87e30aa212dc25a87350e86122c344822f03b20e3c136806702aa0ce44598ecb164a2a9c977c2f7215d1c0638081d8a5db1924976839107e21772976c6490832020438d92ed187a1d1c25d84b5096e1a1c977801d0032123403181af01ae)) (q (ReplayFast.packedGroup 6 0x1b4c24583df06764d4c2ef5145959e451454b53db966218fc00b8013254616744c753d98f72025a5f3cbe716d94f4e7f28ac0a7774efc37f805508364bb436986c708f24f4c9dd87db0fca210c41c85d90bb626042949353096e1d0c343872d26394f5e58a93b715414f561ef8338a7a715443f085650ace4ebc9b1898b007600f449e898f05fe4f4c3998741149242bc7d853d3a54611e438d8faf0b3a4f4c320931b16cd4f4e36984790e3617749a9813302a2053419c84b7096a1cd4080868917214eee976847927761f8c32488450c820bd400b80131e1a025c5b392a3128a263c2cd85f70aa61a749e8d03511094efe9df8424a79f0a9403353cd958e1ed455953bf8dfe1cfc9df53cb8aa215942b3898b131e262400f859b19bd4efe9df88430dfe1b1c97686490c82260441f881d00aa11e438d8b3127961f8c2ef80b7278e108a4b1d343158e258c53f53cb8aa215942b393c99316263c4c4931b130535c617c8d70a78f121c03d53c595e62b445808b25157a0be42a993c38d3a4f0678c8bcea77f01549df85650ace4e8403c8422a77f176c2ec818113024ef60418422a7771f8c2ed85d9016e4d8a9bbc20106654d8e4c0846b00f94cd65668ac715a22b2c3149024a5eb2afc1a98a90a5db02049bb4d13933a26b43f8852715c5333e9da91e88dff0fc49ac8ccf25ea1bfc976881d107e344c42f84289a27333c1f886ff25da207441f861d25ea015423c871b2602344c1e988229a274bb440e883f0c3a4d64435863f27762e5237fd2f5199e01541fb8d130dfe4d8c99a4d538e761f9c6a953638c3a11e438d9362a66b0fc45c485d90aca02164c58979010a250237fcd1307e24d641fb84790e364cd45c485d90aca4ebc4c7898312824a8c67c859d0dfd4cd630e9335255e4eee00b80131f5e40944a053b986e23ec2689c3f126b211e438d93b3002e004c786898f12821dac9518d1312aa2e145de899d24763ebc39c87451f6229249dbc21b16d94bd666783f100aa0fdc20a841f2742177c2ec839110464bd29dacb3b069e2b8a9cfc9b910594bd623c871b25ea1ce49cf52f58c3a4c049bc8f31105a26e470d8c33244648ec7e54f238fe61f8a667c3f126b201547918ccf08560fc49ac93b313924bd42ee4ccf87e24d6438d842b07e24ecc23c89c9199d4ece32493b18bb24ebe2b2856700f9333e99d85df0bba005c0098f0d0aa219044c7801f16ce25042cd85f7199e36224e4c0170026272424653a996421a5c99053358c3a18fc99a8b31105a26e44db8c3318121fc45798b1f1656489458b4f239e464ea49d58caea75b10e434853ab8876208a9d4c3f100aa4e842ec8f2325ea1092798cb95105a26e470d8c33244648ec7988b1e972b2c14596939d172a48ea9cecb2319f22cb297ac83f10393c8e1f880552742177c2ec861d07ee11e438d92f527523c8c9b1c73927393dde2a98dd49e4712ec30e82bf05920fdc23c871b1e461d1c9cc93629e4701fc39e847926061d949a982c9059a129c1fb871b1e461c643ed89a91f1e20b44dc89b71c3630247638f7715794d4e05593529e4712d41f883f708f21c6c34987df0d5a01ec055904b1dde20b44dc8e1b0d763c8a9d4c3f12742177c2ec842525eb12dc16482cd083620fc32088430ffe4bd29d3c2ff274b154c85753a38d7630d45c29343135a149a97ac4790e362cc497a8263263a1fc44cb8c3718124e6c3b2933ca63b2cc45798b2b1602154c98e52f5a5ba01fc25d84b7094e1c6c38c873d0fbe1ab48b3807b00c601949c780ab035e082c080833925e94e862b2856700f54e7e30e939d8e8a4e0a9cdcf3116414e660ed824ca72f2bd46c38b18a72b0d5455c539395ea48ec5814dbf9b7e2cba7bdcabf1ef62b929c8d28315dd4e3e031806507e54e3656f83bd15714e2e5918ac115ce36fc5a68b5aa6ef06240c09376a7130b8456f53878eca1d8c5904f8f965a256e1aa8ac080ab01544ad8f8f0d561b4c9ba8015025e06249bbc9810bb94dd618782c9264709bc0ec5199883e108400a4f8f92b60c3c02a801d07ee11e438d848d07e2018c0328505096e12ec2538f8f0312005403b826f082a107c99193750e8a4e14678937723314e1630e938384c64dac9b8882d270326e470d8f30a6eb062400a841f082a00649ba8cf101ae03bc082937fa4f24df6571937b86b22a3a9bcd36116594dde3ee88230722177a9bac61d07ee1c6c99b930126c220b44dc8e1b18664dce91d9222a6c30d6c573532384de1874187871b0e721abc39e930103b2076c991882d1372386c619922324762c7c5538ced15c54c8e5918b2d0d2e4d827c7c30f07ee1c6c97685dd0bb204bc1cd87dd0fb2005403b82cd082a107c0ec8a5903b63e3c3a2936b04c64c8c9b8caa3163a4dbe5e78d6b1c154c8e35f895517da2f3c991536d99da2b829b5caab165e2ca46df821b12aa2ef45b6535795ae2bbc57891c915353e3e131871b266e3e3c8af8b3110ce1a1a7e9caab06e22b9a4adc01d0032256c3ee86c7091a0fc40318fd30bb1256e02a895b0da61d0c39f898126ad4da6416882b0f32482a9b2cad106da29fa9abd35726ca062400a8077058a07641858f3ea6cb1774091801500ee0b140ec87e10bb1256e02a84b5094e12ec25b801d08f212341f8935900c64d5c0328019002a04cc16685dd12b6) (ReplayFast.packedGroup 6 0x5ac7cb860900ce21041cd8263265e4fcc5938b2f136e2f3a1cdc71b108215942f0839907220e6c39e8fd3082a005c29e86f90fc53f4e64983f726f210a415f82a503b63f4a649cb1f0d2e324a7e9d3870f263f4c41589b91c3630cc3619390908315942f08399083e005c29e88410fc5512661b944792fa1f1aa22d38727ea488c35d8d5482d705aca21c41f0c92005a6e0cb231b822cbaa02c189280950f6187820ca7df0c249f7439780aa075438d8b750da61cd43a18397287a51061fb8ec726df2cb4553936f164950f62859142872f01545ba87430e6a12ec36986c7096e075438d850b072e181ca1e543fa7f2263aa1ec41922864fde9a48ce99d8e2d265538b2515c62af43b2879121a90e5e20f841905e210845ba85e308f22cc41cb85510ace17340778b4919d205545bb93f707b60a94136898296931f84598850b0bc611e48a09429074a019c1368b4913050e5e20f841905e211e46748b7707b60a947ce839710721f8a674c5e326922cc4674931ca79b4fe49e68b04a877346c563543995a236e455e484386660cec18680d483ab210c24381d49967217c659543795562b041b48a92a86b008c56a542d96362bdc5608ae718ce2a4a9ddc60900cd07560ea805510861b4c363871b1fda1cd43a1942d0e363cfc2e383f726160c2c18693baa8672bd42a98b02a85b178c23c8641107e50cc9b2800d16623b2ca1654338c8250c6598931d0fe2265c5f98c091b262bd458c8e37160550be324830b061a4d2498dc07b26350756421848703a950b65798ad116022c9455e8553110a1a7417c9034a85305740af8338a84f2b1c0708a7ea8470f7c88c4eef859a211a0eac8430da61b1c02a871b096e3fb425d84b50e6a1d0c0ea8eee9bb72b149a18ddaa8073b2c5538ae306c62af2777c50b07ee1094a118eef07be0ccc0569402a847508c777d3dd1ddd508e1fb8337283e500e18593baa5f32b1457b87b5156136062d5859d150907562858fed0bc611e40ea8b770c0e1834598936525f202f4a018b4915e62a9c59285811b024edaa01d40508464d4c0419402a5f32cc423c92f90aa250945a4c5511692376c4ce8af115362e3c9db536590aa32ca97cd40516620fdc0d7842301060b1415f8981054a17841d4907f021646ac7a9810105ee4d941c388e125f14fde6ed8a8306e62b5a0eacfed0bc611e4a11860903aa02f4a1385510fc2159c06a91ed27ee4d24a148ad128570ec457151ed90b647b2a14d3f707522cfaa13d40526a617844c085350106108c42d868f108e06a421c87db066603629fbd42715ea2c0c9fb8b2aa84f20344d58ceb0afe2bcc54d837115ad075628594230c12019c0ea85510fc21cb4a12cad1154e2c941f7c2ff215d0756a0283ef0846216c34781a9087a10e419d82a504ee075439692f7a5ee2af21f7d40501060b1415f841b13020a942f083ef026602dc19b54238a1611e430d931d02ba054c0af8ec706721f84185830d28434d8c2f0541f861a0cdaa0ec3b707622abaa0dc6950d9550665668c1915bd505e1ef8334a82b0f7c19d541395ca50461ab8aa8a81f4e1c40489ab1c361aeca06cadf28170d5c5514a0d9e1a38bc00b801500262504506876b194a32f2a04c6930e32098aa03d38719264fcc4cb87f1166e1aec5c289ad10122c642d08b02a7e74e1c9f9540581020604a01c9810bc15006100824c99272c7c3658b2a9087015428583f116ea459c00d856527e2324c2f08843031210ac0c4860727fb020c32948438aca007400d883f1086207c6f9d07f1be535565778d55163d4fd64ae8b8517f626743f88af3110a2c02649c0550a1612ec25b8b7507e211e49fa94010c3a178c1fb871b02d61d1439c936b04c64ff49cd8c93164d4db6552936d163905ae30e93030c3a178c1fb871b270e4c04404816b1729500602a83f116ea006c9f893ff8aca17829fed38707ee4cbe131932ea7f72bd45818b2b27f3154c9fbc59d1bb54cbe40489ab134a386c5f68dbf0d764cba9fac01b27e215942f08189107e210c3248641002e186c20d80ef02ba056408087ff24f24c729f9cc37181220249cd53f182a6060409953efa2820ce25f7c61d17dd4c6e0098faf002e263c320801f27b64c6c5b353ed830201e42b385daa75b218c9d653ab963e2cb459582b516491bfe1b08a8a80ab1bfc9d5805527d7208c1ed83dd279f122c03340558dfe1cfc02a53bb92f224fc9b78944a5db35ac5e7405580aa1bfc36993ab279e4bb41fb871b27764fac30e93e5090e2fbe4c18979131e007c4168bef24754fae5c493e70fb215949d7898312f2263c00f8041247626545f6882b179e1e3c9658a48a7d326e46198d86a7cf2e249b185d8a77710649dd53cf81060b1415f93a1130245842ef807b072204a424493cea7cb004c2999160a77f074c59751618ace45829ddd2ed08f2107c9dd86490c8238bc00b80131e1a4a8c5988b67131e4c6e2a9931aa777107c9768b8926c64ecc48e835b1f5d4eae9df93bb275620729f1cad116563f9455e53bb8dfe1cfc9dd53e1964e382c55453df95aa2bdc5558ac116522c1417c93a4a7bb4f749e98ab2a7bb0bdc3da9343159e42bc54b53d3955a2ac454a93a715754f1656a93d3165d4eee9dd86ff07ee4f7439a87431dde3b1c9e253dd80aa1bfc9df93bb25da10ac04189812742))))) (q (q (q (q (ReplayFast.packedGroup 6 0x512c344885b029a06ac8d5810484e71bdc02a8a0d1662159c3f087d90da61b1c23c871b04e61924253931d17221fc400a8997133a39bc52c8bf3171e1d0c9a4855125fa4f5c8708af1285f4edc54d53d585fe36b2139c5670fc21f6436986c7109e51b42ee813300c21cd43a1934d0f6e09cc97d93b2a66b4cd4562535b96da2c529a6c7e11cde4e8298dc1a302013cc610b8a6298cb2a9c1ab8ae297bb2bec2fb8ae8941b1bdc02a84790e364c7450687db28e61d0ca178ec69723192498d898a941b015437b8a0d08f24c74598871b0fe2265c60487350da61b1c25b84bb0e86122c9a48c6b07522f744c08c650106192411785db26a64b749ea91c31e62019c099801904ee0a94224810117224d0c9a69335876e2ac2798c98101060184093827303b24d8a5eed45f0e59283623c931d16621c6c3f8899718121cd44368c650bb2177c3248a0d0fb602dc42487b700f61d0c18593491ea61d949794a0d88f24c74598871b0fe2265c60486d317ba12dc25d8743141a4d22632c98128da19244264a0d8bb2177ca2f861d02164b7419c810514192f761d4874318d64d22506d1c316621fc44cb899511c231fc8ad896323523bec632934d1845272695681ec8def28345ba86f70ace12d41f8848d00c612dc798948100f21f843ec85510fba11e45ee881d1046154438d8b3110d60f8c4e4873d04c6470c7c7933521764c4a4e4c823103a21ac1f189c925f12f7603f806504e6020425d84b710460fc402a84790e36192c5ee85dd109e38e40bb87b70dfa0764197810924f24d6a9c4d38915454d6e5688b1f0d2e4d6a798ca0d0dee0fc45ba8567091a018c09985dd097612dc40e8f310cf621848a6937e9e63283437b83f116ea159c24680630266177430e84790e36520c98089c90e7a3cc2a41ca0d0dee0fc45ba8567091a018c09985dd0c3a12ec25b881d094e1f642a887dd08f21c6c3248bdd107606bc04b8263290a520c8a680d4a90b2b449ad8b1ea9072cc438d87f1132e265461b8c7f2446164406d810112c651a6131837c812f025c52c89c08def2dd437b808113023b529c2c0e51a7d02a6054803c98470fe456b46f7941a2dd423c871b270a187437b86410c7e26042ef945f2602308c798c263172a3cc42058ad1204a2b32611c48d00c6019439e8e010266006440e882310c226a41f646f7941a2dd49c2861d08f21c6c37b848d07e2018c2ef8c23266b4c041318b95266a3cc2611c133103a20dc61146f78dee28345ba93850c3a11e438d93010e7a272640e882310d62e541f194688def28345ba938500aa19244c085df094e1fa424689c900c6019439e912d0f6238041798a5904ea0b3c37b87e2a903190ca35547f8bee2c52975caef25d62bd2a3ecb5d159951ee3cc92e1974a2b3a7fec01325c137065918ffd1b814b867868a49002a4b84957547980263c34524801512821dc491e547796062bd455f8c1b152107560ea812d00f1514658f8b2b28362c929b9c7711a75283623c871b270e28342b38b75091a12d41f884a700c612dc9b9873d04c65154a35861d0c825142a35c5dd0d1205dc0995455a70e51aa9b9c5670fb21f7438d874728ee1874a3786410c8618fc9ec9301274229645ca878f105226e470d8c3326e65152a37d38728dd51de9c385dd026605dc344946ea8eb386c35d9394a8e7213ca3685d8a8e34e1c23c83f10bb21904a37cb31263a0e6c3f88997186e4d1c65e9306941b28345ba946e9b7f219c3468177035531466288dbea8df51bc24683f100c61cf42ec85df1bf61fac6115451a6022e543c988291372386c61992230d7648ec58f52eb856a2bc27e9c61d26024c0c65294511fa6361c975533588164cd2a37d38708f21c6c5ba83f10e7a1764131864128d72cc498e9407a80e1fc44cb8c3727361aec9834a0d941a51aaa36c535130151ae23c871b16ea12341f8806300ca17642ef945f1daa18746fd8e010032082c652872d28a932965968409194951a60119334a8cf190c31f8014941b1d1c3f484a708f21c6c5ba848d07e2018c03285d90bbe517c76a8641141a380498e87b114b2082c396546588022b0aa31cae728c32b6468d8adca8bf1764a2c85dea8bb4d4c19c51c385ee470aa2dc6291bd951660c19352a8af2cb41af8aaaa8ab2b4458f8b2b0ed62e946288cbc9a3f347c6c454538fe243f44cb8553186e2bf46c48b02a8a3265c4ca8c3717da510c6df882ca833102c5694dbf88165062698cb23165e34c46df544f86c22a4aa25c4b7096a1a1aa21cad31ece2c9aa0ccd89159932965968ca51b7d4e161f885d8a66f09d4167532f959a0ffc56f4fd395a2102c99b4a0d8c92192c50641d5802604ca0b5ccd528310156a25848703aa512c2b2940508da11ac0b580550a1611e43a287390e361594a2193850bc60fdc7e9932ea89b18fc29e532fa6d64e1c131932f27e625849f04fd396fe0f6c214881f1fa60e5c791538587ee2ddc0338129270a1782a21c56528861f942f083990fc5316e62d807ca89705ac39f8b7500a950f613189ab135a386c0de86bb1bfe2c721cbc309287905ae1cb848702d54e4631f80169fa70b1415f82a482d701542f184790e3605ac30388409f8b1c6c420cb3107374fd49118fc51aa905ae0ea83970aca501402a850b096a11b4234846b0bc60fdc23c871b270e) (ReplayFast.packedGroup 6 0x736662947f16ea02cc41183eb20fe13fc37b881d10be21744f984790e8a4514791945f039a4b328a2c7390e8a419438d855104c6535462e89b91ace22a417f9144a9af4cbc9b854d5a99e534e550835715b953460118acd152e2ab456187932581533e3148afd153a33b456c4a3d810628f2a66c07b00fa01e47fe5481964e2c8455491c915c94a4e3ed9293053e0cd2825c2b51599331666280b328fe1ce43a289f308f21c6c9ee936a998b02cca3f87390e8a27cc38d904b08f251249c3826321a61e4c6b98809295e4c1c35d8cc512a951ae20593709ae726ac4d28d671ae551265918b2f16522bdc58d86950bee1b2a825c0b328fe1ce43a284b7091a018c1f884b516ea27cc02a94490e8a12dc431902f28961f643ed945f0bbe412c00c8dfaa8932dd41f8848d00ca018c9c782f32892082c0e581c900325204a3586170c7e0b3c7fe54cb86ae2b9aa64cdab1b25531e54a94c386ba29f2a5fccf71529512637b833293e702cca24873913e551260598851103a207c5ba8b77053e1b1c7f651b5a36a2ab2a07caa506ae2b820e6c1cd135138563c88e4693e7015405987e508f21c6ca3f8b75091a0fc425b87451c2a161ca2489f31f273e4c5778af528362bc27c9cf93281e2c845938aa916062afc34a81e9183b154c60e540fa90626ac6758e3715fa506c57f49f3a8924e3c03186f7297e161c3f287e30aa2159c4f981db04c64fcc4b093d7281e2c845818af5183b166c60e54498b0e5124a6194c595362b5c1b18ab0a9873e4c2fb8f7aa9830d8c55f4f9395423e4c55b5449a71e018c37b9449297f1f74a2f8334a893161ca5787e50fc6159c4f981db04c651245778af515ae1afc1d88b4d18d5512613193871dfa52fc2fb8aa915ca4e6c1708791289152fe58c8b1315422b745ce83b105c2397aa3fc73f0165472e77e8af09ecf2f745814efda8fe2c9a4f9c0650fca0ccc9c788590ffe212419b8e3501f642b422946f78fc2177c76a8e008b0f1f9442b89f281671c6c37b86d30166161c39a874323963bf4a5a8b2c9dfb181c7b38efca9730d7c54b4f678c0e142c2f18479001a21ac59894bd282a02f47b351cb8dee02cc2c387430c0e1b4c23c871b26ca2cc48e58c64a6a32fcc44251cba6ca2ddc2f193cd29763b2c1f4833b017a265c5f985811bb70d5c54d45878dee1cd42c34d81a39630622c3cddb0166178c37b8d81164a2cb43cc8ad108f21c6c3a18af3154e086c5ae89b919d635dc6b391e10dde2c042a985870af136066ed80b30dee12dc28585e30da611e438d84bb0e863602949c7db066d3606a5c9351297a4a4c9e683df282a02f47b38d81019e0ccc1858b31035201e48a64f678fe2265c4ca8bf317da160457b8f6715e14a4e94994baa97b2b149fc8ac6a9770dc49df53cd95ae4fe456c5351a79a4be26edc0b30dee4d446ed5483901a50745568cd3158550e6a0e94831559376e28585e30da611e438d861b1662376c5958af3162e2c0471b8ceb135650e4a14830b296f0c344c14ddb82be05742f18ddb0fe252e44cb8bf3181236e419d9486a6a302cc25b86f708f21c6c25a8743296e2bcc5808553165619042f1935123da522c66c54b78bc652daa5ccaf527f22c0aa5bd3491b2626ac619944386be4efe54e923b15353bf60118efc81671bdc05993bf1045500e7eb8f8510514efe3a1848b20fe2ff4a0150d3a7c235aca214bef962a2b2c87a8adc84e720b43d194ac8167434c13986f70e361cd43a19457296a122c3698bef27ba0f7c9df80ef01660ccaa5acad108164dba9dfc7350e86515c3c9871b296a2cd49df54b5897612dc65694570f261c6ca4593bf8fe226744ca8b8f1ae72fb45ae914497df1cd43a184bb096e1b4c23c871b10ce4efc632944b26be4f747428bef020a0cdc18680ee97df4d7c30e8d73136e30249a48c651d0a4f740678bef285737f459f52e38eca31ac6c987930f8e1f140a484f325c54d469a88ad128562caaa59d20b25c152c63ec8ed4a95f2b4c56585f7158952b656783ff15c1434e13990d30ded518e0c39462a9574c4c59654a995aa2cbc6368ae6a94f31b457150d38e86434aa31c17f0bb93e567ca8af6a1a702044c084790e3612dc25a873528c6434c9998ed4a94b51ec4145333a6921544598931d0fe24ccc97e899d132a1e4c5c78bed2947346c9eb5463896a02044c084790e36219ca5093bfa77e4c72a1dd46319b650ec56554a18c8617740bb868ca93f0b9c1524befa5160c2c49e840b17dd4efe59893bea93b2b2ca4dc629158d5266560836715cd525e0a88e00a1a7190c86953bf8fe2265c5f993bf0fe2265c5f99495132a2fb49b4837107fe2a5aa4acad715ca2b748708ad8a923176c2ef8649130109ce37b827310464d94a48549395fe350c54654918e86122c83f9402a91f2a348578a7aa91b213ca3685dc850f1f2c14387c4a4c32a0c54d836f15ad306e5768afb156e306c54442738dee01549308272a91736045808af30b3e2a3a6c0cd8115d216945415489958e2f746dc548795662ac48708ab6a4c3192c03f8081130217643ec9260a9070ef45614eed86b62472506c1511dd909ce37b86d30d8e01541398641141a1f642b3884b109e216c9a694830bba14d43a1891d290b0d5c7d854838266053425b84b50d11283613986410bb64d4c25b84bb096a)) (q (ReplayFast.packedGroup 6 0x37b437594cf12c22fcc60d49d78ace275c4a94c0d8e0212dc3ec87ff0e3611e43809055174632949d485670e7253349c381cd091a01943a2821100c6035c25d84b7094e0fc425a87e1016601544348d03025e0e842ee83a90c3a30349b54d0384c6154474d83a9088e202c08489ab203e33ac45482f7290d32965d1856720aa1c0439c94cd0c2e123403281cd0e8a084403184a707e212d43f080b300aa5374a268e9b1ffa0fd41378863074e174ca254ba38e0241543a2848d00ca018c39c80b3039a015423c8d030b0e098c10885670fc21f643ee871b270e2e8c652885907ea35541cf83a10d7609642e98955109e25b43c78bb0a0ab1cfc3804ee7a5de2aaa74dc7e10fba0e8476685d3262e4c8a6e3c7651b8e31aa652c84b1dca192473787b6938309041674701839a02cc380882312930f4c66747018e02252425d84b7094e0fc425a8567039a02cc02a84790e361d1c4e094cd0c2e51bca6e944d1ffa1b0c1378223048e0b3a4e0c7d9091a01940318479194a270413187d91d361b0c041864910963b9c5958b1f263a2af442d8d1f077a2b8a773d3871dce2cc4a034ee790b60fd41778ecd04993a6e3f081db008e4fd41cf864107ea216c34349c18ace2852380c949091a019425383f1096a02cc0e6873d04223a6c41183d313824b7ca6e85670fb21f749b892670c7e1c024e0c48d00ca073439e821107e2159c3ec87dd0166015482a89531282270449f898d0f1e4b0274dc949091a01940e6873d042212dc25383f1096a02cc02a84791d36159c3f087d90aa21f749b88ee724ce511c5538b1f157a51b617b8dd4a88f1c6ca37863f0d121a1c43393c983523a129b8c07b00fa01e49ec4e9b9292073424680650e7a08441f885670aa202cc02a84790e363a6c82a8b311312263c66f898a929312dc4a44e9b8fc21f643208e9b10b6212a999c1f316e14bf67ff889ca5cb100457049498e6a2522925d2fd16051c0692587e10fba177429e83950e01492e3f087dd0dfa14ec0ec83950bb941563f087d90fba329482a8ecd24964c8a82ac7e10fb21f7482a83a703b2174c37e884ea4b73bac3ab4cc595c22f9e1de8c6a8d871f843ee86c2929302cc245925b0166015438d8743091625242b3855108f22cc49e4847926661f843ec8be70ba2174c1d09055074d2f9e3f087d91096355c436946d0bba04a403383cf2491252625d85670aa2073423c871b17ce260c4c78953007a007c2ce90fd018e05544a44be789161d0c3f086d30d8e073405980550e362f9c662863f0c86174c5cf8014998b12d43f080b300aa1a2434392e5088e069c6624be78fc21f64320884b109e216ca3685dd0252019c13681d9042633a45958af5164e2c0c2ce8be7168d40ee56f840126e133169248066839b02cc18481cd0a162dd48a086d30665073625b81cc8df303ec94a46c3802a088c99141cd816601540e6916119e211e438d8cc5091a12d425380650d861d1439c86f9174640ec1d483cd1c2b098c9c38d550d762e1461b89ad12fa34345548b271c2a2b9281dc309073e072c1994d5584c64e1c58e8b2115462b7c983879105c24fcca234ca5825e192ca464ba3931e25144a0898b1312007c34a87710b362e8c87046f9a2c233c4184858729ba53341318617289a3ff4137839f07520f3481d82f30f264db416782130dd652047f789608d8733142468065016601540e6916119e20c2423c8ca50e7a1be436188651aaa52c41e6839f04de0bb422654b18e36536434b94549dcf1abc040807f025e52c43dc83a7039e1c626aac983131e25044c58a5113111b0e6628ca5016633c437c873d091a019402a81cd061211e438d8b31263a4e1ca3887f10fba35544cb8ee718d230dc0ed86c28df33314652873d091a01940598cf1096a01540e6916106121c6ca6e94e30df20f341cf94e500f609c2a72c309079a0e7c0e58c688df31cf423c82f310ce4d7ca25863f0df224fc4a08ced13191be618486af002a08a413782cf074e1be42e987e2a9c71234032864128e21a1c42d8e9aa7eb355459886bf22be4fd45798b2b0bee2c5a6aacb3116422bf49838d54994b329466280b319e211e438d826328a953862e983a6a9bf2bfc54e91c915b1536e5788a9b23922b5aa6ccb1f15460dc456f4ca5816601540e694dd198a12ec246806519e2129c25a9161061211e438d874729b253340fb93870c2e51347fe94db04de088c3ee839f059e17641d482d1194a18743c98e572605537609786430bb9536e99182231ff9536667883090c82176434387d910b6213ca6c81f727424ecc3db54d984c64e1c3c787dd269a0cdc17780bd049a084ca2986bb12aa2e145de899d23364cc45928af10b3a2bfaa29cb1f15de2bf42ce9452998b1cfc6625055872a09bca46933b20a953565788efd19b14f2e9d08270a0772cbc5948aab20762b9a991d3230029499e3ec8097269a4f62773c71b0fd2344474d886d1dce212c93393cb0f5e415632580149d371fa48b0864120aa17744279201025e1e3c00a8fb11e1a247413882e10eca3a6c1cf4cc5816601540e691611989451663589ab1ace2db490c8b24998b1b4c1848743091645049f7839f1b421c5c13690ab1305073618484ff07e24504369839f1b424fbc098871704da4d8a059c0b328fe33145ba881d1046217c0e68e390919) (ReplayFast.packedGroup 6 0x1c6c2ef909f10c62832973c53b0f71385631f8643002d075e0eb808508d615942ef81291daa270402a92e721164c3c32480170e8a3852868c3090fc538562439387003611e438d84b70976121439c806704c6355470a826b0d760ea41cf8c3706120e5c4be92dd01ae0a94080915b05a24342892d2f31356386c6758cbd224a5252973c08508d615942ef81291daa270402a930f0c92216400b93030e8a0836973801d041a4c52987c1d7010a11ac2b28ed513824ff49875315890a499a987c61d002e14ec3a2846d08d2007423c871b1aa64c3c39f936aa61f11e438d8c5d137226dc70d8d6718124f84243938704c64cf2981c309079a4ba20ebc0850aca11ac76a863f002e01544e085870bbe04a40eb87450aca161c23684790e36121c30e909f0fce1f8c184930318ba4e2c5975303a70e26e44db8e1b181232f45908ab917ce2b7a84fd36b26da40ec745c2b52901075e30e84790e36218c973909f0e760ba474581d6a5d30e7c15d844ca13f4b9c00e909f06120f34634839f0526082a84fd2e70c3a0074106873925ce11e438d81d7090a0ea484f52e78da61224933d25f213f427c0334a0d941a37ea4e0c08508d615944e085d8a4cb1dac8e64eada19651724e0c08508d6159400d89c11d5a177c76a90cb1045495e5798fd38aa62c02756c0850aca1c6c7568fd2a1e71fa493250539a862a227e9c08508d615942ef89c1003637ec0a6945f1daa187402a84790e36121c8298867096e12d4348930121e61cf47e950f3a70e4d7c81190f30b4e2a841b88adca1e7408c3f88997132a30dc5f6882d197a4cba829c01b1bf60534865861d08f21c6c82984b709764c045ca92572045414e879863f20a6005a92bd2dd26363a12829c2e9089509ce139882893830214242808508d615942ef812920a62702811cb1f0ec6408a924c0db207d43560ca8d2aa0a7495c41149c1810a159438d89c11d5b121ca3849c1810a11ac2b285df02523b5482989c1090a1c6c23c848724ce005c02a806704d61cf49af90d5061245041cf49c193821c6c23c8129090e499c00b80551d5a451624280669d5b3ab4135909f072e0e7a86ac01d041a4352811cb1f204632f2756c2eb228a3ab4226514590ca113286ac61d1d8e2af45958af30eca1e4c1a78d9b15c617dc1e7909f27222c5a85cc3cf213f09aca4f5053810a11ac2b285df02523b5430e805508f21c6c829848503ae019c1d4909f06120e7c1359267002d427e9d58263270e51d44dc909b98ba3e3a829c487010930362008ae29733323456f49c1890a497a4a4c94f0cd11fce13589c105491c061ad835f1531025e17b8c34810b025c38080b3039a11e438d808507521fcc2ec85db27ce429c5cc84d113020e5439c83db053e020c4a493870e8a451479549498d8e4cb23f9c085012e1c0405981cd0c3a3dc42ef839312922dfc40e88510fe63c8c65286930e7211e438d874511661e4c81d93811051252605980850e023dc42ef83930252025c0e680550e7230343f28ca504c64e1c1d484790e361234032874507ea21647728f2b0f1e31ac4d58e1b1ace1aec4a48cf71545329636387e2981b025c04283a90e72187423c871b0e7e075e1318c0d0f2620a44dc89b71c363024635939a810b025c38080b3039a0154411808527ce429c1879248810b11e47b891611daa02142c3864903ae0c3c829801483af1c6c4a9898b1312075c4a08697213e1b2a0ebc76500f61c6c3998741128a1edc49f87911dca435484d40859ee23b5430e84790e3602141878ecd073e09bc0eb80150a6e14ec31f8fa30e7e4e1c1319321217220249838d8912aa25745f68bfb25cd02167b891610c3a02148b089790e361ccc3a08ca4a0ab2c6c9a28dec994b2514995893e981b2c8c68f8b2e92932c9c6c48b1c812f415404b80b3181a1c040e680550e3632947b88ed525d2208c059870100aa073482a8c0d012e32947b8871b1daa2524974c61d061e11e498190b918d60ea41cf826f002a499e31f946ea17326ac4d28e1b261d329618790a704da0e7c1e78cce812f02cc3809491025e30341879055012e073402a871b0e8e3294324801504de51c485c8ccea3d32cac68f8b1e994b0c3c23c85d928e6429c26887d704da07d45d1839f04260ea41ed83cf270e47a465292e9228b50f4635505581661c043638c0d061e1f8c04b90550fd5429e2ec85db09fe04a4033505581661c043638c0d061e1f8c369809700aa11e438d9491025e41542ec86490c8220dc9918015103a3b3411183a916624c749a487f11fde265a82ad49102521b1c18786d309fe2604033808304da4c52652d14516553036059870127ce3dc48b08983039a429a3d5c12f074d1bf63d58c5c812f1cd438080b3039a11e438d848d07e2129c032873d22c2177c76a85d90422187404b86fd181a275e18789d6981b18fc96f946e93af1abc991822900291bf64c18941204a25e204bc71b0fd2192404b87df13ad025e50a86af26461bf404b4ba384da07625c8c7db061e4dc24ebcd1107260c3c4118b908e0341542468065039a1c043a28211097612dc03183f10e72159c3f087dd016611e438d8ba3181a2dfc40e885d13ae499ca3181551949499e06b81af02123296459903b0f260e3c1318ca504264d140ec94cf04b220a474dc9b71a073bac5d84ca5a03e))) (q (q (ReplayFast.packedGroup 6 0x415635586a921552d2638d944100aa2d2409786dd1346083418783a69693415438d80551692082418781b513461e4c1bb839f07523b1c5378b25154e2cac63587650d3a26ac4d28e571b8e359c5f682dd05ae09a40598c5d1056235c53250ad9be63e4a5a4c9a30c2e019414c829f03fa3b1c5958b491f8a075c1cf81310fc2260c5ab909f845a0b3c00b4b5796ae01f282ac0550db940961e78ecd17453f161fb936e9f5f1a1c22386889f271a3425e868a841b268c10682089e47004c7d74e238fc20e9a6fdd11b0c3537ce30293ba9ae7138403e4c1d89c2005a5ccc06523612dce2f08501228228566d083a5058a09c2420c87711b112d691a87e30dba15940ff898285e32b8c1a78abc84ef0a7c1fa420d853e0e8a059ca7116490156006873900a902162b28017025e178202ac0850166181c2f184790e36015442041019af22e62059c055010a178c23c871b27f6324c9c388091356386c6199223197a48ec57740558e6a00360598055041a12d45b9820d096a2e5c05980850a16040424685650e8a0fc42f086070c1a2ddc00e801b22ce178c23c871b142a04cc03f82f104ee3144006907f1e460a9417a81db1a62098c35f8955177a261c9eb8c1d1f2934c6a6b8b22942b02cc042850b020212342b284b5041a181c5cb874507e217843068b77097612dc8b385e308f21c6c1ed812f103e098c0d792dd1e46041c17a8309203e22cc9ab903b142a537a3f9caf127f22bfa25ac101010a083430385e308f23f12106c0850a1604042468565016601543f9820d0b0e3e5a106c20d010a142c08087f30e8a12342b2801b096e12d41f880b30bc611e438d8f970bc2182409981770d1e218c69890d30f2635cc0b5420d810a142c08087f30e8a12342b284b507e2129c05985e300aa11e438d8f970bc2182409780670c2e14f400b826b1be6218c981820c9be7185c9c382631a624fcc3c9936d12c225f43758213059e0b443e347f382020214285848d0aca006c25d84b7096a0fc405985e308f21c6c7cb85e10c121fcc6f991ab026605dc347885b27f65144a5e93cd183226ac61987f1020e522a6f9c0850a160404246856501663e5c3f98609096e12d42f184790e361d1c6f991ed29160e6a6f9d38704c6019c9fd8ccf2282080419d80bd1c46514a3f9c0850a160404246856501663e5c30483f10bc2006c25d84b7096a178c23c87f3235604cc0bb868f0e36098ca228867195a522a3f9c0850a1604041f8848d0aca02cc7cb860900ce178409784b5094e01549d587470c2e14f400b82e50fe60f5492f8b3a82030404243947e99d3102c8354b7d95aa2b3c67a8ac2839b2a7457f821b1889040639f8055010a07345bb85cb016625742e781008b971f842e690668203172c24381cd016601542f0813102021f6c187884f00fa1b1e03d87b6820312d4253808516ee0f6c36380b30a16178c02a8b7d073e14f41358100839b172c042850b00aa11e438d84870e8607342f18ce92862497c30480671412216c1cf8291089933a667493fa8b971cfc2e54d5595da4e945504ca595823e5477346d386120cca2e5c6d30166021428585e300aa32945bb860d0c0e0f6c7ce886b24ce129c25a86170b96040624384790e362ee40804ca5816602142858055194a019c094815f07421f84187831128413296059808500aa129c25a8617194a172e29e85cb0b9e2572652c055010a121c0e6874300c21b4c059850b0bc611e438d8bb927f633a49338101994a04bc0808078994b3ebc00a943f2545288610d8a9a93e70a6c167495d8bc20404833831126c5171e9c08c5c83af497c1d140b383ae02142e3850b01661f944ae8b7710a2207c1ed89f3003600742368df2942b22142a9903493832a6c5778ad725822ac24aec0b300aa075c2c380850b92142c2f184790e36186c030815d02b2057c4ae87450e72427c4e08a211f2527066aa938704c61aec5c289ad07420c2466a8f2a8167075c04285c90b8e187428585e300aa11e438d89c116ee183430380b3147a006c00e846d12ba12dc25d87450e72285413b8b9721160bc4628800d20fe3c8c152832d03b604241c7905520ca307613194d726ae3074a6f4c51a9a250d25cbc85f195d285630e871b20ce2edc5bf82f501ae28c4082838f116640ec9ab8fcf29bd02ce04285c900aa02ca4e0c95d03ae021430e85e308f21c6c39c8d3104c631749f989b692bb1cfc0eb40b381660404833831114690e4e324864b21e6005a0ebc0850726181c59885e308f21c6c0eb839a88d70f6c5cb4393810a178c23c871b2862187404285e308f21c6c32081d72602324c69893f9204a2bf20ebc487010a015405981cd0a16172414a85c7091a3294188830f14290406187826d074d0216042801b0aca11ac23689c103ae04042ec41d7904620742ef8ed51e460e4c8654101810a11ac4e08565003a006c02a84790e36075c628858729221924325945f1bf6432c00b8061029a09d424384b709761d1439c820b213e0bcc13193871aaa1aec61b897d12ba2fec96e822d0202407c167878f292a42b419c82f52746391c55450ada03e098c9c38d550d7625745fd8f53224a51da84fc7e510b21144856884898a3075c30e80851382015423c871b213e121c3a2873928924e0c8698c5118b9427e2358565003611e424387450e72) (ReplayFast.packedGroup 6 0x6a40228109098e034c29f854d0f96019c1689400a9af075c9d5928124320ad4a5e54d1963a2c9ca67caf1162a3bf42d3892ca1eb2b9487a8ad2a97b0d6c57254b594fe2a0460c8a90a96318142a68686a9470ad457a549f856a2c0aa4ac695186e4e2c3008cf3291a36229e8caf7160a3e549e852d19ec24b445b55491851218041e3548d88fa15bc47b8307060a2daa5d1c30f1745521e16283a0a8ff0be44c3547589a217726a4c5d91a921772a38c0bd1a6d5176135839e8ceb19d40d49274a8af25b44aa4b67802e2d9aa29d25f082a1142a28c33b0462512e00c80d4a8930c443f1544795960be455b5445811e022c336477d8efa349c144880aa8832ab47eb8aae868b1dbc5a68344a87f17ec3bd8808a87b0804369500f8efa403aa1ac5510bb550860d48454a80f2b3c60c8ae0a7fb263c2fb8988a3fb0c248fe8066a7f741fc41040b3891e02ca88dc31122354fde5dd84809f63004c7d853f58a2e1ba29f9d07f10454f6e7988a570b4e298a3f9caf108fe17fc3f953cd8c0a1a1a10cc2190f5a466a9ddc4fb0d7542b603381a721594ee63b086bca7531814288517d807200dc3764d83878a45f2006c71b08f2360c0064a4d852629329c8c63d0b3a2d445b78601138a20329c5c47f0ef61aea9c1c51f21994e068ca87e1206d465661b8c0923291626291858908c2125a9b7c50d00194db60bb936b829a06aa81bceeb181233548928baa9fdf26dc81b8fee83af075c3a1945696fb1d0c553456b95ae48ec56c41d783ae1c6c2b58743296915ae3a1928f0ad63aec5be8c150da20fac869d0d31d092df65be882307c61c025bec60b16ee41fc1038be30db908265ae8b7c83af15ac104877f0da2450c0eb535f8102190c23a41d78e8615ac1048c1502521e4c3bf87610e363b1c0eb533d837a26ea0ebcb250d3a2a9c9b793b707ee30344b081d71dd64762996c27319b62fbc3148ad88ad71d0c2b59456a55318042ff8cf28d8b0ec4954456b8e8615ac38d86c529694c86578923b15fd15ae362871b0e8615aa869c0d30675234e34f86e88ad7434ca5c88d30fe23dbc4db8c090eca202417f835f154a2a6c2b58efaa6371464291897f1ace29c2947c7431d8d375e93d8dd7128942ae1db82f907093aee367800c9b7f0edc6644867905a20a43cc92e48d8b36fc10486d10d9e1b1438d874318d2219c606936e90cf0c243b0928f0f12018c281850f0a124d24a2b88670c3a31744db8ebb167d219ea2b87930bba219c59887f1133a26548558b8f17da528c7b3528f861246c6032928e9b7f082436786c50e3636fc3a191b0a62b0f3c987c297073d46c630b9457288246c43c485030a1e4c3c2ec861d18ba26e46b38ec7164a4edc553530f8aa23b1c5928aa725de2af28d8c065079e0a7414b8b49073e075c3f0830f025e2d5c1168ec7059e3c8a8aec4d11dd61d526dfc7430e364fda433c8670d0e16c46df50ab932e26746048b8f10124f82606cc0d16593f1609483f49ae735cc9d949ff802a09c225ac39909c21782106c3db16ed082625a871b04121f7c10692350e8604c47e2860719e227fa7e2d2df16ee3f1483349ff957a27fc553420d8e86082436484b5041a4b7c5bb83db1f3a21ac6348ec6841b181c40e8cf1215508263a18209096a015436e887f0c2e268c8ae92df16ee0a7c0fe8f9d169221ac1068982a2bb2a9c43f8abd13ff181c40e886113fd08263a184b500aa1b7443f820903fa2ddc40e92df2157218476542098dba21fc4d1861704120a7c4118f9d1692181c43590ab041b268c104829f169215945ab820d082e105400b509f861e0e9c167812f00292d26188915c90ff33c41038b76841b082414c89a3041a04bc84f44b58e3612d45968b2f10fe1aa435589791692265c63ac4090fe12d26594869d0eca30247758d931c1a178c268916090ff2cb443f8ac100aa1b74102945690ff0dac3a18aaa896b1c6c2dc8793169212d4349887f0c3a31744dc89b71376359c7758ddf18ea27e451b8b25165648d40598ded0eca02643aa87570f8a1454274845f09b206fc77c4c758d9231a43a1870090ff1f74184879310fe2cac91a876522362e241fb85e316e731d4415487f8d921aac35487dd18d2450c032931700fa01e403d898d0e864ee225acb490f260ddc02a871b0b721b7410284b50c3a31744dc89b71376359c6198eeb1bbe2dcc5928aa7165602cc10a87650d3a1bf43aa87570f8a26cc28a84e908be21fa5b9c0550dba07fc38d8b730aca159c9d0807927b61fc25b9c309261512d65a480550dba07fc10383090e364c3c595876516e61f642b384b496e72cac98b898323624c5c4c183090bc62dcc2e7880908ee26ac2478d6701654c3e0ff82070f261c6c98783f7105626e461993150aca159c4c7923b003d4c5698b93150fe14c5e184813116e62e2298ac599262a176c2ec812900ce137c27e80410076131a98acdf316614c3e0ff8205261e15942b390aaa61f08140ff83092236081c98785db0bb204a403384df21554c3e38d85e31be6130c4cb899518122fb462e8d9325fd2d263a18b48a60344943aa52678aca46c62ed85d90252137c03351258bc6415626885d896931e4c38d944116921a4c3ef905502620e9c1d0825907523b1c6e38b2aa0ab415491a511b82622e2483383a10bc237cc0af85010c35)) (q (ReplayFast.packedGroup 6 0x843e045a5956e2ac46c3899517da37d21b3c79324b216941b38121004300841b682af9b0e2a22010c997133a265461b8bf31dd6377c5c78bed17c2406c8be899118820db454485a70ec633e45d88c29179e3e7c76f847d055e00821b3c36d06cd16b62d685ab15d90d9e1b38a808b4b2adc55882091b0e34f440f899703b621ac77582eb0b49399e1b68a8c9beb2d745564209956e16b453e400d8122075c3a3871b008a00345e58209164a52ac3664d2396ee2054175844c8d9b1d8c62e8ded0dfa26e410982d11c361b341264cfd9e6a3d12104c0b304125392437c997132a3bac5f68ca918ba134443745a59cda0a92104c1d70e8e011438d8cfd0ec216942cc84b70fe226746ef8b8f1fc2082267ec1d70e8e011438d80550b4a16643f8899d1bbe2e3c62082130ec608222d2c1d70e8e02440068bcb008a1c6c59885a50fe1312e1aa8ab684131e647338208979701143038861035216c47c986432299003605981d70e362f2c51b8a6f164a2af4571876318962c5c006859915e64c4c580902318ba154c4dc89bd17aa386c4a882fd173631d60ca851a801b2f2c3b18b250f26075c3a380450019312e5e58763164a1e4c0eb8747008a16c4006c00d181a2f3a006c71b001916963b185a4801b26e44dd8e1b1ace377c0064bef853e0a6c1264b378c524522104c695166e08225e5c0b31675294652883670ad52946558923b156516963cc871b132e267461b8ddf171e00363e2853f0e361a543cc800d1795082634a87991736255461b8bbd12fa1ba473b87c4816702440eb87470e3608245928799016629441f1834b0b49294610480b326f9210e48988ce8167082459287990122075c3a3871b008a02cc1f1877d0b4b090c4118e43108631a41998ad10dee16947b748438ec22c9434a81db0d7a25545f694ab18b902ce0eb8747008a082459287990d2a024438d8ae30ec6210c05983d915a2336c4dc89bb1c36359c6ef8cfc81671d8c0228b250d2a2084411886b1c8616c45798b010aa602cc1998c0d05ea4f02059cb250d2a076c10086bd00ce25542a6850d177a02cc263484383ae1d1c0488b250c162ddc3038af320fe08049898b010666154c17a8bd4841302440eb87470e3608241f1824304c61e4c528834b10461d847218a1110861fc46348333132e457437b4b378b32349a528c26307c6090c022877d1046390c4218c6906660cec18686f70616249c7f183f10a0611bc3c384c705d6500407d82310592112a421c76103b62cc4693477d87c62ddc10082eb28020ccc185823105920b0c226881505490d2e1f18b770c1a0804421424390c234ba104c09103ae1d1c38d824310d61e4c104882107b22cc43f8899517da09cc996949b17dd08263058b77166208043f89143132a2fb410442438122181c0eb87470e36090ca4587f1132a2fb43c9834b07b20822369d05519510d2e3c982630fe226545f688230ec2349c0ed86d30411090e38d85b1008a090c131877d20fe4dbc83f854d07b2090c02285b10c0e131c3f985110ec2205c1a594b11c5a159437b945f066d1fce26e84df09451df630388230ec21df4100927d06951df63c9833306121bdc10485a589a2148e4db8eeb19510d2e0ed82010d7a019c4aa8b850a9a2ef44ce84c71eca4c82121c5b101a6069449a40918122075c1218b1b16462cbc9d58a5115ed090e0eb93ab0122090c38d8c748487195c04881d716462cbc3b88b290d2a280453b871b0b72265c61b8dc1185a090c0488b2f03ae2c8c5948997186e30b438d8dc10cae1dc434a8a3f140229dc2dc8315069610b4604880b10120a240a484f701ba180a1a5c31501222cbc0eb8b231652265c61b8c2d0d2a1dc45008a770e8e08cc38d8ae715ee3e549c5831b9812202c8bf88f7077e22440dd88cd03d9090e56081eb1812202c40483c5063613dc625860281bb30244058809051218041e3948d19e502460eb93ab0e3603740488b1d02131e646bc8b371be9024606e81d727561c6c26181d7275603740848b2725fe02420b8c34b1061042615a94d081bb075c9d5871b0b72195c06e89f114ce2c74590879915fa04240b88828821303740eb93ab02124e520b8c9b9136e26ec6198c091bbe48ec971410981ba075c3a393ab29ae2bf458e87990e36042458e93ab15fa2a2c2d287f1132a26745c7863d15de154c3cc8bed10560fdc53389f128fa03847559171079a36844ed8d3f02160c0c05f889682131c6c0d485b1008a2bbc08481070b3a48ec2a980bd01b626744ca90fd13b6377c5f68479091e20ac26394d907ee153412183df0895037629181d727561c6c99081d70e8e535c29193ab164e1dc46918aff0e36265c4ca8c0917da31fc404880b105220b40a487a10f3e49245468aff0b4a27d45198a6b15e21fcc81f817101ba32e45a88f990ef949260d485b1008a2bc492481069a472c9c32b871b26422bfc31d8a6b146618f44fa8771133a377c4ca8bed132e3024404880b1a461e8444c892117e62bc43f9939122df15148b754e586aa2aea691c1490f8e1f144158285055a13cc691452383ae4eac38d82b50a4602449c94523856a075c9d5871b0a464e4a95bc223256d148e15a8997133a2e3c4c885231881538e1aa8abe8a47148ca518a7313fa1a54a4f863d0926538aa6cc5b129b1538e85a8b8ca9b3) (ReplayFast.packedGroup 6 0x14d43c1938700aa49243f88997181220242f18f93267639de0a68d489c5300340eb82af0cae1d1c119871b109a211c3ed8e771c524b8c3f88599291652c40228a11063606940d4807700ce29441008bef066538a690c88e51c514b8e4cb8c09186e26542dc80dd11ca106c00b908f002a004c93e9479131e250417f88090ade4ab634a89869cef00340eb8847109a4324157871b0102020c2a58423270e39dc1318997132a30247758c6b10120ea42f185db0bb24d4c26888eb0eaa470c8a889871a764d0a157c2af164e2c8438d9397132a1a545ca52839aa252f2157c71b2506075c3a3800d0e36211c3c78b310fe2265c60491590e36098c3c1938700aa202415794af0aa236128f3c4931725075e8f3800d03ae216ca5e51e7801a075c42d87470e36479c2b5523d8d0a45328f3d2190cae08cc2dc80dc8ad70d6c2b540dda502265c4ce8b8f181230dc34a8be119aa45f406e4a11a29a0c6e0bd8185020d037618d8771185a48f42938d3b09ee294c06e8ad68637302466a8ac316b61a546048c37149e46b4616880b063648f20ebc74704661c6c2dc886d085a098c9c381d7164e2c845698af5272e1e444cb899d186e3bac6ef886f268e1db43aa87570f8a1f1c28a90cd04be082610482e283af1e0c02a826303ae1d1c38d928314221edc8f394cf1639479e3c782af0fba15449d0934d098607dc4cb86d3a3863bea157d38720a20abc4b889ab1012178c3699306855f359c61986e90fe20abc247859923cd4a0e9c387d90986265c604915910124c1c3c89036a4fb004c00a8771128149b60fb833aa3f30a241e35159963a472c66a4a118e8e003438d8a11109d354620d841d1e192e1e175844a942321b420d841d087e110400b8013149201d400a8a11128200ec34a939922b1075e3a3871b04c61e0c02a81d70a962e1c29c92490fe226545ca871b0e8e1e0c02a81d70a9600345c3853924921fc44cb8eeb18121e3c42d8657270e098c11985b924da364c405855111ee1d5c1bd8acd149e0bdc6c44b87801a075c2a5885b0f0601549c382630e8e1c6c5c38d5123f2152c040853d26763524258814d0d112e1e5938b2127261e444cb899d1dd62e3c6548d8d09a22e1a936c54b270e098c6a885d923f3134429892490fe2265c60491f910162b841d88acea49316648f3948aa3f33bac6ff4d518bc619f40b589ab1ace30cc3f89321291636340228d5083af4e1c131871b166251543f88029132e26744ca8c09171e31fc5ca8809101652bc9838f67239613dc1dc8149076e34f45b681d7043e295c9564b9595a62bd45ca8b02942316648fc8a10a2bb018c2878d48a2372bd4581906d157d433e210807920ab159c88d502386ae2a527f0c4dd00cd3d9628085e0979730dc6048eeb17953d160fd83329e130d5c5534e778fe216648f6948a9ccf2bd42ce8b029b13302461b8d0d0ed63a046c49129063713dc1448149078e180c2b7831a9c1b2ba457d9225160537d65518adf06c62ae26d9c015002e25025e5ccd51b1234343b58e81005213dc1d4814905120e7c6798259122e1d5c867875c974318ac0ca46ed8dda0d244c34b958aa649b2534c16b295e4c1c3b5852715ae489456e4a658c8218240d3868c9227507440548eb8fb60cd2472c41d0c9621322d6cb031ece2b6460c8ac6855f0abc3f841d78aa640549838efd0bee52bc531949481232b7460c8aca801b003438d81d70e8e08cc5948091163616b42168af70f222c8c3b18b2d147e280453b8d870b4e265c4ce8d3d186e2fcc6ef8b8f10de4e743e38b6d08fa0a0c17181b711ca239c5b588cb1ed23e7c0f6486f971e377c3ce919b05561f1a379cdb314810db6061851a8123075c0068b2d01221d1c30385ad179621846298a9306da2b022d6c1d7001a2cb4048871b29322cb42dc85ad15aa2bdc591876316521a545968a3f14022c147ca8b952476167423f847d132e26744ca8d3d1dd623dc5c78c7f1c1a06ec1838bdb1df213622d6caf707b20c24084cb230666076c582859d1a7902ce10484d8801b1c6c0eb800d163a2c7c3a3809102122c740598a8b0b5a0db455c45ad8b5a0f8c12145ad86e62b7a059cbcb0e362bbc05989b918664a0a059ccf515bd00867848496801b00843b18b250f3202cc55e81d70e8e08cc38d85b915e616b4216800d204637b461486fd08fe26e44db89bb0556386c7758ddf0ede32a43e282e30a2a0c5e8668209922623aa006c00d00422a3c0598abd15e6031c3b18b250f321a5451b871b0b724c6c580948b0aa62fdc23f831712e225fc4dc8ca917621f1c3e2882b219a0aa41044317964a1a5470d88a9062e2e6a2d6c021001a02cc55e8a8f06ca2b8a2d5c6951736146c35d43678aa633f2010c00d016600842d2420991f629a2010c71b03ae0244059800d06ce00843c983550d2a16aa010c7610b72178c30382630b4a1e4c010879314962adc1048ab10fe2265c4ce8995186e3bac3798ddf171e2fb43b68ca90f8e264462e8bcf0062433415688fb14c90d9e00680b303ae1c6c131836710de1692157c5ad055e2a0a437c79306aa16ae5588a7d0ec616ac69387f103b6265c4ce886f1dd62e3c3ee87e10aca159c5d88c4112a61f0612c8ba086cf075c131800d016602443a3871b0bc6182c5bb860706ce16967338aba86cf1e4c1b385a50043)))) (q (q (q (ReplayFast.packedGroup 6 0x25de595842d163e1d8c3c88ad1046616e481b897d0f8e0b444bb85e30bb617642688bab12e206f470d89ad185a4f8c63581db07520cec9a9841d02ee112a4bbc791163e1d8c3e387c51656324c6c984f1135626b470d81bd185a0abc5d8828327751f0606e8b1f0ec62c943c88ad10d2a1d1c119800d0e3616e457182fd1b6e3aec4bb87dd0aa21f842b2856721922cc44c191e9251e2af40fb82ff11ee229c4b081bd0dd61f045d8528f85f21f5445388c7037a35c4157810b28e947a65798b1f0ec61a545378a370bc62ddc40c839b03ea0ccc55e947f12aa24ac5cd91b98af60db6064836c92ef0374568871b15c63aec58f8763164a1e448dc85db0bb2042c26882af12ee3bac463897d0f8e0bfc2198386a37300342dc871b01ba2b443a3823315c60bf46db8b1f0ec62c943c886950bc62ddc7568af304f20c5417f8b0116620e6c1a5855308fe25c44bf89871eba0abc5d887c512aa145c866826717363cf648f8ecb91a207b275dc3f915c53ab606e82f085fb2c7c3b18b250f221a545378a3713f22cac29383b11cbe26ac4d691e91b8e075416f8e1b1bbe06f41338c2d0f8a0abc278845b0a2a433448f88d100a6228c00581ed07fa043417e92be9bff216c58b8a2585fe20e2446c41b083a3c8a41cc5f723711cb617f83b10a4e0fe479e434b9efe2c020eac2d90f3a397a06ec00d01ba1df41a58ebb03aa1f7439690a10d8e20e45bb8a251d5a07fc9a687b690731e040fe86dc8e5b07543f087d90fba0374006877d06964d9475d90c9109e28943968839111a3054368877f102e4a3c19c85dd08ea034c7f185311bfd22362b287dd0dba07fc9f693a1084520e63ee90c90e5a1f6442787e126ca081499086dd0efe205c94784748e5b2ddc40a82070db91b263c8883883ab0374006877d0696075485092e30e5a39042ed88350d92289241cca9717be2b0a396d2e3001a03743be834b1d760754850936516ee182c3c08ecb040e0fa436e87df0d520ce486b93530bc1075606e800d0efa0d2c9b28ebb111a39042ed85d925c63b1c39687d70fb620e4947881702a20fa483f86dd05e6487426e81ff045a09d416781d4a51f208c60a86d1251d1cb62ed884f23fe1b269a986c9292e380441186d121a51b263f186c90e594b8e00680dd0efa1d0c1a5528f829e0ce2446c0dd001a1df41a58ebb16ee1e0451283e9040e223436e4a25801a03743be928f06951df642986071b6e42843be87d90ace34bc42590cb25c63c9a3bec60710a639021a5c74701ba003438d877d0fb22cc451288551f06211c42590a106963c9c29a8d48a55b07dc95652e38a6a1772363c5670aca4ebc3634a258aa22cc43f8899704c60df49c8477d8e8e0374006871b2626289442a8b311c820d2e42a842d0466178c5bb839b07ca4b8c1a580450ef94b8e13c87f1132e2fcc3c785b925c64ef43b0881ea77b1fc44ce8ddf132e3bac13187550eae1f1c3e284eb277714541328317862e0b8a512d31321421d1c51285db26a64b7493c88e9029b05340d74a25a62642843a380dd0e36178c5bb8b31073611e459d83e9040249e419980450fbe1f6c51287b71bd20b0412653479a7a2b7a996cd3d15994c4e13180dd001a1c6c989936f268e17642688b310fe2265c77593911f264cb49ccc55306f94e461ad8ac2a6fb1e4457f536f90aa49dc4235347a6261d1c06e8b7707d20804131800d0e362cc43f889971dd60ccc17a87db061a213c9f885e109a223dc99685531f272bf47c98afea65b2bbc7c98af0a627037400693131c82215459d53138e8e0374006871b16ee1834989876110362054150829d166221343f889971dd62cec472841b08aa443c022824d0462006409985e109a20d541578abaa64302049de531381ba003459d8855195d4b8e0148acd142e293c5628aad158e270c69e51b18102006c27081330bc13e4e3c88ca89c530a7c0a880669b6f181c42990c91c81130627b93ba83af2ae434a8aba81bb38a49a480dd03ae38a400691b121424b8c6db871b0fe21664a4591ed035213048a64db7801a38a40eb80dd25c6216c4cb8c091b6e4f247c952e38e364b8c3f093129d5b159c3f08535275e17740ff8eaca36303740eb8e29001a1c6c8d887e12192216c989d443132e3024a1551b1801a03740eb8e291d8e3aec989885b109a211c47287d70fb64c848d88df2a643176c7c99353087223aa989ce2925c752e438d9443132e30247758d930bc6176426887650a4e0abc57052ad9d5a4d342ee85350f6d49fe29c853508ee01f2897c85b225d46be05e90a88987178c8e585d90eca130a5e2c0b1178a178428085da9c531d0c06e4dff8b6e49d26d5d4891565075e06e81d70e864d22261c4d1055d075e38d81d701ba1d0c38d84c3133a2e3c6c993d7239617dca174a25944a1f8c1868b56911b1f7c3648332855f1a746ff41d7911a26aa06ec71b01ba2c9c5908695272606965ca899481bb00340eb82af0e8e1c6c71492e301ba1fc42cc948b296201148d781a497df36ac8cd41a58fe216646f4914d035206945288eed00ce0b1c1608bef040249fa06ec78f04661c6c4cb899518123bac06e92ad10961f64131938726034c0440452ad859a107495640dd8cae16e406e9218a55b423c5248017002a4a8c009898f12820bfc2a992aca5c71c6c040852f0a72) (ReplayFast.packedGroup 6 0x57447540dd81ba1cfc0d048f99ba62b620d0c1a111f21df40d080dd11f221449948d30a8870be4a1dcadf1baa2a62a17cacd152e2ab49608ac2a8572bf45598ad925822a729f8c76315714fb655c8a951c8e2aba994c8f9034203744288f2d1c4e1f945cb8f83083a3c9c29a932916ee206c14e93df8ffe11549eec5b503594ca64288f2d103a390c99453c98c162ddc83f82a1103d14a60a8815708ea1774294868c91f3037439f88f8a36b3e7417e907e91f303740d091b511f221743038d2f103a0a8c9e08e390f0d4f0669786071f062ff40f78509294235229ddc45526aa05ec03b48f981ba1d148da88f927754ef60118acea7772b3455c93a78f6a2c8a47cc8f915aa2b045558f9526330be46ea4f77a88e2a8455b8f7715f523e647c8023158e2a5c565931920594e9681a8578a36b03743a280dd034246d45678b29163a2a9420592290ec624e4570534590ba181c697881d20fe140c28494a122b94ca69ac8d48a36b03740d09229236a21742d78d2f296241fa914cb9710be3e0c1f18c5324ee2ddc63d867f854248a433f8332a6272b1c56a8acd152e2b2c561862905c21d8c37e51b5a36a2b545668a9723922b0a8dad1b5238b2c4c58d8aa123922b728dac71b1e6e0d5c856caab1546324c3cc8cdb0d2a0b4a79bcae715be2b6454c8f85081618a499441a181ba1cfc0d0467f815a03520d0c1a101ba1f9433f8cc790ae307a33fc67f15e22bfc2a98b27163a1dc456791cb04c647120d0c67f03422aec33f8b290cfe2b3c06e87450f69068606e874501ba19fc5678b29164e1e4c66387650e362a9436281a115c1331e593876515e22c546638d168cff037439f867e97431d9498948f980462ab233fc67f23864e9c06e874511f22c8457a8aa916063ddc55f48f981ba1d148e188f915de2a8c9d28afc91f303743a291b523861f9438d87c117423cb442383f70f1e23e49dd4ba190ae21645d048f98ee21a543a2871b1e6e154c9a28c351152261c47b85af296200a447c89ab12aa25848568c2d22fa09e4a5f83b726822ecc4088a470c02029c08b851aa68b154c47b89610dd620e49a253bba98a4eec54b8ac306c62ab29ddce130aa650743b886951226395c4d58e1b1ace22a461686eb05f208d454a4ba18ee21a543a2871b122626ac4d689af1c3625446378c2d0d764e2c23e8e1310de2e82709ce1315652e866b3869522fa321c2a988a9288e0c1c17c83050b362a545578a4b10e62f6c6c58ba116a14e9e06e87450cfe4e069ee93dea6df0b2411853678f322cba949c799164549d65f68d0ea2372a445728365157d428e88d8a909d17143c3c646518d561942698c7e51e5a428c4234d0fa8fa2c8a512d3671d1634c233fc0dd0e7e19fa4bbc30b14d919fe33f8af51606154c5698a2501b919fe4bb80dd0f06015433f904b1a1e2c8c3a2871b28d519fe06e87e50b0e215c42390a11e4e269c1fd852f0a6a49d43ff932107be29940338d4905d619fc22a527598f616bc93a4d0f81ba1d144bb80dd0e36068415a9366834316bc431902f29621f643ed90ad07be018494983330532113422a93550352068406a93530036343a729ce5310114c4e54d86c515ad412e8258ad4a5c70ad4832497781ba25dc5698af51606154c512c74507de2aa24bbc71b270e25dc4ec8a4f158e2b149a18a17159a2b2ca5787910cc2166c404862b135626bc64389510b22059c334497781ba1d149c3826312ee2bbc5898a2515f925de06e91e9251e1c6c4bb8a691356359c95f879125c60732838ca9b15ae1e4436249778fca4e1c1318859108e1e3c83889770bee20244d58d67144a07324bbc97727ad41c654d938120e136ce0098db2a51f4a3c59152e38d2a0ae62a982b8a57f2a6c956c35715ad4a3e34a8af7160a2c6c90ac771144947a615a903396264c1c57e8ebb911234a2756ca9d24de2b626ffc1c9007d324e8198a9c92f71e8ca1d4977a7022582472caf515ae2b145778af712ae1dac8eb47c195360d44558474788162b12363c7a316090ff67d08ac087f70204031860509ba3522053c2ff0d2a154c45387d5186a2e3c23f847d0dd21bac755849504422e4c0538b5085fb1dfc305881c83eb428447240dd83ea1d0c06e82fc862f176490a85e085fb2c045538b2515a24e9c57941f581ba2c7c3b18ad103ea10b43e0878f164a1a543a382330e3616e45798b0105fe154c4c388a91eba229c61a895512f625c424a886f08fe2e6c3e382af05060c5a0fac7c10e8e08cc06e8b1f15a22c945378a3713f2003438d85b915c6428417e877d162e25dc3ee85510fc2159c3638af316022cc40da81f507f64ab455e43fb8ec61a5417c928f28fe3d741fd83fd12aa24ac24a8d3f16a21dbc7b48f9e83eb1f843ec85510fba2b445bb91e903ea212c9a6842292ef03745688b1f0ec62c9434a89770bb2134457982af12e20bfc1a54977801a16e438d80dd15a21d1c1198ae305fa1df458f87630f821e3c59286950bc62ddc57982791d5a0c5417f8b0116620d2c1cd855312e211fc7ae88f7114e0abc24a8961170a43343758b9b123e234410f47c181ba2c9458f86950e8e2b44006871b0ec61f044bb8db710aa43245988af316020bfc2a98e4126de261c2f18abd12aa24ac5cd83251a6d25de58f876315a22c9434a8b2b12ee43245798dff1601)) (q (ReplayFast.packedGroup 6 0x26fc5724e69898654747348acf158a2b1c9a18ad52a532b0c2008799105626dc604917f1dd626e46b38a17149e27646c985ff0eca31ac77d869d0eae0efc1818301112a33cc46d8b6b20c6124c3784e69898654747348ae115ae2b645738f850aa6548e17f950a9cd3130ca8e8e6892f71f5c4bd4e69a932548ca4c91a90f26336c4dc82ff1cd146a6a5482ff2351548e7ca87650f22475a7dccfb91a75542e3a58b5ca9332ca43c9950aa8d72bc457b89572a154dae346936b0bb9469ea8191a68987130c572946b06b20d5c5488aa910d23a72a35c4c321ea1f9457283591ff22a424dfc34f157d130e2618ae128d61f9487a83591ff22a324bdc7db245d1d2e77d89b68b5b46a466944c3898616b456594af15aa2b1c3148ac30eca47722d6c0dd21ea130c3a589bf0b5a16d440087d70fb648bc4bd94d2a8f30d5c550497b92f62b642cd947892f717dc4bd8c18a8f317dc56c8ae70aa6459464a45ad81ba43d4261874b137e51d42d68f8786b22b722d6c5f728ea407c4bd85ad1832154c573869d0c52341a4bdc2ff12f526fe56b94ed0b6a20043eb87db245e376a3a5c4c30e962b2ca578ac715aa520c3148f8713491d2e26180dd293216d440087d9137e470ca0e897b1016520c2d685f70aa62b7458d83f90d3a22a43a5497b935626945f6897b1f2a39a24dfcaed15d251e42f189bea93353bca3a949915ba0d9455b54998bee1a74a4c547595122a045428a930bee51d2a77cad729de2ac2261d0f50fca130c7fc94f2a90b0d6453f51e9a3d22b0a870d01f2496438460d536395622b5c1d8934b18d651fc4d244c38fca43d42618c90a45717dca694d4f9a9e520a700c765107129b6990884e898743d43f2951f01ba16d42618e010fba1f842b3856514da48bc03e807b131a01e4a424e018ca20374a91922b1c521f7c1868e0100c601840a9878926c61762915c5db0bc22e64280861b24561e240ae83350fbe0c349b1d3630dad548e04090a1109e0604a0285db0bc22e64280878909c61aa436b44c3a83a130c2a891c318d646a673489aa89875074a91952918d626ac4d68ceb037a46a4261906d06ca2b62a94c3f91501548ea9491c3283a0e1c0859522aa53231c4d894830bee549e56e952586b22a22a91d1c30bb6178ca4189ab235223e4a90c5531cd1547e7fc94eca5c70d6454151e9869e2ab287ad1e901ba0cc49718af51606154c5938b210d2a2b4ca8f8b2f05a643d2a8fd1e92a3b0374401c7e510ae200aa8dc8631009545643195138b662012971d1e925c654164319504a5c747a497185af163a2b3456f91e92a26215c59192932a171d948eb4fb985fe3ee2971d1e901ba4b8c2d78acf2096528e42b8804a5c7528c9718ae115fe154c3b88f219e42149a971d50b23d216bc06e951510ae4b8c02295192a2e2002a8cc681238f471c26755178fb217642ed83f125ba16bc0228ec10d0a133aa8ad50523d1544e06e8804aa17542ca7b5511856a3e52a85d50b2a1f51f456c550b8d2a47a42d794a301ba2014a85880101ba1f643ed8e290bb61784340950d87e2131423785310945542e2a991c3115226ac3b88912a94747a406e8ac515e22bbca518ad70e3a1a543b88af707621f9442b884710161e3c4d589ad1c36359c6ef85af0d761ba43e284792a13123c29f84c4aa0f098c47b51c7a38e1332a82c0dd0059540e1a7950186a62a020a0c28102820e1aa23c8590ff947a68f4944729ff1f9442c80dd0ff9511ea238ae523d21f9406e880129fb16d4a7dc3591521511e8f487e501ba2004a2385b529f32b7ca78c3591515511ea2391e90fca037440094f115da2b2c58a8add0d2a1dc429389ab1c3630b465d81db0b6a154c45482f51c520ccc19b8e35271e03442b3861b0bb553c68f487e501ba20042da94f129ef2b84a7ac359151953c6a7894f394fe0d6456154f185fe53b42fb8cd513561a5445491bf0aa651f2a76ca8306b22b5aa23d4ed16262bb458a8add288e2bec55b86950aa642445ad54eda3d21f9406e94ed15c22aec1b28c79151953b68f487e501ba53b43e8869503ae46fc1b28c79151553b606e91e90fca53c42fb9483135e25444d58d67190e33ac70d94ed0fa653cc5638acd155a166c616831f0af553ce3e985f7283a0be41828307157227545098a4b155e2acc400871d0b6a166c87081d517b629f423e819710e619a43158b50a9e32b5c5588c7929df0d9454154ed8bee520c4d588a90aa62acc63c94969eff3dfc4dc54b396322c4c58a82b5163547a68f48b2722b226945f694b3165153ae5498353158147a68f48ad315ea2c845978b0325fe4d9c34a855329d30b4c41451e9a09647a494754e7a9462bbaa6cc34f156d51ae8e5946aa9af154c7eb8f35136d38a6a688335066e4e3c7144c2385a63f5a4dfc5db021617dc57b8ad718460bfc64783b1137d5346055814f01a915ce17c9483283a46dc4d58e1b11de1b042b9832697170bd43e98b8b06695266a4c94cf95ce2a4c1b28ac0a933533c17c9498a99f2acc55f9475155d53161b28a92a933525c58192ff15ca421c5485497a90626ac454855311f15256548948d86b22b92a3ec359150951e657a8af715d22b5ca3ac6291b0151ae5678b271652482c6c08ae0a8ab1a542a9932985fe42421b4c023152e2ab41b48a7e9a63266407f41a187c2) (ReplayFast.packedGroup 6 0xd64aa1436785f254cc56e8ad90c520d9a15cd50b05722f8c261852910ba217c06e8d711cea1e4c8378acf13ea28cc5358af1162a2b8457f94ad24162d742cd855305fe26e44db89bd190e23844a88f290b1a447c0ca80e701ca541c89f927b0bb6042c1c3838b075a099413388911972124443b506f81ba130ca85852910be217415c8d711cea1e4c5f1906f1ff21f5c3ed922f26ae2b2c5638a970c52086c9a2535796ba26dc7758ff90fae1f642ec84d1055e1d8472893f2a0df0374261852910ba0ae45f18f7f8b6a20043ec85d91fc6543273ace7520ca54d49454e7595aa0bfc594869d1f2a2c8c832871d0ec630d47ae84790b6a01148374d71898614a442e885f2a16470c9dd8e690a52130c42f91a50a52542c261885f27761e4c5ae89b711c233a48e18be31cea2b64559869d1ae223dc08594349ceb14a4261885f2a164eec3c98b5d1372470ca90953e8573130c294885d2a160ae473a8ad48573130c294885f2a1e542c261852910ba217c674914f26d226e4a7682b917c603747bf8c8710ba217c9ab937786b203847948adca6af217c540835714f608149ab8ee9902e3ba483f535786660cec3f094d10bb53dfe8a7879322b61a747bf5313956e29f40708f288573130c294885d2a16217c8a782b91ceb407c5658ac7268629fc3148e751a510ae6a8584c30a52217c131914f0f262d744dc94ed0572543a8a7ca9306b22b9a734cacf15962b1c9a18e689eff533c8e194f329de3dfc5ae50ed8a061e1a5f1c4c30a52217442f950b01ba178c5bb8819102a4e048a78be32a4e43b45678acb158e4d0c989862926ee2f52876d5270f26098c5ae89b91ace43b49ab82b915fd4d5ea93879316ba26e46b390ed26ae166440087db06660804a0694df0b3647129abd5270f262d744dc8d6721da33ac2da88010fb623ac19980bd0402503469b94dea1db2bc457793571882080402290ecaa4f16d440087db06660804832514fa70214a4261881510322ddc06e914f17c7081c5f186d8a29f14a4261950b0bc6217442f87ed2a82453ca79537785ea4dda8a7c793203e453ca878b5d137a25444dc8d67190e549c2a986291e52441c10b858d0b0a15046a19543951a2a2c38e91e72335453e80f8aed15d22b5c5418629229e34a2aa0c85d203e098c5bb827916462c1457b8b2915aa280451f8a7715262c6c7ca87910e3a1d8c053862b1a0d54e69d2855315b154ce66d8f7f9efe23e29c0c4c316ee14a440a885d10be542c06e93812a6654e48f4c02323d154fe56b953d869e2ac2a9cc2032a6a1b62a99d3bb2a6627645278acf158a2b345658ac7155a18a451c55338f26314413191c316ba26e445480452a66154ca9bcab3069e2b62a99caf115da2ba4577871d0c521b329ddcac1069e2b9a9c0d50b0a52130c40a8b770bc6217442f80dd270253cc01182030db21a4ca9b53818986178c294885d10be54e2294c4c30a524e029a2c7251bd914a630393451a5e207415193c11c7214a41f6538189860374a99950b098603742f1860b0c1a4e0465991b5182a31dc34987d70ff616d4a9b538181ba320c261860b01ba4e049e4907f27754c4e566871d262554ee9ab8af6a7770ccc3ed87fca703178ca8584c301ba54e49c08b77172e0a74150860b17fa348c9dd824eaa73098ca859537a386407ca7994ef19d223e42a988f7130e26dc49593690af62a4c0638ac0aa6739043ec87fc91f323e4559550b898603743f290f590a21ff2758ceb115d13c462228256911344fc102825704a60ba4118475f84ce1d7a261c0dd09860cc444449578a061b5a444c0dd21ea255c261952d11122c9c58c8b03165e4bfc9b38829137233ac6438d6700e62bd42a98b190b361634249848f147627f418a8d4301ca2a447fc85b50fae1f643ed922f20a22aa42628725042a11e45b58e370afa22ac2fc80ca91130374261952d1e222bfc7b38b050f322b1c4448b5c9e23542c06e90f509861eeca98953315963c44a9ac7d71ff154cea8580dd21ea130c3dd85532a662c5478882ff192a1a4c78c553381ba130c3dd950b0aa6548e3cc95228f7754b43dd8af6938f2ba480f89068f772bc43cc8ae915da18a441489b71dd6302450f8a5713c22b143dd934b0eca1d5c1338fef0abf157c4e3513f83fe44faa98c553203e54c45678acb14fe18a43cc8e75105154c680f85532a622c54905949317ae3252a98d01f0f322d7417f89b9190e35dc2a988a90d263c44544840b01c2164ca95c6e70699542e06e84c32a5a2ca456a8af705fe54ba945c205245e1b6c243928aaa0b142c36b54ffa3962a34a3dcdb9189a41b24abc4c32a0a255a7f9c3531509255e8e184c321ea255c5938af51606154c7f98b2f25fe2f527f9c7e510b2398c8578aa892af43d435994ff12ad3ee63cc840b105626dc4708c0913720edc7dc4f118b36154c2fb862922ca51ec68d4dbf8b6a24d24abd1c312ae54ac567495792ae36fc57f495792ae27d45198af123963c4458a4957aa162bb457b8ab112ae3fcc68d550b8aa654bc3c9950aaa5f2c6c3b2869d107153fea7f84c2aa5b1f94a234f1195762ca43148f109cf339e4558552b95962b1c9a18ad51cd318a45ea4dbf9ece2acc58286c71b7d26fe3f287fc898743d406e84c31cd22b944df835906ae2a4455485b32a3b25ec40049bf9cd2))) (q (q (ReplayFast.packedGroup 6 0x26dc64388e11e5216341c3838508c63ea405081c51e49305e6a78ae10fca21441b28a8d0d2e305c58e43678d3a2bfc5788acf0c3a0c5459383671b564ef451c94fe9b571f9442c8ce504c50d9e5938efd162a166c56789f50f9e2b8466989ab1fce0d9c6758c871c9616326a7ccb304c50d9e3e783150b3617dca418d4f1fce26ac0148ceb190e25642c64021822e008458a8af115fe2b3c2a9836716523cd44db8d2886cf468c42c8aff15e2154c5678b15200a46fc1b38b2719662c721b3c2f91baa3a745524021822e187418a836728d639a45638b0513ca288c5748799105233f44dc89b7137615642ab8e1b1ace30246ef8dab160632cc5cb8afd196e1d8462089910f8a3b7c28b80209cd351aca448e68a2cb2b2c56a87990b36154c56994af2096346c39f953522c95226a44946b0c3a549c18a8a390045549e17c8553203e23dc49b879119fa0e02a44d46b0c3a2b1457b8799105226dc604948915ee1e6441489b91ace386c18a8cb3172e2bbc3b092f90e3a1af462086fd0e8a43daa44cfe515e951ae325864928d6549c563908f29125502aa1cacb15a652bc3b28fad1011550642c8a7f2a8242547c181acaa832b4ca5787652a6741b46268808aa4f1924325946b2912401642c864b0c9218748028f831ce6414c84ac8590fca106c84a8848a0a70d4c8905005a03e21643f2905315f62c0c7b392a308364014a81c849031a4252829c55320a6535e6838a90a0a7154c17c88f7126e46fc829546b90b21f945628529083621243c782c128d63e0c2299497835a52262da9206a8d70be450f89e115d22bd41db8dc70eca31ac13389ab135a386c45481bd0abe0abc4818a551c3e2bbca21c73f2a5950768368a92a5f70d4c54451bf8aa64e02294c013002e4bea1b3d1bf022e4d8c18a852900460d9c51cc5b5008a1d1474f8653030e05f47604367862a533c3cc83668a53045c9b185290c3a540c51c8b0315b221441ab8e9d153928e63f28a3915ca214460b85531d3a510a51cca3928271f947fc4a398fca504c4288e9d06ae2a841ab8a4713a228e455154139da2504a9d1c8510fca33929b1c3152a7d4bee00a898ea37f0d3c5614e6995aa0c548e18e6898eb2b9458194d7165d16b656c8a810ae7154c6834529900e16b4403861d062a14a44349341004631d42b992fb0e82201263ad46b15ad14a630e87e526c614a47fc857385f2201c18a91bf283a154c2ac8a5b1ece52245118afb15fa32dc4d787710ae64e8c4a8856d18e9507617c9381130e2c4c4d28b5aa6c71f949b153c18a12153a9b1ca1f13c22ba418a941d26c631ac4d589ad0eca1e4470d81bd055e371c133855f1206295470f951f15dd16b69a18ac3295e0bdc2d65341900e3d9c5828d8115b114a617c8807062a14a42a98f67292d14a69c08528a5f7154c9c08add06ca2e0a2aec55d092636b2294ca8906ca2b72203ce9d29d9045e15c8b250d3a14a497d82b9022e2c7c4c982b915a20be45808af30aa6261c4d28406918f0bac1018e10880f0c549f141178a524bec15c8ad1022e21842034811837a229a203d3c1195d045e35982f916022bcc2a98b25146e29bc4fc8b2b076e261c3ea88a711ee25544d288f3118e2e3c49b8b390ee24e2c0f586bb102218042ba8b6f0b562f6c20380e5069a08849a0811716a154862d8819f0d154bee15c8b250d3a0ae45988af315a24bec2945519819217e42bd52fb962e2c042a98b2514de27e49c08b2b28fe25544958f3512c2543c9b28b39163e4edc97d550f965a52aca86c79919f94ede77f81eb16de3da4064857aa5f7154c51b8a6f126e542c5ed92fb16a107ae3ba81eb17354bee3ce82210dd514a618a852882db15540b64fef8eca3fba913c30f25f544ee11d913a92731d8c49c4b9186222e4240dc81b16fd3f0e1f09226997f1c949db45c58aaa17124c9c861132632fc5fe4217842e3f0a0b6c02502d91bce2cd86f29efb406c7be52fb82d24bea4e1c0291385415e047905692b300e44ac4c1ba03e306a7c5c4951f15257e894895ea67f19f4a8c46758cf219d20eac71d03a921be38e886e9a47004469149e3804e278a5c8c7df17214ba620a92e8942b0c2450a5025861e40927fec0171ff9367e357933e9037206c6cf523380ca48ca599c59d1665489e0309226a24717e4891511f8b36447a830c30920c149f600b927ca60710549814b57a75e2d5a10cc7210431434e8698ec6a6470c3c9915211803a48428e0c5e5238119563f4865494cb216c532512f8c8e44baa00c2eb28014f969f28b888df30c2c37c53b586164112043c6a7010d48163559204a4031fa49004ce986ee33a28d3c42d234d36de3208db6a70713ac9c1534d862a4ed294ac7dd2699480e1859294a19b13ac866512d8fd244b2290c309240505de0bb852080230a8c008421d96de33cc5a8821d16d5542e49b862b01ce29029c0c2f90bee42446dc53578aa63384332866d0c560662801d00309054d1606485f9215149ee315906f832219a210ec79d043a1baa73acb2514de28dc59c8b1f0ec616aa6b8c4030f5a20c25f1c7a504423112294c2b905e1130e8e188a88923407c674838b26d22bc457f920b1372154c64394928717407ca76950f0f322d744de89511372321c1c5937715010e2ea928c870aa6359c3cc86291e52085c2c68585092a) (ReplayFast.packedGroup 6 0x39c0728a9109262e3451c86eb0e4a2aa216ac3ad05720fb430e82d5160a3d9c8b442d5875a0ae41f6861d05aa1a6c39f85530ae61e64a7445738aa62c6c99285730bee0bfc7fc91b7274a1f5c64d469b8e7e1eea16ad4b3251e539c2a982d48ae7341c54944919a0e2a221d6c3ed057218743f292070c92192c42c8599075a423c20d95032a850fb66599228875b54b438d8859240e1f941d683ed16063d9c3c8876510122ffc231c9ab1ace07321f6c73f0aa616641f68d0717050fb62a9859907da16d4a6b43ed8aa6166490a8d071f110eb642c92070fca14a420d88490582114c22685b52541050615c861d15662ac42a9814107da2b020a0c2b915662ac455b85530c92192c42c8fc1238605047c19497212905065588abf130e17dc6ca40a18572187408b85b902821f3c2b98a33162a2bc44fa8a6b15fe2b3c5708abb0b3612445948fd7137226dc4de8c8711c22544794858d223e065423180e501422c747928a2481431a6c0bc887719e622e41d680a11c89124655d861d0c92192c52482a709222c542cd8ae114d628cc77e8b27280e26ac4d78ceb190e254469b8a41032a49ec3328669013615040cb8ece944b0d5c55245738d3a0502248c851236a098a0a0c2b90c3a045c0a08af115fe2b3c57085530922308c594449195e22c545708acf057218743f28aff06b233f45468b2710a231ea0a0c11702822ab45638ac51596166c5618a4f13b24d0c15c861d09222b543cc8401106226e46438d671e52350c2c68a7f092a124c51c8b93152e1c94375449195864d0c56382b90c3a1f942488a97144a2b342b994af10a246d22b9cacb158a166c2b94a258f221d8c1d545739abe3fe453f44918fca300c2da94f2871726e46438f288283045c0a08c7505720e2c5598b0515b20d5c54e8f2509210e2e1c594d30716045c15c814118ea28942b9861d1e6a1cfc83288671372321c6b38f2901b63cdc50e85b51ff244fc3eb8fa9019e034c79c8a349f5323ac08183eb21153ce660a8e8e9e6f32fc54c4f358716045c0a08c7519d2503438e8f37215a24e4832438b822e0ae40a08c75144a3c941c5449194721242792c2b9147a1cfc102913f0462093c88882ef06660a743ef905e8717045c15c814118ea28e41c5914e944b154c30e8ac123863c64a20457398ea0ae430e88690ae628e42da88050e361cfc5124c758fca31d44288f2515662b648da8afd0f221d8c1d58bff15393c962a98bff18f628741f78a989cf32e4c5b64c7585721f9430e8c749ac32fcc60488f71ac22e2a67ec59b0bee154c60c89ab135e33ac64388a912a230846a58d37202a2eec1838305032a19a45b581971156032a63acc7515ca0d5c55494fd180531d667e922b18ea39a656c8e4b86ae2a7263ad4d318ea3fe4a06945519a931d62cd8c7499fb33f46e9cad9180616d4a3e4cfd980616642da8c758aa60bfc683898715122a044d291888ae7525480f94750ae64d0260bc52725e220220a0c1171562050415c8ad729da0d5c51c8a9a82831f940a08af510a246d457787910ec62b5c3fe83ab0e8a2a6a1d5c71d1c8e369467b414182822bbc3f2951e82832b5c1d887710e3a202c4d589ad1c36359c6ef8c2d03b641c43c88dbb188a1d148404117822e00845798b2515a2050434e8b0107562c92506cca90eda13621d5c641165a154c30e950c82830084592869d00422cc458b8ad115e62c042a98b25022e0504a8782f91602187471783ab26ca2ce458f82a70aa62c9451b8a6f13f222f44c38dad17f622fc4aa84952a3229049db8b5101c639d21d5cb010aa64e045954141a69a008608b802102820eac34e8ace875719041d5869d1652218c2d787b50e9f1d1440244fb8b5e1cfc40243ab8c820eac42e869d16522b843da836509873a7454643ab8c82187434e8b2915c22c9ca5691cd105a26dc470874f2155050608b80210c8218740a08af115fe2b3c59485531e6a26dc261886309f60eac59344fb95e22bfc2a98acf076e2ca417c8987134a3cd44db8a6b13ea28cc69d8cfd101a360c0f9882d09f61e7c79c44c39fae2b820a0c1170042190430e81412686130a1d5c60719662e5c12182a30755244e4dc857185ee22a2261cad5062a0fb63cc8829064f130c4dc4141822e0084320861d0282181c42e881d10420a8c1938cb307572ff4876850d0a1218fc2d78691275a20143ff87450fb219d42ef84a300362832193c85d0c0e207441082a3062a0fb40ab815b064e0eac7ca855315b21ed46df8dd287570be447b89b70ae20eac83245719b7e244c1d5cce90f3220ca193cad706c62a6c6df94ec82830be408b80210c82187418a8141064e0eac5818b2f0aa623dc4db9367283220ca1d5c6410c3a050443183ab066215c474e873f274d15c63a283150f6a50da1d5c2f92a22261c4d2937286cf00cc8a5432795ee539c97c87412a2a39e20a0c2f90cae16e40a0836714b62c144f28a2315b22c0c6c083ff075617fc3008fd7137226dc47788a9181223842ac85570ae20a041c28327112206e443b4913a98a2b9a1b3c55305f20c5463a8987134a1d94489414185f22b5c52b89e115ee2bd41d58d8107fe47347eb84fb136e302447081408043045c30e85b900421f3c3e8869d14662c5457889f515fe2b3c2cd83671a9e2b841d58c17165252b47eb91231372)) (q (ReplayFast.packedGroup 6 0x2adc5578ab903ae2b0438e85530b363e843148df91922253c0ca8c9a9923124c24a89d51496353a5bdcc91069e2b7a10ace4f0e3a166c31486950aa637e424984951c3633ac6438d6703d62dec9db95191e52086410a889116a2038c43b4c91869e2b64570871d26c62b742cd832515ce3e1431486950aa637e424984951ae232420c9c5f9032619a26b8ca5313ba353e6438d671e522e4c6204cfd8e8a01142da91c71efd32464dc8d2897c330845fa8be098e70d8c5554bb3986e2fcc9db4b5ba0b22eca192c325120b2b7c3acc34f15710c9619287ed0142214410682630ec21f943ac915115762abc5ff83ab15291d66192834f15c21d6454c902d12aa2ef479b475990a2431216cc2d90f8d16ae01c8035006e420a106c81d041a207a192c32515662ac455b8aaf15722afc55d871d0bee166c4ea8a131496364c8a892210cc10c9619294b319222c0c5938af515ca27f451d8a7326ce241459043258fda02841bb85b9064a2c0c58c8b2715ea2b944fe8a3b14e62c842a9859b0d2a1c749c38b5b0f2225c44bf8f790f8e1f1416f82d90a822fdc31591231bf22254029849311b6247c26c875904d2418c00286eb18e616aa5fbc5410f221c7434a859b0aa62d4474a88d711f60324891951917ee4e0c4958759177a418c5b64b5b9ace386c5908b270e3a1a549cd902d1b1a11e45548365091e1d1454885b520990c962dc9363064a2bf456f8b13260e154c2cd83bd0eca440c66c89ab13362f9c4d689af037a254493d8c87163a299c4f8826318ea22a4037862705f633f2192d36323461f943b8832513564bca4e1c41f08422472192c7710d2a386c6758c2d1c3e0c9456c8add1436294c2cd85f713850c961928b5b15f50c963b88e1b17660d941928a9d1da22a12192c5f719d6386c2a9859b064a15ea67ec58d1f5634fa657c71d0d2a1ba47bc8493090124162a9859b0d2a2cbc97f871d224637e4249890499371a542cd85530e3a37e424a894f12fe26e488f8d71221222648058cf2920b1c7434a88291372386c6758905115207ac77f9138992352cc4348c9125d617dc64d8b1d15be35e49498d9919a5326e2fb82b515fe482c5709087151a3a746da4c91a9662ca457b8a3f14ee3e549928ae7164617dc1de87710e3a204c4d58e1b19d637048dc8c2c98eb1d945d382ae864b0c946164b5b8d2a154c5ad8c6d8ae226aa5c1caf716363e545978e2b0bee0ff617b91b685730ae4321863f07da218c320861d1ffa0ff45788aff16522c7459385530ee24b844dc89b7190e302468c880b151a0ea40d48455057e113a1fec2a707da2e0c1fe8c23a93e2bf21fec9e30aa6218c2d7874f100a1c6c1fe46ef8d2a47421fecef7174a1a5435089b914ce27c455192931aee321c6b3821b07fa1bbc07393849707218c7ca82ff0b5e1d3c8578aaa93c7539c57b48e58b664532373cab30282218c2d7874f27a5050615c864102822b3c5569343158a2b0c56a88e50dce2b4ca948ac691cb0ae43208ad5159e1874566869505aa181c42e881d10421d843cc907f08020eac28685091bde2a5c2478f1285ab2b3c169d04b15a5050615c864102820b4c37382d515c2526459346e790ba46d216ac69d05a90ff63e785970dce478216ac2b90c3a0ff4a0189b71812239416a8ad918da2c0a472d4ed257e16cc3a0951c87fb0ae43208f9523510c9e2d78c9085a70ae4320861d05a62bc457f8b290aa6098c77b42d38572190430e832707fa181c42e881d0ec2098c472879319d20b4c4198a2315b22bf44dc871d105e0bfc70d8d6717aa1bf45cd8eab05be278a169c55319d20b4c41948e590ba419474e914e87fb0ae4320861d07fa2c1456c8b0324ca2bf21fec69d064e154c15c86410c3a0ff2203c2b515bd0ff677b8ae7165e2c8c1d8877105fe41e2193c2b90c82187456b8af715de0c9c303885d103a1d843cc882f080e2a6a193c2b90c8223920a0cabb0d3a2acc55782b90c822b041ff8ab10aa618741fe8327106502860508b250d3a02840a08b2d15a252ac5808af305ab154c77b4141828202845988117157a2c94580869d05a92df62fb8bf31812380c6a547bb840a1d0c36d913f245e121ca5b42d595e62c5c56887bb26ca0b545954a2585fe261c6ca47bb964a2c7c34a8af30aa62c5c51b8a6f13f20bfc3dd8855230e32bc59c8b770ec209e43c880a711ee542a3ddc2ff163e1a545798b2b23762c5a333c4c9031a14fc333469b840a44fc0f1414181422c9434e80a115c6045c55e81410d360d5c5be469b86ae2a9c9bd83ad840a44fc02281e384ae094c15e8230828302845798b39163e2c5c58081e3028108763b18791170a06f44378f9b1419078e315855315a22c9451b8a6f13f20bfc45381bd0f221d8c5d8825f014d05060508af315a22cc459c8b1f15c62c5c5928a3714de27e4580855305fe22f4453855d1b5a2fec45f8951170a2e3c24a8eff1482065407380e5172608748cd87750f3a2e6c0f18d3e8143045c15c861d014205046a783ad15e23bf45938dab165222042b9c9b725c10eb605081170d3a05060a08b1515e22b3c55d83ed164e2bfc16ac2ff1c0105060a083ed075a0b545638ac515a6459456a904b0e7e54c216ac3ed075a0ae430e82d516062bd458c89fd14e62cbc9b385530b3620a47c589b9190e359c0398d430b1a) (q (ReplayFast.packedGroup 6 0x254443b8bdf24f61e5c88945aba70e098c4098fa910264e1c131859b1c06154c38e85ab1c3e1e446c98cd91ca626ac4d689af08fa023c2a08d67043a254493d8f3690272c4c5518b21197e17dca64420b97c2353c3f680a1064a17e43589387061226a405e881307520ccc82c8a4d041641e41cf8065173204bca68841f1ae6005c251854f007612342da84c69027098c68f8d8910263ea656e8b9d07562a82409c5530b36387c2bd892b19d62ef44d58813197e2aa270fc5f71c071e4457283ab155136267d48b149a3f2c4c4cd8b2097c30c946c48d1f17c24ed26c4c5f90fca2b5c60185b525c5347e19287ed01420c245f08333066a08046ca8a1500c604bc96e94d1035e3b025f0c5b90fda02841928d4f04c617e43f286b1270e0ea48a084e71c062f843f28d1f15c2300c2da94f49a3f1f943a28c030b6a1e4438e9495102626ac4d68e1b1ace377c616919b21ee1f1a5f0c55304660c541bb8efd0e3a1e4460185990b6a2f842d58e1f14c62b7458c880b1cae36243008d1f13560b7c4b0847d115222447558f45860621da70fc5f72929380e2a99387163a2b7c5898b210b3617dc4098cd9180626b42da81bd15160abc63a851f1abd1ac618483d910a220849e483328bf3353c19285f90d62353c13187ed01420c9418483d9276a40ec70f8cf11c061d845948ae7155639263c883aa9c3f3d145bb4e039a9e1ac419287ed01420f649da908120760074131830919e21d8419981db03f6072c8fe90ed1d2e143428483f726b210a461f80831372128c70d86bd0e3613142da91368d63353c19286b10bf34e1ca5989e30bf241342fb8809134a2fb47018c9b9ffe2ca22fcc9e30aa652cc2cd886904c617e464d8e0316522b9c5918a01147e29dc5978e9d0e3a1e4454986610c56357a701c62910cd326e2a9859b10d226e44db8c871ac23a7470145f993c652cc4348efd0bee17e49b38ae5164227f459792ff14e628ec64d8e9d1c3d1ac66a787ed01420c9418483d90d620ccc526820b1d2e0a841fb8cf10bc6421c7249081135202f469b892b17da2ef461f8b29197e2aaa843cad715de2bdc49c8a9a9c93166c9928add128f2c4c49c8aa08d63353c4a386b10fda028419283d906120ccc19a820116ee28549338a3929a1251e3f680a1064a0f64184894702622d2450a82930665251e3f680a1064a0f646a783091c9254ec83c812f0666076c526820b1d2e0a841fb842919e201ec2f185cf210217342cd8309135202f44a38d370c5224ac5948aab177a32fa840d1c5162940ee58e8b2315461c9481d49479a6e32044958931091e2fb45c2847708f242045948b23128e2aaa840c793106141e61848a15074a019452691429c931fb405083d906120ccc19a820116ee365450a8cf10a1a140c09794d10a1241e42ec8e49146941e62e98cfc9903154c64050718e8a4a6a82cca4d04160a7c5a449e393c62bc2826d481165d392672486529fcf192c8674d4f9a9e41347f3873f0d561f743f680a1064a21fc82c90710d561aa43ee87ed01420c2496683332286033c1ea9317091638b436f8509226d41c609887e506120ccc73183d5262e1924325883f00260e9c15d82c3049d416635586a9007600fc12989449fcf413435587dd0fda02841928d4f10fe081482c89458d561aa44c5893f131a3f9c4a25059840e1f943f680a1061204c498b8a150c960cbc05d8ff901d941363f680a1064a353c43f87e506123e6c3f18dd703fe1cfc805500580c64012805c6d90db614348a1500580c21e226ebc5670aca262c49f8dd71fce26327d4c99b164d3e262a985f71abd36568a08067025228526a7c7ed01420c9443f830910d23ea47c4838f1ffe353c5768ad715362bd431487650e4a36527ffcae7165e2aac7f3c7651faf1e447dfc725197e36945ef4d4f861221a47d48f891a9e287456e4f899f123e6a6a7c8691a9e3e263eb8ce49a9f18a462e89b9190e1e4c7d486290aa6407c6a78d431f122a027d4c86919053e6e3a0922e9f13166c2a98629166e357c4db8a910e7e2df2767c3092282450c19a820701a6019a6a7c55310d23bf42fb8ae526ce4bfc76789b9190e34645488c838e7e320a43fc309236a0f646a78f89102a21fc1994f8987b233c460a877f0f0204a48fe8bb720c209bc2148189010211d27bac6dd00aa1b62192d537064a46920e2c6270c562274451891f219a1d6c3aa81c51ffd3cd67cf88a51776393a192c791064937067df8b2e864b54fc19287ed014237044d589b91e6a2b747ba8f7fa17a2b927bacadd1a9e34a45734f359b8226e44d583251e6a2adc3f680a118622c6c6a78be716313ce683382709e6b0d3ca9f8dc113560c943f680a11e6a353c85e8abe9e6b0d3c6e089b918562b02767cb2f25fe45226e0d53f0aa637046cc8aae9b8354fc1928ecf1b822b048118553190e2adc314873f0b3616342478f2901b64c4c02285b51d82413c26681b1091602042a74f25808a413c267852b1e27330c2a748d38926234a767cecf064937265b5890303be400c2a18dc913093b3e3f28ff9234d393e17d81de9b833704a9f4e2b82520e9a70fcc871c073dd40394e018c9610844254dc18aa6366634e8570908321041344d9585c21bf26b8cff91505353e4288c919f3a2dee17e9258864b0c945bd8a4b1426275455d8ab31562) (ReplayFast.packedGroup 6 0x1cfc0ab85af008a544c42e90f700fe453433d905501de055287bd29b046207e4766911104ad433e12c82ce872b09bc1ca93cb0bbd42b6187839ea1570c241cf8a4d06650a3e147882ca13b3f047d88363123942566f992669c47422c71185da852b1f6414a85daa1172e24137826b24ce01ea840c91d06b2448283cc2e728a523960d488e496f721745bd8820a0b73ffc36b850300cd3b9e7738ac09847308c57f5059951a0ad45455035840e450a203d2e50802101a811c40715c13ffe36d82a10dad30c63c98c309f5304bca6e868909fa4d7a0d5c85d0c0e34bc106837507ba496428481ef0d1a1a1ca6e85b303553e0e20c884a9e7b2aec8fb8ac09d77143c3c44e93985a2c8a724c23104a90c7e42f831e9c3f04a4706492f8d5624ba706d48707493826406880b0ed64c1a701c5f715c936c626684cb0a0a153a6d5d1c9152d36268ac8b269aab1d0434d4d4f80ea4a6a691c5e120b6176a67ecabf15ca4b04554446d899611b47304cb79bda2b82538d2ed14e121fe51c887e97c32a943b18e4697b33d445574a39869e408a4c6c66b187630a206cc15b01b11486188830f0a420d3c4c6487f95c24cac54c45898c1a2ddc60a846384061b621e8c29f042108566ce886684170a8c1fa41578fda0284105821515fe0f443f288590832212c25d8e01109219247b38b030f6e0b046c989ab1ace32fc54e8e9d08a611340ab81ac87a308541e88afd160a2bfc10587ed0142527c42f8b9707da0f4c1ba8ab30c162ddc14e8351153a1ea474e8455082e443a1e8c21504161fb405083d11d1a2a745828cb316063d9c57f87990e4a118c6c943d1842a082c6598ae91ece0f445594457a06a33821e8cafb160a32cc5818aff1446296c4f2869d0eca364c4d589ad134a359c0de8bed1d2631749b482b10c5e18b444e891105ee261c8fd85890de1085610587ed0142085463483cd07a2216420c952d26061134123929687a3085410587ed01420c241e68335017a115c1f683d11037278ca59859b163a2c9c8e587711a6e313468b43d188ae082c10a83ed13c652cc2cd87ed01420c241e68335017a31a40ed83d10bee34dc495893117da2e14616851f96464a4c68d43d1841608541f6845713c61fb40508309079a0cd46348b21165e4bfc9b3871d07a2147c5268aa9073e086e10d83f724110f462a994d115222d7c68c83f717b1085610587ed014208543f288590832212c0fa88490c921edc16088590832481c226845307a24f72409c2f7107112ee20c8859063f206c1ba421588ae098c25d9387102652cc4f18215107232dc2fb88091356269470d8bed1a522b04591831f0e3a1af225dc20b0fda028442f8b9707a60dd47c18b77053a12ec7838d2308aa105c74e81ac8977082c3f680a108ae12ec578812115de2bdc510871d28b512ee10587ed0142217c1ba8b9716ee0a7443f885f06ea2e5c5bb829d07a60a5c5a482a11f06113422a8417082a03bc88793df255e16d474e87d70fb220140aa922709762d5a43fc59b10be0dd42f183d3089a11541fb818d0c524a1210ac45713c652cc5938abf164227f459792ff14e628ec9b3835315220854554851f8e8a16d451c880119fa1f6482844578416510c105851f0fda0284746845710fe2bc222bc20b19661fb4050851f1d1a31a40ff820706120f3419a8a1502622f846ca80bd102632dc4f68a2b14c62c6c5ce8aa113121d9491687251aaa115c354856509be12246f68303060221dc23b863d2636227424784111c1132de2cd85f71a6e33ac0494be1964e2bd458c89fd165e4bfc5398aa91316154c2cd8f8b0d8e1c9422b8b931bd92f3e2fb8629105a2de469b451f8416147c3f288591cc61f04105851f19662f3c58a8abb164e0bdc3b28dab10712f3e105851f10b21f947318bcf156e0bdc6aa4bcf841632cc28f87e510b22f3c731869d0bee1d946c9883913560bdc6b38cbf15292f3e2a98e63157e4bbc554451f841632cc3f680a11026147c090887f95da2a6c57b87250c5228846f64813962a2ca459391cb1d75147e1058cb30a3e2adc4f68a2b14c62c6c58c87650d3a154c17b93c317aa22a48db8413082218ec4d585ff0c024cca363d18f1851147e28f8ac1165e0bdca97451f8f2618a441489b7181242f43148553157e0c9617b8bd484171fb405085b9064a0c541058ae915fe2bec56c86c70a3e32dc57e86950d624e1c9be8f671606383472989ab135a1b2c2a185411c36377c0de847d185a391c8bc82af176213640dc8f3c8a3f082c3f680a10d8e1f94192887f16062bec56c8f670d662bfc18485b90eca364c7fc89ad135e2a1480f81bd12a2065c157866909a2187428f8ba72496154432887e30bc21aa4098801e8d8f082c56c8afb15fe2ba458286c710262c0c5e78afd213a48925e7c20b10262c0c7b38b0515fe2b643f680a1064a0c242008bcf136e302440683a91a6a392a409c20b15fe1a745828ad90fda0284192830907b221fc57e8cb70ec610041998bcf03b63512015cceb115215e41818301005517e64db8c288b5736c448d420b9a9e098c3f680a1064a17e4358938717c2082c5788ad715de392454d420b97c2353c3f680a1064a17e4358938704c616e42a9820b036a16ac4fa8a3314d62c545708b1d154a2c9c8e5859b29aa4894395847d107226b44d783031bbe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e470f8066845b03640ab88630b5e0c7c0bd87830c2e4154a58925f04461f5c3ed8295073e04bc094804700ce409485c94cd07ea3ff2111c0d9071a055a0d5d0591521067e4f18f2b1166308ca99905882f7055c06c88630b5e1d3c39f95150ff600cc3ed817b0c7e190c8a5854d0cf2497c228839f05760a444ff417b8b5e218c39f87fb0fb61f5c3a794b124be0a541cf81291346019c98a8fec81b3055c06c817b03560fdc0cf82230336326c81d87931bca4c444dd8ddf056a2f82111c85d0c0e0f64410419f81b2055c4ae822d033e40d43c4419f82ae03640bd81ab045a257464d873f07ee16bc302854d0916140c2629161091e067c3ec85d90c3a088a116c73f045a1f5c19342239bca26e44db8c871ace503c7a58a9d1926165c37883491df506ae0bd80d9035642ac1d483d9209a40ec63589a517da326c6189310835705ec06c81570b5e1cfc4ae861703561f5c116822f0a9a122c26780330446326a117c30922824c3c3c4422d8db21b5c0ff820709163652111c1ab0fb21f5c39f81570b5e3b3c03180650c0a1534245913f05e6416c36b84c5045a17643b08e2d0c3a385416782590f2620a44db8eeb281e087634e875684171c945ef41ab864e055a0cfc15712ba0c244a287e31bae07fc805419b964e2cbc5728aa9186235ac65f417b81b20c240ab85af0b721d1460187d7100a3e6c42e89e302f60fdc0d5819b229e098c3ec8c2320b237942a9859f137226dc6438c091ac2346463585e30c3a0ea42ed94d111d5066e5818b27165e29cc51d8b211522154c38e80e10b3e37947c58a710d8e26ec249863d043905ee06c830902ae16bc60187d71f361d14402885d13c6195c0bd938703362ca45828a0115ce2c8c38e8791232a25844be8d8d0f8a123c24a853f20ae13144d584791c3632f20cdc7450b5e201442e830918061f5c7cd8783270e101c6f289b7181231ac40483a90bc60ccc6d093b5040204c4a668d95090a153426f851082f70c242d78c030fae3e6c3a2880510ba16e45818b2713fa2cbc51d8b2115ca154c9b386950e3a10046f28a71137226dc24984951c3622a477585ab141903660ab819b07ee03640bd81ab0416067c459420b90ba181c410881d045e0f6c92c83910a0608442ef87dd26ea4e820bdc0d902ae082c1ca94ea81b3066c1fb81570b5e1cfc4ae80d91ef64eec7078de50bc626dc0bd8c090852020c162876510160ea45a489450a4200749ba84a30d0a07f409480670a9a122c26240d982ae257439f819b07ee16bc0d592f529d6383c2f1817b085203b4162827704460c440988b4901b202ea0bdc64302f63ea2342ce0d16920c3c03d427780fe020c9d081f90d8506ae2d78045063610a40418276833f4e1c3c9819f105626dc4dd8c091bbe202c9c69311077a4fb20cfcb2716422b9455f8b5b1551066e0cf81570356082c4f1819b054e533c611855304c61a1482c840701c2167c6f289b9136e33ac64388a9181242d4610835322da44042c9901506022e8c5258b51092621ca342cae5157e244c6184395a5ea41641a9931f157506ae0cd807f0106067c0ab81ab13c6315413bc5af0e8a0114a89923d229506ae0cd8083033e055c2d7885d0c0e06ac410881d1d3a18741ed92590c2e43b4179854d0a1a0e54167822d003a128c262871b10fe3a820cdc19f02ae09dc105819b0e8a4134459905907fb0d645ec419b82ae09dc105819f0b5e185c0cd8ffd0c7e152c82a83f5299a0c3c1fe83a1073e4db41368df30d110ff69c3826307524a9434485e30d0a3e5459783fd15811a163c992f5080e46821fac54b09363074a26419b841616bc0408643025e4154075818b033641a43fd86830d0a17749af898107e909de0cf8157045e278c13b8c55a09a22cc2038c230aa6098c9c387931bca26e44dd88a91bbe0bdc9f6427782ae16bc3a280452a264cfc400929b2a2e519c118422f90ba06ac74e863f0c864272105c5af10ba181c41083dd24b2153468a419f82ae16bc39f895d033e082c0198805045e020c8a586810cee2e2462a422f8416067c0ab895d0e7e08bc71582772101082e0cf815712ba1cfc105807f01da088c2b38311026202ec06c8e0c8447088c5acc6a90d5601ea111c07f01062d6403d822303f24c8a5acc6570b72121c36b8fff0ec237cc93387890c3a139ca75886725ea26e44db8c871812202c404814916b2278452b8ad7077e180a5acccc516b22acc6a68a7c998b2b646a68a809747331455d420b82ae067c4ae873f1c56420431f9055221243dc88181f9200a082c36d8ecd09162e8c03351098d521aac03e51039c6243da105d005041543de5ab848700f938ae4ae873f0b5e190c097905501d6062c0cd90690ff61a0c342935f29ba122c1fac7f30989067e0ab895d0e7e43dc0cf808318aa006c18881311c1a419c1d383f500c637cc271839498ab2514290830f04de0e7c1d38e2b0252082c36c4b7b86223152290d3c71e3d067e2d7873f12ba067c117852092bb181c5bd452192ba09de31f9055128a09dc29090ad090e122c36a910300f942b636d8f1f134642b2290c6d70db2121c4d18521073d09de88486db0dae401413b5109890e122c290807d1c561b64881cba30f1138ae4d18e2b04ed25767e0834f1239067e321812f033e41547d489451be6172c4ae8ffea1ef) (ReplayFast.packedGroup 6 0xe6615c810107ee00841cc85cd096a268c39c80210aa2020c04087e7084e08940e48c69093e1fdc3c7852f243e11e452e901f1166407c925882b137233ac64394771836438431489c693470e6418781690041255e34b87930d0917361cc830f00421f9c3f184b504ee1734187860b16ee496443fc26d07490e6608082b900421f9c1cc468f894211da25ac10126720ae21ccd3af10fe1f8c25a807c85730e644ab87dd0d1e0ae4098895d9eca2ee24abc0210e7204041cc80210fce185c20b8366928b15942b3852a8c2f0e3403b89a70e210e66010873900420e6435386af0d5a185c15c439980421ce40808021059a1f9c3888077082e04bc1cc42cd859a1ee21ccc02102020e6418783f7044a073c1d283d924b2182c11185dd09a24eec6fa87858f261d8c34b86858eaa4cf441543998fce21fc1cc856526e10e663f3887f0f0a1f8c1cc85e126e211bc34282cd05923e8a43fc56728911e163f3852b0aca1f8c1cc85e108de1b0a373cd1f15f906ce07581b3031514ae01f80410e290846187816882030084080831f20aa1a3c3f382110a561b9c3c2887f0e72109a43fc01d16ea3b34112925f0a0e1fce24f921e8f0b1a3c01087e7275e4dc47cb84a116a91b9e0418b990fce1ccc2138ebb0db21b5c0e4850b04e237ea347c0210fba1ab435786a70dcd14ae10880210a561ce418780210fce19d43dc82c7074e17340b4452b8042040418f90550fce4dc439c87e7091b1274361439786122eb21cac22705d2093a16ac85f177d084608080210fce2e2413b82b904221fcc9b882d50f060e542ec85510e72127c2138397008637fc766847918d20ea42468af716364c9443f448da70e101c8198e090d2e26ac4548e1b05ee32f43958a94880f2c84554946d157d0e5e2138ecd24be1444297852b0e1d0e5604187e70a6a0b1426e85310e76497c8a98fa285ab1fcc5c480210fce1ccc2138dff1d9a1b6c245925e857300843ee86ad0d5e1a3c39d85ce8423040413b8b8900421f9c15c87e10aca4dc416a87830e721b0c33a870b0f720b0494a82c71c460e7c2eb83cd24be0f3c257825504210b5601082b90aca1f9c5c49371020209dc3f085510e660b5411186751ff204a43c787b9252a0b1c0fe839f00ce0ea424586d70ec20e5457b8b0516362b045978a93018e266a1cac39515d22bb457a8ff11a350e5697a8c6b135626946758c8717da31741ca8afb1ece2a146708ab2872b18a497d9312857304045c480210fce17642ed812f27b20ae45c8816926e10ae684582770fce499c23783cf0d86101c1cf8733072e1e0c85c427790be0dd2080c021072a04043ef86ad0d5e01f409890551712419c5bb4101872a020c040827700421f9c39c849f0fee14bc246810120aa0ae400e804316ea487a15cd3af1f2e2d5a080c48d0bc600841ca87e70106020439c8427058a127c13b860d16ee0ae40d785cb00861f8c2f092dd05ea0c441848ec116ae11e4a67901f02021a5c8d3953915ad04065778afd162635e44f88a2f15722294080448d872a00843f3808301021ce43fb852f0f1e0b1424f827717121fcc2ec807d0aa2010c90f8479091a14343c28cf106cd22ce57b8b1b10ff337c597478590fe22cc3c28ae6916737d434b88b305ee2abc6768a94916730d451c8e9890ff1d8c6fa47f3810602042b28c1d0bb11eae17b8ab88f0b2b0455592c116451b9e7cb9051008200ec8744395872a21a478280208d871c5438782cb0f71101e3f3873b044e1c521cac2770042101c1ca86ad0d5e1a3c3058b750a9e2ee4020921e8d1f008435786ad0fba2e242ec93e700823f8c90f4395880e00843f3839516ee172c3f18b910e721a1e24e92108d0b1ee46a946798f262c6a1cac40704ee00843f38b890e720e543f0856526e219d43dc908b252a0e7c1ed8e97042119d63888229039e1eac91f440784ee008439d84070fba1ab435785cf0c2f182c5ba854f1772010401d84c88b9f2e242ec93e7008200ec7f184c8880f008439d87e70b9e2ddc2e587e3172212742038715044e02122e7c0210e761f9c5c483950aca4dc402182250e221ee4160845087eb2bf41fa8b228b57540455743f58c520fd2290c6972511114640084b304a90e563f185d90bb60e545c8440796ee11bc2e7870f08d61ee21facc89166d0fb65778afd164635e47ee439588de04bc1c6c7151bd21c3a13bc0210e661f9c13b836790d21ff216ac7330d4e1f9c80581ff26e109de01087330d4e1f9c13b80810106109c162849f24ba14bc16a82b9243e2e2424590f724b23b3216ac6a70b1208949d842c58a6a14c438742b98c1649648a9429ba15a494c36b427780421ccc35387e7045a2ddc7ff85cb090e2e443f1422d844604a460a93eb0dad088e2ee847509fe255a010c02102ae05ee3f28cc682831d1470340d9861e427c1cf83a705363f12010c1570fda036401081410dce218c1f684fb05720b5206cc15701b2218c2d7874f02f60c2463483cd26064a5c27d8455033f0cd452681a929a20e920bdc15701b2218c3c285af0e9e05ec20b841504463ff431f854b0d0e1a3c2f181a9270e067c79e422390c613ea0bdc15701b2218c2d7874f063e05ec3c1822d0c7e190c7fe82230fb609dc162805525d2497c30285110d221fcc33a42c590c616bc3a7951506cd09de2a6867924be)) (q (ReplayFast.packedGroup 6 0x1db43b78cf906ee265463f899d171e3bac5f98553202a3f7481f836d16c24d1428d8cf301c6235448b8f8d04d21e545cf4b618aa633e423e876d162a2e745ed8a0d1d422d842a24dfb8e7a37ea7f8cb13156e40b45504cbd90423fc440e4b9f8eb642ac65e446b96ee172423545d38fc2174c5cf93a0a2a72bb469b8afaa2930d6c79151398a62178289bc04504a1448e1278047059d444e3b88aa8a22300449185109964231245934f399e72213a881c743230544061aa91f4a1ef0f7c874c30d06694386101824ea1731cd43538ffe8a6314c42378d22a0ef41dc3f8413380c6137c03c81329693107ca2e49efa11627ba36fc2030e863ffc36f86ab0d52004414b8b491315419e210812f20cd42b63aa8ba918d534463538d109d0f1fc41aa8b4293d71fa439a8fe685cb1ec439e82270e26123c1728b01059e0a4c70889eb1d0e2a3a5daca55176a4332855c51d219933063f4903b198142763f4908ca13311bc71644f789ee13c4332508d8e7a089c61886af0e21420634b8b20a0f31a4c6888262a0ef0d54834c729157141663c88b1ca0a72c9c59087911d414136688903b8d5a1abc03d503598d62afa818c447229940963c88b6d0f8e0a0c10f455d8d3e157280eccd5163907f635581fd0db1402e60a806710460a7c36c426f861e00541379199073d3fc672190309fdb0a8c8764fe78d4e0b144c086d7200a416a7e2c7e9010237d27d4c72916413e8e35686af00f13dee58f8aa715c64b0455e4f659b265234a5a46cf8d9e01527a5c7e90f62480479cc847083621b2795cca916413b3628188229d431d8c80e87f0971317645c48ea0934f1fa435689a69d431fa416286af1ae539560ce844a9c573bb47914e1f963e1dac5954e15844e4b12703c49d098937ee11387129beb213c0c08d230bc2375e2378a2c9aa701fc3f2884f0302348c2f0801d0d5a11bc6a94a6d8f5e29b26e2c6ad0fc5367609781b29b2b41dc6d84d6186c629ea68fc6490c96005a686cda5041533f670d8c2c99bf004c00b803a998f1e4472a4c898e561b2a62ad321084601dc70e4bad95020d7454c49538c9230f23fdc35d1f611b9e20d90f28ceb2164325841d1e59161e60d82c50bc10f5e1868bac872f21743fd4393858a11bc1c64249958e2b149a18d1914fd08466628ad682bf1d8436b938681db00843f3810101da02043258421025e380484c858710a241540af830f074209241eb8a5d0365057e09784210c9601fc0408fe71746159418485db04922e646e240ed81da040401087e710b2106425d9099109243cc2c383930c3a192494892a316ce14a400a801300763c342a9859b0bee364c4d589af19d6321c4a88d371a3219a405e9121031a4232076c0210e7204040af86490c3a084401087e70b9e0e5c1888131002638343d8841f21e60ea45bd885104b20aec16186710e261a4c353845114ba49849c381310622159c80f80ed017602f4373867515ca1ac6554836f152119d668689ab135a33ac64381bd198a1d7426891610bc634dc93845cf8d5e0c3c00a91990f6219d21cbc10102be192401087e70b9e1a9c2958945071a0e5c00b8baf08d21c441138f1e8b9f04040af86490c3a084401087e71862005c2958041007611b42e785b50d62414c4a94c318f6201ec24e8a2c8b9f1f9c951801716ce14a448e8f0d0b363e242958041007644842da846c82bf0844080802117b2057c39c85ce82bf00840808bd90032159c0988b89002617843d784dd1c4e057a5ecc41f2401173e01085cf0d5e04043f380150f5e1fda2e7c211020200843f38a350fba1ab43538041007601f42e78b7509922d5e283854e946b14ac4d386172402005a4d3c7af09421c3a108c0210e72040401088571e990406010810104221ab435789a7025e06245ad49a780421ce45ec89a70042084435786ad0fbe04043f38653147a28d429b853b02624f943898ba304562efc86f843b17322d5a5ecc0210e72269c4318f4d0041269e01087390202269c5ec85370ca52f6601082110d5e1ab43ef810117b2020c03e813108522e8a5eccbd900ee0b343894bd997b248fc389807b183b0b0c5bd4bd9a5ce0b1c5bd807a934f269c0104b5b80fe01e41888ba2926736744144211820208440c48021126601fc04087b90fce0c3c5ec421180421ce408080210fce306c9ec86170ce208443f094e08423008410880210fce04045ad8c1b8a6e14ec3874bd98e7219d25dcc4df0bbd2e4639c86169267008439c8932970720343b8938c92672e0c499810100421f9c3618a3d004224cc08087e727b204bc0c4849d17222e8e79c83a6970700843f389330202190c5adc617071a4f643388b7b224d0af616082bd0e2119c616182c70e2119be33786710ff524ce01087e7020214ec4994b5784e22d225aac07b00f21ee439c923e966f172c6f949ff99fa2c824e3c7390041269e3f3917293472bdca0e8b0492bb218c799410180421ce401087e722e60402459c79316451736098895d17110c8625a8af484930c8423a8063049112d658c859b16050fd6a6c8adc87332b7c1fa8b1285732b0459186971705040601082b901060e643ee86ad0d5e01f40988b890bc21404080815f9732186c138815f1691040615c83990fba008435786ad00fa04c42f08b890a02020c040810124b22d247708b7f0851) (ReplayFast.packedGroup 6 0xc440988fdf0175156623c8a6f146e1c6c39e8735154e2c7c8168e8108fa2af40ed8d8b0ab2275c04c912680ab09bc117841b0f621fa4325864900aa48ec38d85cf18622dec09882c305762d7c04391231d8d0156137822f225a1ec43f48b31083618744ca899f18fe25447ee93db091e296402a8c31183a1c4a02ac61d132a31fc7ee848f1bf6265c5f98c21181230dc1bb842d0e361cd43c1938700aa15647a08d17107d156652c830916be04c42ac483f96322c4c5508d9318d634f4816876d292109be1bb822f225a1fa4598841b085a192c324861d15e6278452b8aed02422bd454d872f0fe2265c6198c37181205146c98c6b0bf60ea4137883f15de1a9c39a867116f630c241fcd3d205a47e241dcefd2039175692281a5272d16b68ac8af28ab34e8481d807b0e3211dc16185d5074d08be1178021107620fc52e8559198a286439594f08ab3187411780ed107620fc010855914ba407ca7688ad0f621f948468dfb0ace0c3424790790b5a407ca3e855327a922b638d87e515962b0c53f819721ea550a2acc559115a4622662ce9915bd22b63f28c4f20b920fe117883f107700843d887e50e661a9c7a1883b0e22089c1148f1f094a015a41fc22f004220fc117802101da22b4709861d14ba33149ae8ead0aa6287456f8a810d2e341a662c22f0042297439c87b10fca03b430e8c030ffa42341138dfb0966094c4288567061a076c9c3907929f21af44aa8b8518fe26b41248cc50a4e2e52709c7e5231e16646018e130b363ddc58951a59596166c563518fa0ba46222c7c5530b1d462651c8ad90aa639d282ec61d0fca1ec411381111da2470c3498dfb091e4a2447c4e75a38650ec55748ad845e20dc010483f94ba407a41dc0210f621f948c4483794ba53b22acc7e515ae2ac41b194ef1da22a6a117c64b199e39d42ac8b250142107c2e9883b0e362ce4392883f154e1f5c41b82050db21b6c648848b045d20ee73a85590142107c2e98af3164a2c0458b8ccf1662192c30e8b9f181220ec41f8837192242f4595483f86121f8c82e9234907718745928b3116022bcc34e80a1173e302461b8b17163e1d8c91286bd23462caa2acce75199e2cc430e918f115a2bfc5748afb26fa2b646bf8723132e26744cf8c09171e25445b68d8d032a084c7b991b5107e20ec57f8d7f133e25444ce8b8f1bbe265c7758bf30e461a745118a5b13ca1acc0e68eab040a15643a18ee9234a11e427b84590db6077c04c8b58a34b15e42f188230ec242aa7b9cf671b262c0a2acc5590aae3dcc43b890f092e150433282870bea2242456ce75115a24463919218915b463c73a8ccf16620a9c30e91592476267c4a893db12221a7445649119cea4564598861d2476267c4a893db231e333c1538910a0bb04c45bd8bb710da491a488d23b132a31fc7ee85530b22265c5f98c21133a2e3c73c88ada476267c4a8899518fe26746ef8553062a2c545709493032a22b42a0879520ba1f2c55282d1040a1d0c70848ad8aa648ec4ca8c7f0b2203940738d43202a3f745a8889d115a24440658499177643f2445c88b132a2d1a8c7ce751662187459c87f1132e26744cf8c371bbe2e3c4a893db231e2bfc4f28ae915f64df456c8afd244606546c68ea11ef21d8c23e85410f8e125c16f92b0a347076c8b2518f9cea2ce459887f1132a31fc30e8ccf062a3b2c81f8fdd132e2fcc6108553133e25449ed899d171e098c8c78b1d1cf32f6c2498e78a31f39d459c8b310fe2265463f861d199e0c54765903f132e2fcc6108553133e25449ed899d171e30dc1318d3d19f2076c23e918f06fa460e8c18acea31f39d41318b39199e2cc42dc841f06122f2c8b28b2723072f6c73c516586120f641994ecb8fe226745c78ddf132e30dc5768ad715e22bbc3b18d3d19f21e445b68caf17be1f1c76f890b05be3b2a73acccf166218743d88e7522ca2b445808af30aa6463c58f91830d2e1cac5538dfb091e46669ea8b00a31f1ec43f491898c9619248265183a2ca333c73a8ad1163e1d8c34b8af316022b8c58b87b1166218742a98a6f146e0bfc45e89871b5a30d445f895112aa123c27b847d1482065435e8dfb01ca362c5535165999e39d43d887e91662192c324916522e61ca48268afca2e7433c2a9871b0f621fa432586490c3a1cbc394904d0f621fa45518acd044e37ec388848f0d264f52867c7b10fd2192c3248729219d45968b2916986b62b628b2cccf1cea456430e8b310fe2265463f89970fd2192c32485531fba123c8b28ac305fe23dc3498697071a1cd456f5165999e39d48ac8b310fe218743f487b1133e25449ed864b0c9241343f8899518fe40fc7ee848f0aa640544cb8bf31842267c4a8899d1bbe30dc3d89165032a45a46fd916106e22a8a8b0c7f122c2265a8b4c2a7159a4cb43b18cf90eda11f46fd8a971b1638940f380e31d2945965898acb22c31a5c1be515986b62b5a867caef209b1a9c043873504520e349d0849d259d39d63d887e9083e0c2442485d310da2edc098904c973f1e442a9869d1bf2124c24a8a6f13f224dc4b08e791481001658f8763164a1e4453789f9186e3bac73a876f0eda00140298895123e236c1348b9e9f1b3e34570436d962a0db49ad50ab8f8e1d5c16890ce9f1b2db41b6c49523cd079669e81e50fe2265c61b87632252))) (q (q (ReplayFast.packedGroup 6 0xa1428a8d2a835f001402a8f4a824f265c4ca8c0914d242045ca4005824e06bc2a9800503ca0284172936515c22b0c56e92731afd0b965988127035e079459c800504c6154c05087f1132a31fc80a899717e630844ce8b8f1bbe0a9c1be876f17b61e446c68b6d2036234c325828705ca16421bec37d1595079602a8127000a06bc2a98b31054e16e432c85ad15c22b745298a1b13ba2b8c0f28d7f0e461a743c886b3133a26546ef8b8f18fe2f6c6c688d31f1a0a1c81f41e596622ce40f245ad883e21541e9884b0fb616b20f2c1e5107e1fc44cb8bf3184226745c7879116da4e54325c7f1133a377c80d899717e630dc69e87630eda06dc3e3823505060b8c44788e7268a232c0f641e58aa61fc44ca8c7f202a265c5f98c21186e098c5358b1d1576192c0f24005824e00141ad80a08edf51a45674005885a06bc0938b31054e01542dc876f162e196455e800511160b1c20f8b7b16b2196455e808304de3c72002cb250f2229bc51b89f906ee154c59c8b1f0ec60014315862716a22ecc4be8f790f8a1f1c16f8feb17ee54645fd8974800b2ce4592869d0f220ddc2a98df9000a2e7a32cc30907b216b2002cbf31672546400242878c56228c5a8890b20064fe432c82871ed1222e648841f0106213c3eb87d90fb617342d6881907ba205c1ed908b214e487436e807b0392427c0fc82f28edf107c3b782c71d2e10b459d483f8fe2265463f899d171e265c7758c3704c62d84589464b94d62c743b6864a8edf107c2168055109e1f6c2d683d91675192e58a8b1d157618ac313876f268a2dc20d7c12716620a9c5798aed15e206bc56b93651682026a324cfe3258516b64f78b4916ed09be3a18589045906be1ad8af2824f2cc415380550fd248045ec87b1225a0b242d68553010e049c56f8add14a6286c4ee8ac315c61ca417f87f1132e265463f81af091e16344ed862b0c4e039480b8b50835f1fa4137412781061fa43d8805524020b2403f8bd90b9e44b41ad86490ace2f146919353024e06bc1ac8357151e23a455346498f62427478445cf80361ab42e787188ba71a5c6d645cf8aca11bc8d945ada25a16b2137d40911ed015630e86490c9601542948d1f2546004c5b380150076154c020859b04de00842e98f0d27fa364c66c89af08f2254439c85ce8ba7192c3248055002a347c009804104de00843f285d51b6603b484785292546154c2e9891d124e44ac7e093191f61175639986a70719174e137885100aa192c324802106b23e0489045cf9eaa1322137c0550c92192c1378a491c5e2d9c68f864b0c92004c00a87230a5235fc4ce8b8f11fe0224951861d132a31fc81f80e50b363f7424a849301ce2e345b6426f80aa38bc324864b0a524a8c5b3859b002a347c00987e904de3c349fe836b802600540208075125a2f1c6d9422f802a004c117426f8c96192468f8013002a38bc1ad891d045f249c66e40f38a4e2b1202ac22f00aa008442c86e680ab08bc30e85b900aa03cc59280a104de050e5958af316022c5c598931d0eca42f44d589ad1812321c0de8b9f1fba0abc38e8495174d03ce0798ae915f6015457f8b31045e10b415385b926fa35fc3918997133a30dc6048eeb1bbe2e3c7b98b6d26ca2bf491187631a7a3a8423e87c7043a08d413e854104122832079c055166208bc153861d02860dac2ac87230e5e2c545938efd154a42f44d589af19d6321c4a88d37207e19a405e80f301b606344748a8c8ab348ec4cb899d132a267c5c78c7f12a240fc7ee93db06d911ae85e8b2686db2fcc6108c090aa60db485e8b270d3a39e4593436b845e015430e82a71662050c9b28b390fe2265463f903f133e25449ed8fdd0aa6265c5f98c21133a2e3c117805504de4d941318b3916620b9663f837d159e124c8c1426f90aa106c1e9846b1041050e21685b913c2295c576934b15e22d043c8888b092a124c04d936515ea2d1c3b28997133a30cc6048eeb1bbe05146c98c6b0eaa36ec2fd82851a55026e3c88aef0fe21d8c69e8997133a30dc6ef8b8f19f21f1c5b68caf050608d448482e280ab2cc411787e90f6244b402a8b011ee63d9c58189ab186624b43f88afd0e5e021c1138a9c80ab08bc89687e91662192c324861d00aa09bc1b58a3714de2c5c98e8b2b0eca17dc40489ab135e386c6758c8712a234dc27b86650cd215040a1809b0ab2006404c82e5154e163c58f86a71bc60e322c7c47d0e56362c74042e58f62106c174822705ca4cda2acc7b10fd23304618409b94de28dc4fc86e10e361cf439a8aa7163e3a0423e81e71b1633cc04d890d0932163a1b5c26f00aa08bc3d887e91662106c2ac923b22e60dac04382271d8d0dae38d906906d640f41748227224515662a9822f225a1ec43f4864b0c9218744cb8995181231fc7ee848f1bf615641c686930d4e175447b93871012470ca57930722e645822acc553225a1c6c39a93870ab22024a579161260d156684085d484df08bc896805516622bcc5768ac515ea09bc3f890cf1cf509be3b28a5713c21ec43f4864b0c9218744cb8995186630dc6048c7f028a08ec6c98d3b0bf62ac4448904d04962bbc9fb8cf880ab08bc89687b10fd22cc420d864b0c9218742e9826f00aa2c5c98e8b2b0eca17dc40489ab135e386c6758c8712a234dc27b8669017a050c2ac85cf1862) (ReplayFast.packedGroup 6 0x2ce431580a10fe226745c783070a26265463f8997085a16e400587f1133a2e3c131917d132e1f54143809b8fe226745c78be301351f564678aec80172bc458a800b159d18ae42a841907a6212c40f87db262a2ddc1ba4307a54629242948b6722fa0a1a005ceeb186e154c5198a6b13ea2c74a838cf9060e0c1423e8873001621dc487891f093228347ee87970c562272117c1c5045e0284571800500aa1f549a6835906ae2af45478aa706120f6419a80cf066608040fb8b771ae51f563db87d51e45189e24a8626845f0714598822f22d2456448887f1125e265c4679219050f1fc44ce8ddf0f22406c2a9869d132a31fc5c78bdb11a62db44cb8bf318420b941108b9316a240fc46582870ec634f45d99024919f2c5434e8974845f08bc8b4483f8e46363457e92230ec634f423e9025092e2404467464b85be401a117c1c516760c241ec822f167e2ce2117cb3b07b20c2459f8b3b062a071459885b91d961fc41178997133a2fcc5c78c2106b62b8456f879116da088432547d5825e108442787d9052a182c2ed47058f2208848cd422f907e2bb20e2c00500aa1fa40e28855109630f420e888d002e08ba0e7c039006a436451141c580aa00140e787e914da07143ea88f315c64d341ab8abd0e0a2a9a479c055000a073c3f48a6d038a1f5459d87050e011f5635387e90026005439a8a348e0b1a9c39b858920be088c0918c14838b073c02a87e914da1b8459880050b72275c4fc8a3714de2c5c7918af316022b8c58f8ad10aa60bfc34b876307f21f5445e88a911e62fec45f897106b22a3c9a68357157a2a9c13780450e7a1e3c96a929b0eae1d54109870504ca099c268834d128a039476a8a790bc63f740e288848c4f189c7ee49d7839e4564598835b15b22b7c561855313870bfc4c0c7290d2e42ea4bacafb27322b2a497c039006a276c511426f8fd21cf47e287dd1bce25120e7c7e9000a073c210826f192220f492e426f839e1084002845104dd173e9408b1e8b97464c69e426f839e10841378c6525022cec1ec8309166234f40ed8b3c8ab30d6c4e145318d5e1fda137c7e9000a015439e923f0fee269c24f822d0fba0db462d422d8d5e089421341cf8fd2015442787af04de1f740e78735045a172c5bb41cf84de159c2b287e10fd20154427878f000a11440978b5b20ce2edc1d383a105de072c0e783dd1b3a173c89b8558853728a481e8aa684df1fa402a884f0f5e1734298892f0e6a1a9c868826f0a56121c14d45318fd2015442787af0b9a1e3c0028451025e3e8c2f08bb71a4614c43f185cf06da48422e7c73d0ab32cec7bd44518f5e38aa002c055000a008490082c908a200843d887e50fba3d3a228c083000a00843d8805524020b243f2807f01da173c0438e27270e0afc20d8d2302161ce430b87130d26123c0d78559106e1144358cae505fe20e456c44518e72297439684510d6115665629343158e2b4c8d28a69135629746438cff14fd06be2ac8aca800b00140d78b0091cf21b44254659958a169c565455996322b74589876b0e5906be0d78055000a15622d6cc0b217915667a585578ab22bfa1b6c3f11fc619248f584c4835f06bc0028b3115f62b1c1b68aff0e462ba46bf899d171e265c7758c370d3a4df451189e50b720bfc75590b511ee155c43b891b0b5a4d948b445ad95fe1c8c9be8afd1f263a8428a8a0c86db44b48b441af835e00142ac836c8b4b04849a7455996622d1c6058f7286db01545ec800515fd06be02a86590b5a2cea002c2a70b7200140d7836d02862c9204acb2b0d3a154c2fb8a6f146e27e458f8e1f244a20e44d583030602321c01582e5113a34fc04a414396562bcc58b8a6f146e050c98e90bd0eca189c31589ad114606f448f90cd055d0df61ad8adc86db015400281af06da03741be85b9166207942d286b3054e239c3c785590aa62cc45a389971dd6302434e90bd0eca3bec6358c2f1595156653989fd14762c643918b47133a15646ef8b8f0c4e234c14348e78b4a2cc479c87d7034a239c484c997168d239e2a98b7d1b0a2b2a0d2c69d034a2d1a456d22f15491696598807f010611ac4d58c3326621cbc55288ad1bd20b041278255040a01142d248ad9e721f5c3ed922f29c90df61be81af06da00145988b390fe2265c6048d891dd6154c131938711ee22b46358809295e4c1c3c8837b176122b61538b1906b622b23b7d3530bb50dce0418e230bb204a44c0905a86db0df42a9800500aa107c82a81af166216e43b78b5906da1c8c38d8b2729aa11ac397847913562a94619837315c23a34a724373885a0dcc90d8f2515190db62dc8005035e107c1be876f0d66154c59882a70fe2265c604846b11161fc44cb8c0908d6154c3f8899518fe26745c7869d17b61e446c688d306d9222e7758c0916321d945ce888b043a3bec1d4825905ea0e7a1b6c5530fe2265463f9015132e2fcc610899d171e377c80d828706da1642445cc6b163111ae2358b148edf2cc41538b390fe2265c604876f107e222c21688ad8fe2265c5f98c21133a2e3c604879116da42f43258b2091172cc43f88997107730241ad8f7e8edf20ec593437d800a06bc59885b903cb2bb40f28af485cb18ac86141e595e2295c4f08b41168e1d943c88997133a30247758ddf171e364c63582af0f8e1f1446985fb0bfa)) (q (ReplayFast.packedGroup 6 0x178c23a938f066628e473a48cfa70e232c46788e795ba2b0c56f86970d61233e51c8a5d1c69232e57a8ac515de1bee17f8697236d1b3e5d08af48aaf1f9404080211aa637d2211c4230aae002c3f280ed0042001402a8c3d002e005409987dd1721108e2ab800b01da001442c84228267004c69191b3002604cc271455780161f940768021000a015442787af175e004c00b801519be1ce429586490df50bf6005802100aa21447968c3d119606042ab87330d4e3e7417e8223002231da2abc8cb0d9e002c010805510a230f479688cf0aca159c03c80430aae182c5ba854f243d233e02a800b10a23cb446581810d9e00843f294050bc23f8c5ff921e91971b3c005802100aa214461e87e501da00140098075002a337c2ea87390c921c5437dc7dd23651b3e005805510a2008471386fb137d155e40e88211fda4d621c4c69504772fa43f841c5959a2b4ca57892c824f007469140a1817a23a2037c23b255244ea005cb3100aa002c093842d038a2c5c579806f01422b443f4931d08f22cac2fb8b01217a26ac4d78951134a23d464387650aa628dc4fc85b905fe0b9441c86930d2e2c7c0a18abd0e6a0dae36b8fe7196a3ffc75d81ff128a17620a1cceb0aa654641b5406f838a002c2dc8389164a2cac5808af3162e4c740a18765217a01bc4d681bd10de31d21c4c00b00aa049c20c9055038a2cac5808af30aa62c5c2fb8a3713f210b459880050fd248dc427931d0f1e1ebc3b290bd08f23c8c4d58163025e33ac5af8abd05ee3384a8c8f9f1072351c352869716d62c7c46186cf03321c6c6e441c5838a002c2ab81c500aa0e2406e800b0b720792445ce11039208c22d6d13f0461079659881e516621ad4465888b0b5a42f44d58c331afe0d7c1b08aa5075a2a32465cb15119e242235ac1a5164d0e260e2800b0712155a2d2d3871672373a1c4cb310016049c0e285a50712106400286b5111616b41e68309073e31a40ff820704e116b62d68e8691172ce42d687f08d6b154c58a8b471116265a1c4ca3b16322c9c391828686d733ac7cf94451a8e1a9408f8b6b0a86230c9ab43198d2e20e20e2cb310016049c0e2838906321ad402a87e911ce17dc496836b15fa1a9c39a89eb06be44fc54e894520be17645cc8eba86d72cc40058055024e07141c483190d6a239c1b586a70aa617dc3f490bd19b226ac23c8ceb186642a43f880bd0e3627ac85c92030dae1e2475d89451daa45721b5c5530bee24b402a87e9000a2b349c382ff1072202466c869313560d7c1b0847919d62a8c54590a90e7a011405e836b25aa1ebc4a288cb20a2067426488e9093a477a473c7e900aa2bec565855305fe260458986a706be2a8439b8d33245e417c7f387e1200a14347db46b5a386312c2fb8d93135633ac6438c330fe21c6c93585531a9622a434986b5272a3b1c2fb87e9000a0154473836b0f5e232a473cec70bee154c6a590a908f202f488086a70fd2067402288e901b6164c24792b309922514828436b8fd209bc3fb43198712071402a81270fd2002c59880051aae1ebc18c83cd061220fc5b380170bee0daa18cd26b00aa10643f480050632312c2fb85531d8e1cdc3538cd908f21b3c09788cb802e0daa367c6270dae3ffc75d4319a70e312c2fb8809135633ac61990a90fe24e548348697063220e21c4cb310016015409381c51606154ca71838915a60bfc1d986a70fd2001436787af1aa20d7c55487371a6648bc82f87e1200a143430d94728d9f1fa4427841d24b90ece8408fa921750e2602a87e9000a355c1e683090f5e20fc786411f96d621dc67988b904be0ecc08f83888c4f176c11185dd08ea1f84367850317463d8c1d341c5824e002c5988af500aa1fa40028e7b038a2b1417f862701021ebc4a9884f0876232c92e8aee91971a5c49687291b7a178c3f881db132e0cec47b93532869189e57a80550fd20014294841d109e0e1c57786a70c4e178c39a8fe71daa44fc4a246278d4e1d9440489ab18661cd43f8835f227e2a6c699922f090e0c3473243878f1e1a5c39487f1132e40dc2a888f6838b01543f480051aae0f3418487af107e14a2093cb31038a049c579800b162e2c044ba8937164a189c59585f70b720e1c35990bd135626b467581bd18ea22123d2c6db119643421c3c69d1656154c2fb8a3713f22c7c04a92250f4a26ac4d68ceb005606f4442891b219a2eaa0e2c0551662002c0938b1716022b8c5958af30bee239c1fb89d7062a071456883b1183226ac4d28ceb11ea34dc51b89f906b20bfc1c383851a8e04f404e82671e01239e3f488e693af049c178497596562bcc479cc092179232e0ff93ae907f04bc21083a0825304a47f0483b9ae6089495c47d583fe2512093c1271222002c59887f1132e30247b98b3100161fc44cb8c09024e16e40f2846b125e1fc44cb8bf3184226745c78ddf18121e446c68287092a2c6456e876506fb415c3e2412780162cc40e2916922b2049c3ea872f06fa45642a9835b15ca2a641aa85f7155e4b2466c47d596621fc44cb883b06f9049e09383078fe208be3949280838b002c43680550fd2211c0028e0108a1002e0e28055045e18ac050936504c62154598800503ea2ce43f88997133a30dc6ef8b8f060e144c0058ae915fe0d5441f400b800a2cc40e28055045e4d94131885503ea) (ReplayFast.packedGroup 6 0x1432087e910a6189c7f38b370bc109ae34e80050c820e7c92f83cd0c0a2af42ec82f709a222a44b882ae81b3001432080d90aae09ac1b982c115e62c045928ad10aa61a7417f8987134a0bfc3b290af18d6149c55383a915c60ba420d844c84df201c32b826e8583036400286410cae155c135880706e609bc20d884d05960b043c7884b0fb61f643eb80dd00fe0f3c39183870cea25844cb8b4724762ccc0e646758eca00143208c091dd6364c89282ae870f17340028641158a0bfc1af8a9b17e20954577804529160e1a2e6c723238639ec2e689970bab48ec93545cd98123bec635855326860edc55943cf95e22bfc567859d0aa60bfca72898106be22b458e437384d6001432080d90aae107c425884d0fb21f6c163839f07520dcc5798b01164a154c3b28c6b0d3a26b44d28987037a0bdc1578abd09a2450430285d886e703640028641083e2134163884b0fb60e7c3ec87d704d6201c82a837324be0f341e78605212a176403d84fd1cde3ebc0ed85991a7a4e549028ec686e7036413580050c82107c42682c710961f6c1cf855724321c8c1d480050c821d946358cc7135614fc6198a5124364f348a0426b800a190406c855704d60dcc59581a5964e399c0d245578fd21ec44234373800a19046db87b10ef909ae06c80050c82107c425884d0fae1f643ed812d26922cac11980050c822f64593869d16062bd43c782a70cae399c3918b470476265c4ce8495186e377c1359387297a2c8498290530f8e10b43b6828305fb151417188ed125109ae00286410106173420f92050e8601ec1b99095090e1b7a096c7d9000a19043038e40822f045c55e40d9825a0014429885b04d62bcc5808b2516562b8c2a9869d0eca036456882ff2122149a06cc12d04d62c94002879110a62cac3b2869d10b62b8c5798641083e415406c883507660bf490989ab135a359c1a581bd197e0bdc3aa8aa7157a13448a083d50c0a42542ec807b03ee4a521d9cb250d3a0bd4184834b157a0dae4d58be681b3107c0968b25000a1e444298b2b0eca1a7453786410b7203644278b39163e1f6c5e582fd12c225f44d68c45037a084c855426b825a0014429885b0cae09ac137d16922b2167435a92190aa616745a3899717e6328c5a3899518fe26745c78ddf132e302434e8efb05fe1d94391879115861f145ed905684d7001442d9169000a216c429812d22b209ac41a864104de107c82a8b59167643449d081ff252909be59c859d0fe2265c4ca8c0904c6154ca5e826f1bfa484a137c2f5130d09ae002885b22d209bc06cc41f000a190442787db0fb2214c82a80d905860e7c135831900220a8c3c485030bb10c663eb8f7484d700143208dff0632425206cc41f000a190442787db10a6415442d808304d60c6484a8df300f6422c0ff80d886330a7c5a442fd800a19046c98c6b0bc60ea44f7426f835e001442d8853025a45642ce8641083e41549c38b390fe2265c604928104c6167420f80050c82213c3ed8d2703b609ac1618871073d09ae20f80050c82213c3ed87d700fe020c991807b212a2d2413589f2835f001442d8853297904b6002885310b619043f48bd90f6248041648087270e04b45798b0115a22cac5718b1f0aa63c82096c12d028745642ce9168825b45648b480558aa6015407582ff272103ae0758c6b13560d6c45481278d2e2b7a075c0eb0762260456f40eb93022b3202acad305fe0eca005c12717450016005802101d61a9c39980ed05fa01543f28005025a09bc33a81af0fc2251418c81430bc6088c085836b15ae380c56e436ba95e50443b2872c8287002c01082fd00aa03ac3998005025a09bc0d787e10d4e1f944a283190aa219d40a1815f08f20dac56b8ad915ba2b942cd8cd886d71d94a08414380aa002c010800501d604b413781af0aa219d40b186a70e6603b417e87e50b72155c56b8ad91436277456e8ae515861ac42cd8c1705fe33645be89ab134a11e44a688f506d6050c55745578016008417e805501d61ccc002812d04de06bc3f086a70fca251418c85511bb6504451c8ff906d6407c211c47919b10c66353822503f2440c36c81d90a1a0a5c3c4426f8d4e1ccc3f287f7175e17520d7c00b00421f9417e80eb0e663f9c35380550bb217845cc8ebb02465414033412d8fca03b4010895310b229b2075c00b00421ce44df812d0ace1f84137883d05fa002c211867501da008402a81af01d64e1c4678a5d29da54942fb911a835f002c07682fd084619d409685670fc209bc41e802100aa06bc075ca5d1c5203aa0d7c00b01da0bf49c3812d0aa2232c2118675119e159c137883d0f1e1f9402a91c30632042c0758ed1285627fc6c989ab1c363fc441c83570d2e2a8a075c08101d606cc0c5806302b211d2096c2fd00164e1c211867501da008402a88cf025a178c2ed810b035e2974a7685f729f504b6005805505fa41447cb826f084619d404080ed0042155c691810b025a01e40b49387119e0bd41858318919f239c56b43198f1e4e1c3f283191da227fc396942e863306bca7683190e5a446a2abc78f0e724e1c24e86ad08ee131426885b529da239c7b289ad037a3cac1ac8bab15150c665638acd06322b4a137c00b00421ce4211867501020bf407687e500aa213c2ab826f03021f742a887e10aca159c3888dff119e)))) (q (q (q (ReplayFast.packedGroup 6 0xddc3b28081146e001432080d9135a093c0de8b39055e0814268854b0666450430294b126d64ecc37c868c81b3002c07581b500aa2bcc5958953076603620dac953000a19041c8877c8253096410e40eb80aa00140758b250f22214c595876510b62b8c09481af9f7e2a9a094c05513f229bc579800b000a216c571885316562c040758b25025a0bdc55e82ff15a20c0418182f50f221d942898a370b7206bc4d589ad1c36359c0de82af036a07d458f820506660f548a0812909161f743ec87a4849f1d943c889ad037a08746ef89ab1ace234c5f19179108107d638e916b11a63be486641b58f2228dc4fc871b0e86234c58f8ef9141906be02a89f914de2bcc005800510b62b8c4298b2b160203ac592812d05ee2af417f8ad105ea036604080d91b2631ac2f183a927ca41146b9412d8f221a742a987650a26001432b8efb115246dc4be8971135618042ff821d18d6149c16d9057077e4ebc3e48cf3036a23544d940eb8fd2002c3d7808101b203ac298800b134e001442d87e90c821ebc427932100aa03649d7898302522e2409880650cfa1a0489c85872596459c26240eb80aa001442d8ae30e7a3c22005c05501b23c8c005847515a20bfc1e78af31602154c0758b250d3a22a44d58b2b03ea529a075c05515e62c042a980d91e46002c23a8ad105fe0f3c59580050c821fa4423884b225e1e3c57183b10eca202c4d580eb11521a4c34b934d06ae2c7c55e8aa7245e34cc3f09404801701540058ad100aa001442d8ae310a62cac3b2852713562bcc5808553269a0bfc1ab8abd11522a9c34986970f762c7a005c05515e62c042a9812d01b201547918421025e00144298b2b10b62b8c57986410f6e0ecc42787d9001504b602a800510a62cac06c8f23070e26b40de89ab0c82108482a812f0eca216c57187e9246e213c3c780eb05822c7c34b8bb11152096417a83a681d726b46ef871b17be1cf45534055849e0014320826f01d601544a98aff15d206bc06e83fb010204b406c85cd06be0f7c54e8b3306fa1142127c0d9025a03ac0d7805504de254c1bd824f0b3a154c34e80050c8203741fd85cd07be11442f1837d144a52e2228c081000a1904099884721921dbc475437d900e178c6f985a505d616b4870424f800a19044a980dd07f639ec1af83df1536152c532806705d60804a109451049d0dee002864101ba0fec5788acf0aa6167417f94e513020d7c1b08b1d154a2a3489f942311124ebc06780d3236200ea137c1af000a03ac02a895304de04b2099c52f0a6a02040028641267639dc346405581d603641ad805502664a8c0fa8ad8826706bc02a80d901d60d6c099431986a62ab2099c0050c82037418c87d902661f6c3eb81f506f504ce0028641002e0054099437b95862b5c57082ff0aa6167477d8b3b0e02265c9178d0b15bd0c663db884680ab03641ad80050fd20154951912f15b1015600280d90fd20c6432080eb109604b40d785530b3a0154897908f002e005417f813313021f741af8db30c2e1cdc7d840558b3a201c48e80550d4e2cec38087371a6644fc4a29404863314a48978ad6825300143208128835f036409680eb035d0b6e0028641260106be0d780050c8211d41bb876505b60d6c1bd84191412212c42687d90f1e14d42ec85e30c0a37cc6c9925f262a26b41cf81bd04b20a4c10e8bb106322c721bdc76522b2294c56c89dd15c2154c2ce8791168e265c6048eeb1df6364c6358295043a0bdc0a4827f078d0b6e3db8eed083221320d7c475000a19043f489531096005c009801508323a42075c0eb000a216c8b440eb825a06bc002885b06b62b0c56b87650aa616740758ae10d3a1c8c3c88b471a26265c0de8c0911ee08741bd8c6a81d704b40d7835b000a216c56b859d0aa61fa4002885b15ae2b0c403864116760bfc38080eb0e6e34cc3538fe7227e11e44a28e5d19b10a563bb8a02835f001442d8451025a0a540d78513000a216c32b82db13ca2bfc9be8ad90e462d1c3b2837c85b704b414a81af0a26001442d86570b72155c1ad8ae114a627743b2869d0e461e445a3823b132e124c6048eeb1b2631ac157821d0c0217fc26c827f05b5155e4f08af115ae2d043b28791168e0df64cb899d1812377c1be4451a2d2001442d859d22b10a560d780050102216c14a86830cfa49e48a680450e010a5600281af10b61c0406c808127ca20ea0d7c00510b6036432081af0f6e3bb4210812f052a213a0d7c00510b645a409680d9035e001442d915906b6201c0028641084241547d1812f10b60e1c4d58c3324761c6c39482c115bd0e1e09780050c8231ac6c983a90bc620fc3f085da835f001442d8eec825b06bc0968387034a03640d7812d08a104a66f985d90252176a23ac0050c8210840978e01052b0a543ec86050bb511461c38b2715ea2c0c2a98e67000a1904a5e8b47083207d450489971096213482a8f0d17e61f5c3ec85350bb2178c3028df30af2497c23c839f04da49fa1c3c0050c821fa44a99283109504b60028641070e1df40028641025a212c315855907230014320812d1096181c6db853526760e446974387879e001430380d90c82254c1c380131a5e432c2ee81ef08e90f3e0028641025a212c303818126b207bc9af4387800a19040968db701b23804315845086e7257c18091ee8583) (ReplayFast.packedGroup 6 0xf343ed8cab1b7e24d42cc85b10fd608c400282a7012a1ad487f85a4812b2bcc5928b01012a2c5a0d2c39111d60f343ed8cab0fae48bc02282e9088a110c0098e9d126a151c59c85b109921fac23c8005263a50c487f81a486f7011401e8dff11d2110c12a42db808a1cf496a83af05b625e43eb87d90fb6127496c941685b7011439e92d5075e25e4356849d0e1e1c54165837b19560b6c597437b808a1f8418492d907be0cec100823d00ce068c07f844b030a10aa16dc0450e7a4b541d78979093a1ab452e837b1646505c3f184850aca132457b8b11160a15342f68eb505b50ebe52e873d06f62c8c022830d072232ac19a9417165e0ea41d78227255e151c24f84cd099216c423c8b1b15ee074c2fb8886875f2cbc596873d04aa0b4417487710e52395c957878f24810e46074838d833a23a21c3c49d25b10df63538dd886f70814966928a85e316744cb8995133e2fcc63f89511c6e4b4c332847921e10b6e58d8b2d0b3a1ca43f88995133e31fc4a890e513ce19a2143c81d0a121a42137c5551621093e1f1885f103d088642e881f103a0836307907e84131d1494541b5a99e04b668e8020810f1f9c043410d9f2a0b9458240b3821a1874002812d165a2cac58f8c5d0d2e26e4059860710c22c046298af30aa615c455e40b3800a2cb43c98b1f0c3a31744db8eeb195226e434b842d0b722c5c05986e115e642d45798c8713f22c0459885531fba22a41808a7881671e4c58f8c5d136e3bac5d88ca91376377c4dc8d670ec62ce459286fd1ef21f144378991197e09ec171854108be02ca096c10d085a187400285b9025a2cbc5908fa9036904b6086820d025a2ce430e8005044208245914221967210b430e85b9036a2ce41318005165228fc58d8af708121e441af87631b0e08ec1438d3d1d42265c4ce8541186e377c437939d0f8e11f414182e31c9a125a106c10d0c0e2184629861d041a4e5421685b90e5206d2106c00512b504b6086861d000a04b438d8729164631744dc89bd12a24e541f18c8719d62bbc58985a7164627c4517861d147a2bf41f692e7207e154c88f848f01ca0cfc4548d470d261a9438781df204223aa104cb1315de4fa462e41b58f26317409986970ec626e44db89bb0dfa386c7758ddf0d7a32a45d887c504720a0c28a90cd05520822096c0050c3a2cc43f88997132a267c61b8bf317da31fc4a893db18ba2cc451f8b2316362bdc7ca8b05273a34f452081db01ca04b45608c6913862b52096d3450a35045e62e85a1193d043630e8005025a003408681b5165a2cac59288671372321c6b38cbf154e083431f8b0115e6154c68c8a8f0b6201148a58677192246d408b420d800a21ac13741b5821a04b4a5e891105e2190c30e81b510ce26e461987f1167616648da867b04190436096861d000a16e459c824f13f228dc5378b2d181a2b8c58f8b250f221d8c4338a7124121bf44ab89b71376088416f851d08be23847758ddf17621f1427484d9123e2374451805320c604341d78e44849f04b459c861d036a219c4dc81af986615aa096c12d035e1874002824f15e62cb462e89b9190e09bc435867b0ce6190c58085531a320b6a1b9c5150ea9093e127871b0e5e0bc431f86430c3a06d462e89b906b6321c48e82111532089c0228c8516750bc6002886b236a2cea127c005049e2b8c137886b0cf619cc321835905b70b6c54742c18d4e1cdc160922e85b72b8c1ab914d008a2a9a160c7db071909be8da82f0849f18740028b3b236a21ac33d86730c8606d462e89b91866083693c87f1229a07d402294ba83eb2b642ce8ad6835f04b430e8005035e18fc32185cf03ea0a6c137824e83eb001430e81af0b9e195c0fa820d0c3a1a5c3b181b518ba1e4c09986fd137226dc4dd8e1b1dd6377c9a686bd0eaa1d5c3e28239050613ac0dc85150a8a07b4468892884df1c6c3948af3165a2c0479186970ec631743c98553044e26e44db88f7190e3bac17b8d190eae2af45478259008a387474b41f58b9e187400281f513f228dc5798b2d181a2b8c58086970ec6317409989390aa61bf44dc89b7216a23dc23e82df1c360dca135d1ef12bd07d630e86970ec606d462e89b91c362cec8d186bc835f187400281af03ea173c127c729041b2bcc5968ad10d2e3f4c77b41f58b9e001430e8ccf062a16e434b876303ea27e45378b1715e62cb46068ae315a231743c981330dfa3bdc4ab82df1b5226f423f847d0ada14544a890d483eb1d8c34b861d0b7206d462e879302661bf44dc89b71376386c6198eeb1bbe1af43f887550eae1f1414182390cb213ac22d82670a2a07b442184d8836b00149b041af800a21ac10681af10420f6466741af800a17245bb8011052e27dc1d18a3d085104ce34b85c6825b52f4595400b9a7a1a5c6318b2c800b00140058803138e002a075c2070db103662a58eb880ab1cdc82f400b80aa2bcc5808553001603ac4a981b516561d9459287910d3a001432080d915a20bfc45491b712e226ac2f182db0266432206cc05515e62c042a9800b01d6254c0da8b2b0eca2c943c880050c82036457184191412212c42687d90a6a176413585e304b2364c5d4821c81b3015400580eb036a2cac3b28953164a1e440d7805513f229bc579800b01d606d4595895316022c9409682f7157a0c0418183b3085a)) (q (ReplayFast.packedGroup 6 0x184a1fdcb310bc61c6c06e861307120f8c2bd844f12562fcc42a8bed132e3ad462e87f116590fc65988ae915e62bc40908aed168e03744ca8aeb18fe43921d9c18501ee061c34494630a221e0c3b08b310e3610b41f1918708963ad413182d1048e0ccc17a809b071223dc6d6897d26fa1f1a04dcb3115d22bcc578809b15d90c5e0c280f7017a1d143a1871b01b60c5c0548485098e14fc2a685070a1213f4a3183b307c6208a1d9cb3107e10c5e0c280f7030e1d143a1871b01b600740bf831716620ecc263853f1fc6141ca3183f186f60fc43f88997132a2fcc63f83cf15d2439457543cf87120f3c2bd43f195e62c3458090e51b5e47021d9c17f1662007406d83f116ea518c9da83a908e90e262aa855315f10dee58b8b1916260ca687f892c862f15342638b750d1105fe0fb830b07c60cca07cc0e9007a011407c8081111205fc00e8ed682ff00f407c819d126a034c05e80e9008a2224040914b02fe061406d80a9062e078c26581db065a0804197848f08de019c2a685070a12518c1d0882304c60ca4a968eb513c652cc059859b0aa632049ea94ae86532cc42ab40f981d200f406d804501f224d404a837b081206a4601832920923a7c29c80ef00320c3465581e30462076c12a8449087a21341fd4329807a0dec074804505d2384412a81f706510c5e054848507be019c175838881d300f4022873d0ada03a4824849f06f603e606780ee81d31cf402292d5007a03a40c2819d00f224d424e80d3099a132c28280f787be2e1c033403d808a16642da85b101ee0c5c39e92d50a5200f4040855907520f8c2b583de807b011418b873d0ada0ecc07b809501f216c42da9049093e00f41ef8587067608f438a87df282d161e1ef80ef061a32ac4328454807b0c5c39e8045007a02d22b6c22705d209522b5c0db01d201e494c849d25b2159423a455981ee0c5c39e8095008a4b5407c833b070e4124074818500f24a64225849d047a1c5205ac49f0163151c264403d81ee0c5c294873d008a4b542d885b5090a142c01e830d016a02c4655833507e216641d480db0bbe11d2294c52928450ece18b80f70b6216d42cc80db000a0ecc19d83a907c60f7c23a8529891634ca23ac4750a522c8480c8b2a876716d42d8859903b608141d983a907c6001406d93090a5343fc22889ab190e146c4968b0d1602439458b451b96122c4c8728afc87670c5c39e80f7012a011496a80f9070e0ecc11e851b08950ece95a904901d201e494c9130862f0c5c2cc85b50b6203dc07c804508120ecc29488550676076c00280db0a36112c12385578a6243fc2d28b0d164a2c7c5808b17185a455c8724531964e2c845958af516062c645878d0b05e3179430f82f08a53113c28dc41d21d203ba1d9c317000a011420485b10b6a166406d83a907c60ecc0ed8b3908ea1fc49988af3161a2cac58f8c2d169a338a1d9c317008a03dca0f83b288eb265c4ca8c0918fe11445818b1921ca2c3a228d0ff10190ece0778a310766107403f8231049a1114850884c87670c2c19b4317808a03dc20485b10b6a036c18b833b07520f8c1d944098e8622221d9cb390166278ca5993ab2476265c4ca8c0918fe436c039431781b616d42d880f708a2076c102840907f60f7c655830d01de061472a8247062e0eca228c7df259a32ac0ed820507f5102610281db0b6216d406d83fb03ee102401e80f7008a0f8c65587e101de061472a8247062e4b62204c20503b603dc2d885b501b60c3465583fb967202cc4f194b3275648ec4cb8995186e31fc0398f291d262ca21e7d0ff0bca2c3a1d9d2dd040208142da80f701f2166402283df00ce05842f18b390766132423c839a876716c42a7808121ee03ba1c4ce49070f020c03f82e904aa01dc225437b808a24d426684cb034614141b6c3df258e019a18bc045062e095470881c9065308c4041807f07650c5e24780db06521114224833b223249b46df893503b62ce41b685990b621f8418683091462010423783171d6a425c69e8b2d15e62c943638b008653036c04a80450ffa0db4186830b03c603bc1948185033a113a1b6ccab245e2ce40d2d3ab0166276c4f140b398462c1204ac04511d6025412a84451d3a02cc3f5804511d6025412a844301fe0ba43ed87d7245e32aca0b83a9066e07dc1688437088a3a7449a80b306da4124077801b034a38b4871436d967216c42cc87d90fae03a40c387eb007a001442692d908d211bc309878f091e12ac288876106da2c9c590838916550db659c8e56816723ac022809504aa110c49a85b101fe111474e82e90fb60cdc0fb83cd0752505c65587d7245e1f643f482db016641240748387007902ce24f85470c921c4c264878f0a7611e418b946f263a3ad47d490ff126502563ed833703ee23ac1e6941719561f5c91787d9008a08f40598dbf126a16c404a87e9044e1c3496c837b072210ac4328452812b1f6c19b81f7012902ce3ed833703ee23ac0d4819d0872111c74e80b30462020c16587eb000a193c42640b3808a1f6ca0b833703ee06a40ce88eb088e0f3c082859919561f5c9178e9d079a0ea43f482270e121c3416d807506da151c9c3853d09921874326847901664c74147840b03890f3e02280f9079e089c38680750a8e13321e7c231010636c41d9c4a3075f006c077409591d6) (ReplayFast.packedGroup 6 0x23ac07c87df0fc20c340ce817100f628f496c848f001a3ad459c90970ec6002a161ce1103ee011412a809b07c6021407d838704610b061f185070a12208a04dc09b017a00f404285990b6a16c4022840911d206341cd80ef03b62ce41608b2716422cac57a8b190a624e4c34a8005133e457c97f89510aee19a2160c045081202142da8b390b620b0400289e3275602cca598d870bee265c4ca8c0917da20246c487710a3d0b06022809b017a102404285b5167216c401e859911d206341bd82c10fe2265c4cf8c0912a20b0a1cdc71b034a0dec16087f1132e267c604895105860ca657a8b03161e179464b42c3a1fe19a466a8ed285830dec5798b0d16562c7c58087712266187c7d68ebe83cb262c4c18941140e24b2058c485002e126c0584171810a16c407c808305960b240a0884e81df00f4474833b0886384204dc0450812026c04285b50b6216640778b3913c64eac05994b30aa61fc440d8997133a26545f98b8f17da31fc2bd85f70cb62c84597936700e605c462040ef810a16c42da8599000a2ce41bd80ef16562bd49c98c7d079d03be1bd8b391d5203bc3f8899717e60f3c4968aee81df0dec5798b0d163e1dc41e78c4d1d7d026e04285b10b6a1664022809b091e10240774177962e52ac2fb8c8081df03bc59c800513c64eac05994b31b0e154c4cb899517e631fc2bd8fdd0bee4bfa04dc2a503ca026c04180850b6216d42cc8045081205da152c03d01a6068c47441e5808a1024022807f010a16c42da859902ef05dc07c817705a203bc59c800513c64eac05994b31b0e154c40d8997133a43f45f98ddf08f215ec26485f70a7e4d9c3e540f9808a222c12a409b810a16c42da8599008a026c009840905d203e40bbc1a501dd03e60a0825500ee03bc2dc800520aa4eac0f280b28137011404285b5013603e400281a502ee01d46428ffc82ef00f402280ff05d20e1c1978e1081f302142d885b50b3203e43a180ee81f3011404285b10b6a166444480ee8137011407c80850b6216d42cc80fb08120db404d80ef86f62ce41cd87f1132e0ca45f983cf1dc5026e2d881410b6a011400281a51ffa1924a6693a1090a445c2ec4085807a01140828cad193202f40c6809b076603bc0bb808502ae06946d8417781de0ecc01e8c99033a011439e82c10ada005c73040859b621d0c3a2808481df00f40228105019e0a9464c819d076603e404d818d017a03bc6568041093a11c4237843d02ee1d141f84177807a32640228105019e32b4077809b054a0ecc0ce80f900821274238846f087a05dc00b82e9091e063405e914b03c60954444853f065e0cb403b82c3073a0214131952d1d6a02cca5989e30aa6206c2cd898d27aa2b5221ec157034a1764806914a876710f4152809b008a00f408280bd01de32b41d9800502ae0694598844905d6019c2a384dd099e11e4285848b0bb24eac59c89e30aa243f2224c43d007a0114656810502ae069406780ef04aa38440e4803f040a08049d7849b08da4b64033443d81de011439e849f099a151c03383fb84020bac70843b3810600f464c819d008a0ecc3a28e9d206211249da8e488767026c01e8c99031a011408280bd195a0fc4444808596620dec59c839b076602121f8cb310e361d0c042837b07360ece3f88997132a0ca45f98c7f079e2ba4575858b25a50e6e5988af3161a2c0489983cf0c3e3282152c09b007a32640c68045020a02f4656861d054a3a7c29b852d0e361d0c39e8745034a131c23c8b3106f60ca43f8933115e62cac58f913328350ca64cb899f17e625441e7866921fe2bd218bc2b516110a9601e8c99033a0114656814081f307dc95b8014813700f464c819d008a041406780ef195a0f8c0bf892701360a9418b806704020bac708873d01f20502152c49b0283193c00286528137011401e8105019e03bc0bf8927195a0a9424e809b001b00140ab921d001a08040f1409b807a011408280cf02fe249c64c819d0936005c174849d091e32b404d83f7083601dc75a8e050282093459c8b3103b6425c5988d3d165a37bc592409b807a32640228105019e05dc0bf8927033a126c00b82e9093a123c1f18cad085a2edc226885510be3ad4598832903b6081459c8263212e026c69e838923322b42194c045007a0414067817f124e32b464c819d0936005c17483e3089a217c59888551d6a1274247842d1c220ccc38d874305ea425c04d838913023d7459242a5808a00f408280cf01de05fc49383e3195a0c5c0338201280231a41758e110e7a08c416180dd054a011411880832782358c05e842d1c221c6c3a187451662026c1cd838921fa44ca18bc485098e151c9e08507104503e6041852d0462131ca00914481eb143c30a40ef81a603a60d18934810b0c5c57a8b3115de0ca4579403d81d203e43a281a50e861c6c01e80db008a02148a680ef031a06a407a830d166232ac1bd831715d22bcc5758b6321c90c5e598837b062e2c3458091330c3e357487243178fe2265c4ca8c0918fe146c18b8b030ee2373218bc7f1133e25444ca8c7f132e2fcc4ed90e5091e2c3c87f8d4b1cd619b20d2c0050019021607c87450e864b7438d80e9007a036c022808100fe06140ce8187126a02f406980f700ca0c5c24784a7095a128c23783b3010a38ec8f681a4810b0fc41fd8085176e))) (q (q (ReplayFast.packedGroup 6 0x4c00b92af16aa29243cc8657255e004c00a801716aa292495186290886010401d808910521c6c4dc8db1190e16d423a847281134a8c9578629105226e423a8d67011111d69518015002e004c2a9898e81134a8c4698629002a004c00b844311fe02244148f8b1372321c2c8847517261baa23ac6572546110c00a80170026010401d86951b661cfc6d885b508e7350c890447181c227ec794446f8c3e357a236c55519de462a221c4430b32005400b80130076412403a898f2546166c2cf8b672242041c0d49071123a11461ab8fb0889310641d044439e463bb400a801700260d7c49f844186c20d54890800d1f8110fe31987991bc220a221ec7350e2510de57b85f7165d10268c3824f1c8603d20b6c16d10510fee3f386a71e860fc69078714863b1e646b6417f90c616bc3a7414794be001453b409f98122fcc2aa8ce3101215e4145814709f233cc43e80531162242c04f80cb063a3f240bf409f800e027c6b2417f97e63e7c0bf8b6a87db08c454543db965e188c58743cf9876462a1d9c6af1f4640ec03e923e873b39fc597439195f62c0c2f38af8871b28745d6438995f6154c576437b8c52322a197cf95000a0b0a093c401024d0cb6115871285870b0c1c48ae885b741ac674946485932c243b58b0e858b100456d42c387123962160ca8515f6356456c42a595ca17b456b429f965e4d9c414424d90122034277813f2485091e5668991159d08f65ae9465105508d6187887e846303842d190e4841f2e6c3e38edf050608d44e4420395de2c242f28b1283cb43fc5878b190bca2bd20e2c81f103a0f6c71d417f85f605de35288f682e3123c70c413795ee1d1c84340ef9166343a058c2c509c502160c38140807f231c9e7401f808a15b401f85990b62007a01fc4cd06361274953401f810a01142b6800d007e02c403a819d003e0bac708829f08a9007e022856d001a00fc0588075030a067407f80bd0302062420e80851d3a007c3ee86ad1a4603ba00fc00d007e01142b680b100ea06140ce80ff017a06040c4841d010a3a7400f87d90e1a19242f080ef9d6a3e3c62e89b919d630cc83b803c803f003401f820f1c2210dc022856d016201d420b8185033a03fc20e80851d3a03bc246801e81df02f48e1818103120fdc03380d7003602bc077870f091e04dc0b881771d6a2ddc8ff417781f62c8c5828f950ba505c65798b1f160252ac2904137826e2bcc5958177160104de4ad80fb25fe35e4625892d0c523d9a07dd39f01ef321c619901907d903be3c7870b0c9213242868b75104a17741bd8eb501de2fcc01e83cf038a2ac45758af51f6a2bda058c25504a60bac107403f8d4e00fc3f4841d0c2d00fe46380450ada0b3491f84170161007e03a801f007d02c60428e9d008a02b4353856d001a10ac0ce81850312060407f80bd00f2033403380950916132424780b081df26dc4188f8e8163122c353837d20b6143c2ee8eb5016226dc84d40b19d6a2fcc604803d278a312c62e83cf13722ba45758c8725a50216022856d001a10fc22082551c2201d418d8185083a16d42d880ff10ca021410786a7012a007c6ff80ad893a121c264409580ce3054728408580c2080c06b80af241a02b426487070e1a1f8a01ecaf322660e242bd401f819a0e42006c0850b6a04dc15280f700ce00f400680450e7a15b42d88599003e033c1c880130a5223a404a80ef0a8e127c05a864903b611e405883a90872111c07d853d263a187442493051d7a0b6a07dc045001a0a9407b80670e7a15b400f80cf0722004c05a847901de076c29480850b6216d409b85990f5e0b6c98e93051a7a40ca058c01f019e43a200fc137054a03dc033800d008a1cf496a856d010a16c42da859901f634cc05a80b1093a007a07dc73d0916121403e801e816304dc15280f700ce0034022873d25aa15b404285b10b6a166401e8d33016a007c05880fb0719007e4c48079003e00fc4c589831282079491f825524fa1ca4002878f05a23b0c95740fb810a03ec05e82a501ee019c022800d0e7a132429f85b11a66192409b856d0b6a1ab40588dc307361f642b28a2d0e2a1e3c0b8832f047a112c22a841d10c905c604285990b6a04dc2d8837b001a1cf4708833305a20ea49c387c912fe25f46758c09079e114457a4137854a03dc033800d008a1cf496a856d058205c40678927093a121426440f7801a1cf41fd400d854a02142d885b5007a011404d800d0e8612dc258813706da019c07d940102fe4dbc07b413787c604dc655926d061a249c1cd85011d9904de0d2871b07c6166407d813705d2112c16484150836093475a81db073904de067817f124e03ec0d283e30b3208c4161832d0c9a091c6348333049a04dc3ef87e1031610fc78b4247834a0cb475a871b03b6091c2258417073b0e743f88d3d132a2c749499274873b2c9458f86cd16590b0e067817f124e03ec03283e3002e04d426d839b0666091c161844a87371f7c3f0847685870f8c123845510aa2854215400d81360f8c15280850b6a011400682eb05d2019c0b880cf01f605fc49382c1090a11cc05884c908e20b0c985832d90aa107422742c3865a078a0b8c3e3007a011465588e924da0c340ce80b1124d003604d83e3054a02142d885b50b3200f402282551c22076c102820103ee019c1618cab11d2) (ReplayFast.packedGroup 6 0x178c076861308e61c1c381470998ce2a12383c0ed0c2611cc8d3470395b22abc6ad8a808df314ec85081408dc715a40b446df9c86207a366cab715f6348454446b5956a2b6c5838c67150d1ac658885552859107e210841f00251a3e34684c301da2b5c57685e31d3a2a0c80f8ae90586357a346d0c50cf51a0e34e82f708ad19ee0768eb4898703b430984730bc604841e98b7f10be143c3d4841909862ad45838eb51d3a2be46ad8a86898703b430984730242217c5df8b7f0a1e0f4c3d483f70832130c2aa867b16362adc3cc82f71d6a1a063a588328cf703b4309885f16fe143c1e987a908323ad4090867b0b5203c407685e30c2611cc42f8b7f0a1e0f4c3d483f708321a044dc882d0b8e2b02340c5a90aaa33ac643907d1a862aca33dc1210aaa03b4309847310be2efc5bf850f07a61ea41fb8419098619ec53e8a9305ee188c5ea467b81da184c42f8e9c89872c545858abb1652188c41689b919d641f426146778c46366a33ac3a1262a054c033467380422bc4585800f0bc609dc814429f853e2c9a336cc4d13bd196e3538cb50db2143489e4659817a3a8c2bd464f8bce3d2475f464d974a2b2a2b0c69f0ac1190620e841b002510e621c92a48c571abc1148e6f0e21189e2058b728c2f1dc42f68da2835b1cdc0d645d38fc244722e7c809165d17365918b130c462c222e4d12913e116de4ef85ed1a4909d60c3914c848b105c1cf42418e1e090438c423f882e004a005c00d00150346033861505d65082005c3e3001608fc1868cab0666034415080670a1e314a11fc00b07c608fc88c8c530a1e390c1b6423f80164a74629400b8e7a002a01ec5670aca01e2005c81510c2215416a83e300161f643ed88eb12f60ccc05e94d1054200f487685de807b522c11f8b17151e2c0401e8b0d170208c211fceb5289e03ec4ca8bed18fe20b41fb8bb70816258a07dd0190dfd002e005885507c603dc07d81ad8d4e48ba07dcd33090e01f207bce430cfe1e1a005c8550a1a140c00580f70fbe1f84347807c81ef002c11685090a1a018c43082d50b6e21541f18cab0666534483081ad048a133a005c2d50efe1424281850d00ca018c43085b710aa522c40a83e30ec2133c262848f093a01f4655833329a203540fb823f048a02bc00590610fc6177c13a87031d6a172416783f701f6513a005c1db2916004c4b283a51daa3ad42e480f7137203bc394800a80fb1f7c185830d26e101ee3f3873b1e221ff203cc07900fa01ec00941ad81024d54225844d10c206b22e4cb2d151e2c345688b010c66156c7a345c7865e2c144d18b81070116b63198b0e8b4b21845fe844e8b17001457c458796261cac550457796121cac54f456b96421cac554455990b61b9a148c29105d9155e3e78039006a165a2a3c555236d14e68738bd721d514c6573800515b514ae46f89a48a4301143a18205245e44fc34d8cb50fb60c34243852a856f20a415b882c8a3f0f8c227451b8b4219a2280c7412a590f760e28c150c220f7441044f98a1631da263ca43148e3a7453744a7a642212429d884a88e7131c2398019094e217427c83d9061211cc055833489f30c241ec83a5142a018427c44fd98b215ea27cc065052e185467844db92722a72266cbd70421131e2538851020112de2d18d5e896306542f291c124f6170c2e08517023a117c86388b888e711cc18483d9096233c425b83351c86035225bc30907b20cd42588cf10f020f6423994d112ee2852258c47306120f648859174894f12c407684a689630f6440f88210a1e0c2400c910b00ce41840559232894f0f6440f88210a1e0c2488682972216019a239c30907b20ccc19a80ed01a6033c239829300ce129c40f850f1041129e18483d9066a033c19980ed01a611cc0e5829310be214444d8309026a38342148da088e70c241ec847289370e94246ce0d08eb072c7644473a4c63a5a228cc870461112618483d9103e208460a878102a650a40ff8a14849f214412783e3240e461c22885af0891114642887e518f51126224844f1e5a05647394449883a106c8878455053a0bb2220c7711d7d08361f4881e84171d8c577404189ee15e2009c0411f62004c1af8f2281131e44105407590a64414106881e8083010448e80132291010600984411e4500ee3718017918a19a200ac7e10891004e00a8013002e01045b38089123a11cc957840108a2262c42e8475128200ec3f38c1312723ec201dc017002a004c23a894108e64abc044891d007601d45248799232241c449f447580822d9c00a8017002611444c5885d011224741ac8c8322411146044891d100e11442398089002e0054009803b1a9e1d0439d94cc88e701045b385af00822d9c42b8df0888743ac3198e16811301045b380150026005c01d88e5224205fc3fd4041802a005c00980410076195c04487e50886292439c8472888702243f28657002a005c00980410076110c239cdb108ea511c48e4443a54602240028a610c3e156c3f286570282110c00b801500261cfc4a0869508e616d43fc912108ea24747c18d07127911d6044800514c2005400b8013131e17942da91212546187c2ad84431abd11ce00b801500261cfc4a086950e361e443708089000a195c0a0847313161edc7134473802e00540098941008200ec503927d1ca639ac3654089802a)) (q (ReplayFast.packedGroup 6 0x843f3839903660014080804319662e5c72186f70fc6159403c885f10422ff42848bbf18a60f443158087002652841b440878102306c8ae404380420e640d987e7000a04040ec87330086305437b900b10461b643f187d51c71010e01081d90e660e640d987e70086044400e80871836109c2ee81d11bfe053c0a88339059d021e00281b303b20084088822d0e661f9c1cc80430202021c2ec82230fc2048c009862b03fe47a2043c1b300420e640ec8111003a08b439982bd0392407c00281010c3a050451e8ed502fa048c973855102c2021c16d914f29da02f46ff882d196a3dac4dc41c980421ccc0028151102e177436c8a3d03924b9c04342bd80420764128c7331e9908b6010822990ba3cca088c73307321f9c088404380421ccc3f38005008604464a285df1daa17640a88c1b1f3a21740a040438e661f9c0fc822d044a010c881811109521ee415e825083b300841cc81b3000a04040ec8cbd10ba08a4721882302a217742ef8565147a01e497388e518a108a6002810103b232f442e8021073206cc1148c5087331ab435780788453008439d800502021bdc3f387e30452251411682250f7204420ecc1b300421f9c00281010766035437b81d916960e621d9c0631c864fca0ecc1b300421f9c00281010dee07641ccc0790aca37120ecc1b3000a040437b80d5066a035401081b3000a040437b816924d2019c39c8021000a04043f386af03b20e640408c1b1a910e663f386c3094a2002114c00500fe28f46a441d980421f9c0ec88170ff9076601080050fce1abc0198511100212ac05a86c2836700843f3800502020ecc4118b97138e0e4c03184df1c72035403c807d0d5e2d2c27f86bf000a00843f389c70726137426f80790d5e1b0c24783b30d62208c0808b971c7201f480f81690bae17442a8806309a210940d980130ce208a40ec914f0f1e08f42918398876700843f380050a061ce41c9c3931bae0ecc05843938a6a1ee486b807f20760e4a484c66b1b5e350a47fc3a51c1a09c21eec85d07b9239e8578a948ef32abc17b90af153119b687f866d19a514ae29585c287fb408c57242f3955e24e455c41ab83562a4a02ec779077e0172167c3fd1502358453e4299a5de2a820ecc2cf03b20a6417948e5844a044246eca9b215e2bc22d5d1a70b55234e5468b0b162a41ec55d48d195922b1453f907d1559233e26a925091972a7c3198aaa9167183c5fe48ad96161554578489b96121554577488b953e155454d48899bda2bfa3a3c74715ed11b62f2846c8a67188c77b43ff95b60ffc56440bb817601e2271c1570bbe176c29984e30d5a35d2443c697157121fe4248189108d09be1378af690e31f9c17b8aba90af2bfc3198b0a9087410c58444f989f22072420cac515d24d2c683483f8fca21644d0483d880224e241dc84b083a004a33ac50f002219d241ac1a90b621a42418cacb07fe251a40cc7931b510fc61f8870e9007238c7e347fb87c61fae43088248f53145480947a595162c4c2388afc81eb208407a881e8dbf0fac36f479b95663bd4314800515810e2e1c58d2880bf1a9c102805504ae0a74102805e8efb1cfc7fc87d70fb603ac38383eb086119462b486508e2b2174110871507d630523b7c81d1eae207a3a7c30b061a01e238cc74f07d20fac60a87188e9f214c38a47199c76441238ac81f10421e0471d40eb8f0203aa366c6450d991c4e42886f99e5a1be4424470d8a760502385c85f1cc51c263eb87db1f351a6e3a0869b1d8a25ca176c44f08aa0afc17647078e7e0252366c64700251afe399905a86230c4403c46b58d6a32c458d46b599662c4430f859b0aaa217c0d88ce515561f9c5948cbf12ce22fc64183808d63217440e468d9e9220222e3c5af10d1130e38e879b27ea1f12251c0e10b3e14e20dac309074906c657b84a30362008452e81b483630cbc3a284a3158200b49928b1b16223ad42f281b115ce217c74e85c689471d142398ad5160a128c5df8e9d100a1ff45948a930b3216bc3eb832f0042082475a8b230d2a341a251caf710ba217c2518eb50382055a251cb0510ba2c6c2cd885f08e62b540e08021162217948a78b29160a154c3a280450b6a355459182ff0d2a4f440b88dac836310b40e0802116522c143a28ac1005a130c99282f702aa036c2c88efb126d05562da80450e8a0554760801b036202042518db089872c4458d85e50d6100b642e802c838329748a740a58d2a11f40148d670aaa31043cc88a922fa20a40e089b71376238c7758ddf2082406c052887711b21d8c37e8bb1199a26ca258c71d0265083e0e0871d0d2a17ac2f781eb062612c435f41eb8e3a07ac3ba820e8963070417b89c8829b03b4309868d10a2130c23985e31d6a0b0c0a6901f285a1b342588ad715da2ba46af8a8289633ad435a84b115f62a24836892b17da19e488a44b189621c2456c44b186ee1c1c4dc89b7137a33ac64388e312a241b46108f9f2a3238dc0e7858d208217045408bbb09ee12c46968e4f17a91c1e87384010e051b365588a7d156e2abc2388ab2829b297407686130d1a206442884c31da21f6c0a64181874a0e7c0c08428829b1d1402285b50d9a02040418429229a05341d046cd96ae452a347c79922291a36076861308e6178c34682c30d1e1c1c74e86cc8e0f1a3c261868d1d3a) (q (ReplayFast.packedGroup 6 0x1f94429869701ee389c30e82210cde1c6c7998745159e2a5c3c88cf712ce21d445f8248844303dc0f587e510a621fc3598cbd104241fc43a84390b5e0a1a07bc6b310a6088472180f7197a208483f88750a1216bc68a40f784421acc287801108de2ab443a80f688df1f94429846e844308845568853103a1f94237c2f7094e3ccc0028ac9158a15543f28acf1e4e42bc7968a970e8a19ba169cbf9240e0b4a234c5e51b25111e1b08a7e88771e84201882a831f18bc0c7443797e6027c4ef44278d9a212a212c75b0eba1e5c3ca92fc87d3120c2bf43d790b620d21e8c20709164b5a1d9c2af0b7620220f5c8511dc9014602881ea875718a42b9439998423c2a1bdc59b06f50e562d1890887271a5426143898d2a0eaa0fec72303f9064e3948ea0825704ac5ad41318b52064a092c71d0e0901e60928078825704ac03c40cd819a01e2067c0cf00f1035e0988078817302e403c40af815e01e2055c0ab00f1026604c80788037006c06b4135803604d200cc01902690db65788ac50f221b3a1b4ca9f0bda2a6a196c2a515b50c462f2906e861f18cc6cd429f87b60a7a186caff0e4a2a7215ecb1915ca065c54842b98b4611ba147c633249d08b63928e24845740a4578413788aa04dc22742238e4a2a7a0f7c437163507a60f48ad5086e2bdc5498ac128f62c120f4c1ef0bee3d9c31481e883df407c0f7879b0c523fca0f7c809135e25444d28bed135607a40f791db1c6507f639287bb154d07ee4f08ca318fa48ea0f4cac515622bdc3a381e883df2acc5828ac7081607a61db828e83b3154c2ce8c2683a30c3c18841c9890e381a0d9c1a922f5062e1f18c53103e05749e48c150542143c3c5861482fb143c227844d02b20a74033400b87c6002c40f4169a30e143c40f41518b423f7471b851b0cca2eec0cc85171186243424c4137857e4a5a088c6a70e6e002c82f41018bce19da06ac3cd18d24c0c94b8454816f1f9c7fc40178c5224ac5f98ceb17da309c4a681451c7e0adc00b40b185ee07a47c8407d9206242c46a889916d6014c4d986250ac617a203dc02114ba01ec0028101008604dc80f82b900fa420405b8ad280fb407c8e180b1270e40cc34b933500fa0edc55b8839156501f653f8acb155a52bc9a1845680f7008439d87e7000a00bc03d839900fa306c36184b3093a4b5403c407d80f60354002802102a2177494e93ff00f90356010873b0fce00141c9811100c6035403e415180f6008439d87e7000a534403e8111000a008403d94d100fa159409b839900863e5c6e1407d8fce01f45a58078826f0084096c5af005d044600284df072501ee010802f0b5e010c9c38005020204440028101008601ec5658acd15a652bc3c9949b114101ee010830d00f6076c04c802f0b32010c37080050b72048c70d8c871ede04b484080b795224bfc05b412d936e3bac604840b270e40cc4048f670d2e1e4c82389571fde1b0413383890aa600a453c8a8320e62ed2091c9b91edd02c69c380b102232c6c56a8b23065e2cbc21b86fa81634e1c0588c5d137226dc6438c09049231ac8408a91016f50cc6838b0281634bfc40589a517da02c4314867916ba2b2a058cac71ece1e4c664407b8162008401785990fce1cec3fe80430f064e1c00281010666458c19b83a9017a53440ad83f300ce218c03d83950876111c25984bf0972044405b861d25fe062c40580131356137467585110a7a178c3c7915316e618a42058ac6816f1e0c05b8c5d09a226e44db89bd0a2233ac60489510bc6454c635866915ea2a4469c8b0282232bdc58d8b0513362cba05bcc5d136e30247758c6b0f263caa058c021005e1f9c39d87fd000a04040218065040202c4186833307be171a058c20100c201940028e3501aa0e4c1b686f70cfa21a2021c04316ee021c058815107d202dc100833306760c3494e40b780421ce405880430c1600843f38b7702a20fa409180050202181c09680b70fc6459c0b48087203e0b6c09b914f0222123c90f854f0a5e020c19641119bca05f44dc8a8115b2321c9bb40b7800a1f7c185807d093a0fc2058c0430c16181c3068b7700421f9c00281010e661a9c3c086d703fa04444a287e30366251400280b108d246c436140b1928a02c403c80b70bc106ce51e92e704561c420a8c005020205440e491c30365072600281b0836704b4043800502020b6c8a394ef11f2154c7978de482a304b40218607000a040462841238fc215942b3833303f601e2088c6a70b11010e021808794ba0082021c0210fce0014080804300360444043885d02a201f416d81b30362048c08580ab03a20ea419a4123800a04040888043024606cc0d885670bbe13440e494f883a337944db88e103a239145628a7f159611c456341d19c8a2b0a0e4c2db0f0906ce01080430222021c42e812302a21f9c002801b00fa159c00c8101036616643fc89a928be53442ed861d00660b6c324914f091e04dc62e817d099906ce6f5802082fb20c43d2837b09b5054608885aa8247021c42e80430ace00843f3800502021a9c1eb87e3016e177c2ed84e31ee2018c35f408780421f9c8bb881d10420a8c02185671c8200843f3800521da1e1c6098ed50a1a142404341118086159c0108005172e217c4108e4117fa07bc28685091daa2efc043c7f31e66194a021c0210e72) (ReplayFast.packedGroup 6 0xe043c985d10cda201c05f8765140204343f386e1065e07bc2e78af7264a26ac3298ceb162234dc076807b017a14a47fc81e88703174405f810d0cda1e4c1c081eb0ba202fc89580050cda043437087930eca1abc26e4381800a43fc19787e70dc23b4480f868f0c3e0d64543410d817e174433c87e722562b747689524817f19b40f586b10eca02fc33c952d15b902fe33688070ba21e4c1c08005140228fc2dc8147065e07bc07685cf15ee4c9406289ab135a0bfc52e8ceb190e06f44548a931a6e043435287510ea602fc21243818cda1ac42e8879303d60e0426ecb112a5a2b6a1c0c61f0ab61b843c78dcd09ba26ac17f8c87018a1abc41f8a5d264a0e02357c55b13ba1abc56b46b1943a29742e846af8b36194a347c4b70eca27343298a868cfb020c03f814117b119b63c9866d0cef00140218b2e8cdb07ac2e887e70cda43d42e887e70f2607ac0e0d0df038119be7ee9351126d19b63c98b2f03d617445878b1903ca2974a968a91050e2b92329c61f1d7e137432789ab06060c046438a790b191926353905e8ba31e4c2f086490fca07ac87a85d08c931e4c2f081eb0f2254b432987930bc205ec5ce80050c922c2c3368a8d050e2bfa336c7930bc21f940f58c788c932e742f387911615175e2aa8efa8b8f24ac63f90ea881318a488386690f7a34e44d58d1683d71e4c2eb80430f1e171c0bd88510fca389c0f5887f0e7205043c88b0b15fe156c204932108e6454417b87450c92375455244098e721e442eb85c70fca10248a8835308e22a32204c7e510a205ec021824f1cc61022329c79115c1192639c873f20b118ae56d85e715c917863c88b288baf1cfc39c85d10f261d143c88b29163a00140bd8b0b173a503c90385990b6a2bc49be84ab151917463c88b268b8f1e4439c8b288b531ccc79d45a38f2632a2213c7e910b61b9c21345318c3e18a429845898c6218d444e45738d1e35ac62045678f2608f22b2c1d11a2114f664d87930a6a0da4196822b05c236ec6d28e0a8a6b383c972840129923cda293c55b0ae1148e3b8852686170c2c371435186a2530a28fca790b2d13fe0768ab111062ad2271cda7222913762f3855b0c9e1d448db40df8ab618d406f8590886f17b421b44cd8d9a3e0a15fc2bf002505de180817689871dac58944bf8c7a4602259c7e700420b0c3f287db18123bac4058809075205243d1869d043a3bec17f82f706061d5412c827f0386031427684b313d2297c44a83c711b610b413482a7030112ce27685ed09ae295c50f89e116d111a63f380210fca2ca4593822b0f26215c6cd422184420314568835506c211a4a5c44a98a8a1f32234caad001a29fa110c0c504410e2624792d28573031c33640c5818a1ce406287e70ffa0ae4a138ac707122b1442c886315aa0e2c56543899586521415cca5d01890a1e2ad82b8848f18ec61240c5959e0314562802115921cfc12385ed0bca2b4c56585af1962528c56a869d0e2a0b6c8e19155158d09ce3118dcb04e5091e1438ac3048e521218cd06d16f21a3a143c0c50e7e0cc4562824714fe2b2c2d480c50e7e00845648acf2a5a2b545638eb51f7a1a3a123c0c50e7e091ca8a82871595091e561824706ae2a5a169c85d24ee40ba0c7c6230bca155438e868f137233ac0528578818b11a453f8ac5018a167c56340c5959e0084564838915aa11a45668ac514fe063c18c8a7f15aa2b142aa8acd0d2a27645278a1720961c743cc8ad310ba0b4c561823d239226e44db89bb1c3633ac6b388a9216a377c6208eab041e15ec2bc80c500a20c4a169d2770b5e0b4a0c7cacb0c462b3c34a89d9142e52942d486230bca15544dc89b7137a00ac47190b512a222e48208131031e0472234c02107122b545628acf159a11a456182471b550e260108ac9159a0e2425492070b3216d425985af159512ce5638a7f15a62b14255c61f0bda1efc22044a980422b24562838915a617b43f28acf159a2b0c0bd8acb235a05ac38e89ad135e377c4a884a918061b22254c5990b6a29fc5638197192d0e263f28021159e214407b84a917fe2b0c3c88acd0ec60e2454b44a995961f945668409155a11c44688931170a40b454b87452a5911c62da8bf888d32b242aa8ad5159a1a542da904b0e3a1e645698bf910be49dc74e91c3180a2a5a143cacf158a0084143941315a90a1e56487990c4620a44db8c831812217c2348ad2848f0a1c21c8246850f0a1c56a84398fca3b42143cad308722b2c0108ac904e626dc60484691589091e56a84391596008456482731372321c123877d050d091e5678ad500422b2421c8acb04e626e46b38acd048e31042478213087201142da874509963654041929a887300845648acf10ea10e4569885d1d3910e62d98ac50bda2b54825879912e60b6c3849439234109ce3118272850f2b142da865718061f9456381551ad22b5207bc005159203dc4c98acd0d2e1d8c143912d159e2b1c38e855b08722b440bf8a97049e02c4556443981ee0a1c8968acf10a62b1c0028ac90ab6264c566871d08361d8c34b836114fe06a428f9089155a0ba40588a96850f03dc366828708722b441b08a7f08df16c42a591ec8873214c3f28c1e850f214c14386cd0c821edc42642878d9a1fa461e912f211d03de07b822195860d6c56840f790a603dc27d8acc81ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6c15a8b0a84df0f8c42f81e98dbe03d2098c1b10f26015c13781e914ba07ac80f829901da031409892ff059e478a098d01f03624e1c3c982c5137226dc4dd89bd190e377c4a882cf13fa28ec5548b2115ea2c0ca198b1915221cac8b6813120123df2167ceeb18124e1c3c990331c1220241d48f67066a2ec48ca80bd06f2161c3958bcf15350b1641481b0853306c402b81e914ba4e1c3c98eb503ca366c14c41e9804207a2137d0df10be49da0f4ceb5270e278ca5980b303ca166c6d18b21161e063c593405783621cfc01680b7010e09bc02b83311d6a07946cb8aa915ea2a445878b03164e18cc6a68df7197d015e05b81e904de0b0c39f913f005a021c0d887930d4e257402b81e5203e3ad41fd8829091e12944dc89b702be321c604858d10122c0a137c73f03d202dc89f802d010e06c43c9802101da1a9c4ae8057018a0fec24784a502be09bc14ccaf515222c0c58c80e1071509be1378299233e2a6c1ae8a8285332a841ae8a8884df2f7431341e9816e09bc01080ed03d20312137c02d010e00cc05b873f03620a64137895d1d6a07946cb4299805a021c01981b10f2602dc39f826f05322ac455a8765156617b418742998f6a0314161879305ee2374a478299153a42bc57f429985ee19cc070859f088642bc54f41e9804607a4799428f98e2220a137cb0f15ea2c0c54890f90b3e26e46758c87214651dc76d81e508f24372104c28f058902de05b838c8317153424584ce816f021c016c18b04120b3c021802d031602dc78387c10bca0e0a05bc02d031606c43c98f070b6a010c0168eb503161cfc0d88c5d137226f46758c871ace25443e0826b016e0702135ce370b3611e433295091fb908e64de89511372321c6758e370b36308488f8f348413082442f8b7f07a609dc3c08c1504470564176420983160314011802d8e7e00b20c5c4730efa1cfc0c587d70d4e437c0d88793047a0e3c4dc8d67143a3cda0c5c73f01d61c1c1f5818b0db6121c3a7833283171cfc075870707d6062c3be838c8317437c42f818b11d5067e0cf844083d71a1c3a7419f99fa26aa06ac5af0ffe1f6c63483cd033e03520f4c8630045074e3198ada8337138c3e5408783a6066c04381d3033606c40f4873f14ba545401090ff160e3adc6cb41e98362074c0cd805b0b6a07a402b80210a7a088c58541e99ff21f9c3848021156a07ac56d4087810e2c3a0e9caf50e7e074c576951503d206c20f5c40118022f9a0f4c05b15ae1d94200882b136e3fe4259846883a706c402d808715ea07a4575419b836215540cd86230bca074c52e8d97064a2c9a0cdc5550362066c0f587650bda364c4d28bed21f23fe42348bd3156507ae0cd873f16322afca8a8f0e833706c439f8ff914ba1c2464181eb163254540cd41eb8eca17b46c984690a6a26ac4318d67197e2a820e9c05b0c46074c55f81e98eca04020e9c6571ff229743848c5d137226dc6b38c09217a11ac554872527c1073614c8b1483830c340e641b183d226ac70d81d3158207ac02181b1155640b4591873f038107ae0f581d3158207a44d58e1b041205fc4318aab09f640b4591420983a62b045738c7303a62b041a98a93065e074c5608b2f0eca07a44d58ed10ae21a7423441eb84122aac0e98ac103d226ac67581ef047207ac591807b0d2e09bc2b8423995ee2c6c597876503a62b042348b050d3a204a104c1d315822cbc3b281e9135633ac70d8233205a2c8c1048ca508d108260f781eb9ff2268a0e9c1e9135a377c4d58e1b00b6082455581d316461cac0f58b2f04533a0411c8dba83d709ac10482290b5e07aa135ca0108e6031402d81e9135a06f40e98b231762097c0218b111952135c51f84d314ee099c12d89a511be2c6c57b85e51d6a41020e9c209155607a44d58d6703a632fc59441d395ee08241148ff900662a4c39f81d304de08a40f489ab190e2c44582859f1a9a038475a85930b5e0e5c2478b2f099617b421141d395ee08a47fc8a930d4e2c142cf832f0cee010c10480330e7e07a44d58c8719d60c9c0e984790b523ffc3c4850918ae1322104c26b05a60824353802085a709ac11489730b5e1d040e08b2f0eca2c4413582291cc607a44d28a77140228fc02d839d10d23a34062826f1d6a22dc349820884d701ec5888b23045209aa0e0c1c115ed09ae5828c0303623b442cc85af15ee2cbc54984ab163508a60f489ad037a26ac6b38e1b140228fc02d87d70fce2ca4582869d197e2aac0d88209165e4e1c591807b17560874616871d162241d426b827d03720c0c13541e983d22bda0f5d02f20c907a60f481eb04520b4c0e0c26f03822ca40d8838120ca217c86f92771dcd0e060d88b050d6a41921b3c3f108f2123c33741c18fce0702169cb1b217a2cba114c1e9163642f433b41eb938e07a439f8b230ec62c6c1378dcd165e1d14555873916523b9c1f78473018907a60f48677165e09bc0f581b120c907ae198871b03d61d1459186970ec62aac05885af05a62b020f5c6b5160907a63b28807101217b4588802101da2574a54405b817e05ec3c985d100b604b4555405b817e05ec3c994cb017e17443f381eb00b504363c980bf02f617441148b2e817f02fc3c98b050ba207ac08687e7288d043605f8ad91c9602fc2e887e71ba502fe2e887e703d619b4403838106ce) (ReplayFast.packedGroup 6 0x311c5c789bb12ce22fc1048a370dc200d41ca85970c3e008451343958ab6289c0028c2b147d0d1e104873f146d09ce513855b0c66165a104c2090b3a287a104c6e10fda0694513855b0e3600dc01a80390d3a420a0cdc3011e8905c64738aba828f012463f903f01ca2fb40ec882d056e0d1c81540c795d2179457d408f8f4629c422f8684811b1e6c55b408b80fe0602036cf9f01ca171a035c5ad160501a6222825504ae089491c404d97062022025c20901da08f2024c52914de051c29e804914b6022c047855b072a14a453785af0a5229bc0bd8a7704e6295c0248a5b0b3e14a4537817b14ee038429c84012a36294a024c0c714e601a4035804b00da012402681471972296c2948a6f0336291c5218a570042297c2f6843914ee18cc0b88a630b660ad43cc808d14ce24cc38d89730e12545429a417194b614a453781471486008452f843914ee18cc52b80c714e6066c523808f0b3647044a78ceb190e1d142da80451a9605c47ee4439948614a4537819b0872291a139c71b011b296c034806b009601b4024804d028e32e4046808f087d031e2948a6f0336031c529885f098e14a453780c714a6051c01082c314b6022c0478273072b298c2ab839484e714a4537819b02fe291a063c52914de051c0108a5f0586295c52d806900d6012c0368049009a32e40638a4b08e6293c139859f099e298c0bd8a770c661a7468344cf94ae296c139852914de051c0108a5f0bca0a1a139c52914de031c5258473085a051c0108a5f14ae296c0cd808b099e298c2f2859b04e613ec26340c7885a14a453781470042297c52b8a5b0336291c047831509fa031c52184cf14c6155c2cd91c1129e321c7ef815489fb14a453781470042297c1618a5714b6023c1b284cf14c617942cd84fd2381133e2948a6f033621742634147828e209c0cd8a470a5229bc39d87e714b6200428b8a63099e155c62f894a8a2f14a4537819b025a291a0a3c19b148e14a4537873b0fce29dc0a390f514e5051e0a3852914de29dc0bd8a630bce174452987e714ae296c143851714861dc47fc8a668ba329dc2948a6f10b214a453787e70336304c52345cf8e86081419987df0b9b329c3a745a987a61f6c1ba85878cea207a2c0c07900cd15c642981c48ac31f6c43083d3038a19d441045578c3e18a40a3452986aa0d841ad8a4b1486294c0cd800d148d066e0cd852889f7214453b419b80b6155c0a3819b14c601a4035804b00da012402684fb19721c9480d898512a2023c52b91c114b5155e11988270aae015c533455780d201ac025806d0092013427d8cb90f321c9480d897f1ace35ea0cdca5b02f629dc27d802114be01a4035804b00da01240268cb90f321c94046808f033514f60108a5e89f713ec294453594a60ef452544fb94ba13ea294c35f14dd145e2cd85f72022511227dc35d148513a639a86d889c71a9c04a44dd9d121fc2267c59914c629dc798862914b512ce5878edb16051296175806688d71f9c4348c12884f1fa442d842707de1ebc44644698d2a2bf2201ca3713f22d4a1f7c849108e106c36643db862a0d447d943b798123f92128c34f1812201c128832d1b71094660483ef18120f6c2018863076e09449b98c0919c62bba201c863181209449b98b0887b70f6c2018b0a88470d4c543440385863ee21f7c80703ca36e21edc34f18120edc18a837707b60fbc56b43fb85863bea1f7c827100e203497c817f03c90f6e60483b719c50e7603280610c310e5e22e85c11fba13ac53a851d09063c6c24c43258a82188433241ef965e0c943b88397132e30240f785ce872f2cb43948fbb0fe10c96597876506490e3e6048d82864b2c8c58d832503de2bdc5978b2d19ce361c6bf872f16522aac699895a87031fc45f287cc86f31b5c7ff8788864b07bc5979379165a388423c8c3319d62c6c57b85a70b02361c6bf80bd0e5e2ca4555852912b50c4639a81a4861f189418841938a821e540c942c580ce0a848a142998d2e225444888db10ee116c654875d0f2e09a202ec2c500ba0a62162c0d50042086652e838c80bb017452e80d50719074e56c81d30421082641482091055043e4218a8b1a9a2bf202ec65701aa015c0d8802107fa278c1628793105226e44db89bb1ace30244718ddf00ba27f451d8a7315522c845878b270ad644241708bdf04321f2c3b987750a2e1514490892311322dbc2f7810f208101768bf829505a6299c5848b1d154627c49c4889b0bda1c9402e87cb0f52170210cc2190f5a100c71e430d8ef62d3c9c542c580ae278c0d880d507fa008432b830d061e40a45528b0b13ea29ac5198b1d0e5618e431b877105a626ac4d689a519d6377c46f8bdf1c4a1e8444c8b511242151423f84e90b8a22b4162430f80ae06c406a83fd056a502a186c05703620354a404131861e02ca06ac057036204c42d7886312ba0cc4817802124ee0b0c06a89e301660314186830f9086215c31982b5161d0c3617f81b1081602cc1868b21164e3704377430d85fe1c6c5d28ef7137226dc70d8c871ace30244718c6f0aae0b4c5338b09163a01bc2f685c30f323aac2b0811b16d50b4e15a877120522022162cc890afe02747cc41318362015c0988739004209bc16281e52966278c38d93871b462c845878b27053e0b3e09980a513710b16a5985cd0c46)) (q (ReplayFast.packedGroup 6 0x2acc4ea93f105e615cc38e916b0c66083c05241238fca06c413982c30fce1c5423980c504c60bfc454812285a71f940d887e715e22b8497284a3151a0b4c42e8e9d016e2a9449c8b1c85a71f940d887e715fe09cc5858af121ce26dc60487db0fae2c9c16989cf163a2aec29ecf9b00ad128e13987e70fca06c458584a315fd14d66da8ae08a630f6ca63452786ba2a52201c34f1569066e5938b21161e2afc34a8526806b00d40cd4147806a051a024c049080514a60248f148533012401a82988a2f00d40248588847300d411c407d806a012403e4425809200d421244fd809200d44674017806a005a028c04900a1083e01a8049041d027e0248035013d05b601a804902d90c4e01a804906250936024824c823f012401a811e89f701244e4406f809201ba279c049006a163a26fc0350abd077e01a81de89bb0124447402b806a00aa267c03525a10f1e02483c6814f012401a80a684b700d4024825a82f300d40bc44c7806a01243d344c5809200d433044ad8092490a233c0351ec1117e0248602888b00d4462443f806a3a5210bc035042d10e601a887a886f00d443c440f806a21ca1f4c049006a1d3208cc035009204621f0c03510ed0f5e01a8b6a875f00d40248b50873b00d4024889c8737012401a8898872b00d402488a2871300d4024889280e300d4024807086f3012443e432b80922252029c04900a50c46024889085cf01245b742bf809233ca15dc03511490a4601a8049199909ce3f3802084872a9415a8aa2841b2b742988ad8831f166c0c7420983061c320fec2ff15a107a600283e310aa07a20e7c2ff0aaa26020d2c74f034907261f182ed039e08320d2c0cf0669062615d8290826f2bac30f8aec81fb13cc2a2403b806a0adc0a2803a80730d7c01a8049001a00e407e8aa113a203c454d85a703122aac0028a9f111604dc55481a50392361c21b899683931d3c3ef871b03d63a3c39341a58bca0bd43b08ebf236e26ac6198d870e3607ac34e8aa4826f00141f1885501ea434c0d181368313003454d8189137230cc6c3871b03d635fc552418986122a5c64a8a9c81fb1d3c18487e1001a06a42d88a9b01fa0ea41ef83e107c60cac55481032356062455581a5153e18145dc41a586122a5c67189a517da07245d241898fb644bc1d740fd801a06240d480fd034a218440f81cf88aa0a7417641a5801a2a7c0d480f1085a2a6c0d28aab07ae216c1ce82ec834b0c2454b831503922aa42aa85ed034907263198a9c834b06945d240fd8e9e0c2417a800d0fda090c55480fd0392018c30284df0ded03f63f68aa3053603f20e4c487039103f654d86b3153a324c91d859d132e03f435b4189835200341848a970fda14fc2a6854b07be073c551829b03fa2aac0c48243222620620c4c54d001a073c7e1806707be152c0d48a9f0412115422782e7053a004c40f8189073a5482104c035009200340d4854b0a9a0f7c0fe8aab0fda073c14d8309152e27444308aa9081e4efa0fec7db10b644bc22a82bf089d073e2a5854d0e9e1f7c3f68993090e07242728379095a0e6a0e4c7df06220de201cc00d153600e42ce8a9c834b012455489d1137226dc6758c0911c6203440482950b861704145813f222609344488ef7023622bc125846701960fa207ec035009203c455180fd000a2aac6048807153627443f686010bfe17dc54e8c9322260a6c80c880b133a26546ef8bed18fe076425f917111462d44494916f16dd03f602480351536274421b8a9e8073003407e8aa30072172a07ec00d00722a6c3f68333066a07fc10380bd01a6033c96b86a90392265c4ce899517e62e3c5f681cf297203f455281fd041206943688a9f1116277c2bd8aa90bc633c2104c4870d52025482d8aa913be2a7c6c6803d1fa903f624386a90e6a127466184c501fa13220e7c1cf1ede2aaa0e4c6a90fe22d1c38d8aa5198602b407e81c8839f0bfc002888b039e2a948528b46839f1aa439a849d0fd20fc201cc03907be122c359800d07c62aa41e68a9707520c543f681cf135626946438c3317da1fc438d913f041200442848723154a1a9c54e8f6f251a00143f483d7153e0fc41c48aa0841330cc245837d168e2a920e7c48b1536202c40687610bc617dc1b4837d15420c440d4854d0b624ea43449099098900e600683e315520ea4551872909b900de42a800a806b00dc5118035146600e463f8a1f039e167c1044039806a28cc39c827314360cc41398a1b006a28cc39c952d145600d451987390fce28fc3fe8a1f144618a401c859b1fba321c4dc82731436252c42f8a3b0bee467c68d87bd220d09ce01a8a3306b2082652e8a0a806b00d45114037946e10e41aa835b06be284c50d800d141d00d601a803904e6289c2ad8395006e28fc222843f02f61f942cb8a2b190e253c104885110b228ec50d85e70e3a28bc7fc8a0b1afa287a104c445006e28fc3f282090ff911161ca8723146d0d1e1d485ce806f09cc513855b006e00d401c8633068e165a1cac273144e156c01b803500720e5451b843f0b2e24ec5c78d6e887f18cc30f81b102f628aa21cc361141509ce1398a370e460e564978a1e868f24ec5c786f084e71b840104209807200dc38d8347145e311c4b388bf041228dc01a8395145605ec51f82b51476010c1394395807200dc38d8347145e) (ReplayFast.packedGroup 6 0x2774036812283370d6456d410f81762c0c3f2827301362b6400783911d6a06c464689b71812334c55988e315f21f6c1618c19101a170c06283a902160e9419982930396285204dc2730176003c04d8391160622043f281b104e6026c00787e715fe3ad42fc409b8176026c087821b033616d41158a908337003c05d821b1632026c18a87e504e63ad43f3829f137226f46758c870336254439f81e504d62bd2115c00f01762c64118893717e641f457a41318ab61f94139800f1d6a06c40988937136e1b942cb41318ab61f94139800f1d6a06c43ed8c0911c620342e183a90216274c1d089b907ee35dc643813080db0bdc7ac403b80da156c7c582f70aba00ec00b8c110d421a5415d83e11c7e0adc1ce403b8ab6455447b88a9082624dc4a689b7046200ea10dc00f04e602ec0f2809b021e156c17b87e51d6a06c43f3821b0d660ad43b889e32966206c4fa868d1072467c0618a748437003c05d87e504e6079404d82f71d6a06c43f3821b13ea2c5457882bb18b9086e04d87e5036209cc007810f0ab60bdc75a8bd4821f026c17b87e504e6003c75a81b10fce2c2c1618bd4813709cc04d8ab5017609cc58787e716161f940d887db0fae0ad429e8b088137043c05d87e50fce026c6e0800f0ab610b41398eb503620794115821b1a8624dc6438bf31886048a10dc7e70fca003c05d810f045609cc0f2809b1b82156c21681b10fb61e6458a8af1002e15ec05e8203066a0f341d5409b801e02ec3f282731d6a06c43f388291372321c10d8b190462026c548422ba03e026e04d805c84371f9413980bb0362003c75a8829136e080e60481e51b25043e00787e501762afc3f38ab703621f5c79e8fa11a3626dc39f8b7d156102ee3f28273001e3ad40d887e701761f4417b82ff018a11cc4388ab3156e3e8455a88291372321c6b3823114fa16d4087885f148a201438d94be821f02ec17f80c508e60bdc559800f156e09cc55a87e503621f9c7d08eb5105226e4643823114fa16d44de895119d63d4c3a28ab10bca09aa05dc7e504e6003c75a81b10fce02ec43389b9190e0b0c454810f2a6e05c40aa80e103a606861a78a7c82ab06c475a88671372321c161953702e2036c4548155016e3d4c48286950a6905c62c883f50b3654fa087c7e7021e05c43be808682e31f940d8800f04e60b0c75a87e710ce26dc47189b9190e05c44fa8b1516162bc4570859b1e52179423680e5072d05c608787e50362003c1398eb50fce219c4de89511372321c67586a10d3e1a543be8b1304062bbc4f8859b1e52447c44280e503bd043e13987e5001e3ad40d887e710ce26e464387db0fae074ca7b94ed143a1a547cd810e826354ac2cb40bf886e22ea05dc273058604c400780bf017505666438d4c8263217c3f281b107ee102c2d480c481771f94139800f1d6a06c43f391d1106626e46758c87026202ec6a68afb15f2021c83e81711565054e73e8af082631f9c9a540bb90be04c40a985e30176320c5424153a576207205dc9b910be09cc00787d701761dbc03180650e0d02ee42f8c150efe1e040ae815902a600446438ceb0fca09cc0078eb50fb61f643eb817d08aa0bb4174814d0e8210ac9aa8805030a13942cc858d0af2123c23c84770db607e405d417190be2f0462981a1182904c63f38262810f11a457f400f84e61f940d887e70586021c007899300b6098c0bf80d502e2229c0988b8f291e0704a8a871b0436474442b8cf71195086e00780870fca06c41fb840b0ac203120b8c00f010e05fc3f280d500b6264c13981b105ee21c43d591c315662ad454a871d0ac218cc10d413186a605c2093c8632841003e098800f024e1f94139808710c60b0c3f3822b19064bbc79e422b801e049c1a8400f810e003c0bf8a9a801f021c139800f02fe2a7a007c127010e218c13987e503621f9c0bf8a95153a2aa41b4800f14f6320c1214131824e1f9413980870fce2aec58581b115e22bfc115800f151a545459388570e7e185c58e4127810e1f940524123928626ac4dc85c30b822e9412640a582fe0172043c7e503621f6c3eb82d3010e2b5c052834f156201747cd94e6814b021c56b81232a79021e139808715b6100c3f281b104e60294169879905861f9c38a8473018a08f417f9507136d02963f281b104e62b6c16987db0fae2c3c1a78ab500ba0ad47cd8b08810f0b4c13987e503621f9c052840105b62b64093832d02622abc0078a81010e0ff2093c4010586217423983dd155e049c3bc82f711ee3a7449b81d2814b1f940d882d304e60b0c3f380a515b218cc1fd81231f0a2abc41982f70e950fee3f281b1014a2b6431989dd05a609cc16187e70fae2b941968131155e0bdc7c283fd042a366c8e8873f00ae0f141e187610eee1a8434f86d70db20afc1eb848703f20262098c7e503621f9c3ed87d707fa3e6c02e40a58fca06c416985af04e61f9c3ed87d7014a0fec02e8f9b094604c42f6938723b9128e59081b100d601746f794950e8a011424784cb08f212c21fdc0a505a61f940d88799105626dc60483fb05ee470c55f876509fd0fee3f281b10f3220ac4db827307f5083e1eb82be814b1f940d882d304e60b0c0918799014a20ac1ee86d3136d029609187e503620b4c13987e70f3220ac4dd8ddf1372386c4db82c304c622a485a82f70f56))) (q (q (ReplayFast.packedGroup 6 0x2bec00280f50ab604dc99491f083372c0c57e80b30882162a093c791055e08747bc87c700fa295207ac20901ea2c240cd8a9f03d22b6c08681270ec60b843e3897f1ace32fc585836f14ba2a1a06fc0df103d07a607a819b01aa0824587838302f607a2104c05b01ea2c243b880d502f6049c583819b153e37344d589ad1c36377c11441cb90b205ec0078c071f06082441f41c5801e1ff2093c0f5033615da06ac19b0706049c0d8819b153e03d458480d515b60ffc49c4127824e094458381c5156a072c0528ada839703d45848697024e0b24587837704a206c40cd8a9f13d2016c2bb82e119da391c72f897f12fa0efc1e08e1b18123bac740880903c213040e590b50531071607a8b09024e2c3c1bb81b103362a7c4f485770f2640b41a28955170a30dc4b689ad12fa2ec42d18d9318d636ec81c84ed078a0b5c28a82bf11aa245c134800909b1049e1288b070362217423981c5156a09bc56d827707a638ec14e8127084509461288aea84df066c54f80f5107a2c22128c1b104a20adc23980c50816195c0cd8a9f01ea2c2449c826f15b50ade0cd838284a306c407a8b090cae066c54f8b0f03ca2be41618eb50b3609443b88577156a467c1b180b11b36356c2928017073109460cd805c824733ac64381228337003c7688a8703360944007874521bd094612881e5056e04b458542b784a207940bd81b1056e2c3a128caeb04a22a1c169c00f1da109460078251161e0b4c583885d17fd0b4e1288b0f05a60b540cd42d385a6195c1288b0f001e3ad44288bfe85a70d4c55a8251161e11cc062800f05a626e45ff885110be500c0d842d382b22be2128c74504a254b40cd4251801e300c57c85af160e094407a8b091d6a1dc43df8808856f03d418b4251801e313a07ac00f0d6603d415b8adb10b2217c43181b1161e2c1c57581e504a20b4c4b98e8d0b322ad47fc8a8715f23ad4836823910522fcc4a6840885a703d415b8adb10b2015a128c25101ea0adc56d885f10c60794587885903623ad406a85cf0752016c4994251818a03d415b8adb10be218c5838b0f10b206c455a8251136e325457c42bb801e3fe20f1c2050e82017c0f142b7801e0d647fc8a8681eb03d456d82b706ae2a7a15bc00f1cc503d6a21800f1cc6015a068c3092161029e42a881f1042029c896842701a203d4126884502f909363f48005250e050429b92cb0ad2367a07ac855014e109c40f800501bf390c07a40d18fd230f4446884a814f2154410881f0ec2143c15b80a7083207f45688b250f221a740028b0d0bc627e405d8b010ab6229c45481bd12860932053c41903fa2b4459286410f221a740028b0d10aa38ec308899304f22c7c59c8af30aaa50947ae8efb186a152c068848f126e11e45478af313f22c0492480df014d0ade42a817c80771f4c5de8c7f00750ad64718936855b2ff43f542ab84ca097c27e4293950e187c544427380a6242a135c00f0df10936148821c8457003c0bd871310a208ac793887e84872bf426d8ad8847b0fb4584423787c6424a115c00f0282004c7778f2c84371ab46e140fd8e5626d2071c8fb075d027e1cd9026811f038c1eb40038e46000c34e8799263620a44dc89b71ace3bac374851d055d000e3918799011e08ac62e800312e206f47758c33135a25f43f888090f8a197407e40038e46027c10d8173072a247c1d78799055e087400189ab1ace0d0467d4003901620240a4827f09da16ec173800309b108ae39189b9136e26ec6198c091dd6377c3f88809055e1f1427686630a89023e10d8723013e1e644908929011e0e6c47688291bda1bf420289b7046e302477582e3101609fc10e421b8e46027c34e879910562dcc5388685137226dc4dd84ed0a3a359c6198c091dd6377c67d87f1101608743e387c50cc609fc219823705f9023e34e890d073605cc31e8a71011e125a04fc69d0f32086c4dd8de5055a0ac404f8dba84371e646ef8b8f0f8e0aac67d42158d521aac06741cb8292117a098c79d05b1043e15d882c820707f44c340bb962e2c04a55861f000a2c3204fd25b12f9026e0ff8c6880db215420c85a880771bb42c9400f8fca06c4139800f0176026c087806d00762c645728c8f137226f46758c8712a216d40f2832115ea01cc1948d370123036c0c680bd020500ee3f28273001e3ad405d809b036200ec56e8c8d136e238c604810f160e156c03687db0fb21f5c0f2861323ba0d3c048880d0b8617042da8761156e0ea408584d108620e8470683a511d60ccc21482930396033c18d8067090a12bc23b403b80da03c4087800f0fca02ec04d82731d6a06c43f3809f15b62b84315855b15ae166c00b803b13be2abc05e88eb07520852091c95104d5027e3f281b1021e323c4db8c09137233ac00780bb04e63ad40f28d8123ba203466983a9077e0f0404f8ab515d6166ca3888ea813f003c3f280bb013609cc4db8c0903ca20341d480c50586238c4dc8ceb00da03c475a87db0b86170408584ef074238342148163013e047445c88bb115e0de406580291871027e00782730176079416189b9190e26dc08787e503621f9c18180e511ee3ca40988af080db043c00787e50176026c1398eb503621f9ca4a82c303ca407c0368a8715022a0c54489cd0802323c5e7809f136d01b6070819b1a8614e4643840125ca) (ReplayFast.packedGroup 6 0x2c5434a90ff100e52cc007815910b2481c0e58c7b0b3232ec0628131092102c60498739004203d42aa8b13162a1a543a28aa10e361dc40588ab681272c4c403809300422c54a5980f521fe1554a9681598e3a1a543b889ed15ba202436591b7135626b423e847f06020c0c01a8e1b1ace377c1eb8925072623242a2822d0f9a0b7c4af4123951204c48ce8d4c8127048c87f813115f6297454481590125048e00281b101da2bec098864d1372321c6a68a5d1511035606a9443163503565448b15004203d42f688271eda015c0e28cbb02620c644998347156d01ee028807390ba01ae0078c1e80a301440cf817900e601ea028c19f165e2c0ca198af500e62c8406a806b00a207a43a2817f1632079425a816d1a9a2a4408685b5024620a20b6c937190e2fcc4dc88850af611f40b641239372048c4de41e9833e05e602e943300e6101a028c19f16062b940bc80510b3207a4554805d298107a60078c0282f3067c06a8b2f021a4452028c19f00e62cbc4dc89b7190e3bac25980510f3e1474795405180e62c8457a8b03033e03544dc8ceb03e250cc597806b03d2321c25989bd12a226ec6ef8e1b15ca27f40bc82e70eea0b7c028822909322434490810d1c8e1f2455485450cae179433488691d3a0af2114cceb1c362c0c57a80731642003c114417980e62c8457a8b03033e03544dc8ceb03e250cc597806b03d2321c25989bb1bbe386c007890f02f21dd40288499045311f434c88850d7607942b585af1805014659789fd26ce01442b941f188fe17ac44241e9936e238c4dc8ceb0bde15ec09e85c282f32c0c0cf80d5165e26e464390eb286601cc59089fd057e03940bc91f280e7067c0f48b030e7e2cbc00780571ff22a4407081f106622c640398937190e2fcc4dc8c3f28323a3407681e5214507c602f92f483d3003c7fc8b030e7e067c54880e1292a0cc458c802100e6321c4dc829e838b003c4b98056833f05ec002819f15222c0c0f281c483c71c744b0897d18923aac1c9840f1fb5049e38e869511ee229c7ae88bd186a25844be81bd10de11644608eab0726192c093419f833e003c63c41c5833e05ec58c800501ea0a1ca968ae4833f1c6c39f93870e722c9c59086950e8a2aa465f8961186e1af402d8d6712fe3e9a0a7c01d09421fa49654131900e04c40a78eb5033e023402b800f02ae1ccc7f386a701da19247cd8d33200a1d3c244861b0ded067e0a78eb501da03147fb81b0829f037442c8131001e3392098c76500b6037400788070f0604c40d8800510b203d487f86131de63c0c6c98697135626b470d8ceb037a1d54268814f0ffe1ff42cc871b25b6277c72986bd08f202f429f81db0a2250520a7c0dd001e187409881b110b23e0c06280051e061a5c87f8d93134a0cbca3f808c8263209c75a813101da0312098c8271d6a01ec403805d0045049646b83ae81bb037409281e901ea083402d876502623c0c723869712fa30247759185101104c6106812503d2003c09881371ff249ba098c00f1ff2037457d812503d208341b78292824b037407a800f029e08240928f030262187c2ad819f011a08144b985990d3a071467588a905ea0cdc05e90ff22a507163b2897113560eca0cfc20d06d6053c104813101ba03d42ad8d988263037407a8afb100e0e440a781251e060824106800f0eca3afc4d589ad19d606f415785bd1da22a141b2808d040a1d040078973227e078c57484b90cb24b3436d4125841a09440cf81db062a053c104823301ba03d410681310c3e156c31a863113da1dc461681c512aa2e141df83c1177a26b40928809073617c415f419f829e082411980dd01ea08340cf861f0ab618d431889ed038a0ea41d88333061203120e2c71d0ee21a5440581d5135626b41ce839b1c3622a46ef88cd006a24848b58c2d12be11ec14184a8833f0c54098c0dd01ea2bec31086250ee2053c104820d0e3a1acc403819b135a377c098839d119a26ac6b3819f04664df475581f0829f0374114805f029e3c0a02fc20500bd053e06e80f504fa16f42dd873b001e08a402d820d0d661dac66a81c5135603146758309029e0cdc32c8ef2829f037475a876b01ea1a5c02d827d0b7633544d681bd0eae09644d789511bbe26ac70d820d0d66071406289a5100e1e0c26b85bd09a61354268873b001e08a4400859903b607dc10086c1005211e40a7914105663b44309829d0a7e1442159c61f0c6a261c01a8925073a1514159429d95f63774542414f8612053a13ec22901ba3ad402d80f5041a201c13e81f7040208147819387038a1a5c06290ad0cfa0c241d48965029f0cd447f839f029e02ac210813484fb08a406e805b01ea0834403805f1e064e1c0e28697018a42b41848d0480bf1cec007880100be12e465a41f183da07c41df827d24990a661eb88c884df030c064820e81bb0374403800510d109461a7808c845302341a7820c84132c5409b8afe83d32a8409b8a9c838b0ec478186970e5a16fc85640dd81ba071209bc6290c3e06c400280f481bb04dc75a861d0cf6037209bc20d026e001407a861f0e8a392a09bc20d026e19ec39c871b001e1874423878f0eca1d1458a8aa11a1a4f5a09bc61d026e3ad406ec73901b904de10680c5076207a409b869d162907a6002871b0e761ccc5508f0305c2016c72f4137841a)) (q (ReplayFast.packedGroup 6 0x1fa40b38655083a10840b58b45040a417c328848b090e1d3c3f180af067241fc151900507e505ae353873502ce195420e85ab0e6a1a9c0b38655083a1fa40b541678fd21cd4353870f093a059c102874f0cb5059e3f48e1524ba10740b3816b9ff2333a0b3c41d0b55059600a805082bf19c4138414583f21cdc8ea4123a1e61b32064c4a7045502fe4a789ab137205143328809101a085c27a84ac816322a41f440078bae2bca000c0070002066204ec39b077e0afa049c2050b9a48ba048c2152599021e098866880d7187c28d405f89a617ac2e0404d802a2b5a025c01526c500ee1f0891a802b003c00a8327100e00540bd85af0076013406281b100be012c55c8aaf0ee21e4c8eb404b802a05ec026805f018a0edc4db804a80bf201c00a817b0b5e00ec026886302fe017c06287b50361017e0bd8f331e79013600a804d10c601aa026c807002a05ec2d7803b01da03d42f6804d134a2fb4025c1b100b6012a01dc00f18060172015c05b17de364a00ac0930246001407a813100be03142fb803b010e407c00a8ad90582363c8f84015810e407c01d80930246001407a801500be0314048802b29f212ac17f91bd151900ae0158087203e024c091800501ea0054098800f0d66173c10283a90d361a4c0b24091810e00ec1c640878076024c091800501ea04c402f85550bee003c2da8ff9180605ac73489ab135e166c6758c8712a2024201dc123240e16d409192070b3254b442c8093000a03d400a805f018a003c5ff873f0076021c54684ab1639021e17f91bd033d017e015812303960c24098800501ea155404985f7001e021c7fc873f203e017c2bd8579017a11e404e80b111e624da058c5f7100e02c4101894c813b485c019408780b600540988123000a03d42aa80930bee003c6c989ab135e33ac6438d6712a2021c2da8c030382166c048d0e50af6024433440878bee364c4d789511356321c6758555203e524c108809d18220c3c38e84c480772bfc4f28afd010e00ea058d01f0cca0b0429f8d011fb9017e0af8092807715542fb84410ee21c7460491b70d960c0c23e879103c500ae00a8123000a03d42aa80930bee201c098805f01e202c40d0859b017e2aec4ea81d7157211043b891bd0e3a26ac4d689a50c9e321c015886f00761474172839c817f166c2aa85f7019226ac4d289af19d6321c46f8951182215ec6a58f9f21ca17042e18669177607a40b388a92702071417d80be83d3166c7ee8f9f14ea07c2064c5f719a6110458e89f101910686559819b010e31b2064c59b0aaa17dc0648bf31812238c1c7857903e60a542e0845b033309cc24140c98b3615542fb8937129a03242bd8ceb023b26ac0a281f30de503262cd85f7129a19a449b90e502ce3f7424980c901861bcc0cc83c31186059435083d681630aec02fc1310246024c2fb901f00be02c45598f890e0604742808526823b048c00280f5012604c402f80b11566353449b8c0908822ae2058c05f203e00540988123000a03d42aa80930bee41f44958c7f0d06524a04ec23d15f9017e00a8123000a03d42aa8093151a29f417b805f15161a5445489ab0881017e02f8a7d002a407c0988123000a03d404985f70d661404381811d19a5017e1ed8a7c802b048c00a87392a59005600a805f14ba407c0988123000a03d42aa80930bee364c4d589a5135e386c6758c8711be25442bd85790422170c1608d7d032a027427b823d09e629ea00ac1230e660054a96805f14ba407c098800501ea155404985f7001e02c423c857902bf33ac4d590bc8163201c353901f0bee1b6c0af81ff10120fc44d7848f12a208a416040158342048c353873314ba017c019901f0262001407a8555012617dc05881e912562fcc67588df129a26ac2e1866519c636e4085853f0752031405680150ac907a635380b10d66407c2aa85f70af241f423c82f7150a0df45be8761126e25340f8883883431acc02f8a5d203e04c4091800501ea024c2fb8f530e06334c1de89ab135e49c46758c8712a207c40b2405f94ba407c0988123000a03d42aa80930bee1cec0d086b30d4e140402f870301620ae46698a85135626bc17b8ceb190e25440f888a88343048c39d8a5d203e04c400280f50aaa024c2fb876503420c54a96805b1b26193c4d589ad134a26bc6758c87037a237c4a88c110af615e410885c30582065427b845b03d2027411e88ab11622ec41eb825d06f1068652e8131012617dc11687031b2626bc4a88d7d034108b6895812284532df449b8fdc823b15542fb89ab134a33ac64388df182215ec2bc915b0b82170c04e84eb08b6120c34e813d03be240c45488b505f60c1453e8ab3181e04720b2c5550bee338c6c889ab134a26bc67588df12a230442bd85790b82170c19284f7013a116c0b2848303be240c45a839b038a1e5c1308dc683e3166c7ee8c2112b247020f4c555135626944d78ceb11be25442bd85c31afa065404e80ca838b027409e811c833f2a8c1ae8a8a82f3188c53e8aaf079e35f20acc7491051048e04981b1026217dc6cb40d58b9e34cc24583de816329f45598b7d126e3532049c00f012602c455b8ff925f502c6049800f1ff202c400290ff15f61d9409140b18126003c7fc873f100e017473182050b9e21a41ef896f01a9024e05880930e72008407a85551626) (ReplayFast.packedGroup 6 0xbe01994f7012e03d4043801500a2016c2aa803304c600ac062800f05fe22a44dc802f17fe21445ae81b0805f025c07a80870aaa00cc131802b018a0bfc45e88bf114e2e3c00a805100e201ec0174097806601340ab40878b7200cc026802b001e0e346018a830b320b0c779884080f7098c403810d01fa33da02ec04d00a2079402680150056031456b8c19135e25440388a83032e407c04340438eae0aac3aa403380662b6452e947c806700cc0288015106d00ce0268a5d203e00ac0628043058601c409b800f00ba1acc39986a701d6025403183eb05fe01ec42884a718264fec185854f00660fc42f180ad091e02642c694ed190236b43378c87004a11744a784f70d4a077a03dc5cf00ad017652e94ed0e72013452e901f100e00ac062804301ea0b0c03881370dc2003c3f685e500ba1ff40868851036205b4875882903a6161407289b71dee11b4471839680bb2974a7c4043800a010c026846b00b901c60268f87009a2b74a3c804d05a62a22026c04d025a16bc03d8015100e05ec007897313c5013603d804b802a4afa016c02b001e2144064402b809600b40288097005500b601580710096013417b802d008609dc25d831f00b603d42f181b11d6a0fdc41989b9137a33ac6438d6712a207042ad91d1039a4d2c34b81f0805701c4026802b1ea101c6025804d062a00ac00780ed01ea01c41068add15ae0acc14f407180960534090827702c9012e026807b00960054090807b002a00b402682f701da0b0c46e404d80560134038807b002a2ac403d880702f60292038c02b00e201365578473009a0142038c05b001e01c40d880b7008611cc07a8ab3156e445423889b908a229f205bc051012f04c403881b118ba26dc604801501da02dc5754071805a216420c826a805710b401680dd0d6603b40b8802b002a014403d8473029a025c038876127e2207417b88510525025e015801500a2016c239807b01da03d406e86b3005a08241308aba80e303b4015801500a211cc16180dd0d2e1c740388029012e2752038c02b002a014402d80ed00f611cc0b880f5058600b406e86970d660ddc00780c70e2608ac42883f70a26037c92c84e700e20bdc1ac8ed114f901c638e8f5d115230d447b88a708b225c44bf896110de2ec43e2864b16da3aac83188db1202246421c80710656125c2a280e5022618d40c88174805703b407a82c301ba1acc01689e115e200ac403847300f6016c5588aed04160552015c02d15e2278407680f50586037435980510eca016c4f1871d02f62bb40f28127067a00aa0b8c0ed01ba1acc216802d02e205ec0bc8af11536288439081cb00a2079401541cb88e6016c4e04179802a01442398a3882e303b407a82c3005a037434b86b3085a06c420094db29be18cc4169155002a26e4028807b04fa321c239834902e10496092826882ab0bdc09340dd8fda055411f80dd002a01442398759002a4e8c02840dd8fda055411f8aef01ba00140bd8ef315da2ba4161800f03ca12dc6b84155885a00b4413840102f2014403d804308e64da475a89b919d6321c161953702e2072c0aa829d11a63ac20e5c17900a211cc03d842d05ee2ac455b81cb1ea505e63b284011bca26dc60480150802209c0168809101605241df80ed19a22bac4f08ae926961a142f884d722aa00d418840c7802a014403d814d04ee03b407a8555005a098c0d880c705ee2f5447b8623136e33d456e40c7802a014403d814d04ee11cc0e58ab6816f396c576402f94f608c454e402d805a00bc00a805110a23c12016c02f002a014403d80ed018e02dc42f83d3005a037a05bc0c7005e0054028847301da03d42aa80b7155e2a6417b8dd5005a2b7a05bc02f002a014406381b108e610041a78a95016e0bca063c1b1005e0054028847300f603b416a8eb5018e05e20e5c0ed002a0144239807b01ea17943118178805f072c56b802f00a20376239953c805f0ae454d81cb15ae03b407a802f0b320adc5768e5b1356297464382c315d2037448342b9a55a072e09081cb15620bdc57480ed05862a6c07a800f1baa2bbc7fc805712ba2a0c25d8aed046201447538e5a839711cc0e5805c856f05ec0d8840100f600542cc85b315d23ac429c40c787ea03d406382c303620acc64689b9190e05c400785e51da23ac2159cad70bca2b720bcc0ed01ea003c159834f15622adc76881788567003c56b8add053f3b44381429d8dc20a4e0aa85aa850f156c502859084fb03f40d8810d18ba32dc9938889137615cc6ef8be081fb03f458e87251545098600a807b162a15542f28c67151a003c58e92c11da22a9212ec65724aa097411f862301ea010c05d425d840621445714251818a2b4211fc1b11659083e26b84d3041d08f646a891704d243343ad422d8f2e0b62114c47906f900ee01d84d8842f10fc294866a8423215489687e9187a20ea101c8552579027e04f838083f314ec00941a790c22ff42d2844d034e12920f9c54d17f907a620a823e80f301e41d0419f8fd2216c2ac912f07de1ebc009406f881a0e6c03740f581ea2c340cf835f153d067e0cf80f5161a0d6c1b08adb001a2a1a0cfc19f1569024610280910a41078e366886c838b1d0c1d641a188fa1ae401a8986833f03d41aa8b0c8333074492f88c70b020e920b5c0cd01fd059e39a86a7000a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca15ec3950092247c3af42bba4aa207c10c92588573021c05d8fce856f1aac71842b184b20342092c2b102490ad62ad808685671a9c39b8462853f0cd4199827da9a2087a0fcc091019107160ba81c50501026e3b2809b016e0a64028809705260bd40aa83d91a6a09f20ebc0bb010e031c11f80df18ba178c11c409b82aa0a7c17a829900a21d8417b807118d20f3404d8ecf034a018c1558eaf104607e40eb821e85571d9404b429f80b60a64028815505ee01c4746835d01910a6e268824e85331acc06e429385ee01c2126c1350032033a10fc48d036907e603f84750115075e09a82188333031c3118fd082bf0d3c05b415182aa474a095c24f28b203d2091c8e30246135c2e0412391c623dc820830504b503763b18050811f214c3f481231095020e2ad88c9119a0e6c28b85911776023a036c071008a0bc4559403382ea075c06e81d700e22adc0198b4715761fc438d81d3220205c40228083104e0cbc558808d156615b435387e902ce05140f28361085a01740af806d02562ab2041c6a701063c4c056412b808a0664095848b016a004a036c5e500e201b435186a502a2046c07285c3056a43920a8c5e500e227541eb840f1156243c0a88bf311c634dc2f480ca82a324dc4a692d3064a3f62036c2ff0bca23dc4c38287115224dc4a6892b01ce250c2f481508067265c60481d700ba01b401941d783ae067c0d841d780e2075c366910103f22acc038829b24762ac20fcc46f23c9075e0b8885b08360a4a019cabf0066364a036c1d7043e215417a824d238601b485b83d30742212442582c7030607e20ebc24d03ae2adc42a820305320a7617a91c307a6161a14cc05d1562155403885a70406178c4cb8bf30af615e44ca8c7f11c627544c38efb1576084430e8ab31f560e5a126c1d710aa265c02e841b083247948e1821f1562155477d8abb04221ebc126421f932e017444388f70ab62aca0ebc99d171e265c7758c3713aa017414d8993033e10640e981d715722aec55691c327e245447ad88f70eae2db45cd8eab0ac6097c14c821e853726745c78997053e264c14e819f03a6075c14d8abb22a252fa14fcabf132e302402e8d930bda2ac214ec05d1566156c0cf8abb10b6212c2b086d285371b3420d885b00e20a4e174908922010a061ad827d86ae032213dc0570f261a0213bcad903962b5c2a990ba83e3187c0f8407d855201f20fac06103e9000e3b2800281071ebc041416990aa05a2137c5b90c3109ae2dc8614803316e400c41358b7204d2130c5b90ad103d62ef80f4849f176407a424b8bb603d206bc0d701e9091627080f48457183407a412f825e03d210cc60b01e9083e32180f4841718fc07a42098c1203d20fec60701e907ee30280f4807b00f407a41f18bca07c203ec27b00f9047e17c811e803f1cf400f41f5854619fa0f7d15900e5053e94080508097012c062405f8aaa017a041c083029d0096012826e81170914045403f8e8600fa014c0290625009e01384fa81b316c406c41df8052077a0b4c3e302d105f6008817c83cb1d0c46340ad8e6a02b20f1c1fb01890156353805483a741a403841cda4d6021a0e5c1f5016d071e9ca8050838339ec03941b792b608fa0d8cb4300e1065e243904e8323177407a417f890e0334474417b8f26015c0288e9b185105e639186ea801f025c18e8b26800f003c0034175801e333a0b8c00f1e7d05b6007829a8177003c05d40a7801e029a081c00f02050596007937882af003c0f74155801e07f2024c00f0091054e0079256829b003c7e54137801e0d2a098c00f111904b60078c0c824f003c9a64121801e4c7208ac00f2755044e00793e2821b003c9ce40fd801e522a076c00f25ed037e00792de81bb003c4e540c9801e2a9a063c00f162d031600789f8816f003c57140a5801e21aa04cc00f10c9025e0078b2a810f003c580407b801e2cc2039c00f15e501c60078abc80b7003c5474057801e2c92028c00f163d01360078b38809700a44f889f513c2279438f93f880672afc2f38ab6805f003c632402d8ab646da015c00f26fd0016007800501ea2c042ad80bb16563acc2e040238a9a1322010c00f1092078c4274015801e27e4568811b022a083a007c02d0046008442c817b001e00ac3a287390066093c9038c7b00a2166400a8131005d00ce010802b0e8a008c42c8531001e31ea016c0210e7e00aea968022804306c401080570056031420580230e7e0cc40078ff90e1625cc0288599002a2ba45418eb10a720d4c07a8ab101aa055a010c023005600840168051002a2bbc019817f014a4be2019c01513c22ba40d8802b018a102c17f813115da32544dc89b71c3635dc6438c0911c2071c140943f06220afc52e824b203e2a0c75885951a8647843b884610f9e137c24081b70d8100b668e8022804300b4039826300423ad416181b100563bdc062402f80420b0c01580c515d22a0c0a98d06805b014400a89e2804700bc2d582d30432008c016804b00a1008e01580c5009a008c017c00f005e00cc7fc8c7b04c601c401580c5004203d402d80150aaa014442885330361016e019802101ea003c01785b510021c6c7688ff918f6016c038802b018a2b5c1b68aef04162a6c42881b10c4620ba02ec00501e900be1c6802f0e7e00cc0078bff0b9e08140108ee900b9) (ReplayFast.packedGroup 6 0x18740d9410582ea05c401f807106a6016c06c81b7003e025c08281a90ec22e1c75d817d136e302408980dd110601ca0becf6f04a2037487c8086826301c460483b7101209442f180dd11060702082c3f703d23fd4128401f80e20d4c02d803f02e205d460a83e7020a007c430942105d2004c0c28e70803f036401f8105036e4f041fb807106a6016c17b817102ea01140e080870176154c13d8145003d041606c81b702ea01c41a9805b182a068c3c983e70efe0bdc06286b30ec205c4119842d034e113c22580c7102a0b440e08105137226dc4dd8c871a8e377c3e3808705723ca42a9873101ca05dc1eb8968820b3dbc414825d04a103660ba80590ec205d40b8803f00e20d4c02d8131020a03620b5c7b11c2904160d4885b08a605f417480130d9a548201fc76102ea00fc019835506a6016c02c81050c8a11ba083c2eb05465082082c03306aa036604b80c700660d5417b805d0d6607042f285551d7e26bc4a889ab190e33ac8db81f1010d016660a83e7014d00fe359817102ea06dc06c8657007e01c417b835300b6070402c8c150346021c05d807b1a52154c1c58239137226dc0bb80db01ca17d46758d4711d2077c81040598cae025c2fb81fa807f03648808175007e05c40e085a70e8601140d18355036e1d8480283e700b20b4403b8abb093e0514559838b001e036c0bf84c8807f0d5488081b702e205d460a8abf00062aec39b804503ca00fc05a806681b3070406c835502ea2adc4c98abf220206dc802810702d644040b880f983ca05d206cc1b702e205d403880c705ee0d4c02d81a9020a305404b879301b2015c0e0810701f205ae0338ebb0a9206ca07cc69d0ec2019417580f916e64f0c34285e30bda154414d40d982ea01c41a9805b02e207940b8873700e20d4c02d80670a1a03620a0c6330de9041e30e86f504150416063817500c6018407fc9930f1103e61fb840b0896497c12840af8416093a056c10704ea1a2a040c3e7012901de3918799226a2d1a02cc17102ea44040228743070e07040db80f9028a0734007838b015a036c0b5401b90c238ec348400f838205c4880865702ea14fc7f1800f010206742a780630a0e011403b8187030603fc02c801b015e04144a791c101e90416880865702ea003c0ce81710102011429f8fe30a9e141c03b818701fe018c02c801b015e02f40c181c10b4233ac69b85e501e901de0e091010b4201dc06d92dd032247046d78d0880ef070407f8077017a26644a7819119d63bc2007c00f0a5a070429f86571fc608a40b891010b42011403b894f186635fc3f88729038e083ca7240778382470402e81b70c52441c33585e3031a34c40c8400f838214fc32b8fe3045205c488081750b42153c009814100ca141c02282e9001e071c8c68729097a1fc4082899f133225448e08190801f195c0ba817100260ba488080450a9e1414283806500c605049e08fe3038216843a1820f04aa0b2c03b81710e8607042a9800f012a208c101869307a606dc8e186291e323172007c1c10dae1f5c3ee884f049e06dc2f2861f1b2e003a107c171220201140ba814504520854107422986aa036c019838b15810856022848702d600fa107c743008a15b43538657041e1f641be93c1010214bc3fb420f808a05143a186a70cae3f8c0f2821b02d6330c0334209808a05142b681e508f21a9c32b8a411fba036c24784c91fc6082404080b50a5e1fdc03387d9043605aa104c6571e25081e3928723019103b688080ec83ff18cc18e41fb812e02ec6cb41d7835203f20e8c1fd03a1048e2aa80c511c6048c820825102160e9209bc06500c209ba087c1fb0412019a04dc135015501e603c810f013504be0f4844e81bb04bc10783a10fc2092a04dc1750ec201e404d80dd0556049e0fe8cf081bb026c03980790ec215543b28097026e03742b8823f025a37944dc8ceb024e01c467885e31c76183c10393ef017a15ec2bf84790dba085407e415f86ba016a04dc09b026f01e4087c0dd0eca264c04b409b82ea037412880b707f2055403980790ec21d9404b8719047e37944dc802f00aa015c34e813680f301e411f82990136017408780570d3a1da43b38158827b15542e0904109ae04f20acc0c700e617942aa8057018a021c05d813700f605642ae8943130e4104495857b027b120c09e827282b301ec9d2410f80f208fc3b28097021e01c414c80510d4e1d8439a837d09f221540af410f80f208fc14c80510fd2017406386a700e617943b0807b00aa043c05d80870e6a0d9c1be410f8ec21a9c0ff84e880f30a6404d8073058201e4038815900a201ec05d87610452021c2a98885021e24aa0acc827018e1d842f185f7012e208c40e83e3014901e6039882705321d8403c82510eca075c04b410f97da05644c340798f660a6402882c10d4e209c3b087370eca025c36b8079014a13e203cc29900a20b043b08765012e209c02a807100e601e40eb825080f31d8414c82c10eca025c03c80510d4e1cdc36c876700aa01c404d810e823f01142b6410f9bca26e447781db00e63e944db88e11a8e031c0628087021e154c1c580e701ca17940bb811e82d7068c0b541d1807a093a03cc05105661a9c39b86d7056e0fdc39b86a7090e02541f3840b04a2074403c410f818e031404380bb021d0b0604d80570572)) (q (ReplayFast.packedGroup 6 0x1cf42b684c9016a021c05d807b091e004c640819d017a23a40c28085089e08441e981b704a2102c1bd4015808e05d40b880ed003e00c40018057038208642aa85e309ce031c03882f7003e05d403c87910d3a22a44c3894312e20abc00a8eaf033206da00ac4d700f21d5c4958555018a0944133825f0522005401286250af6010c32f83b50295011e00f881c8063218404688b303e620d200bc6a71ba1003e8b88edd10521e7c222400386aa003c5568171000601b41d480ed02ea011439e856d002e2adc0d48e71007e013c96e8b870746011c129822504e1005e0e0835501da05c40018ab30b421e6c0ba873d00662b040188abf13aa03c421685530bee24b400b80bf038e22146438208801f05c41aa8033158200c455f800301da03c40ba842d08160704022873d1566154c2ce8081156e17dc007837b002e335c71b408186aa03b40b88ab3008a07040198ac100622afc4ea8175035216c407f914d132e26540b18c0917da0764037404f808a16c4508403f835216c401f403180da0ea40b8835500662b0400f80ed02ea10b40468081132a2fb401891cf16b900c65608ab7100e013c47e91711dba00c41c4404f8792013c1e5408186aa05d40b880ed003e01b41d4808d156e07046c38099010102364309421104a0bac71d400386aa00cc5608abb03623e8400181c7038217544ce8995171e2fb40468c4080070334073806702e20d540198ac11f4206c455d801f01da05d400180c3157e1fc40e0859901d235fc0ae82ad156d039e0b8835500662b047d081b1157603b406187f10382166402287431afe062c55b40cd82e203e407640c3933a26545c78bed188a02361a0882a80db0d540e080e7157e01b404c85d5010303b40b8804506aa00cc560801f02ea1c6c3f781b103a6045c35381e5028a02040d18ab306fa121c10a80cd01b64b74221822b02c101b61aa8033239e0d540618ab7023e26545f680e7157e05c40198ac10382007c076817516ba2ab41e9808d022e01b41158822822f0d54076817102ea06c40e986a703ca025206fc21901bd030e4ca8bed06aa039c55f8033158203b40ba81a910c2030c08b411f8e36023208bc82b16ba0fdc55683d3089d02361aa80e7157e03b40b88175011a06a4430811f07ca0bac22a408d86aa2acc0198ac1156e023408b411f932a2fb41aa80e7157e00cc560801f02ea218471d882507a63dbc55640e786aa039c55b880701fe265c604903481ff03b40ba81a902e20d540e085b1156648ec0d8803f03a5039e0b88355038203b40ba86570b4e17dc496880d038e26ac6758c8718661fc438d81b1156602341048d4a803f007c076402d805a021a03ec0e701ca012200fc0ff00ba01f400f814d02ea05c408f80c700e20bdc04380bb0ab622a44c388f7129e24ac49b812f031a070403d9196825f017403980a18ab617942cd8a410af6036c05040ff82e2007c0ba80ff023f16c400dc1a900361e0a082c553010d03fe03e8153003e02ec0db80d980e20bdc7e3814d11ed02a62a9807280fb03c400f81c70ec205d4216817106aa00cc0e98ac113aa01f455f8f3d156602a455b8b35011a4064496930d132e26544cf85fd0bf60d0c2088413186e302463f8951042e164440582890f9e2d92054c045035216c4738914d0636061c0548011170e3a2a054c73d0d161a24034854d170e1e3203ec01f06aa074c0b8803302ea473c443807d156e06a42d8801b90c2041c3c38509003501f61aa80331582275400f81c70ec2195c054837700fa023462e407d937226dc4dd8e1b1866238c7758ddf19f22d946c385a317621f1c3e28f7908b60a0c52a82a903721504481807d047902a64ea91c3155a102c7b788190f0a26e44db89bb0a82150c70d8c331152238c7758ddf19f2361c2328bb10f8e2ed452a826700f900fe022893519320514054849d032d007e01f801f01870d5404cc033239d00fe0e0801f06aa27540198ac10ec2026401f87d10fa60cfc1808303067a379434289b9190e359c0bc8a79156616742c9409982e21d0c0e6801f02ea05c488081e5008a0d540198ac106860e2c55b85b1031603fa01fc171003e0d540198ac1220200fc0ba8de5137233ac6bb8c87008a1d0c04c87cf0d3a2aec2b681451566004c3dc859d033a030c06d91df069a1274109843c81872acc3a18e7111d22adc04680bd041215f204cc8a90aa6073200fc0d9036e01c41a9805b007e1d840b88175003e030c04c811f033a004c174812f134a2fb4082412f812e202c08983a903d2113208fc01f01b2030c04c809700e200fc3b08175023e26dc60483b7101609441d4812e823f036406181b7020b02ec62e40c3803e025c06c81b700e20d4c02d803f0ec205c40ba81a9020a004c174817d136e030c478844a818705d43b08071003e036404b835300b606a401f8105002605c4174817d136e06dc06182510816047a061c0d9003e06dc3b080970752202c4d789a5135600440ba807106a6016c0d4803f020a004c0b882e902fa26dc15382f724be14242818de518ba0d0c209861d0d1216640a981c1010e309c4548d4702821a940c880490216030c44f417d98120edc405825107521054225411f90561e6402b8737023d041606c801f036e1d8404b81050752202c4d28bed05460044038835300b605d43c48c5d0a12) (ReplayFast.packedGroup 6 0xf6459e4041a502007c02e91590aaa214c36f8019138603da00cc07510a601741ec8309104238ec14b91111d2e06d42108019013500a62fa80408047031c062808701760ae43638c2b1f16028c4dc89b719d6321c7758eff1fba08743aa8493038600ea00fc06500fe015c03c8023016e05943c980a50052007c4db8eeb043a26f44a889b900e61a7406380c5216a02240468251007e099c12f84670152071480f40a9832a0afc2fa8fcc811b112400140898c4618b4317808904a205541328d470579007e00f8cdb01120942014c06500fe008c0b280b7009a014402b869d00f2031c04380bb185637b40bd86fd026626dc4de81bf05be2544014407f811a26f44a889bb1bbe26e46438ceb136e01fc35986e100460594032879300f201cc06380b700f6021c05d85530716447c0ca858d0152154c77580c506b203940bb8a790eaa1a8c20781df07ae25ac2be88ab0e620d8c06540a9818a192c11687c505ca10fa03fc6e100460594032879300f2053404689b9136e321c77587550eae01cc06380c500f6021c05d85530716163447b80a3038629e2014c073018e01ec04380bb0aa60e2c0ca88f7014600a203bc35b15ae169c56e40658046019403b835b15ae2b7403f89b91866361c397817524f2024454c4077804601da046c06500ff159c0b24077966a0d6c56f80cd00fd019601180a500ee008c052806502ea02161ec881e80cb0194721850f0109022692a82bb04563052042c2c502e90196032817480ff05943c9946080cb008c1ec806480ef11240ba406d800648bc02340238046000c01580698122011a011c1750046195c18a8069047e28045738af716460cbc5828ad50ec61ca434b859d247634f44c08997133a26541828c371dd6377c086876d08fa133c464892100da15143ca837280db0e0471282df03d901a60118069016e01cc3c9814d010e09442a98cdb137205544544069804608bc0348aef265e030c57e40698f261a5c1ad8ad715b2036413b8ac324760dfc681899680bf04b4415402382ea008c026805f016e01e411f80730f260144043805700da03240348cf1024e178c31982cf222901b649c806d011101a6026806921da45940ed81f7173625545f68c5d222a02b2034c3d90612421202fc023009a098c18a805f19e2049c2f18e3b009609e40348ae715ee2c8c1978b050bc22ca42ce923b27f21d8c1b88d3d047626044ce8995037612544378c7f00fd01a61ad8ad9039607fc570405f87b20c24042876100460134131837706b62b5c56f8ad903962b8413b923b268e01dc4cb899d132a06ec141808c80470f64184802319e2049c2f18e3b04f201a411f80730f2601440a6808721f218cc4db88e31dd6017c5d88259024501a60348af716462c142ce87291a7a1fc40ed899721662fcc8d7406980d21e4c56f8ad90396033488a406980d210040b682430c664c342ce80be80d30f64a1e402380d202dc11f879300a20534096808700e6154c06286e107b2379449c8785137226dc0648c8711523bac0118bb101fa016c0e180e1216a29e42c9406987b20c24034808582122bda034c0850f262b7c0e580d90e521fc41fb8069132d021620080b4803b0f641848e3b03fa4444042801d019e02a206cc79315be072c41580cd8e52327a05ac0b502da090c05f80c38fea48ea05fc371153502d61ec927900471cf41848335008a0ccc96a821f0542033c38b849d090a008a057c553028d02b630e81d0811b3bac6ef8bed18ba37943c9851902e60232054d44b29a2418204cc08705ee36b2046c1251761022e58989c31595021613682350116006203fc08303d9007600e9061026a01fc770808a81030914057406d92fa0fdc034ceeb1cda3a5a032c0a51041013e05d835b0419011e1408701016d00fe0a88250804b0c54001401f818e3a9411f4015847e244c69440138bda151a007c2cd0f720b1c0684003801e05d40b880ed0006004c11f8015018e017404b81c10bda01c406280f1085a021c05d807b003e277c191880d1b2230240c689370141007e4958bf319d631fc4a6811c802b017402281a90b62216c49a80ad229a057413786470a9a47b2009c00300e6000c0768171001e209c0098115010e1cf40a68079012e011403882f702ea04140a08839004a22a48db80c70c3a26ac2f181a90b62013c3458113229a01a406e4013800601e4007809701da05c402281750e8607040098d9718ba17dc4db80c7181206a42d8818b0226453492f84170261004e3a181e5008a01c404380bb0282154c0d485b1031600fc0878935229a019c02b831b02b63ee406e8250801f05d400f801317fa208c007801302ea05c4076801f000601c417b8047002a06da023c03100ba09ac0d1815d126a23a42cc80db010e02ec0a68286802b07040ba8171001e03b400f80310006021c05d85530049003e0ba801317fa000c0b880ed003e00c4063807101e210b435981e5014e019c0e081b70272068c41185e304560574311893511d2166406d808721ca08e4643800f1291004e032806302e2005439e84e301da000c0b88087015205d400f80310176004c42a81b7004b000c06c401582ea000c0b880ed003e00c405d800302ea004c42a81b700ae01c417b808701522f52009c00302ea05c4076801f0062031c02280470bc6141c28581c1002a))) (q (q (ReplayFast.packedGroup 6 0x1aa4966848b0a9a02ac3c980bd01321d84281801101ea16dc04285990c3a3eba006c003001a0182031c00300c603540018b350072007405486ff21823a0a031c063015a00740548061000608143a185cf01260f7c3ee92cd09161e4c04c87610a06143c080812a80c30d84030402f86b600ba00ec361003902b6006800281530d8454440a780061cdc049405980b2202204dc5f3013502965f585c8811317b404440a3800600f40fb85d28143000c39a837d07a21b6202cc0590bda03ca047c9971812023a04dc3bb101d02660018205217d006e2cc801a812f1e443b2821d17c63aac13440958d2a4244291408f9d7e220c576408d8c7a3d7a035cc6121ca04ec035408b8bda14ac40440898bce2bb2042c28f105101c60b785c080cf131c5e8839a800f001c09b4005800e0012010c00700410196003819a80c7001c0ab4061800e06aa02cc0070549011e00380b28087001c75d4041800e401201fc00713c500ee00394b2806f001c0904033800e0452018c007012d00be0038ae4803b001c5484017985237b44db906324b500560039386801717fc1864007802e001c4c98031002e000c00a823f0f26002c0b6802f029a01e402880c5003a01cc128855502aa00fc4c388a9186a007c31c8637125625c423e826704ca010c04280490bde03042bd401b83ae1a4200bc0310006006c00a823f00160324003801704a23dbc4dc8d67197e015c353873501d607ac04a806325ae057a00bc031003601cc0638003002e08fc019810b006e023404440378bca188c401904080670c2400383e3043e31a200dc003002a00c40a6807900a201cc063800b01920314001823f02da1e4c00d803302aa094420588191ede1e142a08543137226dc6a28d47216a078401d4033801605b400383e30612464c011cd450d7a515c041401b806201cc063800b0192001c00183e30bca1554311803f18ba1bf40998309136e0b7423f8eeb23b2048a00bc00707a6029a005c0070062021c00586b3003608fc02e89930406016400a80a70ab601045fe83d309ce142c128801700ae01e434e8791003e097c0ac401b801600c404380730aa61e4c00d8057008e000a00dc031000e264c34e80bb007e2f547468292801700c4005823f00060056018800707c6029a005c0310016015c3c8807900a21a5404380730aa60054063807b031e008a00ac03100a2002c02b86950036021c02d80fd01c2000c017808902aa0182005c0310016053439e80310176031c043800700e601ec2a98015047e017401b80330bca0bdc04c845711ee22f49d2848f00b624dc4a68bfb08f2011433380a0802b01cc2a980c7104e0e2c00a80e100e2003402d401b8b62006a030c633050d00c6003803110aa000c033806500ce001c018800302d20f8c8c3885500ba09ac030822280cf001c018800302d22f0c8c3885500ba022c1358067020e07d2045c0070062000c8c38bc307c6057488c8e428083001c42a91c308320a72018c003000e00c40458040811b3b3c3bf80de80833a14020800700060f8c2e740418082022e0348006810737943c983f705622ec2020c08b0082407c07d899517da31fc041408b8112000a041cf6f0105022600383e3061231a413e8caa81075274124401b8036001a034c039000501060208993000d01960418e84808301040328068810b001c43080fd010706a40e440698082001c07e80391d8d002e005800280cb1664003801b01f9002e00388610015010600389930081011e0888006808301040018007003a011c07789b9186600e407d4047803a00bc80c8997132a2fb402385550e521a5c5f98c37000e0f8c47b82f517160ccc2f181db27721fea023c7471bc900760038861003a0dd2020c95b000e00c601c944e8037006c018402f800e07f411b401d8c22001c430801d0109007e4088756803317942aa857b0cae031405d80290279001e0ba8041003e01a40038719203e02440174007803e017402080730aaa011c0a6801902aa229c0de88bd1182015c003896102062554128807900a201a4062804d010e1e448b58d8d176215d42c18290803301a400f807b10a61b7c00c404780d201ec03480fd00ca011a03ac309053d01a600f805d0082021c0348075018e01cc2f28555016e02ec25b805b06ae07e203fcfd700ad01d60238041010e01a405d80750082014402b869500d2031c00f805d00e617942aa80b7018a01e403f825102aa040c1fc80b1129610d4334407f8082015c028801f00ba01cc06385e50aaa0f6418483350666013405e81db0af62fd45cd40758082021c03480c7003e017403985e50aaa02dc05d84b700b6011439e92d5029a01d4128815527aa23dc9d2848f129a11e487791c080eb0f64184867d066a0ccc0678475134e107c74b4069808e0104039801f0e3201440a6805d0aaa214c36f801902aa261c4aa80b704a223dc1ac805b115225c44b0893700ea1d8406283150466019402b804d179a2f8c3c88eab22d6087435e808304be07b2032c5b1003e1c6442986df00320194047404182860102032c73d008a0c6c62a4041808201a493c4041a502007c02e9159039e007c02e80410e521fc44cb8bf322b22f242aa899f12a226746ef8c37132a34f43b18cf900ca022c0c981a1158608b4187839c80cb007c02e91590aaa260417a8d3d03b6) (ReplayFast.packedGroup 6 0x1a9c39a80d306ba016c05080ab017e010436a803d01aa416c10d40098022005a001c00d003a008c01f823f0f2601440a6802704a2029400180b7025a017c5b98785137226dc2768e1b18123bac87d8c6b17620ea41e082590656014c0c088db12160a9c134800902ee06e4360856f0901000e006801d007e009c128814d00a208fc2168073001e03240b6800b0006079c01589ad134a06f45f680828057003400e802300a2335463586010195003e01f800d004e0944049823f0f26053401780c7002e024c05280ad014602c4047808d0936043c06b94d10d5a020424e80c3001e0902013c01d004600fc006814d00a208fc3c98f6f081626dc7f78b730f0a302477584ed18d6403c5d883bb057e099c26f8086803f1b8400bc00d003e005c01380c9012200aa013c01d001a1d9400b807f016d007e011800d003a005c05b805700a200cc02687710d2a017400f837700e617b400986cb10120c0c180847d135626b421c8d671bbe06f446d87910c96025a012c01d0bda155403885c4803f003400e8023006601740288771009a005c05b805704a2055429183b107f21cb404a89ab135a26940ea8e1b1ace377c47a8b9b07260e140dc8118802f003402b8017003e0074006869d0eca017401880c9040e0ad4012401f803a003402b8765002e017402680870ab6009400f80c8804b00343c8869d215e33dc0aa8961083203447758128803f003400b80570d3a00e442d804d00a208cc013801f014a024c97484cc803f003400e801700ba021c2ad804d00a2015c3c8869d0eca09440aa81031152007c7c889a512e2099c12f809b055e134c0124039801a021c028805d018e00e402380ad00b500e600e800d010e01443b8805d018e179c023802d00b600e40aa4027801a007400b805d010e156c3ed80ad00e603f42f68027001a007402b86950ee205540818059134a3502023c01d08823a9c1184031801a00743b280b502aa00c200bc00d003a015c11f8799006601cc0438553007e1a74a918251016a03241038e0b12c22e3c6b38c09137625fc14a880922e23fa400b403f801a01e201dc14d02aa004a018c01300e500be006801d014a01cc2fb8d1716e626b41fb81bd2555005e00e80230c0200c419588db005e005a018c01d004617fc30082e6805f18f431d83ae80470034062401d801a00c200ac9211ff500360178023001a08bc00e400d801a024c00a80a50162029ca68849a8047003405a8022803b005400e801501fa1fc44cb8c0918d60ea403a800c805f005474240278126033ca6880a6804749e400ac02f00d20034052803b002a1c6c01186a7019a1c02011c01500d208ba00ac01500d21d94013401580ee00ec034800d014a036c117805d00d2005401f9361008e078c2ce923b0aa632744cb899517e630245f68c7f03b2271414a84bf009e011c2ce85532476265463f8bed097e265c6048295193a2fcc4e281d90046195c0068377019645c4142809e808f01a48b4403f80d2456200ac00d0076029406d8014807701dc01d804b00d200fc013c02700de202201fc091007601a402e8047007e078c9b08069007648ec4cb8c09052a012c2ce8c9d17e627144ca8c7f17da154c81181d9097e013e21d809c807700ec026404b80d21c04048801480770244031402780d217b40f7402380d2003405280230076012c353804f0096009c011404f80c21c6c036404b807601a400a822f00c100ee0118069001a029401d80db0e01009e0348761004e1c0201dc069002a00ec40489ab18662cd4183403b80d201740b293070e522cd45ee9019132a013c0348bed1c7e078c98680af0109008e0348701012200ec0448b3500d201343f8804b00c2265c4ca899f098630244718c7f12a2008a01dc0690e020174048806902ca00fc01d8047085e408a011c00d06ee179c0328ebf18c201ac406861f0ab604fc45d828b0b8213bc1bc40038046000a041c083000501d603a8002801f003c00140918122000a06dc1ad00050346068800281b33b3c00140d5834a000a069c1eb0005033e603800280ab1d3c001402780aa000a012c025004d03369178002819700941e340c391d6000a05fd13f000502d67468002816734cc00140b198d2000a055c333000502a619d8002814f0cd400140a58612000a04cc3d50005024e1e68002811f0804001408d83ee000a042c40115ad01de0348700805f01a4017403980060f3402e8c070832034452681890676112c069819d0499003601c802b00721c040018091001901660018f91130e076c49594710675003601c802f001a0174117814f0ee20164037c1af1355018603b8060807300e400680ad003a3a0c0378003040a01742e787430752024c67192cd135602f467580fd13bd01be006805d015a007474185ed0dfe03f44964061811e1fc2006c00d0e020034015800301220034117800d028600bc9b082db029e1fc49868771132e26744ca8c371812377c5f680a50a320d6c1108ad900c22b5a031c723253d0186046806e801b003401cc0691d090036216823300c6195c00680ad289e0074741844701fa004437f80fb0ee224b43948997133a265464e86010bfe30dc6ef8bed0772172420684dd05ce1f1c1c089230f3e1512008c6a7014d0036031800d0006081401c87430b9e513c00e89770ba63a0c04983a907be)) (q (ReplayFast.packedGroup 5 0x1ec05d80052382318401480190522135c3e1811b03be0ee40ee828c80030074004803f001a002c00b8003001e01cc2f68d93135a377c00a8001014a34441308013016e2f7c064816b0166059c5d184870171004e0018017001a002401f801d00e61554067819f021602ec0454001807e00740068015001e094400080b70d8a001e1ac80c90122016a000c03f002e003400e80090046003c128815500e6004c35285ed1b2626ac6a380151ca614fc04389ad1bbe33ac4d285550d6600440648fe9000e13c40ef825b000203940608896800f00740068003002e002439a801101a601cc2f686a7006e400442d80fd003602840038042802b00340048003002e002c00780730e6a1a9c3c7870f093e127402a801f1a22005420f826101720084012c671074d007e006801d007e008c00480730bda364c4d288df135a06f41288155005a1a943a88753004a171408d8424801f0074006801f004600fc0048087004e0534028802b0e3605b403985ed0026364c0aa82ff06020c0c4d589ad001e386c6758c871bbe06f40178bb1195211f423f84d514f200d446c892513661f242a2861f0b363b62015c009003a003401180870ab6009c0a6805100e617b46c986cb135626b44d28e1b1bbe06f47408dbb176206e401583771366068446c402b801a00fc00e8009007601ca013c03f003a00340048023003e0534028878f0f2a1e5c03985550bda364c4d589a51c3633ac64388df00561c6c0b68087005a05541808303002a00bc23e807d006a009c024402f803a003401f8009002e01cc02885ed0aaa053436090010afe076c07e80bd008a02a412982570132089c177402b807e007400680090046007c0288073029a17b4365847d1b2626ac70d8e81134a237c64385550f2e1e5400981bb010e0684181807d073a009e28b851f004900560058003001200fc00e8555019e1064085884f0c3a022a007c00d0006005c0a6819f0071002e00187e9002d002602e8003801a007411f800300e605040434003803a005c006803f001202dc11f879323ae094405280030d4e1cd40364009807e007c00680030012029404380730aa6024c11f8793001626ac4d689a5190e06f45f69171048e38fc415839507ee24541cf82590eb61d5c35186a51fb2003c03e859309ce036407e400b801a0074011803f00e600240438377085a08fc3c98c6b1b2642f414a8149019609fc142800b0eb61d5c351800f1376377c3e4851519961512007c00d047e45c41238e3f01c61362005c00d007e08fc3c981bd1dd626ec4be82471c7e019c00a4009803a003400b8003047e09447b789b7181231ac1d480090192) (q (ReplayFast.packedGroup 2 0x17b46c989ab19d600040528d1104c200141f8849f093a107c05c802517450016006801d002e002403985ed0166024423c80fd20010006006800f04a2000405b8357000d000600b8003001a008c004801d007e0004043800f00e617b46c989af12a2269446f89ab19d626c42aa86b30022067c06480c7006e) (ReplayFast.packedGroup 0 0x1d001a002400180170016003c353873500e6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476683 : (runProg 6 (evenMask 217) (s2476683,get4 s2476683 0) p2476683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z869 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h53 h56 h58 h59 h61 h64 h91 h100 h106 h107 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476683 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3102 u92 92) u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,Z3937,Z882,Z882⟩,(R u27 Z1541 27),Z2348⟩,⟨⟨(R u71 Z312 71),Z3331,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1067 6),Z4019,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1715 u36 36),Z2475⟩,⟨⟨Z575,Z3620,Z575,Z575⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4129 u107 107),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨(R u71 Z726 71),Z3829,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,(R Z2143 u58 58),Z2797⟩⟩,⟨⟨⟨Z35,(R (R Z3207 u122 122) u125 125),Z35,Z35⟩,⟨(R u27 Z916 27),(R Z3958 u106 106),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1576,Z2384⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1102 70),Z4040,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,(R u57 Z2503 57)⟩,⟨⟨Z609,Z3689,Z609,Z609⟩,⟨(R u28 Z1280 28),Z4151,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u7 Z1974 7),Z2651⟩,⟨⟨Z775,Z3866,Z775,Z775⟩,(R Z1477 u125 125),Z2229,(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3255,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z3978,Z981,Z981⟩,Z1623,Z2411⟩,⟨⟨Z428,Z3463,Z428,Z428⟩,⟨(R u71 Z1146 71),Z4062,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1844 100),(R Z2566 u58 58)⟩,⟨⟨(R u6 Z642 6),Z3735,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u28 (R u27 Z1327 27) 28),(R u56 Z2019 56),Z2688⟩,⟨⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,(R Z2297 u61 61),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3306,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1015,Z3998,Z1015,Z1015⟩,(R u1 Z1655 1),Z2444⟩,⟨⟨(R u27 Z484 27),Z3534,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u56 Z1181 56),Z4096,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1889,Z2594⟩,⟨⟨Z682,Z3786,Z682,Z682⟩,(R u28 (R u27 Z1385 27) 28),(R u57 Z2081 57),Z2753⟩,⟨⟨Z849,(R Z3917 u106 106),Z849,Z849⟩,Z1519,(R Z2328 u125 125),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3942,Z892,Z892⟩,(R u27 Z1546 27),Z2359⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3341,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4024,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2483⟩,⟨⟨(R Z579 u92 92),Z3639,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u121 Z1249 121),Z4133,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1947 70),Z2638⟩,⟨⟨(R u71 Z732 71),Z3835,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),Z2181,(R (R Z2803 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z3962,Z937,Z937⟩,(R Z1585 u91 91),Z2388⟩,⟨⟨(R u65 Z396 65),Z3410,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1113 7),Z4046,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1829 100),(R u121 Z2522 121)⟩,⟨⟨Z616,Z3696,Z616,Z616⟩,⟨Z1300,Z4157,Z1300,Z1300⟩,(R u71 Z1988 71),(R u56 Z2658 56)⟩,⟨⟨Z784,Z3875,Z784,Z784⟩,Z1481,Z2236,(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3259 u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z993,Z3982,Z993,Z993⟩,Z1633,Z2422⟩,⟨⟨Z440,Z3488,Z440,Z440⟩,⟨(R u71 Z1153 71),Z4081,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1848 100),Z2571⟩,⟨⟨(R u6 Z653 6),Z3756,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1336 27),Z2039,(R u53 Z2701 53)⟩,⟨⟨(R u65 Z821 65),Z3901,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1503,Z2306,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3314 u120 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z4002,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),(R Z2458 u64 64)⟩,⟨⟨Z501,Z3547,Z501,Z501⟩,⟨Z1194,(R (R Z4113 u106 106) u107 107),Z1194,Z1194⟩,(R u6 Z1909 6),(R Z2615 u59 59)⟩,⟨⟨(R u7 Z694 7),Z3793,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u28 Z1389 28),(R (R Z2112 u106 106) u107 107),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨Z860,Z3921,Z860,Z860⟩,Z1525,Z2333,(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3183 u58 58) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z3946,Z897,Z897⟩,(R u27 Z1552 27),Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3375,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),Z4030,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1757,Z2487⟩,⟨⟨Z586,Z3645,Z586,Z586⟩,⟨(R u121 Z1261 121),Z4139,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1952,Z2642⟩,⟨⟨Z749,Z3841,Z749,Z749⟩,Z1457,(R Z2193 u59 59),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z950 u91 91),Z3966,(R Z950 u91 91),(R Z950 u91 91)⟩,(R u28 Z1593 28),Z2393⟩,⟨⟨(R u65 Z405 65),Z3417,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1124 7),(R Z4052 u106 106),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1833 100),(R Z2537 u117 117)⟩,⟨⟨Z625,Z3712,Z625,Z625⟩,(R Z1316 u92 92),(R u71 Z1997 71),(R Z2671 u36 36)⟩,⟨⟨Z790,Z3879,Z790,Z790⟩,Z1485,(R u100 Z2267 100),Z2850⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3291,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z3988,Z1000,Z1000⟩,Z1637,(R Z2431 u107 107)⟩,⟨⟨Z453,Z3496,Z453,Z453⟩,⟨Z1163,Z4087,Z1163,Z1163⟩,Z1852,Z2580⟩,⟨⟨(R u70 Z667 70),Z3762,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u28 (R u27 Z1377 27) 28),Z2064,(R u53 Z2712 53)⟩,⟨⟨(R u65 Z832 65),Z3905,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,Z2313,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4010,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u65 Z1681 65),Z2464⟩,⟨⟨Z527,Z3575,Z527,Z527⟩,⟨(R Z1214 u120 120),(R Z4117 u106 106),(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R u6 Z1918 6),(R Z2620 u59 59)⟩,⟨⟨(R u7 Z703 7),Z3805,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u28 Z1393 28),Z2124,(R u56 Z2764 56)⟩,⟨⟨Z869,Z3925,Z869,Z869⟩,Z1530,Z2337,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z3952,Z905,Z905⟩,Z1564,(R Z2380 u106 106)⟩,⟨⟨Z368,Z3382,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4035,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1769 u36 36),(R u57 Z2496 57)⟩,⟨⟨Z596,Z3663,Z596,Z596⟩,⟨(R u28 Z1272 28),Z4145,(R u28 Z1272 28),(R u28 Z1272 28)⟩,(R u7 Z1967 7),Z2646⟩,⟨⟨Z760,Z3860,Z760,Z760⟩,Z1466,Z2223,(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3244,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z962 28),Z3974,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1616,Z2398⟩,⟨⟨(R u65 Z412 65),Z3445,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1132,Z4056,Z1132,Z1132⟩,(R u100 Z1840 100),Z2551⟩,⟨⟨Z633,Z3719,Z633,Z633⟩,(R Z1320 u122 122),(R u71 Z2003 71),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z798 1),Z3883,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2276,(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3297,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1004,(R Z3994 u106 106),Z1004,Z1004⟩,(R u1 Z1644 1),Z2437⟩,⟨⟨(R Z473 u106 106),Z3521,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u56 Z1172 56),(R Z4092 u107 107),(R u56 Z1172 56),(R u56 Z1172 56)⟩,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u28 (R u27 Z1381 27) 28),(R u57 Z2074 57),(R u53 Z2723 53)⟩,⟨⟨Z840,Z3911,Z840,Z840⟩,Z1514,(R Z2323 u125 125),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3323,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,Z4014,Z1057,Z1057⟩,Z1693,Z2470⟩,⟨⟨Z560,Z3593,Z560,Z560⟩,⟨(R u57 Z1223 57),(R Z4123 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1924 6),Z2625⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1430,(R Z2138 u58 58),(R u56 Z2768 56)⟩,⟨⟨Z875,Z3933,Z875,Z875⟩,(R u27 Z1535 27),Z2342,Z3095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3103 u92 92),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z3938,Z884,Z884⟩,Z1543,Z2351⟩,⟨⟨(R u71 Z313 71),Z3333,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1069 6),(R Z4021 u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1716 u36 36),Z2477⟩,⟨⟨(R Z576 u92 92),Z3632,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R Z4130 u107 107),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u70 Z1941 70),Z2632⟩,⟨⟨(R u71 Z727 71),Z3830,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1445,Z2175,(R (R Z2800 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3209 u122 122) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,(R Z3959 u107 107),Z925,Z925⟩,(R Z1581 u91 91),Z2385⟩,⟨⟨(R u1 Z382 1),Z3390,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1103 70),Z4041,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1798 u107 107),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z610,Z3690,Z610,Z610⟩,⟨(R u28 Z1281 28),Z4152,(R u28 Z1281 28),(R u28 Z1281 28)⟩,(R u7 Z1976 7),(R u56 Z2652 56)⟩,⟨⟨Z777,Z3868,Z777,Z777⟩,(R Z1478 u125 125),Z2230,(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3256,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z984,Z3979,Z984,Z984⟩,Z1627,Z2412⟩,⟨⟨Z431,Z3469,Z431,Z431⟩,⟨(R u71 Z1148 71),Z4077,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1845 100),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z644 6),Z3737,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u28 (R u27 Z1328 27) 28),(R u56 Z2025 56),(R u100 Z2689 100)⟩,⟨⟨(R u1 Z809 1),Z3897,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,(R Z2299 u61 61),(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3309,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u53 Z1017 53),Z3999,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u1 Z1656 1),Z2446⟩,⟨⟨Z487,Z3538,Z487,Z487⟩,⟨Z1184,Z4099,Z1184,Z1184⟩,(R (R Z1901 u69 69) u117 117),Z2597⟩,⟨⟨Z686,Z3787,Z686,Z686⟩,(R u28 Z1386 28),(R u57 Z2083 57),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨Z852,(R Z3918 u106 106),Z852,Z852⟩,Z1520,Z2329,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3943,Z894,Z894⟩,(R u27 Z1547 27),Z2363⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1077 6),Z4025,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1731 100),Z2484⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨(R u121 Z1251 121),Z4134,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1949 70),Z2639⟩,⟨⟨Z735,Z3837,Z735,Z735⟩,(R Z1454 u61 61),Z2188,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u91 91),Z3963,(R Z945 u91 91),(R Z945 u91 91)⟩,(R Z1586 u91 91),Z2389⟩,⟨⟨(R u65 Z399 65),Z3412,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4047,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1830 100),(R u121 Z2523 121)⟩,⟨⟨Z618,Z3707,Z618,Z618⟩,⟨Z1301,Z4165,Z1301,Z1301⟩,(R u71 Z1991 71),(R u56 Z2660 56)⟩,⟨⟨Z786,Z3876,Z786,Z786⟩,Z1482,Z2239,Z2823⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3260 u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,Z3983,Z996,Z996⟩,(R Z1634 u92 92),Z2424⟩,⟨⟨Z442,Z3489,Z442,Z442⟩,⟨(R u71 Z1155 71),Z4082,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1849 100),Z2573⟩,⟨⟨Z656,Z3758,Z656,Z656⟩,(R u27 Z1339 27),(R u100 Z2042 100),(R u53 Z2704 53)⟩,⟨⟨(R u65 Z824 65),Z3902,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1504,Z2307,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3315 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z4003,Z1032,Z1032⟩,(R u65 Z1673 65),(R Z2460 u64 64)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3550,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,⟨Z1200,(R Z4114 u106 106),Z1200,Z1200⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨(R u7 Z697 7),Z3794,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u28 Z1390 28),Z2118,(R u53 Z2758 53)⟩,⟨⟨Z863,Z3922,Z863,Z863⟩,Z1526,Z2334,(R (R Z3050 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3184 u58 58) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z3947,Z898,Z898⟩,(R u27 Z1553 27),(R Z2376 u106 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3376,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4031,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1760,Z2488⟩,⟨⟨Z587,Z3649,Z587,Z587⟩,⟨(R Z1263 u91 91),Z4140,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1958,Z2643⟩,⟨⟨Z752,Z3854,Z752,Z752⟩,Z1460,(R Z2194 u59 59),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z951,Z3967,Z951,Z951⟩,(R u28 Z1598 28),Z2394⟩,⟨⟨(R u65 Z408 65),Z3420,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1126 7),(R Z4053 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1834 100),Z2541⟩,⟨⟨(R Z627 u69 69),Z3713,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u92 92) u122 122),(R u71 Z1999 71),Z2675⟩,⟨⟨Z791,Z3880,Z791,Z791⟩,Z1486,Z2268,(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3293,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1001 u92 92),Z3989,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R Z1638 u92 92),(R Z2433 u107 107)⟩,⟨⟨Z459,Z3510,Z459,Z459⟩,⟨Z1164,Z4088,Z1164,Z1164⟩,(R u53 Z1860 53),Z2583⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u28 (R u27 Z1378 27) 28),(R u57 Z2067 57),(R u53 Z2713 53)⟩,⟨⟨(R u65 Z834 65),Z3906,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1511,Z2315,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4011,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u65 Z1682 65),Z2467⟩,⟨⟨Z528,Z3579,Z528,Z528⟩,⟨(R Z1215 u120 120),(R Z4120 u106 106),(R Z1215 u120 120),(R Z1215 u120 120)⟩,(R u6 Z1920 6),Z2621⟩,⟨⟨(R u7 Z706 7),Z3806,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u28 Z1394 28),Z2126,(R u56 Z2765 56)⟩,⟨⟨Z870,Z3926,Z870,Z870⟩,Z1531,Z2339,Z3083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3204,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z907 27),Z3953,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1569,(R Z2381 u106 106)⟩,⟨⟨(R u1 Z370 1),Z3384,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),(R Z4037 u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1773 100),(R u57 Z2497 57)⟩,⟨⟨Z599,Z3665,Z599,Z599⟩,⟨Z1274,Z4146,Z1274,Z1274⟩,(R u7 Z1968 7),Z2647⟩,⟨⟨Z769,Z3861,Z769,Z769⟩,Z1468,Z2224,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3245,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3975,Z974,Z974⟩,Z1617,Z2399⟩,⟨⟨Z417,Z3446,Z417,Z417⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1841 100),(R Z2562 u58 58)⟩,⟨⟨(R u6 Z635 6),Z3721,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1321 u92 92) u122 122),(R u71 Z2004 71),Z2682⟩,⟨⟨(R u1 Z800 1),Z3884,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2278,(R u56 Z2860 56)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3300,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u53 Z1008 53),(R Z3995 u107 107),(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u1 Z1647 1),Z2439⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,⟨Z1174,Z4093,Z1174,Z1174⟩,Z1879,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u28 (R u27 Z1382 27) 28),(R u57 Z2076 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z845,Z3912,Z845,Z845⟩,Z1516,(R Z2325 u125 125),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3325,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1060 6),Z4015,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2471⟩,⟨⟨Z566,Z3596,Z566,Z566⟩,⟨(R u57 Z1225 57),(R Z4124 u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1925 6),Z2626⟩,⟨⟨(R u71 Z720 71),Z3826,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1433,(R Z2140 u58 58),Z2770⟩,⟨⟨Z876,Z3934,Z876,Z876⟩,Z1536,Z2343,(R Z3099 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3104 u92 92) u122 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3940,Z886,Z886⟩,Z1544,Z2357⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3335,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1071 6),(R Z4022 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1720 100),Z2481⟩,⟨⟨(R Z577 u92 92),Z3633,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R u57 Z1234 57),(R Z4131 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1944 70),Z2633⟩,⟨⟨(R u71 Z729 71),Z3831,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),Z2177,(R (R Z2801 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3210 u122 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z928,(R Z3960 u107 107),Z928,Z928⟩,(R Z1582 u91 91),Z2386⟩,⟨⟨(R u1 Z385 1),Z3401,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1105,Z4042,Z1105,Z1105⟩,(R u100 Z1827 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z612,Z3691,Z612,Z612⟩,⟨(R u28 Z1283 28),Z4155,(R u28 Z1283 28),(R u28 Z1283 28)⟩,(R u7 Z1977 7),(R u56 Z2654 56)⟩,⟨⟨Z778,Z3873,Z778,Z778⟩,(R Z1479 u125 125),Z2233,(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3257,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z989,Z3980,Z989,Z989⟩,Z1628,Z2416⟩,⟨⟨Z434,Z3472,Z434,Z434⟩,⟨(R u71 Z1150 71),(R Z4079 u106 106),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1846 100),Z2568⟩,⟨⟨(R u6 Z647 6),Z3739,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1333 27),(R Z2033 u36 36),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z811 1),Z3898,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R Z2301 u61 61),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3311 u120 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u53 Z1019 53),Z4000,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u1 Z1658 1),(R Z2456 u64 64)⟩,⟨⟨(R u27 Z490 27),Z3545,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1190,Z4100,Z1190,Z1190⟩,(R (R Z1902 u69 69) u117 117),Z2606⟩,⟨⟨(R u7 Z688 7),Z3789,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u28 Z1387 28),(R u121 Z2107 121),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨Z854,(R Z3919 u107 107),Z854,Z854⟩,Z1522,Z2330,(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3944,Z895,Z895⟩,Z1549,Z2365⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3372,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1079,Z4026,Z1079,Z1079⟩,(R Z1744 u106 106),Z2485⟩,⟨⟨Z583,Z3642,Z583,Z583⟩,⟨(R u121 Z1252 121),Z4137,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1950 70),Z2640⟩,⟨⟨Z739,Z3839,Z739,Z739⟩,Z1455,(R Z2191 u59 59),(R Z2805 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z948 u91 91),Z3964,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1587,Z2390⟩,⟨⟨(R u65 Z402 65),Z3413,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4049,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1831 100),(R u121 Z2528 121)⟩,⟨⟨Z619,Z3708,Z619,Z619⟩,⟨Z1303,Z4166,Z1303,Z1303⟩,(R u71 Z1993 71),Z2662⟩,⟨⟨Z787,Z3877,Z787,Z787⟩,Z1483,Z2242,Z2824⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3261 u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z998 u92 92),Z3984,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1635 u92 92),(R Z2429 u107 107)⟩,⟨⟨Z448,Z3491,Z448,Z448⟩,⟨(R u71 Z1156 71),Z4083,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1850 100),Z2577⟩,⟨⟨(R u70 Z661 70),Z3759,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u27 Z1348 27) u59 59),(R u100 Z2048 100),(R u53 Z2706 53)⟩,⟨⟨(R u65 Z828 65),Z3903,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1508,Z2309,(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3316 u120 120),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z4004,Z1035,Z1035⟩,(R u65 Z1676 65),(R Z2461 u64 64)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3551,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,⟨(R Z1212 u120 120),(R Z4115 u106 106),(R Z1212 u120 120),(R Z1212 u120 120)⟩,(R u6 Z1914 6),(R Z2618 u59 59)⟩,⟨⟨(R u7 Z700 7),Z3801,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u28 Z1391 28),Z2119,(R u53 Z2759 53)⟩,⟨⟨Z866,Z3923,Z866,Z866⟩,Z1528,Z2335,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3198,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z3948,Z902,Z902⟩,Z1562,(R Z2377 u106 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3378,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4032,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z590,Z3651,Z590,Z590⟩,⟨Z1269,Z4141,Z1269,Z1269⟩,(R u7 Z1962 7),Z2644⟩,⟨⟨Z755,Z3858,Z755,Z755⟩,Z1462,(R Z2195 u59 59),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3242,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z952,Z3968,Z952,Z952⟩,(R u28 Z1599 28),Z2395⟩,⟨⟨(R u65 Z409 65),Z3441,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1127 7),Z4054,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1837 100),Z2544⟩,⟨⟨(R Z628 u69 69),Z3716,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u92 92) u122 122),(R u71 Z2000 71),(R u100 Z2676 100)⟩,⟨⟨Z792,Z3881,Z792,Z792⟩,Z1487,(R u100 Z2269 100),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3294,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1002 u92 92),Z3990,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R Z1639 u92 92),(R Z2434 u107 107)⟩,⟨⟨(R Z469 u106 106),Z3517,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u56 Z1167 56),Z4089,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u53 Z1866 53),Z2586⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u28 (R u27 Z1379 27) 28),(R u57 Z2070 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u65 Z835 65),Z3907,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1512,Z2317,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3320,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4012,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u65 Z1684 65),Z2468⟩,⟨⟨Z554,Z3589,Z554,Z554⟩,⟨Z1216,(R Z4121 u106 106),Z1216,Z1216⟩,(R u6 Z1921 6),Z2623⟩,⟨⟨Z709,Z3808,Z709,Z709⟩,(R u28 Z1395 28),Z2128,(R u56 Z2766 56)⟩,⟨⟨Z872,Z3927,Z872,Z872⟩,Z1533,Z2340,Z3084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3205 u122 122) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z911,Z3954,Z911,Z911⟩,Z1570,Z2382⟩,⟨⟨(R u1 Z373 1),Z3385,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),(R Z4038 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1775 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R Z601 u5 5),Z3668,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z4147,Z1275,Z1275⟩,(R u7 Z1971 7),(R u56 Z2648 56)⟩,⟨⟨Z771,Z3862,Z771,Z771⟩,Z1475,Z2226,(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3246,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z3976,Z978,Z978⟩,Z1621,Z2401⟩,⟨⟨Z421,Z3451,Z421,Z421⟩,⟨(R u71 Z1142 71),Z4060,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1842 100),(R Z2563 u58 58)⟩,⟨⟨(R u6 Z638 6),Z3722,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u28 (R u27 Z1324 27) 28),Z2005,(R u100 Z2683 100)⟩,⟨⟨(R u1 Z802 1),Z3885,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2287,(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3302,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u53 Z1011 53),(R Z3996 u107 107),(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u1 Z1650 1),Z2440⟩,⟨⟨Z478,Z3525,Z478,Z478⟩,⟨(R u56 Z1176 56),Z4094,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1880,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3782,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u28 (R u27 Z1383 27) 28),(R u57 Z2078 57),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z846,Z3913,Z846,Z846⟩,Z1517,(R Z2326 u125 125),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3327,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1063 6),Z4016,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1701,Z2473⟩,⟨⟨Z568,Z3602,Z568,Z568⟩,⟨(R u57 Z1226 57),(R Z4125 u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2627⟩,⟨⟨(R u71 Z721 71),Z3827,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,(R Z2141 u58 58),Z2771⟩,⟨⟨Z878,Z3935,Z878,Z878⟩,Z1537,Z2345,(R (R Z3100 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3158,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3941,Z889,Z889⟩,(R u27 Z1545 27),Z2358⟩,⟨⟨Z315,Z3337,Z315,Z315⟩,⟨(R u6 Z1073 6),Z4023,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1722 100),Z2482⟩,⟨⟨(R Z578 u92 92),Z3635,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u57 Z1235 57),Z4132,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1946 70),Z2636⟩,⟨⟨(R u71 Z730 71),Z3833,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),Z2179,(R (R Z2802 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3211,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z931,Z3961,Z931,Z931⟩,(R Z1583 u91 91),Z2387⟩,⟨⟨Z391,Z3408,Z391,Z391⟩,⟨Z1110,Z4045,Z1110,Z1110⟩,(R u100 Z1828 100),(R u121 Z2516 121)⟩,⟨⟨Z613,Z3694,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4156,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1978 7),Z2656⟩,⟨⟨Z781,Z3874,Z781,Z781⟩,(R Z1480 u125 125),Z2235,(R u53 Z2820 53)⟩⟩,⟨⟨⟨Z188,(R Z3258 u125 125),Z188,Z188⟩,⟨Z990,Z3981,Z990,Z990⟩,Z1629,Z2418⟩,⟨⟨Z437,Z3483,Z437,Z437⟩,⟨(R u71 Z1152 71),(R Z4080 u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1847 100),Z2570⟩,⟨⟨(R u6 Z650 6),Z3746,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1334 27),(R u100 Z2038 100),(R Z2695 u120 120)⟩,⟨⟨Z814,Z3900,Z814,Z814⟩,Z1502,Z2303,(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3312 u120 120),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u53 Z1022 53),Z4001,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u1 Z1659 1),Z2457⟩,⟨⟨(R u27 Z493 27),Z3546,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1191,Z4101,Z1191,Z1191⟩,Z1905,Z2610⟩,⟨⟨(R u7 Z691 7),Z3791,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u28 Z1388 28),(R u121 Z2109 121),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨Z858,(R Z3920 u107 107),Z858,Z858⟩,Z1523,Z2332,(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3182 u61 61) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3945,Z896,Z896⟩,Z1550,Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3373,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1084,Z4029,Z1084,Z1084⟩,Z1746,Z2486⟩,⟨⟨Z584,Z3644,Z584,Z584⟩,⟨(R u121 Z1260 121),Z4138,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1951 70),Z2641⟩,⟨⟨Z746,Z3840,Z746,Z746⟩,Z1456,Z2192,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3235 u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z949 u91 91),Z3965,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u28 Z1588 28),Z2392⟩,⟨⟨(R u65 Z403 65),Z3415,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1122 7),Z4050,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1832 100),(R u121 Z2529 121)⟩,⟨⟨Z622,Z3710,Z622,Z622⟩,⟨Z1312,Z4167,Z1312,Z1312⟩,(R u71 Z1994 71),(R u56 Z2665 56)⟩,⟨⟨Z789,Z3878,Z789,Z789⟩,Z1484,(R u100 Z2266 100),Z2849⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3263 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z999 u92 92),Z3987,(R Z999 u92 92),(R Z999 u92 92)⟩,(R Z1636 u92 92),(R Z2430 u107 107)⟩,⟨⟨Z450,Z3495,Z450,Z450⟩,⟨Z1158,Z4084,Z1158,Z1158⟩,(R u100 Z1851 100),Z2579⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u28 (R u27 Z1376 27) 28),(R Z2061 u120 120),(R u53 Z2707 53)⟩,⟨⟨(R u65 Z830 65),Z3904,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2311,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3317,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z4009,Z1041,Z1041⟩,(R u65 Z1679 65),Z2462⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3566,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,⟨(R Z1213 u120 120),(R Z4116 u106 106),(R Z1213 u120 120),(R Z1213 u120 120)⟩,(R u6 Z1915 6),(R Z2619 u59 59)⟩,⟨⟨(R u7 Z701 7),Z3803,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u28 Z1392 28),Z2122,(R u53 Z2760 53)⟩,⟨⟨Z868,Z3924,Z868,Z868⟩,Z1529,Z2336,(R u28 Z3072 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3199,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z903 27),Z3951,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1563,(R Z2378 u106 106)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3380,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4034,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1768 u36 36),(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z592,Z3661,Z592,Z592⟩,⟨(R u28 Z1271 28),Z4144,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R u7 Z1965 7),Z2645⟩,⟨⟨Z758,Z3859,Z758,Z758⟩,Z1465,(R Z2196 u59 59),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3243,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z956 28),Z3973,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1615,Z2396⟩,⟨⟨(R u65 Z411 65),Z3443,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1130 7),Z4055,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1839 100),Z2547⟩,⟨⟨(R Z631 u69 69),Z3718,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1319 u92 92) u122 122),(R u71 Z2002 71),Z2677⟩,⟨⟨(R u1 Z795 1),Z3882,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,(R (R Z2272 u106 106) u107 107),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3296,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1003 u92 92),(R Z3993 u106 106),(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1640,Z2435⟩,⟨⟨(R Z472 u106 106),Z3519,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u56 Z1170 56),(R Z4091 u106 106),(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u53 Z1869 53),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u28 (R u27 Z1380 27) 28),(R u57 Z2072 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u65 Z837 65),Z3908,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1513,Z2320,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3321,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4013,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1687,Z2469⟩,⟨⟨Z557,Z3591,Z557,Z557⟩,⟨(R u57 (R u27 Z1220 27) 57),(R Z4122 u106 106),(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u6 Z1923 6),Z2624⟩,⟨⟨(R u71 Z714 71),Z3809,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1428,Z2135,(R u56 Z2767 56)⟩,⟨⟨Z873,Z3928,Z873,Z873⟩,Z1534,Z2341,Z3086⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3206 u122 122) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z913 27),(R Z3957 u106 106),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1575,Z2383⟩,⟨⟨(R u1 Z376 1),Z3386,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z4039,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1778 100),(R u57 Z2502 57)⟩,⟨⟨(R Z602 u5 5),Z3670,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z4150,Z1277,Z1277⟩,(R u7 Z1973 7),Z2649⟩,⟨⟨Z772,Z3863,Z772,Z772⟩,(R Z1476 u125 125),Z2227,(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3247,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z980,Z3977,Z980,Z980⟩,Z1622,Z2410⟩,⟨⟨Z425,Z3456,Z425,Z425⟩,⟨(R u71 Z1144 71),Z4061,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1843 100),(R Z2565 u58 58)⟩,⟨⟨(R u6 Z641 6),Z3733,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u28 (R u27 Z1325 27) 28),Z2011,(R u100 Z2687 100)⟩,⟨⟨(R u1 Z804 1),Z3886,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,Z2291,(R u56 Z2865 56)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3303,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u53 Z1013 53),Z3997,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1653 1),Z2442⟩,⟨⟨Z481,Z3531,Z481,Z481⟩,⟨(R u56 Z1178 56),Z4095,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3784,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u28 (R u27 Z1384 27) 28),(R u57 Z2080 57),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z847,Z3914,Z847,Z847⟩,Z1518,(R Z2327 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3328,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1065 6),Z4018,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1710,Z2474⟩,⟨⟨(R Z574 u92 92),Z3613,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4126 u107 107),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1938 70),Z2629⟩,⟨⟨(R u71 Z723 71),Z3828,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,(R Z2142 u58 58),Z2796⟩,⟨⟨Z880,Z3936,Z880,Z880⟩,Z1538,Z2346,(R (R Z3101 u92 92) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476683 ok2476683)

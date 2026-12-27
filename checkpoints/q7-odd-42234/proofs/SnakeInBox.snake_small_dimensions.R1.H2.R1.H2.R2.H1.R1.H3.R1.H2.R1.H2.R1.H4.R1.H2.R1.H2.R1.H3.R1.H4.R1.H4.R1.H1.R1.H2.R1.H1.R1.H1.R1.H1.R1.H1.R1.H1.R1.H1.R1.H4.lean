import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2444617 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1720445434923434046) (lf 155655) (lf 155655)) (node (lf 12013887651) (lf 1105974) (lf 12013887651) (lf 12013887651)) (lf 140200551866543) (lf 123709890978005)) (node (node (lf 1433735) (lf 3178785) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 119856968712216) (lf 837765199746654370) (lf 837765199746654370)) (lf 5839118407) (lf 12987084341976450695200)) (node (node (lf 47832446984211) (lf 3375445) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 16644571256) (lf 12148170899) (lf 12148170899)) (lf 7449862223) (lf 598057)) (node (node (lf 12684861595) (lf 3416479) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 1540282755446358038) (lf 8523735119))) (node (node (node (lf 873787397950718084) (lf 1729453183866994808) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 15704342535) (lf 125905692565667) (lf 125905692565667)) (lf 106115288670369) (lf 9298167940976811344076)) (node (node (lf 1543675923) (lf 3522861) (lf 1543675923) (lf 1543675923)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 58829979639883) (lf 1013431976446263456)) (node (node (lf 10330428896601853558792) (lf 3277149) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 846777897163571364) (lf 128657088397396) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027448525) (lf 13355938164705535475754)) (node (node (lf 6375596059) (lf 1089543) (lf 6375596059) (lf 6375596059)) (lf 855786745484361882) (lf 136903762043033) (lf 130857723101360))) (node (node (node (lf 1237127) (lf 3178761) (lf 1237127) (lf 1237127)) (node (lf 3691323431) (lf 12482723857) (lf 3691323431) (lf 3691323431)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 14161240211) (lf 3359035) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 138550545711156) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 15772442787)) (node (node (lf 7969822190145161560200) (lf 3211625) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813353) (lf 139652607492186) (lf 31339772813353) (lf 31339772813353)) (lf 14698586323) (lf 1941613)) (node (node (lf 53328528793625) (lf 1572997) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 12765570287955625000986) (lf 16712130775))) (node (node (node (lf 1417373) (lf 3227925) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 15704342545) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 140202699612375)) (node (node (lf 117108525670547) (lf 3162439) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686313) (lf 116560715481146) (lf 11879686313) (lf 11879686313)) (lf 14832771277) (lf 125909249589412)) (node (node (lf 120409073868947) (lf 3424627) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280857) (lf 119311307530437) (lf 139104127639757)) (node (node (lf 8265006124671624741008) (lf 16644087928) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1564735) (lf 68725987057755) (lf 1711438235534458972)))) (node (node (node (node (lf 548883) (lf 140204310388959) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 1572999) (lf 29139809902627) (lf 29139809902627)) (lf 1144019871287689374) (lf 121510733455565)) (node (node (lf 1695919) (lf 3457315) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 136349643374616) (lf 3020251173) (lf 3020251173)) (lf 117661100425350) (lf 123710025212121)) (node (node (lf 84023517546408279781031942) (lf 3490133) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 14362001480) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 8120770601)) (node (node (lf 14832378013) (lf 3539325) (lf 14832378013) (lf 14832378013)) (lf 105016045559963) (lf 122610110881943) (lf 16040943791))) (node (node (node (lf 303109) (lf 3195139) (lf 303109) (lf 303109)) (node (lf 125906229469349) (lf 16912449543) (lf 125906229469349) (lf 125906229469349)) (lf 869299194305052832) (lf 9298154428528259072156)) (node (node (lf 1812127763) (lf 3391797) (lf 1812127763) (lf 1812127763)) (node (lf 15906349229) (lf 139649252048936) (lf 15906349229) (lf 15906349229)) (lf 120410416455883) (lf 7181475939)) (node (node (lf 119309428007063) (lf 3375457) (lf 119309428007063) (lf 119309428007063)) (node (lf 846777897163456660) (lf 119861129461846) (lf 846777897163456660) (lf 846777897163456660)) (lf 1728595) (lf 131407546245291)) (node (node (lf 10805829787) (lf 1089553) (lf 10805829787) (lf 10805829787)) (lf 68723570860085) (lf 136904298930329) (lf 811091))) (node (node (node (lf 79791760533807327459983364) (lf 3244301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96218610196643) (lf 589841) (lf 96218610196643) (lf 96218610196643)) (lf 15235326147) (lf 69825364418591)) (node (node (lf 46730922074131) (lf 3522875) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452267) (lf 589878) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 59930162520133)) (node (node (lf 50031738740763) (lf 3441003) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 138553498501216) (lf 66524279136297) (lf 66524279136297)) (lf 14430134467) (lf 68726792478797)) (node (node (lf 106113677910173) (lf 14228168788) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 122610379350219) (lf 206716776947768))) (node (node (node (lf 253969) (lf 3211543) (lf 253969) (lf 253969)) (node (lf 58827831861283) (lf 16912449553) (lf 58827831861283) (lf 58827831861283)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 117110136316053) (lf 3162443) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 909383)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 121510330671253) (lf 15906676909)) (node (node (lf 2885984291) (lf 17046741118) (lf 2885984291) (lf 2885984291)) (lf 69823216705583) (lf 51133398294557) (lf 14020102025498287898684)))) (node (node (node (node (lf 1335429) (lf 140204243271870) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 14228185172) (lf 55528894308389) (lf 55528894308389)) (lf 106115691421873) (lf 139103053766813)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 11274731560) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 123710025113761)) (node (node (lf 118208171532435) (lf 3424599) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363464596172608782356) (lf 15704342600) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966972615) (lf 61030211084331)) (node (node (lf 8117414157133615939732) (lf 3441023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911276715) (lf 9076770979996205891734) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 3326211) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 10200743953) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4765294659) (lf 69825498701915)) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 12080185396) (lf 3154468903) (lf 3154468903)) (lf 129207314784459) (lf 811075)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638307680295) (lf 136353804124246) (lf 34638307680295) (lf 34638307680295)) (lf 5704933395) (lf 131407411962027)) (node (node (lf 10671579287) (lf 11275378728) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 1117015867454570648) (lf 2023651))) (node (node (node (lf 237585) (lf 3162383) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 14362001425) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15235375299) (lf 140202833862875)) (node (node (lf 46732801155093) (lf 3162431) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 15033172022) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 59930162274341)) (node (node (lf 102815008792731) (lf 3195245) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119897) (lf 138553766936676) (lf 66524279119897) (lf 66524279119897)) (lf 1744981) (lf 13429720636300764741676)) (node (node (lf 123708011454623) (lf 14630821978) (lf 123708011454623) (lf 123708011454623)) (lf 139100905971885) (lf 999920078253867210) (lf 136905708208312))) (node (node (node (lf 385055) (lf 3408153) (lf 385055) (lf 385055)) (node (lf 129204361732267) (lf 92369177608216) (lf 129204361732267) (lf 129204361732267)) (lf 1026932878448541828) (lf 9371954918371161194654)) (node (node (lf 7822230218758660702340) (lf 3342667) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187603) (lf 139650460008506) (lf 3557187603) (lf 3557187603)) (lf 5436465223) (lf 6644359207)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (lf 1116994424494424216) (lf 990909030104334484) (lf 139104127590573)) (node (node (lf 3422904355) (lf 1187975) (lf 3422904355) (lf 3422904355)) (lf 11732412989545260630046) (lf 68725987057749) (lf 16980345020)))) (node (node (node (node (lf 1597575) (lf 70927023841401) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 15033171975) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 106115691323553) (lf 139103322218701)) (node (node (lf 1319057) (lf 3244331) (lf 1319057) (lf 1319057)) (node (lf 11611234469) (lf 116559507521576) (lf 11611234469) (lf 11611234469)) (lf 1663051) (lf 1013431976714764496)) (node (node (lf 963857191810515078) (lf 3359067) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447603) (lf 117661971955796) (lf 103916265447603) (lf 103916265447603)) (lf 1712209) (lf 61030076801099)) (node (node (lf 4228128799) (lf 3211649) (lf 4228128799) (lf 4228128799)) (lf 855787295844221098) (lf 136903762043093) (lf 16040730801))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 12080021521) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 53332690001951)) (node (node (lf 10403111059) (lf 3506487) (lf 10403111059) (lf 10403111059)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (lf 129207314768067) (lf 15772459235)) (node (node (lf 7969714099905612644488) (lf 3457381) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437233557518980268054) (lf 125358956118106) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6107586627) (lf 1071986469458690218)) (node (node (lf 14966579351) (lf 1089590) (lf 14966579351) (lf 14966579351)) (lf 106115557187741) (lf 51133398278171) (lf 1859763))) (node (node (node (lf 9887797121271134814212) (lf 3293455) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 792726454291169416) (lf 15033171985) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734143692867) (lf 123710025162911)) (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 16912449590) (lf 11879702701) (lf 11879702701)) (lf 13758980293) (lf 125909316706469)) (node (node (lf 120409073885339) (lf 3285391) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288703129) (lf 139653681234026) (lf 106115288703129) (lf 106115288703129)) (lf 1531274456545771540) (lf 15906726061)) (node (node (lf 123708011454617) (lf 15301910628) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 999919527894007962) (lf 70926889492573))) (node (node (node (lf 1302673) (lf 3162395) (lf 1302673) (lf 1302673)) (node (lf 102816082649251) (lf 12886147096) (lf 102816082649251) (lf 102816082649251)) (lf 4899528771) (lf 1843297)) (node (node (lf 30238247673875) (lf 3162451) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959840803) (lf 14631305306) (lf 3959840803) (lf 3959840803)) (lf 6375989323) (lf 827465)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 47834326425623) (lf 7449960527)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 106115691405471) (lf 68725718556749) (lf 70927023726687))))) (node (node (node (node (node (lf 286727) (lf 1720445434923302974) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 12482723847) (lf 15235113123) (lf 15235113123)) (lf 140200551866527) (lf 123709890977997)) (node (node (lf 1695879) (lf 3211553) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 123155503644696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 98530627489893313900199942) (lf 106390194929471084095471648)) (node (node (lf 47832447049751) (lf 3391829) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550824099) (lf 16913006716) (lf 12550824099) (lf 12550824099)) (lf 14027448523) (lf 8121000009)) (node (node (lf 14832345243) (lf 3441021) (lf 14832345243) (lf 14832345243)) (lf 11584825526706189451290) (lf 1540278906820018198) (lf 8523735087))) (node (node (node (lf 1089541) (lf 1729453183866962016) (lf 1089541) (lf 1089541)) (node (lf 125906229436579) (lf 15704580202) (lf 125906229436579) (lf 125906229436579)) (lf 7121298999747529801888) (lf 8265136760400524181660)) (node (node (lf 1812111379) (lf 3440943) (lf 1812111379) (lf 1812111379)) (node (lf 15906250925) (lf 128654135607336) (lf 15906250925) (lf 15906250925)) (lf 58829979607107) (lf 1013430876934635680)) (node (node (lf 10330428900450345598984) (lf 3342685) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 846777897163571348) (lf 136353669906516) (lf 846777897163571348) (lf 846777897163571348)) (lf 15101206735) (lf 13355929156955920744490)) (node (node (lf 4228112407) (lf 1106053) (lf 4228112407) (lf 4228112407)) (lf 1548349) (lf 136904298930389) (lf 130857723101360))) (node (node (node (lf 1368199) (lf 3227913) (lf 1368199) (lf 1368199)) (node (lf 30239724199971) (lf 12483436602) (lf 30239724199971) (lf 30239724199971)) (lf 97322144410151951708749891) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040468655) (lf 139650057355316) (lf 16040468655) (lf 16040468655)) (lf 5436448843) (lf 1053967672365564066)) (node (node (lf 1269787) (lf 3228009) (lf 1269787) (lf 1269787)) (node (lf 31339772813337) (lf 125359358771296) (lf 31339772813337) (lf 31339772813337)) (lf 14295916739) (lf 68726792478821)) (node (node (lf 53328528777241) (lf 589829) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 12765570287955624935450) (lf 17114783959))) (node (node (node (lf 1679517) (lf 3277077) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 15704662122) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3227975) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 117660227125306) (lf 12953460909) (lf 12953460909)) (lf 15906513101) (lf 1062975421309026468)) (node (node (lf 837756402579759250) (lf 3473779) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 121510599237829) (lf 139104127639725)) (node (node (lf 8265006124671490523280) (lf 16912449541) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 34638576148527) (lf 53332555816989) (lf 1711438235534458940)))) (node (node (node (node (lf 548899) (lf 140204310388927) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 589831) (lf 55528894275619) (lf 55528894275619)) (lf 1144019871287591070) (lf 139103053766869)) (node (node (lf 927837191354318982) (lf 3522851) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 138548666662936) (lf 4094009387) (lf 4094009387)) (lf 117661570228358) (lf 123710025212113)) (node (node (lf 87421443301523) (lf 3539285) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538661834773) (lf 14630469704) (lf 33538661834773) (lf 33538661834773)) (lf 13893198023) (lf 1621361843262521384)) (node (node (lf 12684861589) (lf 3359103) (lf 12684861589) (lf 12684861589)) (lf 103916399648939) (lf 9076798002144061571270) (lf 17114718415))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 16912539772) (lf 125906229502117) (lf 125906229502117)) (lf 869299194036617376) (lf 9298167940976408625308)) (node (node (lf 3422740499) (lf 3424565) (lf 3422740499) (lf 3422740499)) (node (lf 8707709976289488486564) (lf 12080037940) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509478091) (lf 6778806339)) (node (node (lf 88520954912905) (lf 3408225) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930791) (lf 123159664394326) (lf 34638441930791) (lf 34638441930791)) (lf 5839167571) (lf 130307900334251)) (node (node (lf 10805829783) (lf 10200743941) (lf 10805829783) (lf 10805829783)) (lf 68723570860077) (lf 1117015867454570708) (lf 811059))) (node (node (node (lf 79791760605864921497911300) (lf 3260685) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95668787273862) (lf 1187912) (lf 95668787273862) (lf 95668787273862)) (lf 13624729795) (lf 105784551419033653416149022)) (node (node (lf 46732801122323) (lf 3195197) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 14227767350) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 59930162520101)) (node (node (lf 50031738707987) (lf 3457387) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136281) (lf 139653010145376) (lf 66524279136281) (lf 66524279136281)) (lf 14430134419) (lf 68726792478765)) (node (node (lf 123705863954589) (lf 14362001413) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472885) (lf 122610379350171) (lf 136905775325369))) (node (node (node (lf 385041) (lf 3227927) (lf 385041) (lf 385041)) (node (lf 10994520702001000833058) (lf 16912621692) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 117110136348821) (lf 3195211) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 128655343566906) (lf 3691421747) (lf 3691421747)) (lf 8707854109071898132676) (lf 581671)) (node (node (lf 2214830107) (lf 3375481) (lf 2214830107) (lf 2214830107)) (lf 864792845361676440) (lf 990910679573217476) (lf 16980484301)) (node (node (lf 6644080675) (lf 139271) (lf 6644080675) (lf 6644080675)) (lf 69823216705567) (lf 68725718605901) (lf 139104127525053)))) (node (node (node (node (lf 1597573) (lf 140204243140798) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 14362001415) (lf 55528894341157) (lf 55528894341157)) (lf 106115691421857) (lf 123709890928845)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 102265856147496) (lf 7315365933) (lf 7315365933)) (lf 5436416071) (lf 123709890961617)) (node (node (lf 711652314142883974) (lf 3473751) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11363446580124630417428) (lf 16643981384) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040714439) (lf 59930565173323)) (node (node (lf 1302559) (lf 3473791) (lf 1302559) (lf 1302559)) (lf 105015911276699) (lf 9076798002144061472918) (lf 1144045712696787118))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 10201735192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033730115) (lf 53332690034719)) (node (node (lf 10134659219) (lf 3359031) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 116560312827956) (lf 4228243499) (lf 4228243499)) (lf 120410416439491) (lf 811043)) (node (node (lf 119307280490633) (lf 3375461) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638307680279) (lf 138552827412566) (lf 34638307680279) (lf 34638307680279)) (lf 6107619411) (lf 131407411765419)) (node (node (lf 12819095707) (lf 12080021509) (lf 12819095707) (lf 12819095707)) (lf 11658617006051033448476) (lf 1794139) (lf 2023635))) (node (node (node (lf 368657) (lf 3211535) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 14362484822) (lf 101716705222821) (lf 101716705222821)) (lf 8338874188302428700867) (lf 123710025195679)) (node (node (lf 46732801187861) (lf 3277119) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 15301640246) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 13134568224772871192612)) (node (node (lf 120407194837147) (lf 3244397) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279021593) (lf 139653278580836) (lf 66524279021593) (lf 66524279021593)) (lf 51132995624981) (lf 15906726117)) (node (node (lf 106113677893785) (lf 15033171973) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 999920078253867162) (lf 136905708208312))) (node (node (node (lf 647199) (lf 3424537) (lf 647199) (lf 647199)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 7822230220957683957892) (lf 3457357) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959873587) (lf 1572936) (lf 3959873587) (lf 3959873587)) (lf 6376005711) (lf 7449665575)) (node (node (lf 2214830101) (lf 3473785) (lf 2214830101) (lf 2214830101)) (lf 1116998273120665752) (lf 990910679573102740) (lf 9298226494919463764140)) (node (node (lf 6644129827) (lf 10200743943) (lf 6644129827) (lf 6644129827)) (lf 11732696719070832476190) (lf 53332555767837) (lf 139104060407996)))) (node (node (node (node (lf 1335443) (lf 70927023841377) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 15033491552) (lf 99517145063587) (lf 99517145063587)) (lf 106115557171377) (lf 139103322218653)) (node (node (lf 1450129) (lf 3260715) (lf 1450129) (lf 1450129)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 58829040083011) (lf 8302034753247350751392)) (node (node (lf 1253401) (lf 3391835) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 119860995244116) (lf 101716973740197) (lf 101716973740197)) (lf 53331750412361) (lf 61030076801067)) (node (node (lf 6375612447) (lf 3277185) (lf 6375612447) (lf 6375612447)) (lf 855787295844221082) (lf 119311441764505) (lf 15906513073))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 12080783412) (lf 2751782947) (lf 2751782947)) (lf 5570617411) (lf 69825498701903)) (node (node (lf 12013723795) (lf 3522871) (lf 12013723795) (lf 12013723795)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (lf 981897982156300482) (lf 15369789635)) (node (node (lf 7969822190145161576596) (lf 3408231) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437260579666835849238) (lf 128657491050586) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107586579) (lf 1071986469458493610)) (node (node (lf 14966841503) (lf 12482723845) (lf 14966841503) (lf 14966841503)) (lf 139101174472891) (lf 52232909905995) (lf 1728691))) (node (node (node (lf 1286289) (lf 3326223) (lf 1286289) (lf 1286289)) (node (lf 828755251310133384) (lf 15033573472) (lf 828755251310133384) (lf 828755251310133384)) (lf 46734412128323) (lf 140202833862863)) (node (node (lf 99516071190675) (lf 3457347) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702697) (lf 17046683702) (lf 11879702697) (lf 11879702697)) (lf 14832738507) (lf 130307497435301)) (node (node (lf 102815008776339) (lf 3482023) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184565) (lf 138555109113976) (lf 136902151184565) (lf 136902151184565)) (lf 1531270608053633044) (lf 139104127639781)) (node (node (lf 7084274890716363292816) (lf 15704342533) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 1810525) (lf 70926889492541))) (node (node (node (lf 1433745) (lf 3195163) (lf 1433745) (lf 1433745)) (node (lf 129204361715875) (lf 10201137176) (lf 129204361715875) (lf 129204361715875)) (lf 47834058006599) (lf 53332690051105)) (node (node (lf 47830433718291) (lf 3227987) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840787) (lf 15033958496) (lf 3959840787) (lf 3959840787)) (lf 7449731147) (lf 827433)) (node (node (lf 6241624093) (lf 3219847) (lf 6241624093) (lf 6241624093)) (lf 33539064487963) (lf 52232641372183) (lf 7449960495)) (node (node (lf 15235063971) (lf 12080021511) (lf 15235063971) (lf 15235063971)) (lf 140200686117051) (lf 68725718556701) (lf 70927023595583))))) (node (node (node (node (node (lf 548871) (lf 14093889002892771967038) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 12483354682) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 864796144299262110) (lf 139103322218715)) (node (node (lf 1433759) (lf 3277089) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 125354526933016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118211393151171) (lf 12987084341976450596896)) (node (node (lf 84022336846697872777953286) (lf 3424597) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 17047224446) (lf 12550824083) (lf 12550824083)) (lf 14027448519) (lf 8120999977)) (node (node (lf 10805813397) (lf 3473789) (lf 10805813397) (lf 10805813397)) (lf 11584834533905444192282) (lf 1540282755446259734) (lf 17114718443))) (node (node (node (lf 73733) (lf 3162371) (lf 73733) (lf 73733)) (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 869299194305118384) (lf 9298167940976811344028)) (node (node (lf 3422724115) (lf 3178801) (lf 3422724115) (lf 3422724115)) (node (lf 12684992677) (lf 136350717116456) (lf 12684992677) (lf 12684992677)) (lf 12175256455500821782594) (lf 1859683)) (node (node (lf 10330428900450345582600) (lf 3318163) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 828761849185206420) (lf 138552693194836) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101206733) (lf 13355938164155175485482)) (node (node (lf 6375596055) (lf 139269) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 123709622493337) (lf 15973613744))) (node (node (node (lf 1630343) (lf 3178765) (lf 1630343) (lf 1630343)) (node (lf 3691307043) (lf 1572881) (lf 3691307043) (lf 3691307043)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 1220629) (lf 3440955) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 12482723894) (lf 11745452199) (lf 11745452199)) (lf 5167996997) (lf 1876069)) (node (node (lf 32437539397651) (lf 3359083) (lf 32437539397651) (lf 32437539397651)) (node (lf 66524279136309) (lf 128657893703776) (lf 66524279136309) (lf 66524279136309)) (lf 14295916691) (lf 59930565189709)) (node (node (lf 10625473221738958618640) (lf 1089608) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100906021021) (lf 12765561280206010400794) (lf 139654621749462))) (node (node (node (lf 1679533) (lf 3326229) (lf 1679533) (lf 1679533)) (node (lf 58827026554915) (lf 16643981329) (lf 58827026554915) (lf 58827026554915)) (lf 97926681079912863791333380) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3342663) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460905) (lf 119859250413626) (lf 12953460905) (lf 12953460905)) (lf 14832738501) (lf 129757741613220)) (node (node (lf 981871590655615122) (lf 3506547) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 121510599237781) (lf 16980484325)) (node (node (lf 1335331) (lf 16912523388) (lf 1335331) (lf 1335331)) (lf 34638576148511) (lf 51133398294605) (lf 1711438235534327868)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773386943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 1105992) (lf 29140078370853) (lf 29140078370853)) (lf 1144019321196232862) (lf 121510733455517)) (node (node (lf 1187857) (lf 3178789) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 139648178307096) (lf 7315234859) (lf 7315234859)) (lf 44535120453701) (lf 123710025179345)) (node (node (lf 118207768879251) (lf 3359063) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286613) (lf 15033172040) (lf 33538930286613) (lf 33538930286613)) (lf 14966972619) (lf 1925227)) (node (node (lf 14832345237) (lf 3383707) (lf 14832345237) (lf 14832345237)) (lf 103916399648923) (lf 8191327264458147414166) (lf 17114718383))) (node (node (node (lf 1122437) (lf 3227907) (lf 1122437) (lf 1122437)) (node (lf 6641602578041397330052) (lf 17046683655) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 869298094524989600) (lf 1826911)) (node (node (lf 5570224147) (lf 3473717) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (lf 120410282221763) (lf 6778806307)) (node (node (lf 101715631349909) (lf 3440993) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638441930775) (lf 125358687682646) (lf 34638441930775) (lf 34638441930775)) (lf 6107603027) (lf 130307900137643)) (node (node (lf 12819112095) (lf 10201636888) (lf 12819112095) (lf 12819112095)) (lf 68723570860061) (lf 1008925627905638552) (lf 679987))) (node (node (node (lf 684626317392527492) (lf 3293453) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95668720124038) (lf 14227767313) (lf 95668720124038) (lf 95668720124038)) (lf 15235342531) (lf 123710025195735)) (node (node (lf 29139004497941) (lf 3277117) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 14362001462) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 7315693637)) (node (node (lf 10404224882845128286226) (lf 3539307) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638497305) (lf 128658162139236) (lf 31339638497305) (lf 31339638497305)) (lf 14698569923) (lf 68726792429645)) (node (node (lf 106113677910169) (lf 14362386518) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472877) (lf 121510733373595) (lf 16712122584))) (node (node (node (lf 253959) (lf 3277079) (lf 253959) (lf 253959)) (node (lf 10994736874783114616866) (lf 17046683665) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377247941) (lf 9371954918371161194702)) (node (node (lf 6641530511650192507012) (lf 3244363) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (lf 1695823) (lf 7449894983)) (node (node (lf 1946378261) (lf 3408249) (lf 1946378261) (lf 1946378261)) (lf 1116998273120764072) (lf 990910679573217428) (lf 16980484269)) (node (node (lf 2886000675) (lf 1187847) (lf 2886000675) (lf 2886000675)) (lf 69823216672815) (lf 68725718605853) (lf 16980476124)))) (node (node (node (node (lf 1204359) (lf 140203706269886) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 14362402902) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691389105) (lf 139103322218709)) (node (node (lf 663569) (lf 3162411) (lf 663569) (lf 663569)) (node (lf 90673421238059478307651620) (lf 12886278184) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 4899512329) (lf 123709890896033)) (node (node (lf 963853893275631750) (lf 3490135) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11363464594523139899412) (lf 16912449608) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040845519) (lf 59930565173291)) (node (node (lf 2214846491) (lf 3506559) (lf 2214846491) (lf 2214846491)) (lf 105015911211163) (lf 9076798001593970114710) (lf 16040960209))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 11274616849) (lf 1368103) (lf 1368103)) (lf 5570601027) (lf 53332690001999)) (node (node (lf 10403094675) (lf 3408183) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 117659824472116) (lf 7449468971) (lf 7449468971)) (lf 129206509461699) (lf 7181459523)) (node (node (lf 119309428007061) (lf 3391845) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437260579666835947558) (lf 139652339056726) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5839151171) (lf 129207851638955)) (node (node (lf 14966579355) (lf 12080685108) (lf 14966579355) (lf 14966579355)) (lf 106115557187765) (lf 52233044189211) (lf 2023603))) (node (node (node (lf 630801) (lf 3244303) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 14630469649) (lf 97318121808009) (lf 97318121808009)) (lf 1613893) (lf 123710025162959)) (node (node (lf 83417800140907063963435012) (lf 3309887) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 15704342582) (lf 26941189365801) (lf 26941189365801)) (lf 100344827939109294114947140) (lf 130307497681093)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (node (lf 11511308765289750265880) (lf 136355146301546) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 51132995510293) (lf 16980484331)) (node (node (lf 123705863938201) (lf 15033475168) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 999920078253801626) (lf 16711876792))) (node (node (node (lf 647215) (lf 3490073) (lf 647215) (lf 647215)) (node (lf 129204227498147) (lf 10200989720) (lf 129204227498147) (lf 129204227498147)) (lf 43435608825923) (lf 9371954918370892693662)) (node (node (lf 7822230220957885309060) (lf 3211601) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691405347) (lf 14228652116) (lf 3691405347) (lf 3691405347)) (lf 7449747535) (lf 1612349146315407398)) (node (node (lf 4093911069) (lf 3506553) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 1761367) (lf 1957999)) (node (node (lf 87650737709102135901454371) (lf 10201653272) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11732696719070564040734) (lf 68725987057741) (lf 139104060407996)))) (node (node (node (node (lf 1597587) (lf 70927023808609) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 15301640199) (lf 125905424130211) (lf 125905424130211)) (lf 106115557171361) (lf 139103053717709)) (node (node (lf 1712273) (lf 3309867) (lf 1712273) (lf 1712273)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 58829979623499) (lf 1013431976714764448)) (node (node (lf 18143619768341) (lf 3440987) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916265447573) (lf 123159530176596) (lf 103916265447573) (lf 103916265447573)) (lf 53331750395977) (lf 58830516477995)) (node (node (lf 2080595991) (lf 57349) (lf 2080595991) (lf 2080595991)) (lf 855787295844155546) (lf 136904298930391) (lf 15973843152))) (node (node (node (lf 581639) (lf 3547567) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 442385) (lf 30239724216359) (lf 30239724216359)) (lf 6644359235) (lf 69825498701855)) (node (node (lf 14161207443) (lf 3227961) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943850287122169894) (lf 128654940913716) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1053955576194228418) (lf 15369789603)) (node (node (lf 7969822186296669536392) (lf 3424615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579116744491030) (lf 136354072559706) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 102157552558725185994768402) (lf 1062978719843958954)) (node (node (lf 8191210140627843104918) (lf 12483338298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665325) (lf 52232909905947) (lf 135255098540210))) (node (node (node (lf 1417361) (lf 3490067) (lf 1417361) (lf 1417361)) (node (lf 828759099802173576) (lf 15301640209) (lf 828759099802173576) (lf 828759099802173576)) (lf 55531042021443) (lf 140202833862815)) (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 12886425658) (lf 12953460911) (lf 12953460911)) (lf 15906480331) (lf 129757741859012)) (node (node (lf 120407194820755) (lf 3359091) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973658265) (lf 139654620758136) (lf 101716973658265) (lf 101716973658265)) (lf 12544200348022960848916) (lf 130307900350669)) (node (node (lf 8264866511433774596240) (lf 15704563818) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298010295745849426076) (lf 53332555817045) (lf 70926889361469))) (node (node (node (lf 1695889) (lf 3244315) (lf 1695889) (lf 1695889)) (node (lf 129205167055019) (lf 116558433779736) (lf 129205167055019) (lf 129205167055019)) (lf 5839069255) (lf 12987084341976450695248)) (node (node (lf 30238650343447) (lf 3277139) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550840499) (lf 15302393956) (lf 12550840499) (lf 12550840499)) (lf 6375989319) (lf 991305)) (node (node (lf 10805813403) (lf 3375485) (lf 10805813403) (lf 10805813403)) (lf 32439015923739) (lf 1540282755446358086) (lf 69826438324303)) (node (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 69826438225983))))) (node (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1572871) (lf 1351717) (lf 1351717)) (lf 1144019871287689390) (lf 123709890977949)) (node (node (lf 1695903) (lf 3293473) (lf 1695903) (lf 1695903)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 113263053914246) (lf 12987084341976316379168)) (node (node (lf 84023517438318590189256710) (lf 3473749) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 837768498751226002) (lf 14227767368) (lf 837768498751226002) (lf 837768498751226002)) (lf 14966989007) (lf 6778593321)) (node (node (lf 12684894365) (lf 3506557) (lf 12684894365) (lf 12684894365)) (lf 105016045559979) (lf 12617996332616565440534) (lf 16040943823))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 869299194305118368) (lf 9298167940976811278492)) (node (node (lf 5570207763) (lf 3375413) (lf 5570207763) (lf 5570207763)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 12175328513094859710530) (lf 827491)) (node (node (lf 101715094462613) (lf 3342687) (lf 101715094462613) (lf 101715094462613)) (node (lf 846776247694688404) (lf 139652204838996) (lf 846776247694688404) (lf 846776247694688404)) (lf 1008921229322190992) (lf 131407546245323)) (node (node (lf 6375858207) (lf 1187845) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 136903762026649) (lf 15839396016))) (node (node (node (lf 40134926082057) (lf 3195149) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691372583) (lf 1573009) (lf 3691372583) (lf 3691372583)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 29138736029715) (lf 3506491) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 1572918) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 6778806341)) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772715033) (lf 136354475212896) (lf 31339772715033) (lf 31339772715033)) (lf 14698602707) (lf 59930565189677)) (node (node (lf 10625756950164884652048) (lf 14227767301) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115557138605) (lf 12765570287405265141786) (lf 2039929))) (node (node (node (lf 918828892453732484) (lf 3162391) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831894059) (lf 16644186232) (lf 58827831894059) (lf 58827831894059)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3424585) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 123157785346106) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906480325) (lf 909411)) (node (node (lf 981886983952629915) (lf 3539315) (lf 981886983952629915) (lf 981886983952629915)) (lf 136902151184537) (lf 119311307415701) (lf 15906676941)) (node (node (lf 2617548835) (lf 17046683653) (lf 2617548835) (lf 2617548835)) (lf 69823216705591) (lf 68725718605909) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 140204243271902) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 14227767303) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421881) (lf 139103053766861)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 98967321215016) (lf 4094009381) (lf 4094009381)) (lf 4899528773) (lf 123710025179297)) (node (node (lf 118208171548823) (lf 3408215) (lf 118208171548823) (lf 118208171548823)) (node (lf 11363464596172608782372) (lf 15301640264) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714443) (lf 61030211084363)) (node (node (lf 14832607389) (lf 3408255) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 9076798002144061571222) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 17046757502) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1597507) (lf 53332690034775)) (node (node (lf 5570256915) (lf 3506485) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 12886376500) (lf 7449485359) (lf 7449485359)) (lf 129206375243971) (lf 876643)) (node (node (lf 119307817394325) (lf 3490145) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339772698647) (lf 128657222615126) (lf 31339772698647) (lf 31339772698647)) (lf 5704933443) (lf 131407411962059)) (node (node (lf 14966595743) (lf 11274616837) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 1117012018962530456) (lf 203416228479026))) (node (node (node (lf 756683911430455428) (lf 3326221) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1384489) (lf 14228267092) (lf 1384489) (lf 1384489)) (lf 14161633475) (lf 123710025195727)) (node (node (lf 46731190542357) (lf 3309885) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 14630469686) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 7315693605)) (node (node (lf 10404368998033204142098) (lf 3178861) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279119913) (lf 136354743648356) (lf 66524279119913) (lf 66524279119913)) (lf 14698569875) (lf 68726792429613)) (node (node (lf 123705863954585) (lf 14630469637) (lf 123705863954585) (lf 123705863954585)) (lf 139101174472861) (lf 122610245001371) (lf 16712122552))) (node (node (node (lf 647175) (lf 3375385) (lf 647175) (lf 647175)) (node (lf 102816082665643) (lf 17046839422) (lf 102816082665643) (lf 102816082665643)) (lf 954875284410613892) (lf 8265145767599913156766)) (node (node (lf 7822122132367603810436) (lf 3260747) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 138550948364346) (lf 3557187619) (lf 3557187619)) (lf 5436465227) (lf 7449894951)) (node (node (lf 4093878299) (lf 3424633) (lf 4093878299) (lf 4093878299)) (lf 1116998273120764056) (lf 972894631594852500) (lf 139104127590605)) (node (node (lf 3422871587) (lf 1105937) (lf 3422871587) (lf 3422871587)) (lf 69823216672799) (lf 53332555767885) (lf 16980476092)))) (node (node (node (node (lf 1335431) (lf 1148553160883421374) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 14630469639) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691389089) (lf 123709890928797)) (node (node (lf 1187977) (lf 3195179) (lf 1187977) (lf 1187977)) (node (lf 11879686315) (lf 11274879016) (lf 11879686315) (lf 11879686315)) (lf 12101424440460528091144) (lf 123709622460577)) (node (node (lf 963857191877664902) (lf 3539287) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11363464596172608667668) (lf 17046683720) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8781650092566125297862) (lf 59930564976683)) (node (node (lf 2214846487) (lf 3539327) (lf 2214846487) (lf 2214846487)) (lf 102816351084699) (lf 123709622509781) (lf 16040960177))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 25841275035683) (lf 11275477032) (lf 25841275035683) (lf 25841275035683)) (lf 6644342851) (lf 69825498701911)) (node (node (lf 14161191059) (lf 3424567) (lf 14161191059) (lf 14161191059)) (node (lf 4228243495) (lf 119858847760436) (lf 4228243495) (lf 4228243495)) (lf 129207314800843) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835947542) (lf 123159932829786) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5839151123) (lf 1071986469458690250)) (node (node (lf 12819095703) (lf 442373) (lf 12819095703) (lf 12819095703)) (lf 106115557187757) (lf 51133398278219) (lf 1859795))) (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (node (lf 828759099802173604) (lf 14630920282) (lf 828759099802173604) (lf 828759099802173604)) (lf 42336097181763) (lf 140202833862871)) (node (node (lf 83418980732527781374738436) (lf 3350935) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879504) (lf 16643981366) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14027432139) (lf 130307497681061)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288703145) (lf 138554169589866) (lf 106115288703145) (lf 106115288703145)) (lf 1531274456545771588) (lf 15906726093)) (node (node (lf 123708011454621) (lf 15301640197) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401697964) (lf 990912328639266970) (lf 2072701))) (node (node (node (lf 9961593105864873607174) (lf 3522841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (lf 47833655337027) (lf 9371950412022486253726)) (node (node (lf 1237015) (lf 3342673) (lf 1237015) (lf 1237015)) (node (lf 3691405331) (lf 14362869846) (lf 3691405331) (lf 3691405331)) (lf 5302214727) (lf 991333)) (node (node (lf 4093878293) (lf 3539321) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 52232641470535) (lf 8523735147)) (node (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 106115691405487) (lf 68725987057693) (lf 2089087)))) (node (node (node (node (lf 1597603) (lf 70926889590881) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 106115557105825) (lf 139103053717661)) (node (node (lf 1204243) (lf 3457325) (lf 1204243) (lf 1204243)) (node (lf 11879686309) (lf 123156577386536) (lf 11879686309) (lf 11879686309)) (lf 58829174300739) (lf 1013431976714698912)) (node (node (lf 10330428900450345598996) (lf 3490139) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103915996881045) (lf 125358553464916) (lf 103915996881045) (lf 103915996881045)) (lf 12396576851988690042896) (lf 13355938164705535475786)) (node (node (lf 4228112411) (lf 1105925) (lf 4228112411) (lf 4228112411)) (lf 846779546229620890) (lf 123709622509721) (lf 15973843120))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 1187894) (lf 3154452519) (lf 3154452519)) (lf 5570650179) (lf 52232909938767)) (node (node (lf 12013756563) (lf 3277113) (lf 12013756563) (lf 12013756563)) (node (lf 11879702699) (lf 136351522422836) (lf 11879702699) (lf 11879702699)) (lf 1053962173398212802) (lf 15772442819)) (node (node (lf 7969822190145161576584) (lf 3457383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 138553095848026) (lf 1515577) (lf 1515577)) (lf 14430150867) (lf 1071985919098699946)) (node (node (lf 1318945) (lf 1572869) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 12765570287955625001034) (lf 17114800375))) (node (node (node (lf 1679505) (lf 3178773) (lf 1679505) (lf 1679505)) (node (lf 828759099802157192) (lf 15302008932) (lf 828759099802157192) (lf 828759099802157192)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 3342661) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 12482838586) (lf 106114751766697) (lf 106114751766697)) (lf 14027432133) (lf 129757741858980)) (node (node (lf 120409073901723) (lf 3391859) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280873) (lf 139654889193596) (lf 136901614280873) (lf 136901614280873)) (lf 1531274456545656852) (lf 130307900350637)) (node (node (lf 8265006124671624773776) (lf 16643981317) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808193998979228) (lf 53332555817037) (lf 68726792364093))) (node (node (node (lf 1302663) (lf 3277083) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 117657945423896) (lf 129205167022243) (lf 129205167022243)) (lf 5839052867) (lf 12986944728738600452128)) (node (node (lf 47832447000599) (lf 3342675) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 15705047146) (lf 12148170915) (lf 12148170915)) (lf 7449731143) (lf 991273)) (node (node (lf 10537361557) (lf 3391869) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 12617996332616565440534) (lf 69826438324271)) (node (node (lf 15235080355) (lf 442375) (lf 15235080355) (lf 15235080355)) (lf 140200686117023) (lf 105181121531399715726917660) (lf 1720445434923434078))))))
set_option maxRecDepth 524288 in
private def p2444617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32324c5c7e512fa20fc4c58b74991f14946474d038176044a611c3cf1845340627184df0db933fe30c876f0fd933f65e084ba99f713a4033861b0ee533e6272846e99ef2d0c2ce8b2c99eb2c342ce8b0899e7026404e8a5314b616743504cf18e02292a677c041008a165450a4ced8f9e1f044e68a53166a2ca440d8ce716653396670876f0ee23392675cce919ce026c04e8a4b0f4e1c1c3b28a5e99d31c044e24ce799c21db43b58ce5971e019c671c3cf0fe133863f687ef079a2e3a66fc34d008e049266ec6f919b71bec54b4cd9835606dc2144b8f8c222e3a4a2c50f0a061e922ddc7e712fa20fc4a2895d0e3e16ec3d74cd787461ee41914cd58caa1a62669c1d918651d8e0c484e90ec53346166825c91530b0c3ce4835906a22a2610c029004e0bac61087c8999f1d0436e4ccd87ce321a665c9db0e86275a664cc1312d9331e1528066998b0d843e84c8986c21f3a41cc9df191220e2660cc611395322619f8bf9135633043e087bf0faa272c4f385a70b5232244e389c313a62404295847d0c6e20fc486857c99830cfc3e74cbd8fc220ee601897c9073277c41c89b317f226ac01480271982272c65e89b705d60c4c457883b12121f54644c5a71911330e3c28bc299831f045fc89ab197f16843e64cbd86ce26fa65dc637190e32e65f5857c996725c4488483999662fe44d58361137e1f3c3ea87bf0b4e16a44f389c71386274c23e852b107218dc65bcb9d0af932d64c6890c9967272c3e08bf913560d84469c5a10fa50fc603b83f110ae25644694cb18f6232be11486de919725ec4654cad8eda0f443f74cab8d721ef2654c6b9194f1d4c36f4c7790ce25e444044f389e631da652c3571891328e1ab8c3298a300ac0138c5098970bf41da8320924f0d5c625485b924e20ce03b883310b532861d48380993f1ee439c4839934e00ac01480270046157c2ed85f113c61fc43f683a307960f3c1e687411366019c18b876f0ab622b44eb87a9107224e43694c9d8f5a156a64dc445090d1e063c087fe99330bac1894c9782c20e8264ac76700cd324e5b587e49923229c1894c8f8ece1e9a646c76b0ec52dae5b588aa99172dac4824c8998c2271a643c637100532160148027004a049418b8c7310e130a64088c291025320e165808a99032e444c54c7f8bc21a0263ec657102531ee40e863b18f31a1463bc4f50ffd31d61ad87d098e726044544c719806200249ac981126931be2cc8c0a90eb24c443a4c6d8f822f4a5f4cbe9179531ae3bb86f498d320dc4b7487992f221e2280c8030a022002633c5470cc2174a60bc077029e214c43dc97b10f52fe65fc8c16980b1f24602880298cb15f427f87fe98c720fc4c5880298c300ac0138c5a98bf1e2c29187a298bb196c5dd4c5b8a56156a449c839112531663d78c57914e26344ae4c558cbe12dc2ec4c538ee2019a61bc7c3186d31462f8855e989f0b942144c4d8c3a1fb2625c2e508453126172842a988f26044bf4c45900e309660188a6982f272c6128c1713bd310e2cc87d098831f042ce86570d42163c2c985490a0a121a60bcc17135e1c044e14c3f96f6229a61ec3fb16ed30ee40e8631100530e6316858e986f14fc2cb86570b1d30d6331859498670b942164c2f8a8230ba41ac835186325b43e44c2f8c02174a41ec83d11612ff61b28bfc985b16743e64c2b86ca1f3a614c66b0f1a022a613c7650f4d309637e89c298470f340334c2192da26044548312983f20ec4844c1d8626306e4848c19926222ba60bc9bf182b0d946084c139302240a608c7c10f9d303e1af87d2981b1674605c7c10f9930261ab8c078452095a602c96b180726344c54c018cc216525ffc5e10fc92ff6172825c97f7262c41f896b0f912fe607f89b697ef0dfc5fac83f11812fce3b287ee97e30bb45f7c029004e0c4a5f6c75b0fdd2fae4888be992e226425f3c35b0f9d238e4b488e297cb1abc3d74be38a6618fc240857c97732ee44544be1879610b25efc3cb0fdd2f7643f889b92b2226a5edc2ed07520c3a5ecc18f0c4e136c274873c97af0f1c0334bd58a5a1eba5e0c4db17812f4e29f85990b1d2f4637086df09ce1da40334bcf8dc21b7c273846e978b144c5e24bcd84fe1cfa5e5c81910012f2635487430e3d2f1e4c68944978b0b3c0454bc38f7e203a5e0c4dd0fd92efe137839c977b100c200808a97771e2c4074bb9930225b25dbc10302022eca5daca8301a22ae249fc95b127d2ece122824716e32dc40064bb1818a15625d7c2070dc52eb61cd81bb0ba52eae0b085d297530fe41cd4ba7907224e25d2c0ff066d2e8e23085569743090419a4b9f8b0215645cecb9112192e6e2748736973311f45864b9787361ed44084b958cce19940454b93906a22a41884b91907e24025bec00d04262df25c7c60f00cd2e361e2876097171ce439f82a909ba019a5c4c7850e712e1e429882b80b220ac4234b85904e032c412c82500192e0e35f84b90e792e0639f86bf0d8200825bfc00d16fb0164412897910892dee4c688b28ec71db403347618ec61d840334b79896e19942e84b7785fa0ed41cd4b7587ce20025b9c46116192dc603b882912f6214a5b7c85300ed2db63f08b6b906e260a5b4c449088e1cda5b3c5490a9600825b2cac7068a2aba5b1c163001e019a5b0c02f016a05fc0b1807900cd) (q (ReplayFast.packedGroup 6 0x7400f844d1b0b0c1c3de4be197c236146d8ca6f1b571efc3e64d858fee36126a4cd49147d36166c28daa9b5f027404d87750f461d543bb8a629a93026c04c8d489b571a245f0805b00be36aa6d6c2fd1955309e5f08c2700be016c3448dab813a026435086269b4725fc3f04cc99992155a6c1c7c30b1533ce29f858a97c31a2402d805f1b4619e45f08a5319e6165c6c18a669833242460c83109b5311542ab4da78f86203a6b7c765013a026c3d14be1904e299c02f805b1b46168c31485a91466293c52b85330bb6369c53786411ade28ec5f08a469b4f368c4138a670b5228cc02f805b0b4618a452786890bb61efc40983e1148e28fc5f08a3b0686369a5f0c09b01320d6c5f04da781fe03441758d55066e2dec4804d839b0618a25dbc337176e0cd242ac85500ed369607f847d0b05368e02d805f1ae2189a6c2cd85013a026c03d807d0f261d543d34da18a6618bc6b24d9380ee215c4ac88850389340e68187bc9aef0f9c17988031af20cda497c931125d35ce00e81611aa135ae3dd84b917060e5c2ec4d4b8a66359268ac8b30d01343e3a086de9a170e8c3f248c187521f9241fc7370f720e6a344c6891b42364c6b98a530bb620fc52348b3996a24a241fca6b013a026c04c8a3f118220fc6bb842a907f026c04c833f06b60d645338a331a1e03fc3f287c9074625ac214883f07c20fec4598d4b1485230604e809b1aee28fc51d82eb14d6026c04c842b08520cfc1d187e512fa343c41f8a6711660d941b38a37146603fc38ec24106711a266d08a6b1b2635cc52986890c5a176c6d18a67103e291c52d860114ae14cc38e8d0b107e28fc29988c11b49342e04e809b12fa35ac51d8d151a1535ae1ab8d6a9b4b24644ae85c10f5e050c17582f3147630f452148c1813a026c3d287850d5e298a38ec62d013a026c04c842b085a0f8440683fb07461e8c5218a3f0e820bcc3f3897d107e230448c895d06fe16fc3d782610e3a1264352873f14c5368e6c987bf0f9e292c52383650e0228da6d0cd730d1201f403c860b0c2a19ba6c9cd730d1201f403c86750c0219da6b9c6891ae629bc6c98a6b1b42206c40c8a5b14ce168c6054c438f82310a6d0cd731b2629ac537862d0bb6366604e809b1b31367e17e839a9b3b03a40a04d9b90761f926ccc7a70f4a1d043ba8d978fc220ec3ff4d95988e24aa6c9c68900fa01e430586150ce536460a185c09b1f0f844084d8d81c60c9a6b9cd73148d362e36187bc9ae73614330805b00be195c313809d013602646b946899ae21a226c4c7310741361e3bb87fe9b0b027404d87a49ae3027404d8d271ae1360e68b8c27813a026c6134d818eea1ffa6bfc0d1062535f66058a669af70cd46bcc9911aeb25c445b493d92e224f26b8cc2714bd1a26344805f00b618ac32686289acf245449888b88d131a246ba4d5b9a660cd44af898111691b0e00d801d0d8534de487898112bd2e7e295847d08c215f45ce85568d131a245cf8a469a2f1bdc52f4b9f9aea293c5298d3714ce2e7c31685db00be016c6b38a331ab6345c32886291ae2027404d8099079610a46bbc80d0f49345e03e807914de19dc3028a6b1032345a6adc52b1ab535d603e807900be016c33a862b1aea291a6adcd5b12d535d604e809b01321e946b9c7a7101a1fac2144d678132025c09f83631ad534de5278097173e026469b813f14661f44529852b0c5a176c04d809900f601e43da87bf147e3594486883f120235540688d671476291c21583b5081934de5298a4f0c5a176c69b8d73146532de65b8d549a6f34dc6b8ca3b0a5635be0688d551ab624025cfc0f7149e294c31685db0132025c6b88a3b173e299c6b780c501a228cc0a08a4b0e1228dc1b18a46973f293c2ed862d1ae228ec07b8a530a5635d451980d1173d35d604c809700f227c408c80b3028235ce1b38a469ae3026404b807913e235c46b98a67022e0d840a04d738132025c03c89f1022e05041ae8d6a9ae303dc52980c51adf14ac5cf4d6d996a25aa6b5ca370e12292a6b4c429148d359e06280d1064628ea6b2c0ff0b01358e48080ff107e24342c04d5d9aba0c426b0c52b0aad357e61f83369abb32d44534d5b907e24346a285809ab31dd43d14d5786be1f3a6aac52b0ab1354e30287f09a2f345c3e44d51897a1762600c7c31801353e31b87fe9a9b322c3f34b91972225726a5c2f3066d35261f083e708520eec5214d47867e1f226a2c0ff147d350e29a88249a831d0c3f34d3f8e861f8a69ec52f0a622dfa69dc1231a7322cc4c6886e934f27b44d3808d0192033c5bf4d3786b6291a69ac60b0fd934ce17987ae9a630d9452344918b061244090482992f620a25c3cb8700ed34be07f85829a5b03fc19c4d2b8e4a1c8426384a49a5303341884d278df2292a62dc0d118b5349631685d2908b211402c4d238c5a201a690c3510f91347e2958d1d81a21562413c6fd1495209641388249a370f841d184289a3311f42be4d17869628fa688cd1112e934563a087a69a27261c688cc1f0ab1343e19f8837930620dc686c96f0f91342e04d8099148e1f843f3881907460ea4537842907f6290a684c0d1062131562a38c5491d3098c13485c10b7e051c0a584a3093a2dfa1ecc97911d10f5e1ec806107ad341e2a085d2989b3414611876b189934163f887ef0c3e) (ReplayFast.packedGroup 6 0x6dc4078c411afa0c642a484870b2616842b0841116ce1f046b887cf06d624e43b2890896cf1edc3e087cf06be26d455d8b670eca2e4610e86de8ac31f046338d71011606dc33583190a522f4c0d68c41177a158420886a719ba1f3c1af8ab1155a2aac55b8ab9156611842ee8557172234ca49cc7ef0f4e0f4417343198f8219ac0db8d7118ce2ef449c8595090e11343de8c0b0fde0c643e74c0b8eca29ae3e7835f13473374484cb0f0e022a822b0c7c118ce35c42ba86610a8e204c4078cc319de1e3404581b3036e174c2ec85950c1e29aa208c7c118ce35c42ba8309082219842a38813101e33bc5de878d011606dc49c441186121f046e28411002e00644d18a1f0eca1f3c3e687ed0fde16642ce818f19f215841e186230dca138411682530f4d10463e08c671ae230a42088dc50f82319c6b88bbd181615842cc85a10fe21fbc2ed876516722d345748b1f150a14b435782ed01a224242ac4bd58086320a208c7c118ce35c43aa87850fde20442088387177a1cec00c8cfc921324245ea893112c9371e3c68401102137163e08cdd0f9e0d9462b4c678cd22eea62bc6f915e52e8e5708adf15ca22c62968ba28ac310443c6878b0f0a35c43e085750ac222c433085470c1e204c677808b036606dc2ec859514d7112c25e48b18ac2063c6b884110f161e344588065079a28243e0808b0cd6204c0d681b718822f4c31148b18ac2063c53584110f1a1e2c1848d7107aa22c4335808b141a2d8e38089f891631f04409840f0f9d15863e08d7108221e2c3c688b10aea1fb415487650ed61f3c3e6833f0b42158433085471026174c0d9818116c529ae3e08d7108221e2c3c688b1061215d43e787cd067e0d941b4859d1afa371415487eb0eca0f540c08c670ac122c617682eb14d515863e385610f0a0e8c4588b39150a2d3406886af17aa315c1884dc58fda1e9c0c782a107a935f63ca8d7c882335c43e08da71022195c334866b082210141608dc38f3e1e943b585269b8328240454dbf85da0bac5624db786822b1a6d1c53f0b3215b26bec527172b13843f6441187fa0f341e784110116268c64680670fda13843d14a6b958a28040458bbd0cd6204a458c7cf067e1f3437c87ed0ed60e8c3c6878b0f0a271467a8a0d14f63234068818106222e544588b0b11b214b42ee890b0ab115863c5878d0ac229ac6be87ed17c2368c6cc87cd0b3236ce37c8b089b4736645138b31011614fc6d185709b63289c0454da380fe19ac64d8813036e16526ccc7bf0f862cc26bec6f9160d24e66d985948ac31e1453586a70f1a1e2c3ba8561164228444e48a4d141e271c04587ed03261d043b58c8d02d20f140c08ae105da2e5458d853312712e565ca844f8ba6175422784bc8ac31e14353878b0ac21fb45f0876b0a8215c40198d27191a35a60c085d68ac31dd43c2878b0fda35a45f0878d0ac235f42b94d379a6634dc6b24d7d9afa366437c89c49b33168c2d38c8d078a35146d186f91b31368e4af8981121e1be453d8b0d0c5e35945644d7d8e82289c4f08a65144a277c5aa8b3d011632340c98169078a2bb417689398f5e258c4af895b1302252c487871f0e422f8c24e82631af915863ba87850f161fb46b48be10ed61d043c68455006632340b483c50df215842b687b30f9a289c5328a2513be2d5459e8aed01160bb40c987af12c6256c49c894b0da61c7c3908213094212746bec267170d21464bc88508ac300cc1848561162611c43df8d7c9b332b7c17687ae9afb007400f84491b0935a65f0876b0a5214cc2b88033191a349c0c085d71a8b1be45854d27888e12f25f0c02f03163232535c78d0f0a2d3c50f89d9169a2c7c3df86af0fda32343e683c5030216642d18ae9165a2c3c5a182ed08fa29ac5b685290a662ce45ca85d296db1ebc69b857c94d718b43178d071671290e01780330ae1269e03b810510ae2564436490385da0c3a0f8cd7113e22f8434485db14d607c43008a5b1206206c5378a470f7e204c1f083fb14861f342d38a3314961efc04e809b0f4e1f3c3a0835b134e28ec4b883a913061f9a481cbe103e2180452d89f10d12176c48185a71466292c5358b6d14de18dc6cc4b6d94d6027404d87bf10261f3c3d383e10e822db44d3c33f116e1c0451b835f147e28ec1758ba4920736c42ed8be113e207c43008a5b120629ac04e809b0f4e1d043a98a630eee32f46a749039a4e297a145c7430fc107c653589f10d12027404c805b00be176c527862b0d4216a45198a4b0a5611f437c8a5f013a026c3d387a50e821d4c3ba8a630d5e07c44c0890f1a8a160a0f8c90312fe251c4af85570ab21f9c39087af08be11640f8828b134d24364c6890d0b05340e6458556920b25c4482493792e224da4f8cbe10d1201e44f88a530a8e209c53387c11afa16846b485951a06294c344882714ce2f846b48d7d1b46292c35c86f914bd368e2a387c10b2a168403c89f100fa017c6db4d6993e201f46df882714ce2f8452987c10a8e1a243de8dc10bb2368c1c9838d013602646b44dc193e201f4225848690e725c44394d7d94a6209c6be4dbf889a121a6dec7350bb1239e4b888e69b7720dc3f04db982ea1a0245dc8d9117536de089801d017235426dac7350741368e03c805b1a2f02fc0b14c279302368a5f0cbe114ce309c68b4db3890e))) (q (ReplayFast.packedGroup 6 0x227e4c6889e91b3263448c429591b20a52427c8d9109d232646c88c890ef236443b40b1926202c2479c931123d236e498891489ab256c26a444392b6110a42bc95b10ad07d64ad81f48f5f259c3d748a392ca1eba450c9610f5d227e4ae87ae9117258c3d7453d91fa14f2444c8f90a79217647f853c90b323ec29e44d591e61352221c8db08850af645182bc852b228414a4857913e0a520fac88903e9213e44581f481632174058407790b201da425c85700ed016642780589093212402c483190960162006c831001920be417800c905b20b40064bcd8d822f325d9c03b176503063e48b46817f02fc0604cf98a9e35ca635c6b91c2930863578c6a85af0d1461041078072041a049c09305ad071604881c4838f02440e340d7804e035a10ac029042908660148218842f00a410b410980720422082c0390209120e01e848288cb00ac2324049804a012228fc0950a3d012e012804a81ab009c06a44098f82102264dc35b189510461ab8dc4813b02742084527808a326a245c03319f112260228488890f011424542e7808a121a027c03f009d03b604e8526805f00bc07640f1805e03c2077c02f01dd03ce01780f283b7026c17340998132076a0f0c09903c1078e04c81e2809b00fc02641dd813207725e2c0451789044e0208112822f010408b411580820452125c04304950466020811888df00cc23740f5805e03d20efc09903bd0936021824c88e300cc2384233806208ca117c031045d08c60188230845b00c41164c05813236e25f4c02f1ba92f9626c8d269703086c112828292ff063c31588b780ca0f7a429ca4f139238741fb83fb164e214c17288b7164a0eec3f887ef0ec632341b2861b1646207458e48b785ca284452789c91032206c5918b1d06ca2f943ea48539c3a0fec59383e1149e272445b8b2312fe0cfc2078853164a1fc467387ef1636323430d8b1d0c623012429ce1d07f62c9c45b8b2312fe0cfc1f0885317d234324bfc2e5149e27244bf8763164925fe70e83fb164e22dc5918acb1422293c1fb83f9011638ac58e8de707c22f2c3ba877717022c8245bc8b70f6638741fd8b271422293c1fb83f901160f844e483650f822c6417289451c421f543a08e230ec62c944bf8b1d17cb16a4026825d04be07dc126497f990e263c4c0897f0fc2176c2f08df292df1a7c34c81d90b5d22de70e8acb07f62c9c5088a4f07ee0fe404583e105ca25bc712833f06ca0d8c20b8357164629f45598819103a0bac5928b1d0a462f944b888b7066e03fc58c86550d3e186c7134be590322c94716881d163a293c4e489910f4e323430d8d230d3d257e4c0895f17c938b63ba87770f461d545904e2592de0b9470e83fb164e293c4e48e2d163a30ac7128b2310322c941dd8c8d0fdd38b640e87cf1645214e17288529c5728445278e1d07ee0fe404582e51c4a389e52789c90dee388464a8b1e9c4b0ee40eb842c92df38741fd8b2707c2389c19f8365081e2c8c3e4896f12e226447128b25100238741fd8b270eee2c843aa87ee9c4b2c8c70e83fb164e0f847128bca8ec70eec3b1842c9c5312dc39b4e279c3a2b2c1fd8b2707c21f3c5918e251002379e4c8897112de389c58f8de70f91389e37b8b229c4b2c8c1728e1d07f6214c5934b8187c228444e48c8710062c643188b809c47145428387a49c431e7c28487a697032c6c25b8c55072a05845c04e1f86862e9270ecb07149e272437e86f916462c7c17283650f9e10943d883b9076e019c64a8d010f4d252e4ad894a9b9f373c3e44de7867e0d146f348ab92e222aa70dc6411635251e4c089469c3305f42134e178c6e377a6ffc7bf1021214e3ba87770dee1e7c5908753163d211e700877d00ee214c4bd88471bfe1d2c3a480589c2b1d7439b8e1389b21b726e7cdcf12d938460da839a9c1f14cc58c4e0d8a4a1a7a705c0c7023d1d8e3f787630fe138263ab875900cd381e13b839890a3214403b4e05853a0a0a701c4e50dc531f63e18c7c9c0317dc1d887e49bff1f8c3f083b1075e17d402c4dfd85760ae419a4dfb87de37e631e88029bef03341d883109beb05e41884df38ba22c6a426c059124a21326f8c6410a6615f26f7c7bb073537b62f08b1a9bd71a5c3d34de98f3e138c3d24de79b8a2aca6f2c3651bc71efc3e74de1835e10aa6efc2eb01fe0d0c19c8d670b093776623890e9bb7075c21448299052003264fcc9f0731376606283109baf0eec3f7491192e224442c04dd5816a05fc0794dd38f721ae435e8283073137462f087e09b9f26044bf87e29b9b0e7418182829b9709fc1cc458d8f6616326e4c3a3040e0c3a6e2c2291895370e2a387bc9b7306a40be81dc9b1707440af81bc9afb14cc58d4d7187420e640c08b8a8af715ec19c4c958ed23252060c0c11b1534ce1a28aca91c325e44704cef85e60f9c1c04c8396ea2b1a633c5410c161fc46838bd38ba20aa40c08bc100cd10260db81bb17a5101e2048085080d31063e48d6d0b0930a64c1892d0bee36e43f24c0b87de19244014bcf8c3e18740334bbd8c32186c0334b678c6a1a14278857c96c7018c03283d492732f3c484c0330dc11046271852686331f0418c841113fa28346ab8b6286331f046338d7118521f046338d7106321e341608da70cae370a2b0c95f0f5d0c666b887c118ce022c33583ff035a) (q (ReplayFast.packedGroup 6 0x1a0440187ff09e2065c15d884b10fe3a442e0891d120a2e8a748c197015205ac0a6457f828e0524487892b0cfa1a040df84c309de071463b8881110615fc213842b07b22144415843907460b4c253826710af1d1c42b4e679cce3a3e54786fb15753a265088aaa9ccf0bb471c8e67164e2c7c58c8b1b0a66393c7444e8b8fda1fc41e787609d13263c742ca111595399e1768e391cce275c50e8a5d16862d4c5968b390bba14cc7428c1311f215842ab8d550b8216fc21b80d1019605242628e8b1d123a3623288dd0d662092745c8db196a2654494880307d23912744c57d0b0213dc246867d1252300c4018a11134f0fa44d34e85931e39ae5088ad29ccf38e4733852d1cd62a7c55485dd1d0a304c743c55708c22a5a742c98f1d0728445484e81942239fe2b0898e9cd714b471c87c71cd639c45a58e6f1cfb263c73dca1115a139de5e0845309ce13943f64e5185da0c4c48180d301960e8c1d2882d0fe221242ed8e509ce314b417685dd1ce2243c49585810cfa1a0441c81971cee0d041a68c770b82247473cc6a7114131de0cb81470296071463b81049cef1a9c04a82110a5a0bb445088a30f5e247460f883d0b8216fc6aa8903028e130c06883a51ceb0714739c831110939c62968e6f85da393a477c1c5094e23bc4424e6b8a5a2cd459585dd1cd6263c736ca11159939ae6098e698aae11845844e679c722d0459b8a9d1652399c1a08ace9ccf14ac1088a55142e273c730898f1cc728445674e6185da304c63985610626240c35586ad01a6032c1d28825108a17bc728c4630aad2f8e5f18aa51c9b1bec5a74be39ca239345f18b1f15322c6c58c8ab31cbb0d3c2998e5b85da39725f1cbe3151e1c1455d4be385da396c2968e6117c62a7c5a1834f1cb92f8e29682ed0bba398c4eb8aa1143a0d3c3e4896d12d625d460988f90ac232d449786b30d5e1ac46aa85570b7e2f8c33e80cb09923996253882d11d9398e1768e3b1cbb39743e44e61965a397e3828a9a9cbb393c4b64e5b96721c1454e4e519ca639445738ae50c5e2b8a728ce511cb32ae472bcab70c5e2ad2728c2ed1ca239564b68e3c9ca72c7458d862f16313946728852d0ac21a9c5a1862f1659394659c8b290a56393e35385609c9b2a4c3828ae89c9727cc5188a831c8a2a02724c5c10d02028c0b680d1104a0524723c8810389391629685dd0cfa1a04279884b110a07140b581730b821564482891c984b309440146c78bba26c451b87ff0eea3914496890511421b1c2ab4e458cfa1a0428c81bf0f3a109c1e78c8c9c8717744b68975182623e42b0892f0ab217042df86ab0d5a19f405184ef16e131ee3408c7b0bde2e1a720ca95069e2aba71fc99118d238f63e48e3b9c760d241a78aaa9c772a3c1a28a909c7338e471d8b370c822caa71dc6310c6e2ca271ccb4b166a18bc5a04e3785e60cd271ac2710e7538ce5a385e1167938c6334866b003138be13f8d709c5b03ac1e483229c5703fc2c24e2794562a32712c7b30ad2111c2eb4e1d95aa1d0c5694e15969617845a04df38e0a2aa26f3cc9500ce11b43714dd595ae2bb45088b5c9b8b09fc70487389b73382439b4d7381121434693c73f12e20a02691c5110a1a114a686c04500821642517c1b9022d28ae53b8a1114e9289e5a285e11675288e50d8adc943f0f9c5634a1b94222b1a50acb590e862d4a03ec1b502c501e603e80790ce92426018890894230f9c4014a0d810a19d2338c6c105fe1ef2336c671010e19b2504c5430d7e1ef2502c1b90231013e04b804e94032d0c2f08b3893fb2b4c4de8aaa93eb2a0407f8ace92cb25944fa87e093f315bc0c6856a933f0c042a287bc8d131a24304899e93eb1f8c1d48ab90bc22ada4c6c01b060226324f7c579067125a60fc896893cb1ae439c86df040225a24dec21117b5267e2e4860d12e2019a4c6c0e313030c9419182a5045d25ee2a084b909621724238856a92cb25943f049798972114a4b8c737053a1cfa4b4c2990459259e5b486b908da12ec39b496595ce178457249639036353a010c9cd004125864e4896492bb27044b1495b937225824acc9e512b925464ea895a928727844ac493193d22542492c9dd1285247e4e28930923726d44924919935a247a48ac9d9123523fe4d8891891af26f448a408b935223fa01fc02d007d00d64d080348047008c46b404f805a013a026c02d0099012604780488097023c0254049806e0122025c0370095006600c808a802f005c0454015802a022a010ca1500412596508802092c728240104961940200824aeca2b0041256e50d802092b3289c0104951945e00824a1ca23004124c65068020924b27f4010491f93ea008248dca1f004124664fc8020922b281401048ff93de0082040c081004101fe03f8020808b011401040438086008201fc03f004100d601a802091af267c010408381060082020c0410041016646b8058801b235c006486591ae219203bc92500ed221e492888690972564425483192b220c2417c959105d23be4ac88ee90b325a442c482d92d220b247ec969128522f64b488bc911f25a4447486b92d221aa430c96910c1210e4b4884291f725ec4a848eb92f623aa44bc97b112d22264bc888891a325e4468489592f22252433c97910cd22864b888a08ac326042b048f99302246a461c9811185) (ReplayFast.packedGroup 6 0x1f244b58cb50dda15f211bc2ed046e2a9454e85330ac2395211bc2ed046e15842998b3d069e1f244b58c031cc508de1ba896d131e394c6ea420f9c7219b41ba820f046e2d4455d8b53165a2ce417685331cd626444508afd13b2297c21e82bd8d5e2d3211bc66d06ea083c2a88e39046e0af459f8b4915822d6c4f18b33154e2d7c2998e530422241a15ec2bd1cbe2cc215ece5b1c720af43538439153a1c1459e4e7187d639be1f48b8688730bb4299889f12d610e45ae8e53155110e617685330ac2263c5088a9105da14cc44f896b0aa2084472989df05da14cc2b0898f1006228c47988db113e229c494843916d9394e1a787c8920f25b44b5897518e623e465a8c03125e15f42c084ff100510e627f8580857b0bb44ea8a5b153e2cdc5a38533069e2bec3e4843d12da2d143548560846f154471c8237139a2cd45998a9b1396294c5288a1316522ad4595821105da2bdc21e8b2f0d5239b44c88995115635d4450892f0a7614e456683e706820cd419b8903062608e41d383a5105a2094424885f0bbe035c08e8680846f154411b8b41139e285c4e88a9d14ae2adc59f821105da2be421e8b3b0d52398c4c888ab1aea228429a8537159e0f9c1a08335066e240c189823901fe0e9c06b882f10c508de2998907046e0f8421c8ac116be0bb415e443987c214cc7378ac3190e10e47294e6f87c214cc17686a70ac2263c4018e698df62aa272eca8d1aca2b6a11bc533046e2b0c56084390afe321c729c99106fa22822bfc3e7155510e651d89b50d522af421e8aae85a7052c5bf4237846e2a9c51b89b1189a2a5211bc2ed0a6615fc729823716be0af674a8c86846f0bb429987c70d4e227c451856111422db449488db11e622d44c788c5007a2e8c33e86810b0217042df880309e2130c0df8197160a20e40a3814b087231dc474837f07460e942138429108a0cfc1698851104a2b6c6fe82370579394e17685330aa21a9c44f88a30ac224a445388db131e2e8c2c088031ca521a6414886902092f8e2d38e668aff084417685330f8e15445f1889f114615844458b6d1252229c46d88f3131e00f45d18581107213fc5828e531746084417685330b8216fc3408379062a240c08e833f068215fa729c7c71072084417685330bc6177c56d83411aca0404481831301ae0e94430884889ff068c5d1803d07d21ffc27f884b10a2218c4428e5d0b821a040a38e529cbb0bb42f185df108a0e9418a890301420d3406b4be397c62d7c72cc3e715b12f8e3548c7707ce287c5f18ad49ca70de40e2834d120531de4f48a6f16b210f45824be3937228fc21e4ba3812a024434249338eaa1fb2483cb4b1692275452d8ab905da2bec21e8b450d52158473e443d9d16187c30e876118461fba107cbe3041e2ba421e8aac90af36fc2b0443d8d4e36fc5708ae50a5a2b9c2ee889f12022e8a107c20f1ca610f42aacb43165a18bc59c443d9cb20bb421e8b29165614b4483443d85da0f84295843d0c5e273c50b8a55153a2cfc1088856887b0bb41f08a191692274c52c8a9f1cde084445a86a7113e24cc48088a70aaa155c22e8e98841f083c21e8b1f169e275c5508a1d16862aec5968b39069e0bb429585dd0f9225b44b589751826158465a84f7925e15f4728867c887b10f454c8b1b16322acc72e8b22887b10f45988a9b139629445098b29156a2cac1a782110a5a31da21ec52b087a13dc72dca8f0e0a2afa27bc52b09ee273c50b8a55153a2cf4108834f18ef1f24730896c89ef0bb429585dd09ee2a94353889f114624a44b588db11e61a043e48d210b0217041a28c7689ef1c14738443d953e2d1c55c834f1cb5083e1078b1f13ae2a8450e8b4315762cb459c85dd05da14ac21e8c1311f215842ac85570b7e110406584c509ee15f465a89290cfa13bc7344e8788ca003446f44f78bba155c26285590196110450e89d709ee39a221ec52b05da177452e8a1d13ae243c495857d0b0219f434084f1032e10f444f88a31116240447985590aae16fc06880cb08621234264846511ba219c1ec8851104a0414253823d041209940fa443d8bba19f42788a1d13ae10f4728890111b217042df814b098639a635986af1cc9394621e85590aae032c24684c91d19083e1f0820f15322c6c58c8ab30a660bb43538561116a2b2c5d3c3411741083e1078b29156a2cac29682ed120f1774734890111db1a9c44f420f87c214ac10789cf142e295454e8ab7167e084417688578d4e227c3d789331202229c2aa855708ba2b3c1a08e51047222ec19a420f8a562e9c7438a8f0d4e083c2b0837d85e62aaa107ca3913f626cc2ee852b121e24ac2be85810cfa1a0427881971d3624044838c1f11b217042df8147029610e426188a305f20dec1be8829105a2dbc4768849094e0b5410788569d37155c2308ab09d0f177429587c705da39c435388a3183e14ac7434ba78a560f8450c8b4913a6296454f8ab904220bb473788b5121e15f435388a311161ebc60f88f3174e20f42aa85bf08723a665688341066a08e472845558bb61fb43f8874107461b4c2aa83149d2f0bb42b04e959cf22642733c3670fa12f8e5f18e671d231efc4094e679c72399c5738ae115e22ba45728ae30bba3a446098ba29d2720b443e4e9195c22b9c572852d0bba2904501890f1256263c2be85810cfa)))) (q (q (ReplayFast.packedGroup 6 0xde43828b39167e1dd474d877716750de640183e907d62e8c3ff88f918260bb429685dd06f239142b085bf0aae1564340800500de1c6426280d311dd1a0e363834f0f9225ac6018e84852b0a545928b3f16b618c475187c10bba14b44c889051a3a32fc5454295852a1a0c3188e438e022c2a713c7c1197d37561f488010eea1dfc74d8b3a99fb08241068d3c983b3a843e8468394222b3c1ba8dd50ffe1dd440183e907d60bb41ba87c11d0a14b42ee868306f2390c2d08a851c963a6c496892b150e228447c87190b7d0de62ee852d05da0d340688d1d1202242c46c883d0b820de418846838f82084434185a11496392c53d892d08c224142ab4a4b869a0b52341c7d1067e0b5474c8e2685ab034460e8d1c852b2654497898f11f2264448282ed06ea292c59189df144a299459e852d0bba18c44508d1d0b8216fc35281470296052424c8683169e0a545aa8e9b0eb61fbc3f6873d031e0a6c1648623050213940fc86e2852b11044c788f9132e23a435b849d09421c4c4148825108a2dbc1d2820d05aa0a52341c4410d521ab4414800d110623c40e28683098613bc2534a4b9322292c3188b1b14aa285c4e787c1115621cc48282ed0f9a1f3c2d0833f15022c2c06883130622337c104820d074e19ec68e855f1cce117c4224a4b94962c6c67e8b391c9a3a7459d4e4d94aa285c4e787c1132a24bc4c888ab05da1f342d08a8116160d3406883130622082410683a71c9a21144e28e678a5e14c44124e4d8bde3aca6a3c5a11ccd33f63838b0a94971f044c8890519fa292c6a3852d0bba347472185a1150e3a745424e438fa238fc1b38c7714e938fe63b8ac69a8f2c7c74e8b2094970bb4525852d138933f64c782ed0d4e15842968707160d292e63b8aca8d8f0bb45538a99153a14b43188cfd154a38fc3ff87750d8e2a8474d8a4a8d8f18c44018a9507d20fac1f0852d13ee26bc51a8e431a8e1b1a67eca9d0c622a642ee852d13ee26bc51a82ed19fa2a8c54a8e4d12022364601889f0b8216fc40187ff0296052422083e90eea13ec74d885515421ab44164e4d8f823a0c3e883671c993a0e2d08e4d8ab203445384cfd93ee26bc51a82ed1d0626444c788a1118623e475b86b711d217042df81470296052424e84a1105a212442a83a507d20dfa52bc53b1059274655583e7120f090471b4237846e083c4838aa118de2a943818a96920f08dc107890718de3932483c7050e122c3a11bccfd1d62241c67e8ebb0c622a7455b8b3f167a274452b823716760d3c3e4896b18061ddc5ba8ace9d7733f45ae8eb995521c2458b4eb78d6a242629c8560847f0714343423b847e08ec5b849079212241c5af4eb58a321e8a758ca9f1d5f1bfc5a3490999fa24246b7caa716b61c2458a4909921226446348d6f1d4f2a943808b128bbf177c7594d6f8f921bfc4138e4113623132484c7ff0eea1ddc3b28d6f0f3a1e7c75782e31d6224247534eb38a3a19f2758c6b913ba3132757c9c1046e2bfa756c1bf08513aae37086dd054e08b2754cd0101d93a9e5e78d0118461fd2752c3a5041a0c3a67ecc6f041d08de3ad8237179e1fb2432c53b0a7205245b842378ee21ae43f782a505361b8c39c873d08d6143c67e420f9c72083c362823710ca2c9459f8b49158228a44f18b3316be17741768ea309ef14ac4c88995120a32cc27b88a09d47284456c4e9f8afa1bb43ff4e9b8d721d6c39b87ed0fde2f0474d48659c72219459a8b27158614ac1768e9d16b21abc5b6847d162d39b61b38b049c93231448e88e906fd219671c88651632272c5098b29156a2cac29682ed0bba3a745978e6d1322263c4ca8905114223e449785590d6a1adc72448658d8a38e474e8e9f157a2acc55c8ab70a5617747448991131e26544828cb311f224bc2ac85570afa16042df85c10cfa1a040508431093a051c246811d08ca035443288de9d3f3a7471c8e9f05da2c6c59d852b13893a861b38af89d3f0bb474e8e390a6627145518c7715a93a7635c875b0fda1fbc36e84e51d37063c3114e9986ce288a74acbeb0ffd10e606885dd0ab108de1078e39046e10e45608aa716be3a3656c8c7794220f9c1a082411d1910e671c8439166a2d04582853318ee2b6c3578d37151a398e2d38ba6887338e421c8ab71cc62ad2746cd791c6d398e2998aaf147626d421e8abd15560bcc4e244399c720bb421c8b37165614cc57d8a5b13aa10f44e28b449cb70f9c5d04ba786ce1f5221cce3908722a6c73689911aea0bb456683e7174d10e621c8af914ae274421e8b3b1cc6264449e8e5a9cfb0f9c19b4e5b953a396c6108241159d396e23e8b0a88730bb42998439152a26c451b843d14972a8c4e2c6af0eee158427fc98f0ffd10e627f86af087113fe3808af316222714525843c887314cc17687c70aa22db42b0889f1146243c495898f114e23cc2c088030ffe20e427f82070eee1d9436f847d0d722c4211bce39046e2cfc5608b5b16662a9c5af853305da0d3c3e4896d12d615846018438846f08dc55789b51476313211bc237120f29bc4f48c4d160908de71c823716622a6c1a78bfb1cd908de71c8237154a38fc74142379c7208dc72d89069cd71d9436e4e5b932231a47298e5a9cbf225441286b504d9396e5808a6713c2313272ac54308d6114a483c3751baa10e61a787ff0f52) (q (ReplayFast.packedGroup 6 0xe8c2e981431a920e024e6c61119c526b63f787ed07460f340f88311171e03444e68dd51359397e4c888ab16c2263c461820d041200a417685b31cbe0fa44e08a47148a281c57b885516de151c1bc8d6f0fde0e8c18880cb10ee35a44164e5f9cbe27045238af71ade151c1bc4e5f932222ac5b0898f118635d417685b30fde0e8c1888381019603440a7887d10d6041c52fc337158d276652787ff132222ac65f8a5f13b2394e48183a31cc937561b388d38f82234a4ecc3eb0ffe01c40368069132222ac65f8b6105da2fbc4ca892f131e230c10382110412298c01989d90fe20e8c188838106fe032c0ca86810bde154c4228e5f1141276610881f113b100ce3f681f10065298e1088afd0eca263c46189911aea0bb43f783a3158e0e040ce833694bf293c52f8ceb143d27664ec87f1079e37524ecc6111ba900ce3f787ed079a2e3c01986e513b1297e2d98a4f0ffe26444c788c311562d841768bef1cd60e8c48183110702084410480cb01a2053c43e887f10f222040e28e6d079a0f3c72989ed03e2297c41687ed1ad21d6c5314e539cde08241088207132222ac1768bef006626844ec882d0a5e228472986a50dc539be6468b8f0fd939b64ca892f148a20c42f786809cd7293c732c7f10fde07c46758d6e9cc32e8c73a86809ca708446ea4e4d95a626e46724dd5991a37263b289d89adf18444e08c8c9ad314bc35a88a09a4b1b0413a873898cf14ac2c04c258a5622825e9c61119192d8617683a701a60c42527ca95046f26c451b8ce680bf083c02f82371add290e0d784288087006400a804293930c440b683808c67272435a863293931c84263872490ef21ec44b826d0706028c0a74237846e21dc30587ed06ea272452787050eca15043058a4314be339a527c5410c16290c5338ce69393182c3f887ed055215045218a4707aa0de40c0818b0bae15c4286875517c921de3058541148628dc6738a9480bf083c02f8b2516be21dc31b8c6f166521de7468aa680fb0d0456c405f86ea017c537807d164d017e02f82368d8f0ad460b43798fe21fb45e985d2846f27245278ce715e901e63b087ee80bf0bb41ba85410c161fc43f682a900fa017c03c8da3046e2d84692407d8c161fc43f682a90a82290c633807d0eb61dbc03381810316175c2b8823f8a1a2f9203cc60b0fe21fb415483a306ea016c529807907aa341c6a48143190e1b1c1c0407d8c161fc43f682a90a82290c633823f0316019c5e085d7016a01f211fc2a90a82182c521857109ce11c403384471ad108de15483a314861f042cc8da30ad61f44062818b09ce0cfc1ea806706223524612420f846e083c5618ac115662ae455b85dd0a5a08fc55d868306fa0de2341cab9156e18c474443799322241445085570d4a1154735423f86fa18c44fd89b31d1217742968991131e265448288a111f224bc2ab86ab0d5a1aa42e085bf0cfa118c0a584ef1cc9083e11b823f16922a7c1078b47069e20d458e8a9f166e0d3c2968b4b06f21a0c43b8d119a221f2243bcb370c8a190c58e8a9f0e0a2d0c1a7852d019621da6a3c6b10d662dc243bca5913a6286417687c912da25ac60985611806155c3528455086e18cc5a2875b17da372437146338d6e20a43198b6e8d072c7459b8a9f06f239141a78a5913a628645a582ed10ee0c441d3868290ef2c7459b8a9f06f239141a78a5913a628645a580d30d0714b43e4896d12d6304c47c8c030aae17042df88030ffe052426284fb1cdd0de654f8e4514b2274c50c8b4b0bb617942f4882b1ca625ac1bc8c030c8619144998b6f168a18ce1f4877f10010de652c8a19169625ac60188030ffe24cc1f583e9168a1df45b7420f846e08fc58e8b370a5a2a7c5a48b4b05da083c31983790d062d0c7138a8301a221dc45388af113e307c2ac85db12661abc5a248778a5a0bb418883a317da2d1443b8559120231de357889e90ef0bb418883a70c8a190c2f285b514b2274c50c82ed06260c4410683a310562fb45b78b4507d2099c3bf838510021b1e46489968d072a7c176868311da229a341c2110c661f04176831301a22bec6a38a828c671f0419f834d0fa216845414379953e31dc568429588aa156a11fc2ed046e083c14a89e7145a29b45548b5f164e2d0429685dd06f22d741a787c912da25d46098c7311f215844978d1d0ab2155c72286a501a6032c21b86830c661b1c5a9887712060e8c5f68b590d6e20bc4128885047e211243bc455040e1d9437146c784223982341c4370b7e19f426284ef108a0f6441286b7094d0de659385dd0a5a2aa45368a2d13ce0bb43e0837916a6389c546834d01a20b5468e8683040e2404485862d113e21dc3528b17008e048407b86e11272152422285948d07177429682ed05aa3474104820d1202304c46c889f125617042df867d028e052c22084c316fd0de63e082ed0422292c54685a11cda1f4214ac237041e1b1c14a834f06f218c431e863b1636273c50b8a55167e1c1459c87c912da25ac4ba8c1318e6300c4978dd516de215442888810d0639147258d1d0aae1564069882b047f132411f4e4b8be617bc4154e45869e32fe1768ea48d072c6c52a8a17139e0d3c176852f0a6220b410483131206034c0688553074a071441586870a3a2c2a1bcc6c7069e1a0c3e4896d12d625d4601892f0ffe) (ReplayFast.packedGroup 6 0xf9c1d48c5114ea25f46018987125e09444c18cb3115624141f382ed1342084418a80cb0fd618dc2958581174600e403e49a18fd618dc29585810cfa15f444f80391ca122962f888c1130e24bc4be8c03130632cc455890507d20fac17683a917de240c5b08cbf0622082406580d1134222945228a0706ed268631b852b0b022e8c01c8376914b210c6ea8893942629441bb4843946227cc1bb47eb9baa2b32319c3e715220fa41f585b30c6628644e98a59168e0d3c3e4834f05da0ea44b6896b188e31cc46188c10fc639144818b610622134c10480cb0aa62114424882d113e21e444a86b5029e09b41c1463387ce18cc1a78ad689eb1a043ff867d037e13d4213842b10a20a8444083dd02d20712319c5f11182261c497897d1806260c63488ab120a0fa41f582ed0752240c5b08cbf17de0c4410480cb0f9228945328377841e094631d87ea841f21441bb8b6e8067083c01982508a3b1fc43f78771171d09465608251155d0dde42281f11051094651d89b519cd012631b8c668067083c0198b4900922bea02fc6b900bb1ddc5a2404994b627546734033841e017c0198aa716be012454580d1069a278c5348a2905da16cc02e8311114e22bc5fa8c03183e0944104820d1d4618f431d837716de0fa41bf82b510010dde7258d1d057314bc298882884a30344176834d0b66017418888af10ea229c6018bf514d228a472c838106fe200c40081a1056a18ec5b7887b04a2337c58a42518342070c33d814f0a62292a084c0a902110176068834d074e094472c8ad904222d4410389e314d228a41768b1500ba0ae44008991120a22842ad86a508aa1b8215cc77719522d5a157c6b90dbd0176176852f0a6233f402e85ef08be24042af4251869a03441768313115e307c4538c0316f60e941d389e314d228a472c8803100218f431d8ad9066e0cd46fe80f9047221445b78855105a211472581f080fb0fac4d34049954e01f458185b3154e01245ad8dd5166618dc7464237916a263c19b880301ee30e202ecb7b17ea300c19a8803100237ec11c863b13b101264f18a691452046c02e8e59009101763e4896d18e632fc5b08975125e25ac6018209135226e41f583e90ffa0172019c05f0066083a049c9cd0ec23382019c03300b502362958b3480b72c1453789e919cd00ce019805b011a28dc4d88aa519ce3902046c05b00660d3c5318b0080b700cc17685b300b608dc4f68a630f9225b44b5897518e6251c601892f17de2d8465f890306260e8c06580d10e0a02344d0804907d60f9c1f4837700ba18ec31b87fd10a221143198ad317da277467289f10fe101764d681c518f5012617687c912da31cc18980d1019632fc5b08bef12ea24bc4b58c0312e6224c4618801100618f431d82af00ba21445b7884111022294422887b1c9607140a78687070a14740f6804901260942157c2af056a0ae41288385029e1c2443e88430091298e53389e119cd294e0a185d2948f0ad45c349ed8b6600a41088209041a291c3e4896d12d631cc6018b61011a26844dc89a90ffa0fac1f4878100bb1f244b68c1300b926864d089ed19ca28724d4c7c912d6300c401863b0c7a20044b68c7316c2230c609820900520bb4529820d0052392c3c18b6e811b26a40468ce514b9294e22d89d90a5e155c527c4370ac12766417882d10fe21540a789d8948f27845338ce5169d276615a838493731f244b68c7316c225ac6018c130ffe200431e863b07d20176428885516de211472581f108b620b202dc0330b662a5402d805d0c5a18f431d86371602291c5228a0719061ff43828a630f9225b46398b6111860bb43f787ed0746176c1c0837f0d8e116e29880cb1a2107c6297845b0aad017602d82ed10060fac1f48b01148e291450389bf0f9225b44ba8c73125e2d8465f8c7b135a0714068805d03e20c424d6c8811106214472587eb89e619f202ec9bf140e29140688313041226e202dc99118d21f245804033949e00cc1a0805b158d00ce019805b99d6293a019ca4f0fd600cc176837500b6017431686370ffa27644d688c51ade1fc41d183810286174c2a38af680bb0dd402d8a4f006601744d68991143526b6455890303e30e8c6b787f080bb1dd41ba87ef0fda0e8c2ed861112060f5445782a1125e3ad433e4033840e084402e8a53006501764d6821106ea286c316863700b6298c4ec405b80b601740f883d50fe1298e3b28dc9165a151c5e9837893b31dd41ba87ef0fda18441ea82a10f3d26e63f787ed0746176c0688311115e307c4978d1d0abe1a0433e8e670386132442249ad842200a417689ad13720fac53149ad932222ac52989ad0c6e2762529cdc91b5e339a4ecc991196622ac3f689ad0bb614ac2be803d09ed26e671f862d0c7618dc72f47eb949e2764316863d0c7618dc5298e5310022dd41f083e91906352472682ed1cd6399445388af10ea26e473589cd0ec21fac1bc85290a8e227c3548b2e8fd7176c3f58b8f054610942148e6d037e27fc51e80d11496047c425853110da0422732c2ed12060c4c1d180d10fe239b421282a31cc939b61b38a749cd71fbc3f683cd1ccb26e45c74e53932222ac7294a53949e0844529880116ea320c6a48e4c94a7293c10889d90c6e18ec31e862d05da26444c788ab1186397c4d68dc919ce07c452987f10a8e))) (q (q (ReplayFast.packedGroup 6 0x22542ed82090212228429a8acb1b462b321fac8ab07520bb418883e70b660fd44c3892f13fe13cc2fb81730d0218dc53a87eb143d221e2cc85a714fd13ce1fa8987125e25f46018bf5115632fc1768bef07d20fac443863b04a213cc2fa8e750d09221e1d488ab120608241768311197e212c5b7886310ee035c053867b8d5e22821fac3a91156240c10482ed062232fc5f783e907d6230470087e30bea21ac422882b106222544418863038a035c00080a710a2228431d81090706231c464892f132e31e2084c71504d901f62d988c51306264446085db110e229c4578cb510ea01f4084803d007200dc50781210246031433d8da30b0a284a084c86d118217d41d487e31c0216cc08483f490db009c0128bf902410fd63ff85b30f020fd2373c4b101d90fd61f483eb10962dbc43f86e682130fa41f383eb05da18ec31b867b10962dbc642887f10da20ac1468383029e0424705407d87ce27fc2d98887114e260c46085f50bb60ea43f18e01132223141f483e707d60fd4473807d0ffe26dc373c8c10bea0ea43f18e0107d60bb4415828d0706053c05786e7113d239e1f483e707d60bb41d4862d0c7618dc5b78acb136226ac4df8dd51395221e4c188c10bea176c1d487e31c02264446283e907d60bb45f78903197e0c44443886b041221140628a0f070622546d1826d14261c444b1447588ea260c63489cc8c671df41364475918238042ed85f512ee18cc45588e7196631a423a4497964615042b6447592ee0bb45f78cbf1062218c1d48311018a20ac1f483eb0f922c8c512854116de18ec2b6857108aa2c4c28d89d9018e011c4dc8475092d276659180d71512029c050859b0b022cc24bbca650e122922319c2ed0c6625dc013802517f22fbc4eac8af10ea04824bbc6331322231446085f507521f8c70083e907d616cc17689770072000c01b8a250f9225b44ba8c7310ea32fc4358123109a0e0c33d889d0ffe1c4413649778b66221c41e8977139b0f9c3e48ad6936320ac14683830286341a443c991118a23042fa8e0107d20fac17683a9120632fc4358209105621341c18b6f113a18ec13688470ffd18ce46085f51c0226c43198a8913e626ac1f483eb110d26c61768637139a26c44ef883517dd273601e8039188228924d8c8c10bea0ea43f18e010b6626c24dcc903197e26d61048b7e936318dc46283e907d60bb41fa807d105632fc14688a7070632d40a788d58a6e02a42c04633918217d470083e907d618cc59889cb1426221e3e4896d18e632fc4158b6f0c7601f243dc46b0ad521ae1768cbf062220c4051887f029d18ce2a388c10bb60ea41f382ed15ae2b2c3e4859b12da31cc6ec856c886f001c005853c80fb2644496888300fa2dba1fac991125a21fc43c884b110218ec03ec4f3038a1a1203bc5b305da00cc1d4807d1696279c5168a6d155217c4460898312fa261c4828cb317ea24bc0608341069e0d345ae8b05151a375459a852b1ac235544d388a1086e034c03b838106fe07cc416887d029e18e40ca868080ef01dc0d3810583321a0203bcd5501a6358421b89a70a560bb403b82b30706053c43e887910d620b444081050d5a07142c18e510d0d01de1fa88d5110e01dc0e28b66818317c4460898318d222ac4828a6d145a279c17683a90f92240c5b08cbf06222d7410480cb01a22a347138b350a5635844508437104a211422f8b1680fb0bb401983a900fa18cc4e98a59153e030443d8071136a0d3457d8a831baa2cac29586491362200a4dac2ed075226d44018991131e22ac6598c4711860c44460838101a2154c0ce8a830b02389c59549b585da0ea40d0864907022cac46288ab06220344449ce27150521ee54f85b3112626b452c89d305da0ea43c1887b1001224e54f85b3112526c64c8898f1142311c46188c10fc60dfc2fc85fb0e2a07cc146884d113a09b2449ca1913a6296444989ad86822b42449c2ed07521c14280887b9322263c4558c4711862d8465f88c1070217e443d887910891c1617683a91096214443f870511821f8c2fc85fb108a210e65f828d17ee229a382c2ed130625f44558bf510f60e02060ca9f05da0ea45a3834f0e0a2d0c060896d12d6311c4618c030fc60dfc40087410e2209843ba805f0e722d12319c2ed075217c4460897d17ea300c1c0837f1002200c15a86330be223044be8c03100618ec31e880107520bb45fa837f056a0e044c3892f130622ac4828c470b6631444d38843146a27dc4258b6f10fe053c06983150ab207a415c4843920a269c401863b0c7a200415a8c87115616cc176884306820d344d68a3113e6224a4d6c7eb158d26a606983149127212c5b7887f1351210e48289a7100618f440082b5190e22ac2d982ed12062d8465f831110f60824068887d10fe210c449889b0a8e1f042d0826d046e35a44ff882c8c6718ec31e85f11182260c63486331c7a2a92319c5b30c6521ee1768b610622032c0a746338be223044c188ab120a0bb41d48c510c660d3c5128a6516de21ec4d389a9829e034c18a855904120ae24d3c53101961562319c5f11182260c4828c51130e24bc4be8c0318d222ac17683a90f92240c5b08cbf06222894532820901960dda03ec03307ce18cc03e8ad09343191c63248a58c8e32e43c0407d87ce2a4450f88a5069a17c44608983120a) (ReplayFast.packedGroup 6 0xdde4b6896b1186300c1c085b5100505ce03b803302e625dc49089cf142e29543f587c9167a0ddc453883d1806262443b880286ef248452a8a17139e25dc1bb855105da0ea41ba8903197e08242618a8111ce200c4c8898f188e230c4b288c110e60e041bf84d30a52213443588a1113a01c408444c39242130c4be8c03190e389c59444c38b4e24842a888730f6630720b9c3e702e620f44c488c10bc22b3a0b9c3e907ce0fac17683a917de240c65f8311041227742f08631118225f44c388d9180624bc0b989b1018e18c45d189ff098505ce4608987125e25f460189ff17460944340885102e6391a4eec3e7159d1c1629f856e898718c4128867d16de20ac41484c30a7216fa1bbc2ed07520ddc49089cf142e295458d85f1118225f45fa8c0306fe20044018501056a18f438249218bc218c4460883b10050dde1f38acb05da0ea42f888c1130625f44c388ab11b2300c4978bef12062d8465f83110412032c1bb86310a5a1ffc2df88a109f61c642208921135b129c478805913d60032490c4c30cf90dde06585f11182261c497897d1806260c48283e907d6285c52a837691ab0d0456d419d833a02a40a74859906e230203bc07700f9210e55485a715b6013c5828367027a03dc38e407d95521c0458b407780ee16cc019807d153e1ff44d68a5913a6286417683a91086260c4be88ab17ea300c18883811002200c280816d01461e0c0d08c1690870bb41d488c10fc6134c42185fd02e205e41c08311115623123fec3e715a117f62fe883112411b1e41a831080fb01dc2d982ed00660ea403e87fd153228d44d786c7067e21644018991131e22ac62388c3118238043f1838106fe176c2fa814304c20a344248861111e235455289dd13db29c41a18a9093bb15042d387d10ada15ac3d887b50f82389406280dd1a0e175c47f89dd062923561a888d493d3005c47f48d5851a27a406b831503d223524f4c00701460c5446ac6cf042d216619f8637153638ec6218aa48d8f26bc51a82ed075225dc36388031322263c4558c471186240c18888c107020dfc14481e9014617d4424884d1062223c44e887f042e053c69f807104d91b1e4bb89f7146a0bb41d4863d0c7621644c1897d11562fd4601831107020dfc40080a30d8d216631b8a9b0c7618f44bb89f7135e28d41d488c10fc617d442c87c918de2a9242cc2ed12da25ac63988c31806240c1bf88010522291a3fec2ed07521ff442c833f06820d3c1a689c9100626444c78995115632cc461892f07020dfc6238261028615042d982ed0752230470087e30bb617d41468ad713fe23543e8856d0ad61ec43da87c11c4a29d406280dd1a0e175c18a895b13bb14341038675040a021412548d58b4e221c5d189ab11a9273600b8942939318dc56b88870fa21f0456648598ffa15042d982ed075225dc42c8873130625f44558bf51806240c65f831107020dfc40088030412028c15a863d029e21fc44d877704d921ce4bb82ed075223043f185f5108627244018991131e265443988ab118624bc5f783110702028c5d1882b13ba21224e4c8c10bb61f1c17683a90c6e27344e48a3d14a21f042cc8da3046e03145c949cd90722fbc6af89b6939318f41d487e3108623042fa897705da21dc4188001007227fc43f8337029e22d4461838092ef0bb41d489c890b316cc17683a912ee260c4be88ab18d22fd46018bef120632fc188838106fe321c40088030412028c15a863d029e21f443f88611136035c136871b1142216400288e71a4229924bbc5b305da0ea446087e30bea210c4bb89cd13d1277643588f510c227724e6c9cd13be0b5e16b89b693d3200c4c8898f132a21cc45588c3125e2fbc1888381105620c4051886b11ea218c4eec073033a065406b86850246011c28f49cd8fd621dc3e48a248ffb1ff44e689d986822b2a46ac8451062212443c886311aa035c0a78315033a08242c28581087620b24e6c2ed07522b2c4e689c99c02260c4be88ab17ea27224e6ca4d138e16cc17683a9139a200c4c8898f115635d462388c3066e23041c0819d0bea21aa4e6ca0f149a271c2d982ed0c6e21dc4738b19188e29f42a387c10b4208da4d8ce0116d637da473c63b0c7a0bb41d48877130625f44558bf518060c441c0837f1002031c36348778c7618f417683a911821f8c2fa8843105621345b7895510ee20044c8898f1156230c435838090ef0bb41d4877f056a0dfc3a888c5115626f2421c2ed10851ff652689c70b662c8c1a787c90fd70bb41d4896d12d6311c63988c3180623047008381100617d431e886a80fb0f9c03e8a908c67261c497868088eb17d4759407d80ee00cc03e847509360f9c1a6833f14ea169c3ea44f3814214dc2c0449b87ce2b2a23ac03300ee01f41a783f587ce2b5a03ec47507ce28f41f385b300fa0fd44ff83a905da22ac18880c71bee240c1048cbf17de0fa41f584f3130a25f44c3894b17ea300c497849b0ffe1fac43588450706225431988508fd71ffc1f483eb05da0ea42fa825116de1ddc43b449b87d20fac17683a90c761ff442a8b6f105a20ac43b849b0e921ad438f44f387520bb44558311018e37dc06289bd197e240c5f783e907ce0fac46087e30bea21ac422884d137221444aa863b09e60e0c46489970ffe211c3a844f391562fbc6fb85f5108a)) (q (ReplayFast.packedGroup 6 0x10e2742cb17160a0d943808aa89d071d4c3ce4e7d8a56034460c855a9ce714cc4504e6f8c6a38aa5c9cb93116939ae3da839b07420a6c1ef4e6587360a6c1d04e5f856207b41354e539b3e0e7c1638e049c9b1eac187497b8a82216c300849f0ba625ec2eb4a5b94b6005c00a895096fb082c5be4e4b875e1d3c3f14e478d5a0bbc2b04df5807a20ac6fa4e4596f6227c19b83350d6203e407e8bb29c7f0ea42f38e3d8622389e60d85589c4b0d646254e0b8362044a6fac4fd034e2dba6f6c337056e0ce223bc53508ee160a6e4c0c705e20c425ebce2d17ad349e3dc8d269b5f005c00c80409b2b0f9c5694d6f83b205026afc6430f01352e1f38709159135261038bda99ab148c66a4d298b2214442934d0f8c823462684c641165933ae1f386ff15ad324644f8c9099c314943514cdf8eca1fb265cc52d0b813216059802e99070b8c3d14bb981a234845dc831098f707a4144826c98f307ac10b4c65840e343a4eac027004a20e45f789d51355314e4be88d90b7d262646489889883307c4514c3983b21a7260ecda30ade184c60bc44508e1216e2a086010ad9192e42d864a91071adc41641c79106071a5fcc5a30fa12fde3b78c5297a714fc2b64b6b807a00e42c148f780b223da4d4c2ed074e26a25b3c5f7075a1f92537cd950fc1298e14887e294971d2c3f14a47888e28ee26c847093e3127c2b846338c6623024f2c1430705277635a882c820f11dc4bb40a18142041a084c1f3021127465b588c093930d3468449b196d60c424bbc5350af925966c38afe91df23046ca867c91cf14ac2be48d591b224a2449c50b097915fe2bf85d0910b0d0456b48778ea61b7242cc5f110b121ce37187fd92d21cf22f1c5e30ff9210e36087bc8ffb051c2e04683836a030a2bfc1b50bad127e0bf80b5005d11060bf857081830bb4060423d8eda1fca11cc75b0fe503061d38df480ef0bb41d38d28806700cc03b8ac3151e2ae40608ab304722adc2f0823d0d0626444c789951aea24bc2bf423d951e08dc55f423980ee00cc56180c1156628e44fd89b315722a3c2d984410ffa26444c789951aea311c4618947125e15fc2fa85f715560bcc1f3886b1056211443c889510860d1c19b8e3701fa03e40ce8239047a0e041c2882516de1f7c13686b50efa127c38f484394e6169c421486b87561f8c146837e908729cc3ea8367155d1c661f583e916dd15fe62387e50fc20eac1d68719108621ac55a857f15560bcc1a38ba490d71f042cc87d1067e2742421caaf147226cc5398dd515562ad417983e704820cf408186810cfa07142668e728ffb01dc0198ac301822acc2208ab91d1218dc6378ab48e3318b431b8ab50f82166463687d101ee0cfc55584f585e639f2220c07708822b0a277c80307d20fac3f287e10cfa09441d584cd170d110655f8a8f155638ec1f387c912d62dec48342378e122ac2060ca3913662ae41ba85f101822adc318852d0d0626444c78995188e23e449789650fca17042df8293098e0eb41bd8059114223c42208713094e13bc33e40c1951e030411b84c3868e2aaa11bc237157e2ae42f88a39136629cc5558aaf098626444c78995120a32cc623892f0fca1f841d583ad1baa2ad431b852b1ac2160434084d1020639d2261cab9046e2aac55783e714e62afc6438dd5156908de71d80c082e7135c07640c1957217c451c89fb13662a3c37f8abf0afe03044c1897d188e24146ba8c03190e20044018501156a18f40b98a7315560bcc19b8e371bfa03e411c8b6f10aa0ae44168ab108b2155a0b9c7c10a8e168455582f3046d030655c8a8f0dfe2afc2bf85f1147227ec4d987e50fc20eac1d680c102e6200c4c88995120a35d449786810cfa13344228aab05e60cdc71b811d0472399c2ac420f9476005400c8017123505ce55c8a8f0dfe2afc06085f10fca0eb41d587e10afe28e44fd89b30c7a18ec55582f302e620044c889051aea0cdc71b80f9047208f41074173957218dc55a87c10a8e18ec31e8741147227ec4d987750f062dbc415874d0e922aec55e86b913ca1ef2060ca730be21f941d683ab0fc215fc51c89b301822ad431b852b190e26444ca8905196624bc6b085810d0213444188885032e0712060cdd5155d01de019807702e62aa446a8aa901822c9c70a88c1130631a46598d7511562d0417683a9062203143e48b5d10e6210c5468adb18de352c59a40c196962354060417380ee00cc261817300ee00cc1a084f515a2248456744f582e60d045688173069a0d3c1a0833f00ee00cc38c89c913fe2b3c2f088c1130e24bc4be8c0307d20fac1f087d706ea2e8c27a8a1e8e330fa41f583e106ea1f5c2da88c1130625f44c388d9180624bc56786310ffe1c645268a0f09ea2bd238cc631120a0fac176852d114216fc2e084fb0e3211040a385570d0219f426488ee8b6b17c46f6417380ee00cc0b984c3953e2a7449083e7152105ce03b82ed00660ea40b98b370ffa130c453883d17ea300c4c48381100616d446044c38ffa3abc2618b1d05da0ea44818cbf06220824062886b12fa300c401887398de38e2435cb3714b2274c50c82ed07520dd44b288c109a6176c2f688491b4638e459588030a6626444c788a111860e040a587eb8d6220b2261cb3705da0ea42f388c1130625f44558c030622200c06888931c71) (ReplayFast.packedGroup 6 0x42614681089cab1aec72a4f938a163e4a7b6c6d51ed93c9e0fc8f269c1702e47054dc180f637025eac07b17a9010e00b80429faf2c945af804916653f5600f822c9fa70eec3f84fd185e60ce27e7c2f312bd3f361f38e369f9703142af4fc986061ef27e3c7c30a7e1ef27cac6310bc219f277acc131ac136ee5f285d0991332242d64d3192d20e62533c81b0fc128de3768962904f207c2f88dba81370ea477a409781a20d0c188407b904e299c51b807b0136025c698825d1f2a09327e2c35d06493f0e07485b09f830ea43f14cf186ae0c8251bccf1146d3efe4f78d649f7b1efc5f14fbb86d21f3a7dcc1f9045d3ede1e087f29f6b09fc39c4c018a8e30027d9c01b01e539be2408e6e9f631e147d7c3fb10213eb617583389f5723e42df4fa986060e627d3c5710ae614fc2d84fa587761fd27d1c63b0f013e862b9856d0a8611c270fc2eb1c3d3e7e2388f9d803a00ba7cdcd9b10013e662f887e0984f18dc29585f1184e15f27cbc4d3099a1a1a7cac09b012e097c0fb825c9f27112c1734f918c6e2e946b38e2a9a1f14cc6874f8f8036058a7c6c80303461602613cc27121d3e2e2fd87e49f1317e422f85569f0f16fc3f084990e821cda75dcebb08c93e162a687bc934332d460189a09757153c5d54f8384460c9a7c0c78317953dfe4c8898f120a311c66785569efb03bc1934f7b8972174264ec3511772034464e4f7983821a027bbc44d05cd3dd60b0839e81eb04d407a48f791ee147a7b9c1610bad3dc63d887cc9edf11242384f6d88923cca7b5c5611ed322d45d24f678a6639fc78740bd817a02ec3de4f658a8621ea667c455199e1f8209fc13f028202cc08c4f6381d215b27b0c2e50f3d27be3d689ee94772da451d4f5f84fe1cf27abc3250642062c7ab4f5d85fa0c847adc3bd077e019a7acc2ff0d7a0c9419086df0dc2062c2738f578552019a7aac7b10e713d4e13e8399059e1ce27a8c7b507360e840c7829b00cd3d3e47989949e9714fc7a54f4d8d7a1b8a7a5c5990ad53d26274818f00cd295e29c8a569e8f0bf474d461b9e86186c5de8c8d1e8b0f0c3f74f438fe21fb41e28c8c9e8311d433e86810a3605d45c34a3f8cd63b4a4adca3f002e005400c895a9d7f1f0475f4f3f85ca1e9a4a6c8c912993cf6300875e9e772c0c79cc81916093cde4d58a3110993a8602c89570ea128ce2a08ea11a0d246651980170032005448c4ee785d63b9a5ebc0b701e1241e4838ae292ef10c44bb400f801e2f5a746c00f1d1936be0078dae97ef003c5fb475d801e1d7203cc00f00f110f6007843c998f003c6634379801e0de228ec00f0a39024e00780928087003c0214de7801e379a745c00f1d1537160078dc49c5f003c7174081801e02026dcc00f1b711a26007868880ff003c03f4041801e0102041c00f010534360078d0c808b003c0224763801e1d8a5e7c00f179d32560078c94977b003c5de4d71801e35c2704c00f1c1134160078d0499f7003c67d4c8d801e3232626c00f189933960078ce49847003c6114ce7801e339a5c7c00f171d2f460078bd080cf003c0334b8b801e2e2a3b0c00f0ec12e360078b8c9e6b063c0c1839c9e67139c2384f3188e215c2797c6410ffd3cb626c84ba9e5706040b14f298c2a1fb2793c29905013c960c2842883bb06240ee4f2383060592790c323064e0d7c1174f1f8c6e19f25bec46308ba2df278ec0990d3d3c6e2c184fd0b01047e07f811e93a327445ed4f198f2a1a7a78bc47d0a6618bc2be4f158c8e1e02788c5331e213c4e3bb88009e2319042c04f0f8c82200a786c5330c5e1602785c5f11ac13c2629585609e0f14ac2c1419b8ba2145439b41998332066c4014f0581a23bf24e0c1ef03ce0c3a007c00f13813c0e22c8b7e9e0303fc6334eff8bce1f9277ec52d0bce1562382c59b0e093bee424888f042d3bb613e873e9cfb0b3c2054d6384fa10041d049b5841a26d223dc64708f615f2674c1ab0231306622e882c93c3200c280864a892303442958e7d0622229c4578cb510ea1242016c0d11832347a009c52d1a3e19046b1400f9dda003c4f040118fca0e8c774400f8022003c009802d19d134e60908d3906713be623e8dde9def1ec43704ef593621f8a016c36500593bce37f88fe9de31df44284eef87de0cdc0d2880281fb0fbc07e83369ddb004c008800f0dfa247a775c5410ae13ba631888030b820f840a1839a99d333a447f4ee78d4e2db26b7c5a91add3b9640f834510b13b8e21984a49dc30b742144ed78a5a3b5a76fc7b3101d041631c81049dbb040c2c048cd906223341d94edb85ce165276cc65d10253b5e0688e3e9dab207c3e44ed387fe204a768c89f12d53b3e1da83989bf30fac6fc44cb8992132c6b04ecd82f605dc6aa4ecb8f6a0fec764c65110253b1e1d48dce9d8b0fb46fe88009d8709f439c4ebb988e1f84364cc130ac21b242ab40318a6616fa016c02d00623aea760c1bb036a0e7275fc59d18e93af635586ad10493aee172825e9d6b228c46d8d2e9abb14ac0688d5d1ac93ace1fd88129d63227c4be4eaf8a563a966b28b9d1a393a8e0df86809d4314342eb4bd3835e077a3afc59717a51d763af875d00cd3a7612086b1067204044164e9b81d20c8a74cc47f09022dc2746c3d107a6019a663c7ef0fda1b7c0c78cc69d1322ec3d744398a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2cd45a58f0b164d42ce5988637168d42c631b8b42a15b17c45a150ab8912145a722c7e115ea17c457d4d4789be11ba48dc15903160e7a46bce45113e0fb46a341f1831a063c2ed801500321ed44ad81f1215a235c3e4896d188e23044ae891b06460d5c77941f1803200544ad818d031e42b43e4818300c63d440f8907f07f63702465c7410fc107c603087b5031e060c1cf828300c63d441f0896b180625b462385db002a00643d887e11796200c3a087750c5a1cdc25d81f10c0e25420f8c95b00c205a40318019002a00d404580230f660dd40ac85d30bb62e3c3068f51031a063c7ef896107c242ac31d863d215a3b544b5897518d2300c5bd8bcb183e209c4c187e505261e0c5b788cb10560ecc0f882eb134e42be5d98334a15b1ed419f83450646246a855c8031322263c4ca8c69188e24bc40e85f11daa3e643f2867d068a133482050a980ce12c46dc50a785fa1ce43ab8e0920173d6c80550a58596102a851c1b101720462850c06300ca0f727bdc54d1ef50f8e1f183e516dd427e114835706513dde3db85910b1e14447bb507f802e41fa84ec4df09ca1a8a7dfc90f116a3efa84dc54114662f942eb46c78ae203143634a3b8f6236e47048a3aa1333ce458050979ac2155c2968b28a12b019c832859285f70bec44f50938f720c92848c21d1271423e074870485a7051c169508d87523f04845c9890701422643c814ca10f1e34408402f8ade27e4017508581a22b7471f8b02a107308c3fa508185821e8a83fc015003224c283ec51503760b3c00b507b8f4a1e7415181daa0f3223c42448418032005400b802080972104025507780ce11b42b55075988e3742839c5a5204615b2838c04f0b5604f2807c653201d41be1b181d9027541b62958b6c9de31dfc778506b87fe2042834c81d1fb5164e07283228b1b16342c950678bce1712832c3c9078e019a831cda31e96062c2738066a0bf417c2e950618a82341c82fc5d102b212c40334cf38f8216646794e078786381a1a5ca7906962b1a82ec7f10fda1dac746437792da311c1d482ed06ee230282dc7b320b61e343c580171db30ffc76c427b84f6005a82dc7b31dbe20440dd865b07fa005a82cc2210dbd415e1dc83b700cd4156175895e878b0f141e18066a0a712745c3505187862f3a827c777165d41360c08c94a09714fc824c6fd1611411e23e8b6ca08b1e1c3c48014a0871bdc37f8aa09e932d1c2ee8b3c80f701ec7a44f5180f63d427abc07b1ead3d7603d8f5c8c3701ec30d4f4380f63d0a7acc07b1eb13a3603d8e8c97ef01ec5fb475d80f61d7203cc07b00f110f603d843c998f01ec663437980f60de228ec07b0a39024e03d80929bcf01ec6f34e8b80f63a2a6e2c07b1b8938be03d8e2e9b7301ec6dc401780f6005a00ac07b0029006603d80189c6301ec718476380f61d8a5e7c07b179d325603d8c94977b01ec5de4d7180f635c2704c07b1c112f8603d8be09a0b01ec6824cfb80f633ea646c07b1919313603d8c4c99cb01ec6724c2380f6308a673c07b19cd2e3e03d8b8e97a301ec5e8404d80f601325e2c07b1789019e03d8066971701ec5c5476180f61d825c6c07b1719410614988cc9e470e7c1cc81b31e453b462958ed10f9140fe2978531176540f63aa873aa07701ec306860900cd40e6074818703123a6c3dd856c801f03a40075037854a08ca81ac07b1d1a1fbc1538326939b01ec00c89cc9b6301ec33286671b6140c603d90310cd619a400a50338c5a18bc6cc8812a06301ec3358669002e38c44a1502f8f6e139c2748570a05b01ec1148caf0dc2139c7ab502b84822b427adc07b1eb5003e03d8e9b064a003c152818f07b540a62f8828aa04f01ec3b087389f33206c7cc49e980f600644f450258166044a708c1bb1c21408e03d86130c2e019a810c6090bad407e39e873705920a0280ec07b002e005400c88d6a02f1cdc80b873aa0371ec44058736a03301ec3c28db90e76204480bc6c1058e0a0280ac18d06453cee79d8b5a89972644496863712c6206c2f88dfb1e2a1e0c33e8c290fca1f845b784cb052620aa809c3650fa91a0e3dc87b703721a0a808c01f096a0a0a807c07b0962019c30381530ba53fb60d88feca01b0a4c750500b82b20e7a804c7771579401e1a58aaaa00b0764350500385b21e8a78fc3ff07fa083a088c11100fd23de0db80c288c717c431b8b9f0a5626444c78995120a32cc623892f1ac235542be87e10fca3c7c231817709021d3c47b4a6f8f4a1e7c28c874114de19f20b9c50302e540064c78b749fff0f9c179833c9ffb00cc5564ffb8b3a162a7fcc561131e201a1bec37d15593fde26d84bc9feb14ac7f9ceb10fc127f64fe8a909fe317642e8818302c53fbe030862a9fdb02e40b14daf80f600546d74feb8b6a2c742f38b369fd313943154fe783160f7a5dbc52b16da1ebc240847f11762eda7f2c6691fc71e3c4074fe18f2220425c9cb9317493f7e03d8017003200544ac4fdd859a010e03d80429ca31ea47284e3f8a5a38fa5dcc3511771248640d89209fb70c247ed4d5d85d63572312c07b02fe019a310c62100c618925bec02916f93a6601e8e989c7f0bb471f4cfd805233f27edc7f7006508ee01d823a9daf0bb476b4d5d868635726c9c0911b25216640f88589ae714546b94f5f8d823d7a7ecc7bf1d09) (q (ReplayFast.packedGroup 6 0x2e3c3f64c639806318c78991429eeb0c147ba4cbd997a200291bd03b0ae1488e17e816124462eaa91ad2310e3d48ce2a685d30ba205642568066a463176c24c85d0a45f05845d58e650736176481d9131031e136c315509586b242524e6c01513993b0e3c48ec2a263180c8984edb8b3e40126d7c0191b5e3b6a916c4b70f0e1cda770c3f71dc1292e1d78a4aa4570ebc3f24fc38ad63f0c2b852299cca40ea913c2a52075489625980189fdf01947f74dd38d761af40408dd2a447176426d8f5b2443367c1cf82c70505487e7058594a43b1aec35e895ca4371d2c5c35219854a0f7a779cef31285485e35d86bd008126061ad8980a42b153400c815f0bb1484e3c68814a4231f042ca520f85361fba906ca1f1609482e7ad82fd23613fee3e08ffaa4131a54214520795320904565514d8a4645328eed11305fa0a648ee52058f0a2da2901c78b102948061719057055547fe14d873ca3fb415c1ce4bbf87862efa8fdc13906e547e65778b1516662d2456c8b2508fa18dc179906ca3ef168c34e51f58cbe198c00c51f385fa1ef28ded1bd168947c617e83b506b647be1cc82bf084947b61378066a3d7448c58251e9961e2c7c8728b2ca3cf315c57e51618f6a0e62795cf2b22c14796591852b1661478e5658d2d14f9478621482dd0031477e5598211153147767ad8398a3b73c0453c51d98a5634628ebc349152947562a6857f033645e400c51d38f7e371a8e8cad5165e357454351cf872e1cf28e6c73d072e1ef26dac7b90b9e36d26e5c3031b95472e0c580c2871f175c1c7873ca3870c0c8e151578f1a455a8e4c5d10ba613648e3c15900cd47168c68acca38709fc1d050c585fa0ed486251c195fa46fe3a18afea37b17c459051bb82be194c2ea4f7d85fa0ed47128f7ca373194434c51b78f0a42a2506c089141945968789164a36b150472c856ca367150472c909b17ca021c86a5183a3062cca8d8c32706420d840774ec98f7e3b228d7c7e5224a2b728d6c52b15e946ae07f84f4a35317540b1854f0ba1469e28882e699e3419467840b98172010261ac547186946963d9857ea3472bbc57385f115c142ce8598b5c811b023459351a181ce41ca0cdc4b70335345e0c08d16a33f2bd45818afb1e162bda8cec5d30bae19945f2519b87060dfc0cf814e84db0e0c1c082b304d946660a98066a32f2b8c8c188c0a32b464c2e84271802a055c1388066a32719448c091918f0a20528c7cbef136538660c08e18a31b3464564518b903e3f7a8c4c2f316d9461e58c8d19160d3c960c58f24a30b2e8c52c5183965617c458c518197ca45b43328814842b41e410a517f85e62b5a8bec1011d3145ee0598040a2f31cdc164873ca2ef0d141a88a74a2eb2ba45ba8ad2a2e72b4c55d8345062145c65998b251582316c54542718f2209c439c415d82ba01fa8b7c8170ba245b62878be4a2d70a6c1935169a19200ca8b3c3a9070534362c880b31a1909ee360827b0e71458e0a9815d22c6019a8b2cb051a9f2bdc6a78afa9cb3174472c85d6a2c7349403f5161a1aa0c9a8afcb331a322c521becdbf06f939660da90d499d33964577498d82822634674813ca2bb291c23884e50ba1456e4b68c4722b34544581515785ba1e8a8aac01502c5454e6028428a2a32bf41458afea29f0d6c191514d8c9e145a8a5cf45171d452616382c10555449e22484470a9a1cf486c8b69072a17640dd9126a28f2b4c1a28abaa28b09dc39e5143965e18dc5a25119837644628a0ce0b0b1944fe89d8b02a27b2ccc5608ad91c3e2a2a89dcb01103e2bea889c2fd222544e61ca85d8a26f06dc6d74ef995ce2b145498af1155a2b7c5718a77048218dc77c51358ac6122a899caed11822afa88ac54d003a12e488a51318c0e019a897caab20122dd2896cb2315da2d545988abf0a56358435782ed188144ae0c6818f064d447e043911ea2532b8c07f8a76a24f145400c512587522aba840c2cf2101448e581912190362bea88fc08908194476623911b8fca2c0a88cc08703662f942ec51179d1a361288ac5d9030606cc0b151139eb60c9a888c2970f45443e0d9807f0a9e174a87dcbab21f61742886c0150a1a3dce2a78f729b1b0c046c6508d85da4232885c5950b16168470551098e022a92883c4d9088e11ba483cacd120e2a6a882caed157e0bb41c0486d90da26aa73fc6af1cfe3c4a5f8cbf11375440e7898afea203022420250ff9906019a87ec777100d43ee5f28447010543e65ab8ad915822ccc54587771c3e43de6bc8806a1eb2b6c1a28ac299430bb45fa8ca0a1e7201c878c77715fd43be3bb8b56a1db0d74191423184620aaa875cb65160143a633285d121cf15342a78082a1cb11f483650d5816a435220bc7d1082e1a8a871cb5321c31be458b43db80c601941ed50df8d1a1e8a86ec1bb0366341a86dc4010806005a86cc2cf058e1ce286bc1bb0366175286ac17f02c5434e0308284a19342fc5ae90c916bd434655c881b1585433e1768ca0a19b1abc590502ba0562a7a865cae30a562b82864c81f169542b68568b1ea18f0224043840aa17f431c85f8b5aa18f206440e8b48a18b0d6474d4f3ba1323cea861c77716a943063bb8b4ca17f206c5a350bd83b61e8a85dc35f064142e65a886fb154d42de5af8b330c6e2d22858d0b116590af635382bca16b) (ReplayFast.packedGroup 6 0x4dae165824ca4233e4c9084d5180fe020c0408d50a2eb45d45a953698a8218042d1856aa6cf4d54586536588fa14ac9b1c2411a094d8683292b5084d4d7e08b80c2a353118458b427b80c60194258860304f646a2977c01525dd4d761798ac6a6b7206c019498d81d20d842d3898c9a0b34bc07f83471a0a245a75ac2f31d694d6646d88a2997711f465d535795c62b8456f8ae723464d4a9aac701153d4d4e31b8b9ea6a30074089449b89362b82827d04f166940268048ac2a69f2c443bb8b16a69b43045a9534b96421ddc593534987fe005c00a8019268f247c37c8914a68b0a7c1528428a6871ec44075341902a44fc98b91b72632005c00a801912a2207c4e6533fa2624c3a99ec5410c160de299dc76f0c1e1fb299ccb33103e2caa99bcad9103e2b428b9d3171dbe46dc8b9533595de207c5735301a6022052999c5250c0625ba998c341157d4cbe07f834706714cb61fe83ff13993fd62f88ff4984b3094598532b8ee20884371532984561b8a993c50f0979361600f86bb1b094c967688af6a203021c88044b3810e007425981630bb14c8e152818100cd2f765ee814ea6432b2c5558d1d14e94c7e3538aba994332844be53018c024c0298ed1310ba538a63c78e2884f744c480785d084e309ec1388080a63712dc4b85235a46a1f82476c2cf07fe407400c8017108200544ad8961122a0bcc29588ec9e130bcc7844b9b89622e6a98cc3fd07fe3f7a98bc78d07fa205298ac40300fe49de2a79276a6271da464a8159248d406635c922c8dcf1e143a990190dce1e72988c42b084e0b8c1ee530f8ba61a7c8aac1a902fa4552986c22b20763f0a8b9d30d12de1744292852322e54c3689886070c061da41718c5f1aa14c2e3578afea61312a4033530789b617628f1d20723c54c1610783a920394c0e3c2875325a14c066838eeb03664352968c6b921b21ce479386e29ac74b4470481591ac54b4613e878d08023b0c968873aa4b712dc97d925b16f1248e25b8922a04f1d54813503d858e40f42e48932a5ff1e143aa9027101d4bf629b863917654bee704922ca5f306cc8a152f785e6158297ac3fd210d4bce1a789bca5e30bd417b81031d314bbe00b801912293d167a18b8f0eda3d12976d2eb161d48a62e59228a37b46f45ab52eb963e476459652e9960e2c24558852b25594b9e5718adf21963462972c08701121e2c2028814a5c7007400f84511b0935468aa80191aa145ce91284bc8fbf1f7c8df9172a2b3176c8ac52e183ae1a7a96fc363085507c600b81f0a5bb19949644d639ac61ed46e352db92da311c96ccadd25af44943f151438a82174c86a8570a0370b6c6e046e78dce1994076501980c6019480c46e78f0a203c40a87b1203648b43735027a04e450a8eac6bf0972475296acbdb155d36f63db81611b7a3dd2969c4012481483e8d78b02a04f01843c287b1241e409a968c7b11b6a204a91bc061246d4b3e3da8322a59b19846d351b787fe199c40a49798a9a25e280cd1b72032019a965c40321b6006400a8960821b043402050198f6212c480c52c98cce3702963c52b15ed4b1613b92bd170624c2961ce591dd51d863b0861125832e343f852bf893e426a95ec2771ee907f616281fd049913fe74b84fea577058404152b98f5a1562491c97120c117fe02c89230bfd4ade13f8204a56b06140c383229adb35b48ec52b3814e035a17dce6705f62092942c757250941fe946907f126209f47ba52b186060e7a521c1bb148549d693a839aa55f0b1c1cd52ad85da227a955c34315ad341645d833a97c3182c68289330fda32345f0818121363baa61cc5a518714aa624f8eea94b7006452d52a7973e2c52952ce090f1238d2951d05707ee10a2361c6c3060a1ef2950cd87162134d63aa8d34a53f02540488686a53b18141bc529b958e4a6623e8e2aa52b0b8494a529785ca0d5c8328424a52b0d5c1e384249a7b157c2ab80d31a790aae3ac82aaa5272af41d48aeaa523291c775528f9c962112946c6c1245a005c3c4827aa5170d8c944c1d908594a1e35f84b912e1492e0ac91312496061c34f528589623d7a917c9610be2254247bc305245e23dc00a52838d7e12e49168ec32429405680a8066a50305642ec500b85fa402c03342ab877a0b8413b8225055549fe4e6927d82be49ee7329246a4f3151c0b08305245e31541d0866304fa0052717c6c1060638ba93bc305245d49d61fb83f91399418681d9060a4e748dc0334e7b9cf62b9a938c01513d149be7ad82fd24db0e6c1cc815924d925e635f8978a4db09dc0334f8b87623e2a7dcc2991f7115de27e85770876120a935c1a924d305f404c526785d61582918ce5f0e490a2e4a38c47051648c45e452658eee2baa931d26304562e3c11c5263854a1d6c35c82231d1a12c480f5261810e194c227525f9296264a92ec7650c0a1fb2529ca53219d496e0c185d8975f31cc6238fc117b61d045d75259a48e40ec4f8525795620d145644d339a662aca91bc54101d648da92ac3a905da0dfa74ec6b31d39494e3248806a4a32a4c1a48ac4a49f1d244dc524d8752262a925d05f0baa1eec396839ea4930edc14e8398a48f40ec6835245962a2c1c2f88b0ca21b44345d5524388020fec920c4031b8148fe3328bbaa47b2c5423e8b32a47700641c984b30bb148e63c587a2a287))) (q (ReplayFast.packedGroup 6 0x4e8e2d483610fa90c6e3df8ec9101e0b3c18d8404a4d31a7c93485d483ab0f5c0ea83daa7431ae43a986dd0dbe441c3fe41d583aa2bda8b2c3690fa907561be91650f621ecc9ca8be92146075456e8af514f22bcc5638aaf224a03fc1a1849083ab16a43ea8369009e04e40ea81cf192a058c36e801d220e122c2e853958f661ec42e985d92262441c9b1c7690db945961be87cf0f9a0cfc2d48add15ea29e45798ac7155e44949b7467b97a2325414f87a687af2c0c9b183d707b6407c33d8ae715c62bc431b916517d64b9a33dc3db26c60f5c80f8af50cf62cac568852b05e64e8280fc6b90ea61b7436f91070456088c80f467ba3d64e642f891eb0f721ae435d86bd0cf64e543f2895d06c20e8c06d8322a6c70f5c9b191eb15ce468c5718af1235e18dc4c18cb325cd4e865a59165168a257c4c7530b8d721d4c36e86df220e089c10e901e90d311f429588ab1966228418a91d90b061ac435980cb034a21a21ebc3d719131efc6448daa87af2b741ed83d7224a0df43df8cc317861e343c58e910f9e10141b481b31b0a1edc294854f0a9a3aa403f89390442076c3d387410ece113c2ed87e713064c2c450539fa20e4e6e8bc8f270e794e662f88af7158e2c142958f7f19994e5653c8af70a562bfc5638b050d5e18dc69b467b92fa19ec60182f322ca2b6a9b1cbdd07b519ee4c1897d18064594046867b16b12f7657a8afb23d617c49b18bdd0d721d4c3d486dd08aa340a9b1d1eb0be24c2c5ee4d039a0646ba869c18903790f5e74887bf07b61f3c5e1878b0f1a330c20281ad03662bd41eb831b9d221efc3e78bc30f161e346618d5704960c6c3db87bb0a9e153403f822317a2434c102431b836644642e985d909b612f435d87bd06361b821ebc3d7224a0dac6c287b70a9e15345eb807f043a2f4436f86e103221d0422a85db0fce261c60f85290aad36162e985d909b612f49bb8d8487b70f6c991cb510df22c52319c5a9174d0f6e31983db067e4c8c8f3835b06ca0d9c606837d19ba2ba45698b2d15762a1458780ff075212429a4ca930e0e2b7a81bd03716114c8e58f8af506ca33721edc3db19ef2ba437c8ade93d31f542d4804d0cf22f2466e8cf687b727a41ed50378e0e2a6a75ac2e504ba097c0fb9037046610b41538dea93d318cc3ea85a9009a2f244f486791d6a33de58f8cf715a62a145878b53154214ac1f392e988fa4d8a75ac6330faa16a40268cdd17930b9412e825f03ee093416682cb0f4a1a5c21549e98f7e3b2491f9317269123b60468b17166a2a3456d847d1d690f6e57e863315ea1f542d4859d0d4e23b43e787b30f6a0f6c2e985db158e0bcc57b8af30a564e62476c7d50b5216741be8aaf11da2b1c4c0c34314f123b689286a714f2034418888a70df24ba2319c6330f7e2f0c748923f0f1a1f3c19f8d4113020d6c1b2931907fe3c7c47680150032407400b88a713d226f448a4981960618cc3df87cf13020d7c9ce498195f618cc74887bf247e2f0c3c68d410eea330c15e8981179135063df85471b5e06cc0db92110bb12f2657a85f1179126064c1837d080a260445081b3093214a42ec4bc995ba2bf457f91251a8126064c189851142252c4c0852b165a2f245974981963e2f2459046338c662bec4c0936d27290f6e0778323064a0f6c9915397854a019a9cac633272945968f59164a70f17c457a463393024b3c9c3863326a74d4c5a153818e821e729a9c6f9161918ce608863298e31dd44b1463393024b3c3e787b30ba631c431952d586862eda638d35318e118ce0a1863318e32d445af86a723f118ce1be8633272631c45a9808d19434e6c58b4c71903631c49ab83e719422302638cab525aa2aea319cae1164e2c645598c71103618dc0df8632a6a7491437c90ac98e32c945708b2716324e041d4881b0c6e0b943f28a6f085625f43ba83e118e14b3e5f3835b0f661f043ea85d30ba216b486a90650962137426b84a90f3a1e9c161879281df02d40bf80eea117206c0a187c106b64e4c17983e721aa0e8c84587e4a1ab4b3c09790d50366109a5d8c2e90f5a2ec41914bdd955e0bb45ee8b02a5ab4d4c5584bdda35e260c96388a0930326042ed93970b662b7457d833f273a0d7c57e86a715ea2c148f58b03143e0df48d79125130625f445588a118062fd42988f131bf220041bf8381155e4b543c18c7b16c22f729ceccdd15f94e5e3e787c1272d4e6e353939988c241729cbcafb272b2b748f58af516062c1450f8af7190e2bf44df8a4508c54d5e9ab8ae8a7272b6c5648acd26a62b4a4c0c98106b64e1e1b29386930326041729391a71a4e44315538d89d24e324c0c7cf0f824e4c15e898106fa33745a990b123d126063e787b50f664e4c9be862b09d2136c27085d90f3a1e9c1618793010e43540b1801b13014e4e4d182e506ca4e3c9c8c18f031210b29c7ce090c564e3627087a6a70f4e1c9c5cb4327132a7c3838b0ca70f42e49c38cdd15d14e1e019938590364e0e7348b52a7032c94570935b164d4dfe40d9366a6fb0f240c692cea6f742dc8af537995fa2bdc5638af5152a29e4108852b06820b5205fc0bf26ef00742a793270bb14dd60c08187089e1754281869ea6e7147499d8e8ca0bb31042ab4cad995a2e3c82e537186820d3453a536f81fe12429b6c7c10a8e174c2e88f932215) (q (ReplayFast.packedGroup 6 0x237443e8207263a132472884650b0621a428d819d07c6433a891c04b16462bb485791231662339c9b7537581a617cc2ac536f968e0bb42958b5b21920ea42f89317113e4174480897d114e115456b8d1f0fce2a243a0936f17b6081c36886e5169d4dbe19f8341154a0b9471089cd265a4d2e0e6842aa2472d1c598852b1d62339c5ad50af80962c02277c81b09dd211e3bf88469a9f448c6a750698cf241a2833c52d20cd418e03d90629fcb1f0c7f24cff97e633fc6114ba3866e040c08090ae89df2e8c2774f4197463d02265cc510995211e40d884688c7206c2314a6f903629ba986c541261923de0b088f69ca300f47284ced9bc633b286ac35921a9492e030924a984f206c61348a5890222928f7c3f723dd488617e9220a06b019481a4e5385fa394a92dc66524b547c61fb91f0a403019490051dd80ca47728d9c5692365443e0dd910ea2171f048854f9590363e5204dc2ed01354a9603092a4a2cf0bb48b35115a22a3dea831c2a920c53dde3d88f76a04315048104dc58d823712995c6bd26554c9618490eaa02302248084ee3898a3b8a68bc38d1a2d3cb62238f2c80f70aa403d4eb185da17c475888c0a63b14ac68e867d0d0e18e40e25305832a053a967c6371b0d40663a99018a58f028c13652639d6246ba88bc0d11a2141ee9928b009def1b749cf86de9aa71ae43ad92630dbd02fe15e85608097012c05f89330a3b181477b40bf8096339c65680bf0c0a354c3f68b6326ea32321bcc51d0eca36143f686bb171e0a9415086e51a8e1e9a05fc04b017e3bdc67387ed06f21fc4646876b0f6615340c087cf0baa113c1b493270112140c83d4ef78c1e18445c78c8d0fde0a841ed40bf8096339c65680bf0f82151c3e7837906d6183c3088b8f05c232341edc7a71c4203b205fc04b195a0df405f8ce715ba48341ed8d850f62445a1edcce7195a4b3c2ed8611171e32343f782a1054a3bdc3cf8e210f260b3412b833f15ea4b1c1ed52cf86f21ecc88bc5ad0f993bde9bc8aae817f012c6738cad0f7e2f0c74882cf080a06cc05f87b71b0a479a1edcac7057a3bdc57b83db14f13bde55a8f6b14e5361699d8765198d0f6e7448e1e817f48fc97f83790bb236143078611017e12f4646801f08a2445c3f7404b80961f04616804b0f821f3477b83db009635041b2835b0aea33d667a924d954e45963808b1499eb459403e881b26aa33d28b8cb1d10362c9a8b2c0331eb32b7c27fc70115250f6e1ed84ff1dee0d846f644ff87b60f5c02585b31a822c0c8f584fe9a831f046d38e91247e1e346a044ff89fe2bd277bcc11009537b602693a71a872bcc62dc701152913fe57d8b050be246bc4c1898512fa261c482894b180624bc628825112ca2bfc31e86af0eee2abc56e8c0310024ab41f48a45140e14bc5b788eb057207561348d2a80970f6c0ea804b06b613fc3198be70f621ecc3da8c5b20ca180c2e891071917137436e4c5b86420c8c11580ef26392e4e5838a538e022a62520c5371a85280e1118f588bff1bc419e44ff87b60754025835b1bc62f9c96787b126fa325431584e50db90e9e4608c8b1a3d012e0ea83db0b660df427f86790c66012c57789e314d22c945998ac115b22a2c1a180ff14a62d7c67484f5172622d41d283a71826347c8b884cf0bfd23b69268b26809718cc1be916507ae012c58c8ae3159a2ad459a8a7f07ce0ea406883430622229c5bd8bf5120e433c61581432729012e8b2863306fa23b462d8a4115c2280c8658aad158a2bac53b895f01a20d0c07f8871116a243c09080fd1bda3eb42c18f1b10a2090423e804a98b718cc8b288ed249a14ac1be8c5b15562af4539895f01fe243c2c1847d1561316e295863307524c1453a8ad501a21abc3d7889f107a24044e4831518b62a4410384551dee30aa982c3a90a5618cc1f38b93150e1abc3d788c9219e050c53d939518561c045384b9381a20d0c5c9524d86fa271c5268a0f15662b2c24d8b21269629f41d48e1f068622d46ba8c731186257c4c88dc917b6495429a880703d2099c323864916e123b64768af0a2cb18cc1be87bf1d923b4c98b87cf247e005c00a930500320cfc78f895b108224644b0936f123d13fe27f81d507b6294c5af83d716ae1abc8fc4a538f7e3a4491f93189317262c59344ff87b60f5c27f498b963a2acc565849b14fa206c6668d791c3d13fe0ea837d22ca13fc5738ae321962bc4575881b0c6e271227fc1d506fa459427f918316562b3455a8b35209e206c92644ff87b607541be916509fe14ac4c58a5306ce1f3c3d887b326ca0b949bf8032a6cb4e442e885d3220e251436e8ea9192a1e9470c82cf0f25294e5298033103643445688b4515060f9c4af904d916a387a529cc2b05ca0d943d887b3272217442e98945180a2f94216904d0db9262e5a58ac316b217c41d486af20ba227c22a890112fa34743f38a8d0e820d9c36e87b10f9d13fe58e8b2715662b2c24d934b219a258c40d86370752263c4c584ff1186176c2948a52a2cb1efc74893170f9e48fc1ff833f06ce4c1400c8f1f1082005c00a8919245e00b44b041d583aa2c0a1ebd30b27410c6e2d4916483ab0f5c1ed81d506364e8c56e8a1f809a4e9c5828a1f15ea2bdc5638a7915e64d9454a53a784520d7c9d2cf5904b7097c12d82db049923b65ac86af11d9) (ReplayFast.packedGroup 6 0x28ac2bc8b3516562ccc8c18acd10364e7c3f245798af230968fc8b5e94572f9c64a87b10dba441c27291a48af30b94025862d0af24d9c40d90e28af314ac2bc9367009e17c409b87e5018a344a2bcc52b0af22b4469b8a828af314ac2f887e5130625f44c389051966300c4978d5518ce3974340811d14550cf650d8cad0096309433a8b2522e22c9c025862d0936200c4c88cb3230e2c94025862d22e22c9c24d8803132224f46ba8acb05e62c646c08b1f203237845909207184215e419e4d819bc2322637d8a98984b0d6c0dd81af08560b945c94bb18e022c1a50dc04b0cce199431691971b024df4420895b26f214ac17990469333012c5568ce7158226648688de100652666332866726fa083a1d3cadd074e02a44cc8aaf195a2bd43538afd23d61a9457d93991605266602586650cce1abc87286a515fe26646e043a795ba02a41d38af4809332cc02448ed9826311c2b08d0b17610e9e02588ed184a18b457b852b23d62c1450d83a7132130966568aae91db3224557467f8e821e7a1d3d35d114102a6054882316462bb41d386530c9e2734476867f0d4e1abc5a78b5513170b743a987890f3d19fe598862d0a563a5c48791d916250e9e4118aed16622c8c2d9867f0d4e1abc5aa88ed13162d7467386af16aa1a9c5a78b47144a29944ef8b5b217e1d4c1d3498b8dce2d3a33fc823168e2bb45918b310a5602a4476867f16ba339c5a38b5b217e3ac233fcce71b620ab41768b310a5628943168b5b075217c461288a316da24b44c18c1f11b612043f393751a3e319c3a08ad722ae040c28c8d930cfd23b64118b0090af40f4843482381520c244c5882310ae1a9c357931c90af194431688571ca21eac18486a70d5e23b41848633215e0f5c8e850af809a0c245a88b2d161e2a141d491d9121e31cc4e48eb5154131165a9875b16b1215e18486a70d5e42bc57e4823815218b442b80a90c5a31146738822a2e74dfc3e6504f86d61f52622c2ed0152262c328862d0612208c47691730ca218b4184882311da18cc1d482ed06124eb49d78b3514fe2cb41eb8acd209e0f9c6228096a75f14ac4518b6d11b611f46338a7b01fe2b229d6c04d06121b1475a8cdc91db2c9458c93ad163e0f5c31988eca75b18cc362804d17263ad61b28eb520254dfe7ec87d497bb0b6c3cf498b8152262c18486a70d5e2f7498ecae907ae2baa5eec6a70d5e4c745ee8ce70c5a0c249bf8de107ae00cc5ab93ab96b2206c5a2537f96a22d4c8568b4325da0ea440d8ddd0fc947465ab83a923a137861b282e51c4619d40dd8de097bb2f7456e534b9e4e1ce25eed31d0d4e2f741bc8afca15f0f5c57f4bdd86122bf45ee8b029ca3339404982bc9a07199c332937d215d23be3d483090be246bc68188ef130600ac4828cb31ca215f298ec6670cca1efc35786a7215e4b563c69087058202763d2809d0f3d43963538afca15f005400c8017124a1b9c48a49998f7e4c74843498b8152262c4cc4fe187fa3f824c5c62d1316215e86592e710ae243a6c0c6650cce4df480e498b8612339c31682ed13164b549a58d8105da439429582ed215e2db423e8b1710362c329a5d2d50c5a1994333937d108214ac5b6847d26f14b561b38ce7164a465c8b8803305ca388c33a81bb2695465e332866726fa4dba4c5c30919ce18b49bf92d51315360659a8b2b1666460c40d919711de00cc4be851905ca300c6c087a4a753347c54652d5a5aa2cd45958b33159a206c8cb939f9076284296ad2d515062d2456883a91ab94b56176939f13c629a45148b5f151633a496a8ad8a73f14ac1768eb10ac2206c4878e5c93172c644c58b24a6ff18b4332866726fa210448c936f12b635741d48ce71fbd4df63df92f4a6df005400c936ea6f3005400c8017123d4dbe00b89609333266456e482385da208a999c6b9263b1d4c86c52d195921be45694999933202a28b9cb3321cb439458a512d85421e8a857c2ed0a563ac45cc8b6c93330bb4316882395ea2bdc2958561121e4764579447f8a6a11fc5b640a9809602a435386af16aa2d3c18483d688cb013412f40a9a15e119402592d1169e33fc0258b5b00964b445a7830907ae1194857804b16462bb41768b310a56158448788a1132225243d788c9113e229c4be890125a22d3c5128a6513be2d544118b5d0eee26648968efb1512076434f8b132666148c23e91d908f6160c3fd8649219e49540a180a904d2099c2ea8855097a10bc4164efb87520bb40688d1f13920c543ec85f90bf61c8414482691df544b623290af00962c8c59883090bb6181c8988d1f192a0b8c5448e210f3e07643c9912d059e115421482a50dc926661d487e31f163c4c78a874b0e9239c2411c465215e012c5918aed05da2cc4295888b127e227c453897d12020ea49688b4f0cf228944ef83090fee2b5c04b8a89263a176c589912d22e61f9423e84590eea208c37a89a713320914414531d83b21a7c58991730a121e64996842b0e020d8c55252d180962372891c94b1115237637c8b1290d31d4c3c288150e6e441c968446580962c8c5768b31224642bc67386a7169e1abc5aa90190ea62d1c5128a6513be16cc5ad83a721921e149a043a78be20ea435986b10d4e0bb429587e5074e260c4be8987120a32cc5fa892f1e164dd44d38455104a20b441486e51102)))) (q (q (ReplayFast.packedGroup 6 0x14ac633890f11da4a9c5a8431da3d61ffa085c7c7067a012417e80df0f62472c0b0835f0fa61edc08585ac81bf012465681330f8e0cf417e911d071e25e400e854f02c240548a48087021623dc06f8f5d063a4af46cf81db271e443a7aec2fd223a4054043854f02c2042c47b80c51eba0c8425883a31ee746b47b94cb78a5632da1c7c7c7067a012488e82fd195a0d7c15589790a9e058480a8087021628bc47b90bb1eba03141d1875709620e3c8d6c5db15ea446e8f58d55120a260c88d501582c2102c00a910d073601ec9164a2f82c2153c17e8087021623dc18f8f751c22405247bc1610a9e030c51788f68217036c08580c292f31f1c19e8049223a0bf48e5895d0f6646b44bc511d8f1209f485349798972012465687c7067a0bf48e880870afe48542ed862d1c220e8c7ad84e512f211cc8f5857d223a243a8e8c01908164bec031926ea3973604082808100fe370218ec16105fa3d6c18e84b1018628bc2ec51499f7208bc1528f74a07b12c47ad501582c2153c17e905f24ee17641c384b1202904ce3e3833d184a04ca689c6672629340e35c82fd04464ada099c7c7067a01249b982fd1a2604cc81e8d030f6e1aec35e921d02c2472c732876904563fbc1de910f229244328e5c2fd244605845179221063a030a681c2fd233e340c00f822317a2018c89583bf02b2402c6cf82790816021c25e90d69a07467c6819196a33f01841158bd0a32f3d6c0338159244140f609980491a261f1c19e8a03207a340c3d885ad0fa540f617e8f5b1eba0c8c11580ef2441340e3b38d028ddb08a403e41338f8e0cf402486ed0ece0d8450182fd1a061ec43e981331a853f16476898e9d331c04579413384524e9c0998fc49a071b7426c8d029a271f1c19e804926e60bf435c9019074e1d4c76186df044608ac689926f1eb6019c893840b1c2201fc2a780df11ed344e2588d0388d213947b9895c8ddb0d8402f40e586be40b202fc2fd1eb63d74191822b01ca019a024caf700921f1c19e903d0eea0de4376805f16961efc8e98bc3247e199c52d405f8eea1ddc02f8b450ea6406436f8ec30e6e1ce452d829902be340c854854f060a344c70881b923951bb63e3833d009240f41bc8af516062abc6128a45137e1dd42958b05219618dc3c1877715fe1ae43a99019074e3b0c39b8739199e370422a890f0326340c785857d013e24043768e9905de227a81ec0490f8e0cf481e899115f60de45818963184a2c128becdc10cce204a8a5ce650505432e1bc91eaa07b2bd42958049120a2abc1bc919f08aa0e9c57f86af207a2b1a857cb110e022a8a84ac7bf23a648fc107908b8cce411e2018812a07b0bac4504d538f7e474c91f8d5326de199c748501f8be6070c3404f85a2961fb274fc40302be470c0428667262a3a0625c92149cbb12e439f4d5388024b2a024c7c7067a3d145578b0315ee354c8f58b0515ea2bf43e3833d06ea012457d4105896e1e1c6c08bcd010501262f88e5d137e29142318c87020a068c024892c9cbb14ac45289bf140e29142318c8712c60aec6d983f09ca3200c3ff83e10eea38ba6d9c6370a561ba47734d818d7e3e126a9c7c7067a30963df91d3247e4b246124d2d896e4a0497d4d13810a057c2e985d909b625fc7f7862b073e063447b8d03097a007c1414d03897209fc03f4c25a3a6490474845798096194c327835b0ca21f5480f868f0d1a15e416e842b059e1e922bcc793081a15e2515c10322f9287e6d98b2c93d30d6c025865113d10f5e50f899915662ad4025862d0c660f5c1be8abd0d5e4eba50fc04b133218b498f8ab3156a14ac3198a731a6e2aaa4cccadd155e479c02586512746287a19ec0a9067a2c8c5988abf168e14ac4cc8a2b16ba42cc6128d030d4a1a9c3578b4f16aa354c5ad85f1199e3dfc4878e9e9a070cf45158b5d16622bb44cc8c2521662c8c2958ad719db0bcc7404c2599ce4322515c999067a02a455f8b3115da28ac61286af0dce2d52667c5f11826311c6678f0a984b2b5c5918b4715da28ac6728b5b0be214ac179889f20ba240422a8559018a2bb4591852b05e6158445a8a1b0f621ed437086dd045208ac3b38aa520ca4254120832315120cfc6964a2b95ae339c1798b4f0d4e2c8c2958b4716b617c482e84611625286e50d923f1b624cb48434a1b902648fc9964999867a2c0243bc22927490e9e35c8876867b0e9c0548999067a394435386af14362d4480f8b56943702a41d3833d1332286c3538e510f5228ac5718ae723462bc46128ae8945702a41d3833d133228ac50d86af0d4e0d6c72887a90d4a012c31685b31a06344c59a8b2b23062b346768f7f1421344e689901f2755344e80f8ad516222d645a283e71975340e5968ad316a62d0c1f3881b19762c3a515c6a7219a407c58f4a1b8d5e1a9c681804a867b266450d8cad067a2b8c8658ae715de468c5788a2b184b206c5708be70f623dfc967901f15d528ae9ab8af0867b32b450d833d184915e61ad8be70f3a1ed43b3936119290cf62bc804b143619d428a850706b60cf45f387d51c461e743da82e30ece42542d6433d867a15e40258a1b0cea143428a850706b62f9c6f087d51c461e743d987b505c616b484a936709d217c42eb8cdd21162d4a2bcc33d143632b41ad804b0c5a06ec0dc81af084e10ac1d183c920ca) (q (ReplayFast.packedGroup 6 0xde4183451d8a8e1472183c049060e12c43ab8c112506011228dc51b00910c1e0248547060e4db26f0cce70381374e0248c150381370e5608ad905d62b0456c8a8b18ab0d0c6bf4b638092151c3e08dbd1fde49dc4998113242216542ec804502b21134222862b09d21b72499c087010a057c03f92150506136c8fe451da4f205841fc83f718aa36ba183c62b02b2176490884b90081070602481c1060e4e746448dec860f07040248d2d06be013443b91e6838301240e0804b0cbe18b43e08dd3126614742a387f10fda2d8c64681810bae12f400e801f08a20c1c6e14dd3a3d62c145818afb1446263c6239387235d24ce02481c10096198c32f8933171e17249528dc098e320ec6384dcd85fa46c40ac8db49b7b1af47e44db5a55e0e7a6d9c6bf097247d43c48eec9af71e9c3ce82c303b51136228844d182107060e08d429aa71d0c55e4c718fca1f8c8de8743215930462a3910b0bb107060e091e690872bfc8148afc891b1be457e43798606210a0e0cb05009234b41bc804d274e146c865848d182226444c78995120a22ac623892f18e218b449e890503822bea638c33f06f24db42ed8af5158e2c0c53c8aaf0fc20bac06887411afe157c10384550dc91d862a387609823012428d8c708ec3162c2c78f930ec1146e3e085470d720e9c3a991071d8647342ec85d723ea122a246cc110091070624690f10381123657a85f1160507068c286810cfa2bd44df8ac715e629e457f8aaf0a3634740e086af01a240fc2af848d0de931c686589650c5a0de486580490f82151c9b68fef12fe440c1f092771ba631c43de859524220c0c02285d9088a05646a3cc950db934b61b488d299130d844694c8189ea2b72638ce0b242e044c3de8085036e3732620c2830739309e2ec8ff70ba528be0688d388ec3382c2ec46e98a8e162c7c985d085570aa41ef408b8ec23e12024c7c7067a022c155808b0092287a06fc7b30f9d012604580490f8e0cf467286e919360ed41ad822304562f9c8f887b101be48848cb81610ece00844bcc4690db9037e115822320320e9c3a9884101be28bc03f46e981160124374897917032a6c4d8c701161125866bd880091ef26c43f2457798823472231c5771841022e02487c7067a23dc23182fd19360ed404583fb071e3ee41cc49519d46109a045c0490f8e0cf404588531725022e47b935308c601241ad87c7067a0bf41da8323018a47c464d88f719ce022c498839907c24c8c2f88d551202300c4a886f9162e256640d8c2692a34d344b18b5292632e047dc408b86b60bf41da8323018a326c673810b264617c40458d551f7208bc48083990eb24b1460183e11036321a231c04919ce23dc3e3833d08c61efc1fd8d5326fa48fc409908b1fbe18b49778a5b0be21e0e5cf937888c7012467388f70f8e0cf449893532646118c87085f10c6e1e0a231cabb0be2275c50e8ad316a6118c175863710360b9427b8c7114dd24c6429880599122c7a3c1cb9f0be24e4c5588b171492270c49844638be214ac4eb8a1d14ba2aec5698b5315420bac31b881b0682229427b896318161e0c42a92ed23d2245c45d8e9c8117339c17283651bc21f3c9c88bab1ef61ec43d987b51a5a417c2e980650eb20edc0af926d251a1e7c761907f25de0f8404580230eea18dc40d8463100924c62318db312c523de02487c7067a339447b8c9b076a0d6c111822b17ce378c3d891f1126248848cb81610ece340436e879d08d2020c3c949318456088c80c83a70ea6115406f8d470f3a1dd44ac893112a2258c4c889051e162584517936e92a325445178a5a926324c4517907e92b325645178fde984f17c431b8803190235524f7c4b721ce175a47bc04919ca1f1c19e88f70f7e0fec6a9937d212a378c91f881321160d9c316895b1fbe296c48c85f11d5d23de0248ce50dd225e447b8b1d15662c845928a99164e2b2c8b8920705d64b3c1a08637132227146ba893d13de308247bc8f726cd30663808b0c91ef23dc60c881b00f9306660c87b10f9e1f341b385ac983317c42958ccf1efe243c60c863700f9306668c92a1162d25e60248ce505ca0d946158de10f621ecc9b248f78a562b045ab8ad905d61abc45188db26f51ba635c90190ea64e8417286839d521e9a155c7bf23a648fc84588408093012457b4133920a22842ab82f705ea306206fc469224e49ba024caf50f8e0cf461282ab0266012465680df23d62c0c57d8afd0be246fc3f0897d180639a49678afe855701241c782ab15e90e3e3df8d568557012465680df06be04cc57d91eb0a560af41558b030be223b44c7838e855747ac155438f960a309c374896285570aac8df8b02855714ac15e8b4316a62d449a685f11f8a258a06fc7c7067a01240858c2501bd042e17e86c104fe44748538787002e057c1cf92851eb5037e02487c7067a0bf406f87b123960aac50687c7067a012417e8cad01be1ec408591cb071e41141558161081600548868e650736141c03d90bc871f0aac17e8e1103761a0c1d18db5018a3dca155c1610f6e36f481e85d88217037c3db87b100921f1c19e82fd0556472c0b0810b141a09f42ec84b12015042e3e3833d00920bf40998cad01be1ec48f591cb02c20d7c085840b221a49dc1cd85db0c5a0e8c57a838f2126031488d438f8f6e1a9418f80c301ee) (ReplayFast.packedGroup 6 0x33e45e287bf0a82344c68b838f22fa2036202880d036617649718c269a2f2f146a14d138f7e2f0c4088667080933e667c87bf25a933e62a0860126d219446dd4c418a8246747754bc598821efc91f937d18562f12620c66707fe3a420ffc1ff15e912ce2ec85d1030612ca227c15f0806199c04280871a2630442a682fd0ba6113c7f78c4099eb4ad40ef4c9b810a01fc1828c10992f366c3ff4c8b9f720e7a638c90f0af930468a583a097932cd45618adb1c3e2a324f4cb2727522cd24ccc2770eb21ce24bfc16113322eaa227c97f089e22de03188b693334c1c67c49198e3e497c40048a98112021c2a692250ba1208e55d82eb15a5012e02488230ca2012c3df8eb31d9248fc96948238092303404c47738d5e1c822bcc4ad09d5146e6da8f75060602021ebc6bb0d7a02020ffcaf723b62b1a078c6bb0d7a020a06fc305192d026602487c70132208c4cc83d70af227a467b40998092026406f82fd19360ed41ad832301e218cc02680ef073e2f247dc40f1876a326c5f38633044608ac3d980ef226248842eb9107074d037e04c804901e20fe41fb851b009218cc0268bc903fe148c32784490a1e037c7108769192a44c40eb8f1883ff07fc9b744498a46193c3d282e3083244c434f41ff923221049bc820f12b649c407f80d10686011c17582411a7103c6024809903fe146c16e804901e2323c164905725460e640eb87b5192a37ac3e641ff809207fc04c84490a3703d44d14449809218cc0268bc927421e4c291864f0a1e037c6478e2120ae10866ed8c9481bf0b8c898869f0ba2108406f41ff8132012407880f50c3618cc22492770a3604546c581ff0a461e943ce82e322621dcc91984a91151146e22486c303fe148c28d879c8893193c32981fe81eb3ad418d804c81e30124319804d17924e84078852520ae11243cf80f505c625a47d4822c8893149482b8769192a1e6c89881d702b23c940c840f58dca112436f40f18f4a1e741718767192a44c482b81d702b2064434f86a3084e4984078902517ae193c07a4bc986ca2f248094be9900620ec3f149158f6a1ec413e8d70915312248a6451ba496382204cc09923cd0b1e153823284f31ecc7a885d28133012404c864f0ca6146c48a8dc104f222a473e82c1058e323c3cf8769201522a65f4815901de32548ee80670a4a22a46474be985fa367c1d08f5b057e323a13cc65306d6413c3e7868d04f239f416087a4922b146c02480990ca6193c2d493a30f9a4e843d887b3178a09e473e82c10f4a323c3cf868b192a05642eb9107097a007c75542798f6a1ec430d827902b22f4490c8d3084f31ed43d987b11cd60e8430382790bae441c755451b80920264329864f063601349d38dc105b6323c638860702b2146c1d18db50f6a0c143e680f10d1e064228dc04901320c6c02693a70c5a0c6c57a8ac715ee29e46ae8aae8133012430d851b18220224291840b24ee322c5f480990c06181c8988c95122a38841b58297054245843e74c8b8a460c6c04c8607226232541708e2081331a7c93580990ba6061c6f74c118092146c6088c8b17d233d46e08d170c06181c8988cf91229345e5d58d171b9a088c1158d409b672eac13c826f1a8348cc0404d179eb60efc2928f1c99eb2fa430d836b1b82413c3e787b10f661ed49ca8159192a2f4436e921912d2441c1cc85d10d2642025f4c04f0c3616a49d187cd0f621ecc3da939502b2428c5f48c9517a204e436e921912d2441c1cc85d11cfa102c16086950f49322e0248c11063601346e082db191e31c43038159089d31c616d8c9500ce2f741138fdd04b130461d38753220e4a0c245846f0a4a1a642d492688a37012430d8087010a057c9ca87cd1822146c3c986070d2632543ce4c11874e162436191070916435a224c44908dd2f169bc8b638e0249c2499c701154d0f5e1eb8aac8ebb1ae413b875d0e79247e9b186dd09ba019a04bc2eb012d2456115920a91ff44c482f46c38b12057c93b91c300fd162604280871d01147611583268a37057c8dd85d324c2441c3db8c8a83830da43e94049809201143308d40808b01240e087c11856339c022857517ce33d43e6448585ba0272183c0d1062907fe9bc92710e0e4bba022c0490382374c6f08307008a18b46ea86630a8e1f0428d86c30cbe42e49c5938503fe12148fa82dd013a0fdc3ba82c90a3a0e8c8a9839c83ff0c0c00b87bd07ee0b7413c81ff05a20e643ba83a30a3b438c63887fe8a3701240e08dd3008a3754331865f0f82151c6de8be70f9e1f342c480f5090a47d435d83f705ba3aac75487a508d20b249518c0523f903d61828161002a030c6da818b01e9121648f870111fd11364ed8a2114c22e1a089c9d7143a29745c3404583823784024936d1fde0c1c3e085471baa0114361844d003e0c0c3de8203090a0fe41fb81131b5e48442ca85050bb22f140ac862b09d21e72242c3990742415c03d910b09c20b9c289879c889b37543e08547008211343de848507f20fdc91d44858a8e1f04020893303ba044c90885950bb2121468b91e0808b01246ea936d0f82151c3e78b63082a0fe41fb938d1b5e18ac4a29280808301140208594860f37846e981c10092151c28d83071b6624543e083790a392456331865f24f20fdc00a451d91fe247c3838914860f01243e085470a3a))) (q (q (ReplayFast.packedGroup 6 0x19c0268eeb0dba093424f8def1d4e089412c4373978a0924007933d227e257458983730ec22f824aec249001e25744f88be18492003c99e8bc5227e4c5c2a085d11ea2174a4f8cbc50492003c99e913f0c1a40ec3048d5092bb4cf45e2913f262e0fec40a88130f161ed493e8eb4801f1504124800f0c0217446178bc512ba27c45898a1b262e0dcc632878b22da202c380930f1dd62f845528525252a18924f8c00f12ba150412486010ba230bc98b89f1078f31943c5916d22aa4c3c8a185250f32054c1ff806708520f1c5f04c658a8218042e89301102a11245f249f187f6057c0ac91931b9925765e28b010a82092400786010ba2257402085250a462f9425e923708a23d74033495d92ba1504124800f0c02174461780410a462f94980878d22aa1a742d289f092bb092400782d9985e057c2a086010ba201042928523097a48942009212808330bc30091b90d3e1694935400f978a003c02087c314360b62020cbc5001e2c4c12482d914361ed41b9804112ba40ec30482e307b60a9c678910892bb15042e885d31f8646cc26c856d1bd616c2020c00f178a0b645898abf00821d86306903b0c120b8c1ed8c950df22d3a020cbc5001e092402082d906e62bb498b8b5b0a8217442e98c65028646048b68be507c2140c9c0908c86e72f1450d87b5262e0fec40a878b24fd0b665e2800f16010106124933c801f09242a0895d0f863d1c124804105b23bcc81d860b0c12003c581404185b2182481d82491b36257477982fd1f8e0b643048f5b0f8640ec1248bc500823dbc84787610aca444c191822506e53d1e98b881312ff48fc1ff8dae808315049898dbd12fe010435d846b26c5257616c860912ba40ec3068d5185c60f6c64a8dee92bb3bcc124895d05b2182c304903b1e8e003e6a8898318d2003a7b6c2e1044a097a007c7c9067e378400787b91ebb467c6f74d518c1240ec30685db0a8245443f2919f04561af435d83a31b1a35427a3c2d90c162c0a6acc5191ab13bce16c860b0c1240ec30685db1b660b8c6f683db0e8232543f0898318d2374a6d9c6fd15e5257616c8609207609244ae8d9b87f60b8c40a88130f161ed407692490f4d257616c8609207618345e28db30ac615a44ae82fd1eb647746cd91130646100c851822503be013c8fd495d85b236cc30586092076176c12485410fbe4c4c2358ec912ba25fe0b0897f26ee176428187a1052e0a847ba4db3978a0b643058609207618342ed82491b663d6c7799313261a1b92779d15b0f92378419f8f469d03013412c4db3978a09243ef931326c61b9435d9219044e0a647ba86bd1de51f7e5b2915b0f910b6612485410ba2174c7c98db3178a0b642a082490ba6174474087df1ea3428c63291b317ca46044a2856d082a0b9420c85b11e57013c09b4c658a8209242e98bc51f864be45f0cbe10a82174c40a878b22aa450c775856b02a6127c09a93108fbf3a045e282d90a8209242e985d10fbe46cc523916d17ca136404385030ada16c46328f510f621ed48cf835d00ce076c0ab87a10db63caa632ce810fbe150412485d1148e2f945f08c651ea344048b74c658f622d943e4896d1606319472cc6fd156131965b28c73188e2b7496b8c6517b51f7e5e28be10a823f0c7408e591dd603145818b6506fa1f244b68c4718e645443ef92d89d03150412485d30ba205640af8f511d020fec6e6c815102637343d8891e9ea3150452390fb23923254764c6bd20b13a062a082490ba20b642e9815f02b22eac740891f01e23702740c5410492174416c85d302be05646e68dc10952140c03389a305c21e926f7c6f70dfa2c3a6e6c78b1d010b6612493170a8209242e88f930ba60b646d9c7c30dd216542cd8e0a85b32f145f08541049217440448be5010a174c7e191430f1a022420081591b66205c3da839905560f7c45b82d91b9909265e286650cce19445f08249227e121477642498ca219945e286671bde194433286671882194433282490c1203b481d860d0bb62f8496e878d05b21e8403d8c95054e456c3e4833f1ba63784074832884932f8432886670cca2f141248eed17c219445e28ec9049319443338665178a37bc32886670cca0924620c4851d4509265e28c4117c219843288e9d1cb246cc84d846b08da199c3328dc10ca219940768f510e82325436d8157010209240c082ff064d092658192db0f920cfc720824905b6095a7a8c78d0f3939662a08eeb0ad639642d880e701ba487448f4f1d8dee2d42776ceb51b613b2689f866509093ad68c58a5a988319443338665178a31046f7c9cd160212163c6848498833ad476488090f6a1ec432886650a823aa43ce8767192a05646f78c409d9319943288eb51012027433389a305b63a8a75ac6670cca371c751c6fd26f13a7637b8afc9d031e34735c6f725dd37be33281590316175c6da8d41097937b637e8b149bd7419486a435d86ba40b26f0c34b0f91374e3e492570e06451a6e6c0ed0f4136ee5aa8b4f0e862d6a6cdc2fd22260ef414c839e9b17150492c4d418cca199c00c41c18b4e0702491c5410cca1e3c25b89230bb21afc95d4d31802a006401f4d1781ba15ba662c5a71989344e2d3836a984b291c67c873a978b30945e287bf247e1e1466186670ca2345c80d809c99f3291c7b6873e984b1efc91f8bc5184a) (ReplayFast.packedGroup 6 0x280c43b82fd06ba113c698805f0f621edc25480f089e329144df87c920f625b41758c13188e1f943f08ecd09e118e60ac9308827f339c09f451f92d632d431c8be123b2147a078c7bd01e21762632c299050504fe007813f1e8a0cf2078c16101e104fe57f8af71e8a04fa31acb6506fa3b4209fc5ab0c6a1abc29587c912d632b409f480da5ca32b46c287b10f6e204c406880e8c6b32b45b24481890218d2620ce93029d2dce3578b72980f0bac7684be192ea24bc4b58cb50c72319c0cb8684977f00f401c8f07142518d631a88e696e72cac5738f0915a12dae5898461169d28ae58e8b73168523be007804b11dd28165818ac705e63fd457b48ef804623bc4bbd317160123be0118857a62e36ca3c1c52b199e2b9c5a28fcf15a113ce64a876702b209e2278c74920810f5e5e8820f844e019a05dc6391db900d60fd82328047003c02586670cca02ec00b8d41002a296c3308841001e18b46d883d71fbe48bc4ad800f26de005c00a80431b821e0c97780230f921bfc1a29271041e0b946044023804600d44b6896b12ea304c4978f0b1aaa19f428c8579196a25dc279892523b213c22bcc7851d0513c6295896d12ea304c4af892f1e160bd41388e8687af02ec332866719ce3702112c00f009502ee05d8d630cc2003c19e82250dce1bdc596422587ae02ec6b18661001e0cf4112809307fa1e44156862d0a56215c16e8de90f3e1e942f98519067e1f244b58975196a24bc4738c6716d619f42f88578823b17c4295896d12d625d46348c13196a24bc6148d5511ce319c5b5867d0d0213c408e48578176358c330800f067a1bdc3738b428fbf14ac4b6896b0ac232d435988e71456319a1ebc00f0176358c330833d0dce1bdc58f4225801e198405d8d630c5a0cf41eb85ab15f62bdc56e8b030a561bdc1128aaf11de3ac22e5c753195d0f5e05d81dfa04e1e4442b40bb801e012c05d83fd0cca198400781df067a1e3416e8a1b1bd21e7c3da90572492471c93a41df8cc202ec1fe862d07ae2cac673878d05ba2ccc6f4879f0f4a1d042f98519067e077c3e443d7801e02ec1fe82ad0c5a339c3c682dd1bd21e7c40887a50e821ec43da851907ae17cc19f87c912ea172c4978b45237a19f22f9c4250856415c83282a9030e0f722e5c52b12da25ac4ba8c13196a24bc6308c6716d6239c8c2857903be2b44978895e8af314ac5a48ad9090219f43428d65020617cc6c943d7963a2c9456581df0f921bdc19f83491a662c7c162d02d1531077e4b68975188e24bc3f1868507463ab205dc00f009602ea08ec197023a364a09fcadd255a2aba05dc00f0cc202ec0ef40df8dfa2c3205dcb010cc22bdc2d5813f05fa10041ba800f195a0c2433086670cca18b46f787df0f920cfc50180bb01be0e641d083d701023d6c2e58ea90ece11a42bc40bb88020b1415f8de1180e02ea3efc52b12da25ac4ba8c691826311c65a892f18c22f148af91850be23c2c61487e50fc209c482045ab801e2bd209fc661001e04fc0efcdb3067904fe580866115ee04fc5b287c8827f077c3ef800f027e18b43308af512da25ac65a85ab17891f7e3d88dc68b571984316852b199e457a0efcb01001e04fc316866115ea1f7c5b29245230635b43e4413f88022efc7a140bb809e16ac09f81df02fa06140c39071073602ec5024bbf971e172c5df4bc5963a2c348ec8b2a93e32d0c40f8b50825b10a4096842485b70b6c2ec4923a332491a374c087096e3fc2285d177200e29ca264c22704ad0b6e285844b184d058e03184ad00fe058a13dc2231e9909c626784c90cf9003e007892284931ec492d400f801e1e1437482db04922f142a08601185e09ec5bc8f7b1882203c98089cd0f6245743a982709247003c3c286e912461ae43a990191d521ce436f87a1057e3c9a491c00f04921e142a08923010e27c4620497f87fa1e4440a495d9d3e273216dc249001e150416d8601185e2de47bd85d109621e14620880f0f6212cc4bf875304e22572259c99920c10b6e124800f0f0a1ba416d8be109661ae43a99019074e467c63586df0e72481492382711e4d2f862a080871882183481d86091c12349407687a1052e0a8414f8b831b1a01fa259c2db0dd2003c3c2824912fe183481d8e0917c234942a08089096e12cc041873b1a4e038c793916a98833dec2e885d30962054c704916285b7003c3c286e91bde1ae43a990191d521b7c39c87a11e4e0b6c4b44923801e15044918be18dd2003c124878512fe27c630686091c1203b43ce497f8a823dec8ae914292bb4d2c36f4923a4b61ec491f46e9801e09243c290610dd226643d89243102d1d8635c93628dd31e3c25b8bcd124512162a092a90ba50f1e37c8b42849309243288665178a0f1c2428db088ff1ac423f43c784921944333866518810dce130919a85b31eb41c04249978a36cc5804041948e11c439d84df008108966f786fd0dfe1ae43a98caf152d010615f87a0801f2f142a08249001e4cf402087c3259a204c167822512fe44fa112c6010b2e1ba2020c24906e601042a086010ba230bc98b83c7262e180461c85410ba230bc1fd8ecb02be20548c992250f164c9c00b8eeb00ca0a0c767849e8083150412483730c0217446178bc500820b642928523097a2f9400f845126021e343ca879922aa489434e81530b4a)) (q (ReplayFast.packedGroup 6 0x1dd401181d107fe0b94441842908560e8c1ab837d12be227c45088711202229c4a4886d0c6a29ec5588a491df518d653b809715590b1600786fd160d0a2e1138bd08493003c01186510cca1ecc0b187b50f6218d416283ff03a246dc3ba82490d5e0a2c373c33f08561e64171933e8517008c32887c91da225b41be82f3188e251c14586e715a61d048cf86dd22624652124c249067e31249284249958a09243e441638046194400c801702c50b160078ae126de46dc3ba800f0f061f246f786ff067e0b146994783801e4334011865112da1bfc1458a99163e24c4420463595ba2bd456382f30d5e3b4431a833f23ae40b474e46659b663b6475146398cc2008c32887830c720fec90146398cc21e0c0118523247e1e2c3d986650046194431c46658dee199457e478384f23a8a374c7490e962122373c0230ca248d2333c019002a005c49241df83be37b2332c76901e20a7c3d14639a262174431c85d284f3008c328840302be422c13c87b30c06174a0efc66503be19840118c5d24ba39aa332c0230ca2077c40986050366435c5e092608cc3008c32889770046194442b42498a5625b44af82f3044b1bf456f41df8f66008c328929c81e31ec436f40938d522bf2011c00f009603c40118791259a077a011c0f10046024c4068785101e3b7c1249340812703c497f86650cce024c6e041df801e008c0788d6303be1b9c3c141df81e2077c97f40f181e2151c33087c31b4e204c1678105247e36ba078c00f0096008c112800f0dd203c4477833c91eb1bfc54f48ef81be207c6f64883839a4b7a078c80d004644fc1fd8813102a1ecc3da878b01e2057c75a89cc81e303c4608480d804619943338eec8dd320340118225227e0ff43c688110f6a4c5c31682dd10ee003c441833d266a4cdc47786e9103e14ac5ab86af1bd21e7c69b85f315161bfc1b18aa691df2c745a2852b0d5e34dc54186ff1bd21e7c54f83630be5220e89f82dd1bd21e7c82b92a3192a36d40e98c048f071e0c19e480d804608944064877a6722cc2406c783101723745a747838dee27c2374cb23103e2c92112cce7001e3d14112833d1d3a20346c2878d268508960078f450cca199c6e0878d067a3a7499d87650fda03b48018b8e8047089401146c3a25646c20b1c015184e3fc400a81630979172e57b8aff174a1aa474444f391b6160a240c15f184d022e3b487a08047120404587c300462eea240c08b0f86008c2a388ef1b5e13cc2e58481036e3a7c88a82e71801172e01192ff09e7008c04588ef0a8e1f0c6d78813020b151c0db81b305b63002078c01f184d022e007808b067a0414078802311de022c3c781f1901e12dc3d887b326361cfc374801b050104fe0a781e907050416007802311de03c4045813f09e607c42e586c3020a0ffc80e801714b6256c6988ee50dfe3c7c938835710ed1b0e01193192321172e9b783ff232113ce07881f10d72003c09f808b15ea2c0c57d8add158e3b9437f8aaf0b962a520f8c8ef1d3a04141ff8e6a820b03c40119190811703c44778023001e0414045895d0f1e12dc5e690e721d217647f7815902c2019c4a186bf17350416078802303e204143d887b3101613cc25b91390e7d0416078802309e61e3c25b8bcd21ce496c2ec87b902c20412279d24303e303c427987b10f661ed40f8878f1c522de403d8b9b24d907c6279813f004603c400788ef0f0a1b0c7ef87b50f661ec46b8827720be07c45cd862a89e7008c07884818f0a205a09fc02325fe03c6007813f067a04fc07888ef00460fec50d87b3102a1e2c44189cc827f03c4007813f11de13cc2408b1916562ccc5668ae31dca2ad46f789310dfe2a6a240c4f3027e03c447785b3140a2d946f78481168a2b5457582f31dca2af44988aa306921f24768896d0d4a1e0a240c52b09021f2435786ff0dfa23d45688a91158a24c47588aaa91eb1abc19f852b24ae24c49288a9f05e617c444f8ff520ba24044be874108aa35543f286dd018a335a28fc1f704991206295896d12d625d46098c47128e2dcc65a892f18c23c2c2f8929f177e35543f087e50e921d2c0bb882b00b223d447886af12be120428f8dbf1dc62dbc82082670ef61c925b2cb5715b22bbc35782f31da20d241a286f7154e2b044988b50940b008c477800f164a433457086f7163e2104278893185ca0d5c6048a03049921060078acb05e62acc69983a90f923b1c4b686ff0e82311c639856115323d843f28bdb0a52176c10385d122da1b92279c0f111de008c1fd84f3102620543d9878b11062102279c00f004604fc07885ab07f649dc4778a0516ca204c40a87b10f661e2c603893109e61b72498c3fb102a1dd440987b50f66003c5f083b516ee0e640ac89311ef9301e0078be50bb217440ac8fe897c317c429582bd1ba625b46098d55188e15845f087e506162af25f0c5610516208a5b2c3fb11de008c40988150f661e2c4418a5a940b0fec4778023102620543d9878b1fbe220e0af8279184e12b42ec45ab90a613c637f8a98889f2b341a28ab486bb212435a888286970d1460340f19602003c09f80f115fe2bdc57a852b1d3a2c0c3578afb158e2b742f88a0505e61d0483d905d24c6475c22a82290dc903c657b8ac7001e04fc2d58e9d06ea23bc0118afb16062bfc35785f109e20cfc5b2834b23ae) (ReplayFast.packedGroup 6 0x2cdc8908dd517ce2a0c55c8c6f15a220ec58e852d012e03447134e9f84fe4ac2629c5e118a63742484c6b112113a561ff83fd01613a4e81190769d171b7c36e822b08da019a744c0eb1d07185c2b64e73895602c2735c6311639394e59a8c971665353677e85e71a99153e3da83208a9b0fe405840818a9e153403fc07f0101020e0268f6c8103020c04080b09c5b1f845af4e29815242d270ec1530bad21a62f390968a3f415c1fc842884bb169c026851f04b901166ea8a8d008a31bc593404595b61f045a58551008a2d044348be7158521a62ee852d05e60d0c2bb80fb1dae1a9c357820710d22d7a6dfc5af0d391c6638c925316dd2ede5be8dbf0f8e38e457e8af715ea2b1c4c089d5140e29143538bb69c2f2a6c5848707165938565ad8c9716b9380e57182f3159937b63188dfb05763d026f5c52d1fe537a646d8f109ba72c140078af89b9b17843d48c4711f2299c6e0c7130b7d36c63358669016136be81d92c29b3700e401d8fad13fd0aee3ff82bb100536361b18c489b0b1efc76c8fe10162196c7f1475b8d721d6c6bec7ed0dba13946634d6d812e2b1a6b1d0e51141354688088110a2a204a667c4e70ad5059e043816726bd1b0e2b5856d09ce18921e0c3c10fe2333c361860b0095333e1e087ef0fe213a466782fd0036354403c80671ca602d481a4d5180c2063479046c387821fbc3f884e9199e0bf4791829d179e019c361818d03f23c82600c35b06be2a5419f8d5107822fcc6004d5183fe245c45d8a79158e2bdc07f8add05e61c726a0c5f90e921f82138c2710aad333e1e08bf290e71d6c35c887296c709444e6cd930d0103ee2ee852d05a902c69bc80150dfa2732021c2ed0a66052c07d80c71b9202c4457403f9e22190474a4019920a10e200acdc1002a4de200bcccf121d00560218019002e005401f8bfd16c534c62d187cc9a5318cc24f8d2786b61f52692c5350d6a158268bc56f09ca368a678cc2b1605147e28f825e99cf31a46f04cd7964e17c45af495787962fca46fd04b0ad91de625087790e3d203603d818f0d7e139422391ff00cd1bae52a800f14d900266238c130a5a3bfc3f08557052605dc26888451062016443188df12ae335c00480d506161bac4068560801300240528eba99af304c296855709a223e423084590ea21bac06a80a50146158438990668dd7304c2ab84d1134e1bac4124caf8012028c8338cb909f2129a656c6370c5e2b6c652c00f159d322e27286269903168c42d4c6b8e823742633c63115f13176133837e988b3bd44874c3f9f362c12613ce1516bd2eae5958b330bc22ca2010cb2b0bb62ccc2f08b2924662eac0104c099606301e2f08af898030bf47a183c10fde3234895818319152fb6595852b16390236046800f1445024e0498afe8b9729e42e58afc97c30e7c1cc81b31cf92e6e1f0839916f9288e511866516312df69068adc96f3387456c433b9c6e44a419d4a15942a2d7a5b2cb65100d2dce59c8b3f0e862cea5b5cb1508c22d425b2c64115ed24e66378938944719946be4a1b9606179c57a4a058cae1a624f8ce651fce0e6a4bfc983123a28444df8a450bc214cc2e085bf12bb1f843f284c702de41024adc97f0c5a31b407b895d235e176c6d180c512b525de5688631159d256e4ad8c3f12ed25764ae898292ff166429f897f018a15b42ed81f092ff288c4c888ab160625de1be8aaf06220ea456e495d9aea256a059c0b32049256e6408ac69287166429f87c11a5231b2059c0870372149c679402f8a7e1f042b7802f0166007463691a70b2124c62d385451a2d24967398b4091ff3c5c5a048ef84823eb2434cb5316b21ae45f68c451d16380c61148578862120a420cf49164520ee7f58b3f16921774592480d9d7a1ad43a846eb9c8e0bbc3a886b70ac11b9e5788ae3158a2b9c5568e1714ed1a0e0dc86668ceb2c8c7a486650ab119be3dc87bb08a5199e337800f0ce91996296852b165119861668de88a13142428a86a08ca302940bb8b7e8c730d6c716463581d60d842d390390281156e0ed82bf05820e62224c34901120b0c754879c8693388434142c58a5a2d02151cb7d0ab507c6511883b235d058e26d806681532c9c8d48b5280472dac591400f801e012c05480230ca20a8c044878f02c607c2151c0230ca202a400782a312fe1e148c8880f236e0fec3d88019002a005c4349346854702a40118651001e1e144078edf0f620a8c43491e685471e140118651133223fa13cc2a3055210a20efc22b0dbd058e25b878f004619445e690e711fe176494392ba820b053c13640a980461944054878b102a04142249100820b008c32880a902c61e2c40a83fb160102a60b18661004619444e680a9020a31f2054c1630cc2273413c800f004602a455f8b01265a07446528ea682c7008c328816303be1e2c2248814849303fc19c86eb0b05077e31c80230ca24b940b1c661004619440b185470f8631f40828dae82c7077c31c86610046058c597866715aa2bfc1ff81d104920cfc1a4842b05ca2a8a124caff04921bfc55142498cce008c0e883ff15d62b54179800f16420b94652888325262af454380ff09222c420b1d0490c72008c328866103be19943d98163049236cc1ff81d1236e0b1437386350dfa2b223c1c6ff152118d637b86ff0dfa2a5c357852b236e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc920b3caf116a62c9c56d82f3194104de3df87c10f6a1ecc1e087ed0c1e186471c8bdf16fa1dd440389910c3a288c12981371c0639e45964137996624141af83c117be1fb430e860f1446186471c8bc10fde063c2ed85810afa03dc2398e77026e03146aa8af4826f0b0c192939b043609543c9807f026e059a1eac79d0eea1f0451187bf1c720e8c2ed825307aa375c20d82e5083e1f549c1845d15762a845748ad3068209041f390f71c6d11761be87c10d4e228c44f8561183e236c453898f100e126c82e8559177e00ac22e80c51afa2ad454d8a5115c62b341a08b61134e26e26bec7c10b0203dc6b1cf2b0b590f560c78d7b0c460f5262bcca30f821efc3f687ef031e094c0338e8d18460f141508b7d0f4e1e7c3ba83db0c2a18143498a230faa3f646b18991100e315c684cd091671358e1be8d6299471fb43f7818f1945331e3f687ef031e1ec4651c7cd1946019c15087a70d260f6a651c7cf031e01949c686190c3a138420d8d7b0c46355c1ea42538eca328c66387b10f9e1fb43f7818f0542106c03384e509c21b941298d7a998f1d946be4ca38eca1e9c65187650f4e1ec43e687ed0d264e341ed4ca39a02331a1a4c34919461b7a77dc7bf1f5d3bce1ff80b09db30b741fe842a9d6b2a8c3a18aa09d3b11ac3714e8189d201ec75a4e698eea3e6a72bc6150fe917161c2851b0b89394e55a8e570c6e003c5614df381fe0d1c6b28d6709e937ae7a785c09ab706ec3334ce58d7a08b2651c449053e076a3b8c2ff060201fa1e9c77107a20f4c5fb8c07977a1fb23b8c7ef0fe21dc45de465d8cb61972515c5150ccd24963208806918f1ec41a448738f621ed407247e98f82152c8f9459386c2164a32ec65d0161146e47988c68403146c6da8201060b0c1403f44f389e6228a3b7c34315b51c9e3a986b90dba1b7c9cd89691e5a143c39c46f78f0e1e240584409a01e15fa203c40719fe2d2a203cbf319ca0eec5788c230ede2d04317852d162e101c3d887ed17822b6c272847d23121b8c357939b16b1101e58b8bf307762bc41e58ac305da33945a0862f0bba14b46158f17121e304c47c895f0aae16fc5ac8455093221ca098c7530eae38243aa87890f0e1e5c3938785016210240988b0316a206b421686fb154e3c741b28b5a86df0bf41cf41318f0a1d5470487590ea61c9c3c4878701621d5c20481ad037606cc3ca87970e521dd43a0813116a60dbc37b84070fd2328c73447e995e2101c19f8b5307c22b0c37d8aa906c60d9454687e921924b848119131164e3b5c5a047e99bd63f0237bc7890f0a1e1c05883f916090dbe5a9842d080e3a7c1cf824d0f6a0bf43e782c716ba095c6f941318f0a1d5470487590ea61c9c3c4878701621d5c20481ad037606cc3cb87290eea1d041f086f7080e3a7c1cf824d0f761ed417e85d9058e04c43e78f3b197a176c78c8e9d1c6504c63da81310f9a0db41b585a90b4e04d4310819086db0da474041319e760db41b78cbd04b2176c09881908def06b40dd81b30f2e1dd41f083f9085a0cfc3f4837d124a1bdc4c1897d115635d46018bf5100e2f2c51586a7114214a42ec8d5b06ca2afc6038b3c9ab727f45d08a8f153a301e2de90ce94570cfc5698b4f17420d9455046f78e821bdc55d83a91f821f9c40d85db1e322d0a37bc7950e821bdc5158365157e0ea47e087e7217e176c9704a2b8df61d0454783a91f821f9c40d85db1e322a7a492cae90dee2bb41b293488fd31e5c0d6842d067e0fe40dd87950eea1d041f08ca306b61fa465e8819217e2a9456b92e10482408c8988b23167a2d3c353852d15da0bcc6ad47e9835a06ec0d985db0322435c78c80eb107510260d681bb0f2e1dd43a0807b21ae3c641d183e1180e394c77987e920ae103c1be87d5124a10242d38e3904ba3be40198ef514561f9c5e4c5e126a528ae4c1897d1aea300c4038bc8924b20ec49287e722e2260c4be89051dea14b444f85571db2206c5154ef5966e206c5a047e987c247ac3f4883b12493bce1df83c9080d394e5af8b3f16922d4456c8631100e1a9c4c78e530ac20bcc1758aef077e2b02729c5330a5a2ccc6378b249bd725f460188011bd645d2603d0c907460f8460387e312fa300c4008b531bd71bdc5ae4c079e3a2d6a492cf9b16a62b0c56d8b41164e1a9c1758dea8fd347ac1f084091c722bec5818c071f361fa47298b5315862b6c4c186a705d62492776c7b70e72143c39e4ee38e721cfc26e84ba8a97152c2a4807e9dbb06ec0584ed98d4e2d4a768c4e50add3b36073818f0ad904f62d3836101d204f2765ce63164d30ce1cf83990366102a311cecb0096176c31083c10c4630cc0498ecd15ee2abc5638eaf14f13b36765804b0bb618841e086231866024c5118fbb0f7e2bdc5798aaf15f22b1c5828d0f05d62e7c487895f15fa1d6c57f4ecb8c462bd2049caf51a5a2bec5578af9158e29e4175852d08722404485889f107a025c1d187ef0eaa1d940494ea595722cac7528a82986718b461987bf101e204c167840317772eec0584c338c462c14025862315f218c457d4623809618841b283bb1bae13a4311818918653aee40d86311b2d3ad61cd92491d5b060c033487b8b463a4c2b6887b01c3038403f4c5585d63152751c6fb163d033e2968efd0aae3e2406780c91e05389e3e08b4b1692) (q (ReplayFast.packedGroup 6 0x3bf20d3c1a1034e44124c4cfc1131249521f1c2f3105a20a442a83e318b9331e2d2856d1eca0372662c0e30f791fc601387f092ff18dc4bf431d8fee0c72328c0270ca101063c4804090f7038c43d4cad8a8236ba62bc54918ad2636071898c8ed7007c3b547798d5e1de264dc15b193515162a58d0c8a87020487d413d8a8204f204cc00f013103ce6b5817a81c7150c079407f81c601fa0aac15500fd056e0ad807e81b3036403f40dd81ba01fa06dc0db00fd05860b0807e816f02dc03f40f38a8a01fa05ac0b500fd027e04f807e803b00740794165803a059208ac01d0229006e00d8164994729f45408eff1515328654e85e71531286e50d8af899272cfc5a4862f166532260bd8caa830f370c592417d830e05f474f4c678bce004a62bce310b150b4613e82d0982f1efc6d89047002919ae3df8fe118023f94335801498031efc7f0880f10261e3c1ff8014817b02f408a499fa31a160468c80ff14f5263630b887a926329e454a8347158d1e463df8e9110221e4432e463595ee29e454a8ac725d22bca28ec99f141201fa204c5f11a390d86674913c864b44c4204415782ae01fa182c52b13410c0e2b4851d20750c062958cc90f9105ee1818304823b25ac08e8c03057505d60ba817b0d0106ae0278d6e827b039c306856c823303a41b085a7009e18d46ce813d035624c46448119131a0c042368e9b272e0c92498c13d06c2169c6ce81ab1262423c08c4bd78bc23aea5bfc149170d1fc62e085bf02da10cc5bf40798fe2187c03c49cd8c6e206c4808c13120a300c4d0892b1852302c15d89cc9783169c3e84bb799260c3a5b0c04b0b461f54025836906be22ca02ec05d169522ce4598c80813b0d9480982e504ba022404e4a6b86be150466285a701d23d8c3da90ed244e0c924c0c06507b525de3aa8ac692732b446568acc91674da430092be83bb10b421281ad03b91a1634288b31ac9210e1cf8db505050b5632b8da6808b30344c0853f17ae152c2a387bb0a521edc0228afb15ea024c5828b0318ce024c557883b15f22edc04991eb0c4220ec4808c13120a236449589830b7e170434091af1c8a1f9424c8143037e1d041d18f5f03220e7c42181f917a1011660685470a7e024c41d89810a9614a43db87c118562f040228ab715722acc5618ac121a218c47bf8b611b0e394455e40458f822f043e7833f0a921edc49c8207181a151c29f8093107614a40228a8b164a2b6417582d4808b151c29f8981181a2f042a487b71272081c3e087cf067e29ac61580931076152c294804518022e4c9b38f7f12ee2a0453b86311b0e394454349779efe0b541be82eb12ee361c7288ad494d72d2c5938a6b168130068b88ef526ce206c535ca8d14d62b6a022c7c11856024c2a38033008a0ea440d8e2692430f9c4904bc18f82172a5b0d0d11ff92606049854b0a8e14fc4c08b610f822efc86d87cf067e2e3a5dfc6690f16369a5dbcaf51a3a29e25b0cb610cd23a4230ec61d16892d865b08e90971f2bd453c8aaf210a2be25b0c7c10cd6421c0584ae98f1e1e440584981930219ac334937d016129ae17580fa93033b7c4028e908c3b187459048058f163a523b5c6bd21211d564c08aae8c4718c46c3461d950e2cec21c8abc8943128482946198c822be22c9ca9d0c822aa22adc6191845107e7358b1a882b2ce42968b1e87ab2a742968a988633305c28b42c38a66095658587011539094e5668533159d078e57b853315f1076e58587071539059e04380850f2504de6b68a788187030c03f4093826e323404987f1079e094c8f34093826e1db43aa825319f62f3c1ea879701261efc18c8811101e164c3e784150582199c0ed86231aa1024e1ea8137191a06343b68bcf171e094c3aa8cfb00f6024c161862305ca059c20f8fbb0c39059e3118b7d1446176c12987b503c60af41be88a1132209540b342c384a604dc3aa876d19f62e3c0498e39179e0f54646818d0312060c03d855b083e1ed4161455b8bb6156c15e8e391446158448792ed100a41742308cda8ab70ba41be855b1b6a0e6c1cf841507f20a0c3ea801b0232358a049c2530f82024c2e5cc2b1345024e3e0841f026e1db45e78b8f04a61d5467d80930f821f342d0841f08bb0dac3e743d5826e1db45e78b8f04a61d5467d83d5083e11747dd86231856172c049861d976e2aba2e5c1370eaa1db45e7825319f6117431183d5083e1f3c1be8c2b1f760cfc2ed87f70632023415e85611146243c60f932103fe18b474883e10b95164e40881bb101d15f605886670f1a2f0a24dc3ff0851117612989a2883f094c535441b95ea14b457c42c5858a2c9a1eac137191a06343b68bcf171e094c3aa8cfb00f61ed43df87c11c720b0c1ea87a50eea04dc3b68bcf171e1f04129875519f61efc4d18a231c72094c15e85db0c460df445088a302ce264446d8807238a0f9c97343d5826e1db45e78b8f0f82288c129875519f61efc71c82bd0f6a32340c6818900f6176c3b580ed01120b0c4d1862302ce0df488f8285114210a45cd899104a90b0e2c98c01064509563df87c11c7243ca10dc3e721f9078e1af8322826f328c3e087bf0f6a331c3f687ef031e176c1298c5700ca13045e0938d0c32183c30e84e114461e7416183d517be0f046bd835f0faa059c09b8cf503c6021c09787932736) (ReplayFast.packedGroup 6 0x100400b8cf70d4e1fdc04682f314c22eec05f4d15a5ee2b2267bc7bf116a1be453d8ac905e62bcc5d28c2b068e2a5a5ddccc30c5a267a530c90f0802005c3fb859d0b46023497b44018f221efc20084030cba2eea3c8ca610f21130e9b884c314e5305e5478a9d15323b5c5384b7396162ac45838ed714f52b965888a871b4a2b52067c5e71826311c4af82f9019e0eac3a587e68f23005c3c885a90b461efc007809315ca2d5c59d8b21150e1f3c19f8ed7157a2f9c57f4ae595ca16742d185a90d5e024c00b87f7011a1efc0078b73182e228c6f188db067e332c67b8cfb94e2369454b4cf7812630ac6ab8b8e99972b6453a8acf15962a4476b8d571555305e00b837d05e60e3c5484b7381261efc5b987ce96f31c045644b73849e1abc3fb808d001e0cfc74c835b06fa227c451888b0f5e240446d893f1176267c8f1862d102a1dd42bd8ad9155639b47828ace8af709042bd86f495cb16742d185a90f7e003c5948b1914fe2b943e7833f14c2005c76b8ab517ce2bda530d1d314c12b962ce8adf81262cca530c65d1d21242e40d8983132237ec42348ed8b461f523a1c5e700111c1e9188c208aab13947b74331a3a62efc60b4197a38202963eb8b7919ee1f5c6f78dbb066215542cc8d1508fa169c0268adf014a2b940cb87011bbe336c75a45558fae37bc6dd8113a026268a052ccf70fae37bc6dd8331082a34541ad8197014a36742aa8cb31322378c3ea8b79142a168c6058f150576354461481128aab1f5c6f78dbb066215547318ade8aab1f5c6f78dbb0662105468a847d032e38ac5bc44158f82166463a43318fae37bc6dd8331082a1f045f3441599ee105467d87d71bde36ec198835b00962dcc29685e7032e029415e88ed25d510563eb8def1b760cc467d804b16e6179c0cb8b9f1a2a1f046ab87011d690cc63eb8def1b760cc450a8ae519f6012c5b9852d032e0af43f88d1516f20bac5b6847d19ed0cc657283311aa21f5c6f78dbb00962dcc67d8197014a0af46658741082a1dd43bb879d1442298428c85e71f2a24b449589050872002220ac52d0bce1ffc64b8991120a22841858efc86631f5c6f78dbb01ea3ad43eb8def0e8636ea0cbc7d71bde36ec0cb8a150662012c5b986310c82354468a84151d7e33dc07a87071d690cc63eb8def1b760cc42aa8d5086631f5c6f78dbb032e285431b8c6f1a29065e3eb8def1b76065c6a8890b0829065e3eb800f16e637bc6dd862f0fe234520bac3310ac102ae31785e112da25ac4ba8c47196a24bc3f2829311f214cc2c081750d024a7c2b085c1032e02ac422837b2111380e3ba8f609b87197468ec2dd03dd28fe8118c3883df1e343cf40a58fae02946f78dba814b02942aa81ee8e871bec20a41ef9aa21f5c40d8a150f7e30ac0f740a58e860294485c6f919ed1d0e3a18ade8fe31efc9be8bbf147e00523a1ccfb0fae012c5b9852d0fb61f643a18d51103628543df8be715ca3474485883d012e2de23a1ccfb0fae012c5b9852d057a332c20a87430e9e28845308dc30fe22b926e1ccfb0fae012c5b9852d0fb60af45bc8c5985d6316404b4daf9b8e1974407479983a21e64292851e9b4f057c5bb4d9d8e9a1d245a64d7d8bce32da6bcc6550cb202c26b5c04b16c20272686c6630cbe02c23c9c79f1c421e4a67ac3671bc52fae6bc8ccc90472fac4b144158fae0af40528adf0aaa33ec0258b73082a33d457280d11046227c4808efc99eb155402584150fae2dcc67d80a515be0af45a6874b14ba275c50e87f19d7e345467b847d16f2179c07f8d2f09e6243c17a8c13019d15562d1901303df3ad43808cf6814b02944d1901315f9029615e8b4d0e921d2c52e8a1d0fae16a42d085a71aa242b468a8cfb009633dc2aa852b08fa2dcc67a8d0d196e243c48980a5182623e449f8f0b0b7e1fc438781ef0de9358e01980168aab18dc2aa800f142935561719022970b31cc1d482ed1a4a2e141884d5389c203b2132c2651a5535466a88b428227044c5a6874f0899044e3a58743022535463a18b448c9319247c64d15965e1d0c5964d0d94464174451846111b633d267dcb210e862c7a67bcb110e862c3a67ac55525d923b6476890e95cb354c55d4adf950e1d0c5424ac58cba20520d8ce7107ce27fa0b2c1650362006a0b2c0b90362059224dc1d109351b9e80291570cb919c61a282eb1ddd160e0ec8d8c89ff1b7c745822b0446263219ec67100fd03ee2d38f9c802f2b7456f86e715c2012c572852d19ee024c5778ac50bce005c606863315c644a453b804d08fa160c4878c131a3e2ab49d384fe802f33dc373804b15ca2b840498aef0bce14b4573801714ee33d42d687c117ce1f3c556837d067a0cfc07d86af040e32a45754cf599ee2b9c00b90130f9a1f546d587c106b63be2373cf590dce0d9456e46e799ee2b7c3e787d518de1efc43985a30b4e2b8c026847d0dce2b7466dc23517f9303e35d807e92b71784469c62f1a2a3c5a2bbc5990f82024c6968c0f185625dc4ad433d955a0df42bb401786ce19e43e3809315de2e9c6f188d30f9e2b7c2d38af115c60cf471c87b115c2206c00b91d899932b7c78b8ae2995f29ac02546f18f561bc419c40738a5a17042df8caf029a01cc25343018f9225b462385f9060213443f041c58332071262ec63d03321a02004cc130012))) (q (ReplayFast.packedGroup 6 0x22640a7810922cd150e176856100a631cc1d4888f086a240c267c345147910d63658c788653311c2f386eb10323f043e3806b00d201444618c7307520bb41a78ceb0622495486780cb0aa6053c2b0887f11360422185c34d0752372403b89b90e12282a181c435149d0bee26884cf0fcd086603280610c5107d68098b04814b40ec9148e651c1631b202dc00f00b6438a041ca6b0105022e0b0839e80b7003c045805b16bd022e00786ed0f621af4052807d009640ec30486010382089c170804d04b2093404482cd01da022a052c00f0dda1ae435d832916ba07d405287c883eb1f5c00790c91e7244c4300860305c61da43cf87a70f261a54167846f268a1b92052c96b12e625b4623800f0bb60ca437686b916b21f5c5ae87b90d4a2b6c36289e7145a16cc37587e10fca1d2c3a483a3060644c481d8b4b164e02941858af105e60eb42b086e9108a14bc44782fb04d209140fa86ff04310c0e62385db0fae003c37686b90fca0e8c4658b5d0d7a1aec3dc806500c2150c31583031b3a05841cf8db5052e1e4a181c22b06061b922a1cc130bb6003c3008b270a8608ac372832708aa3f2a2a1c00f0a862c12376c00f0dda22a65ae87998dfa2c5a376c00f00fa0a2c02545438652176c00791310c060b8c3b4879f0f4e388434a87c912da311c6ce8799254602c2145d03b0c1a0a2a052c00f16be2d745938b4b21923b9476a8af112da02946238d0a8653003c1948ac315b643d41a18b5d151a2c1476583538aa2012a194c33f001e0d4c3769093065201ec36f4353867e003c1a98b5d00fa21cc3e74353831a003c2a18223045608a40338aa909d213941a98a8d1d321b722a1c18d067e150c19087b917a1150e007807b0dca13948328b0480b7003c02d435d8102150c11f85d68617003c02580a515862d7c5ae881f19ae2d641ba89e70b661bac6098c470fc21f943a08a150e9241040078b2702ee157c22a86e50dba088c11586bb02c24882052c00f16be012c5ae881f164e0c2c4b68eb501490c2e18490f51da902960078b5f00962d7440f8cd7164e0c246098c470fca09bc87a80a484df0c2c95c40a5801e012c5ae8b2716be3b544b58b7b16b2207c66b8c470fc21d2c4f385b30dd61d244228b05014a1d0460989a70cf228b41ae808d1cce07944548db507ee05640b083990d7609bc4bc8066915307945d4800f1a1a02c445483e115b6091419a48a987360e640b082831fde22a25d4c15f17510d7660985570ac213441ae4edf8f763e0c2a54ebb821a030a75acc471f15186635c86190dbd3a962bf86670ba13a6635d80da80f33a6482880789d334b043f64e91984e1f945af4e1d8102063c0c58e1d0972030a746c60102be194c6834e7981ba15ba6cecd9d15e139de00f86c11a2939c6152818b00cd186610e822700ce055c92341ff95ee18640ff4e6d9676179c5904e1b9c362c62735cf2701123cb2722cea5163938de0bd87bc9c630a7c1ed4e2988d6322247fc09316be2cd458b88ff1695374e6e98b4a91ff38a44808cb5009623fa713c09323d5374e0498b5f164e2cd453689e7145a012c5a08f170e86243a6cec8c1158520a629f85990f8233cc2c881b91051361606e856c9aa3074428f4b8b8366006a28ec2fd0a3a09fc5c58e9e83570d9c0ec842b084e42841508067031606aa68ac7390e7a143c25d4cfb9c2202c2673c06509d235ea622c089010a19da473cc4511cd15565958ad1166e2ae46738a8289ab14fc2cc8da30aaa15ba22bc45709a933de4808cb51e21339e299834305d63daa63ac5a318e915262ce85490f823fec2c8865926a1332e1d48096983b16742cc80491fd52eb65d68db50ba6175c28680b0975b057c5d64a63875e298c7264c0f9b663dc45804bf78c5e18dc6e94bbb81ae001c963461f88fa2bca085c54124de042c25887570c12175c8ea816087a32f3c1e8861e906b1af4607461f8c3e2f3c5fb822b106a0c9c3dc8e9d0ee120d65e7822b0c3e2fdc2b486e32656303a18bc835062d2b962f0922a95bf197482380b094c3339c4c848438dc21b9435e86bb192a1da41dc8155108524c629f859d183920a6812935108e215ba3c8c18b07391d562f688488c7f0b3c89b463595621c0454740cf819e36aa200c1d10161033e20080170b3a168c2d4800f019e2ca458c8a7f159a18d455a83431dae2b7a31ac59d019e2c243df8d5707a71c0454d40cf8802005c3c883e10fee16742d1808d0b521efc00780cf10e222d4487899f01260f4c17988291aae30ac3aa913d15ea18d44368b7314622a0431f85e717461ac422c905c90531fdc0468cfb002e0bcc3df8ba112622f9c26143d38f7e003c56483d308c31c0454843d3849e355c61589771995033e230859d0802005c3c887f70b4602342d48ae515962b2453a80cf14c22b52067c00f159e27fc4db8a3d12be033c1be83d315b1071e41481c695cb118420080170f220f843fb859d0b4602342d487bf14c20bcc2b086af15ca2a1c48b80ff11760cdc31a834718562a8a530c7530d72436432e8cc28c6b387c31a88699aae2aba230c59d0802005c3fb85a3011a16a42308b0f15a62a1423e82f31a5e243c05f8d8515f911862ce8401002e1e441f087f70b4602342d4800f01261a9c67b8c131a2a29845658acf15b211844344a618b3a168c2d4879107c2) (q (ReplayFast.packedGroup 6 0x1e1440883e103764954130873b184a14347a5857c808302a4020829522e502a602080a9026e07d403e413780b601dc4618c4707521f5c06787bf10761f9c3a0819719861e1440883e10376495413087390e761afc28680150976135c84040a980b601dc0208c4718260ea43eb83750152033c3df883b0fce1d040cb813715ea330c3c2866b20d6204433385070a1a320c80b41379826010403b805b0152311c1d487d7019e20ec3f3819718e6117433585a1026d11761d4804100ee304c02d80a90fae033c41d8c470fce1d040cb87bf1186330c3c282b590220f840dd92550cce0984286873a81532d0459382c50bce02a42ab405b80ee0104007805b06ea012c2a082950ad6291c8da4295808231cc2d38a8d052a01f203bc04118e60ad403b800f00fa012c2d38a8d052b1dbc5ed8207052a2c12204c46d07b501de15a8041075210243df807715f20956615825480ef0ea402082b50812033c63987d705da01dc41d85e10b32169c5688b2b150614cc1a1856117b61a9410386af194e289a03bcc73056a0ea40208409188e1f9c3a080771bc61b7c19f8d4880ef11c462383a90fce010415a84090f7e014463982ed06121a9435d86bd0d72027c261832917de11743f889090ac214cc046888714262a6c5978077249d130e2d385a1011a1582238cc4707521f9c3a08041056a10243df8c7305da1f3c6158fbb067e29e45ed8d6d040e2bd436f85990d4a15842998af68813311c60987d700fa2d042048c271d221f9c8f5874108cb0b944638c2a8813168c2ce85a9164e179c4f442b5808245ca047c3650fa5010604780410b4631cc1d482ed056a102457e87d5067e2f6c1888207018a1192204c041011e0ad463983a905da1a9c2b08409152a36dc4de44098b460c2418d8c6f12ee2bdc1888533018a216c57c42b58082023c2d18051118631cc1d482ed0612404c319832917b60c4410380c510b610244de84651672242450e89fd19de0f9c15a925488cb168c3e687b10f663a0c5e842b598e6168c809863306520c44051816d041203141038bef188e26d441684c10bd622643f387410e9231ec15882b5066a35d44c888070b7a158435286df0b46216c3198d09126220a2204cc7307520bb4194831117b62fbc02888c3188e2a4453889f7153a33bc1f380c71212495414481e905a620942f5888d0fce1d3410b43298612130c4f64281840e084414a8a9e8083010457d89d31432023c4618c730752398c6378ad1161a2a0c5958cef07ce03fc1a192551c3e2f6c03b8dc903d222e4103887511b60a547888477153e20b4023887d260a048a020c08f00a2230c62383a90fae0bb440d8e011f821f943a084d30bb601043628281040e00a414886e5195221344488fdb049e0a5410b8c0903d2279484d42818082311c1d4881b0fca176c7e0874117fe023c3fb8c7305da240c18a833f018a310c1408af9165238e45678e6313ea0f54540428186121504775856d08da169c4bb83db05ca3f6a020cc470752206c3f28fc109a6380402888c305da065c386804113ae3a846ca886a8083311c40d8fc1032e1c341d487e509a638045ff808f00a2392c02089cf15f22134418889d10c60a041038211052a2a72140c551118631cc1d482ed12060c545dd8343159d0106623881b1f82065c1d487e50bb61d040478c7305da0dd42a091d506520c5406285711b4611c4523804122ba018c0328ea5204215fc28a8f8f05023092194cc4710363f041d487e50bb6023c2a08e4b0e1a134c7008bff00a2230c17682070052084410586cb109a20c444e887f04da050c2e9862d08120f9c6769255015e0ca2204cac7052a2a421eac3431aed0ca663d81ab80e2053a047c04b0fee31cc623808f16362be40d586331502332c56741ab8fae20ec0d5408f811e31cc176832915ea2c7c5658921163a18cc6068a7d14460d0c4af8bdb1642081c6544329988e0ea42968eff10363a5c35283a90a5a179c176832916862bf46398ad3012e2a141b3831b009e2a846b783411bb10ca662383a90fce1d046098da90db9023e3fb8c4705da1a9c2b08a230836023c37d83d5202630742ce81ab9dea2302047ca2318e6311c1d483090a5a023c46091710b3a404c8ef8a9913b2240a047c52d1446230c63983a90fae0bb41848375107616e460e838120260f848ef8ca10356240c1a68a7c80d71f4c2b68069867e3762028ca4500a2293402a8a65011e02440348c6f1cc628f45288a3100d603fc69d91aa852b404c1b282e50b4e1192035ca6d0f7e30ac5248701146901a60348a6d052a296440d8fdb202628f42d3806a852b28f4319806b868628c2034c7bf1f7a30ac518834d1469015637e8a4880a7207c5ff4051988e0ea417680690fce23040288a6510321bac29686c90a5a15844f58055134a014c609890912be1acc4d38751105a254a028cc4700d22304609835314aa14b40288a590812206c5188a4519ea29b2028c35314aa14b4623806907521f9c02a805100a60bb40678a6d148a257c2b086a70ea225546068633147a3cdc0098a5080d315442f38a5500d2012c532406998e60ea417680690aa6133c188406986520bb41d485e70dd620646238fc10e8231cc609856100d2032c18a82070d96297414a86e480d30bb42b08c470dd620647e0806b00d20144461854310fa) (ReplayFast.packedGroup 6 0x94c1a283110987031420c865d22ae1a2c346856c8833205474a8c5f0a460b8c20c90230d3d0afe176895e84c3204440783fd0cb9084e0078af908e22bda066c03107520bb40668aff0f0a0b5446184cf0932003c47c87d715f22bdc29985610d4a1ce4130837f07c2204440a8ac50f6618b432d82bf0b7e3cb486f85db0ad6286a066c00f008201444618c73188e0ea417680cd0afa065c59d8a2113b62d3426187e717b617ac2f68213109201a405f457d8062230c3c2857d1a3a2b122bec3e107fa495432e82611eaa203a066c04118e60ea418480cd040e240c2de84c28a871ae45c444c396aa10d61a28ad4819b00c406683ff07fa02c432e8c5f0a461e2c17184190d3e1a84811843526861b8a21ad135220e111428b40cd819a0a5636f82818f62204a066cdc30063003c02088c318e60ea417680310502150c5a38b43098619a40668b450d721e14267873904c20dfc1f0857d2321033663983a905da01042a18b47086a2a7c1a78311018a2f6c1048cbf05021f5c4e98a19001e0a5402888f91186311c75b85b50fce1d2409b82d30ac20e048b385290a5a14cc29d83e10e2e2c7443b89b50b8603343168a83102a166c382878b0a4e360a2dac9d31432014446182ed0bd617b42da46698a8610d454f8c7300822d1c1a78bdb197e00c45a189d31432003c140829500a2230c62383a905da1d043a98c950fce289c0b485eb0b6b2124034895e886b01042a18b4700622d0c4e98a19001e0a0414a87d7227e01444618c73188e0ea417682e5086a0f841ff83fd24aa433c99b8a5b0292052c1a284ed1c422f6c3a0875303d21f9c5138eb707c510d63eb8041050244fc17280310a862d0c6398b470986003c14a8051128e230c62383a905da0c2421a83110b6a1d043a987670fce289c2f98eb706c62a0c99b8dc90cd220543d28e2301d919a64e98a190eea1e2c3c68a5b0ef21dcc0c9826907c516d61728f611c420dcc3c68a5b163a220c5da44c387521f5c10384c28a8701040078281052a1f5c89f8031188e0ea4184881f0bc22d3c3f387410a8616d45aa85bd8d721e1439c8f6112d116d662383a90082003c14082950bc21f9c40f87d7227e0bb43a4874b0b7a01040078281052a0bb4276866907c216d2334c04113be289402888c324aa433c133814716fd150e62383a90082003c14082950bc21f9c40f89df144a1f5c89f805111860bb42a18b550e9216f4276866907c249548678267028e052490d46698f162054334862a8b7b4cb42dac5bd0b6a204a2dec5bd0f1a40c4315c471166116f640885b588e236622a1cc47075201040078281052a17843f387410062207c5a787d7227e1ae42a1878523221cdc2bec50d1e5a1b8a1b9c2e508121b9214acb3d103e2cda140c031001e01040288c73188e0ea43eb82ed1f821f9426985db107638cc14089cf166e38041b986e90e9621844478845052a2f6c188895f018a154429480a70ada035c585811b0b6215d4444800b0e02085a1b9cc47001e0a0459b8e0100820ea43f28e33006228043eb883b167615f414a86b9139e311c1d487e51f82134c3a08051118631cc1768bdb06222ebc14880a708da11ac4228d1510f20dca2bec031001e311c1d487e505022cdc70089cf008238cc7e084d300a231cc1768561052a298c7504295868a3292140c00f0082311c1d487e51c6600c45008bff05020d1456842818752311c5ff89d314321f942f68fc109a61d0402888c318e60bb45ed82070522212403485610d4a1b7a09bc8c31d6e1c5409b40698b72295c0f491668063003c3628c47008200c459e8b37103e3f040cb878507521f942da85db0e82230c17684cf00d20f8492a82610e721ec43db82951fca3a5479693250d8d01a60078811102a1ecc2868acf1e5a0d1436340318d8a010447c88c3188e0ea43eb82ed00d244fc140881f0bc21f9c3a081970f0a133c24c8543102240cc0188d988a870bb41d488c30f0a133c007804107c24cb492a8bbf096a12ac13082950f623452267c73b0e6e09843d88d8f06fd0a063eb804100d231cc1d48b470502084c261c903086b0d1499b4281988e0ea414087e70bd617b44e98a19001e01444a382ed109210d451386a90ac216dc52b82690e4510d64e98c4707520a043f385eb0bda01444248861109a227442285e700822d1c50c87d700d2230c63982ed0e1a4cdc1a28bdb0622082c5dd8a571b9210d2140c7d7008201a489f8c73168e4bcc54f82e513a62864362805111860ea41768741032e1d3c3a687850f464cdc0b983450e762f6c4848261041604de169838280d3003c362804118e6311c1d48fc10fca2ffc0cb8e330f0a4bcc54f8afb0e823d82020c069188e010403b83a90fce065c3a087bf019e02a4461878518de0a52034c07700b601040678a010f7e02a463980691f7a30ac1948bdb137a0a042f08a9c80d31f5c02080cf00b60bb41d48c7301521efc2ed8069175604dc2618a2680d316646d180690fa1130e02d82ed15f211c6299895e826f176c02087bf019e02a403b88c3026e330c3c28e0910220f840dd925504c233e47a586670a1a1cfc3db86bf0d8203842b841378bb601040548077118604da22ec041015201dc4618c4707523f043f28741032e176c09b44359d7a158215ac29120f210d214ac2b5101d04de3df80cf1986)))) (q (q (ReplayFast.packedGroup 6 0x81c0208c4707520dd413088191f821f943a085db1c421e7417282e30f0e14542878513032e4b840bc86e500ce11a44b7828d0baa03c42a38f8f01721652146c0c7188e20647e0829107521f94269802900a231cc3eb82ed194632841a88bb91a42352c6fb83770bf909860208c73151209845918ccb15ad09860208a890a46031c1038051118631cc62383a905da2b5c67783e70686050c92a81e905120a340bc8b4f137a2a9417289450f4e1e943a087870fce2d542ed85d504c10a36544862d0c9e19547118b3d16620b942998df3154905e629182c71c421b94171846d20464b8403340c7817e010463983a91206031c0bc828d25562a22163c769192a408c970428d817e01041d48c731206031c0bc828d110a2a92146c7d7017e010406390c92132076416382ed075231cc4818315018a05e45128027067e01444618c4705ca363413c83e124aa433c0b680a303e602c45ea82cf1316132412b879f16aa08743a0826304d21f9c0e58b2301c641ca0e5c0270bf2154c0e5884883e707646c68a25188e304c0c981b720de2c4c2d2859f16462cc429585611f1207cc3f5887d1092053c14685e70fcd0b1e05f804105da0ea46398903062a0314063817916ba28943eb90c92132009c19f88c3182624d41848375169e2b5c6778341068605b40518aa515120b940ec842b223e0b1c0c981b720de16942cf8b2300462cc42958d610ac2391c2f386ab18810b1e54481d905ca10ac9448b4f01622f5416786a71512031416a85a504ae1e7c163807b003e3ccc2b942d5969e008c33f86d284f30764084928883c716e42fe41798612206487a41098a4638843d28e2300f63c62063cc7305da0ea418a8027120601444618c471f821f942698179018e1b14084827910623a8443f886305aa0d442b0871506fe0e0c0cf80a303c6053a16ac051188e0ea43f28fc109a631cc1768315004e031c362817904f23a8408480bf0082230c5ae8ad70ac20f9c16a4307988e3f0402088c305da158467582d58e2a495213ccc7305da0ea418a8c470fca05e47e08903017e0104461828d10d60e0c0cf80a304f2179c183814f10fa22f41fa8b5d07ce0b521facc7305da0ea462387e5118621ac13c85f107c2240c185c3091c760d14185427998e60bb41d483151186311c7e0828d0706028c435819f07c21f940bc8903061209e41a283511c76035c42f8879029e2ffc185cad1158e160c8bb42d599d60d5213ccc4700820bb4461886b017e0fd45ae410998e60bb41d48315188e1f940bc8fc11206010402888c30aa6029c084828d10d60e0c0cf85b9029e21f443082788213029c2a9817909a6009c418886304f1031e63982ed07520c5462387e502f2009c4818041018e154c053810904f3035c1a892aa8213311c1d487e51f82134c05f805111860bb442f886310f220c4725828d10d62d4c1c183eb0b72053a063cc7305da0ea418a8c470fca05e47e084d3004e240c02080510ac204241a880c7144a2d3c75e928e82130bb46238fc1032e1c3463983a9062a240c02083090212451c5a741e39dfe035a084cc4707521f940bc8fc109a6009c02888c305da392c7238831109a21fc431889d177609b42f38108835719e42fe4109988e3e2c1d487e51f82230c1768553019615840a7819f24aa433c0d5810880d3311c1d487e50bda3f04269805111860bb403481e2842731ec92a41e3856a1582066c051188e0ea47e087e50bda033437441cb93ba158209bcc471f8215443a583a91a7e1f942ed84d30cf2014463982ed17de2f6c18880c10bfa03143748eb70ada223c2d280cd000627cc1858216819b134c02888c307520bb406680690ac1033635b874b026d02fe018800f188e0ea406687410fce176c05f81cb0426078c16a85970f2a2812109c1cb188e0ea406687410fce176c01882130cba1e3413c4213839602fc2948c47075203343a087e70bb600c40078041118631cc1768375262e0c6440a83e107fe433c2dc821316790c6698b8318839702fc62383a9019a1d043f385db0062003c3fb87d7011a195c50d931703960c663c584011e31072e01887f7017e0b5404640bf85da03342b08c4707521d043f3800f017e1abc3538e6d0ea62c7c2f38b38817f0bb406681cb0ac20dd40188c4707521d043f380bf0bb631cc18c82bf07fa4c5c40a83ff04250ff632e827984f20b743d242798cba0ff4271879b0d1a1a4413c43198d5e1a9c57f875315f909e613c80671e4a15b415fd05b01c5084e05885230d321694202917725c20c4464a80c50ae2291c273831883970bb40208031188e0ea43a087e7017e003c16a844f16aa15843a986a7169d02fe2ed87850f161e343ca865d01621a7c0e58c95017d0336018800f00820bb40668213057e113c4af800f167a1e2c2968b23186e18fc63e42bf84261e2c3c680b1019a00c400782ed057e18fc1ff841b12be30dc0f142bf80620afc63e84c2857f0afc06642958f1a197414a44c3801e412429984718dfa2c2a227c62b1679106e20d895e87c728944ef8b7084c3251c4618a2513be2cf456b8eb70292052c16983e30e921de2109c0cd00621fdc0208c7307520bb418482d5042609843d984711662113c4af831109860232238c041001e0bb426784711679133e01882610f660b5400787f718e60ea417682bf011a) (q (ReplayFast.packedGroup 6 0x2a946c683e1219e050c1b182e52512031c1038c4707521f5c176830906ea033405c816902e2051c1ee87e7167a0aa4365856104f2095c3cf810517aa18fc83781bb26d630bc7d940cd91860f8486782ed015e393a05cc0a3018e230c02081d9154a36341f09255051207a486780bf144a01446238c1307520bb41ba80b9019a064c0dd81230fce176c34e8c39020a0a8c59141238e9a0a32082c5a50b3e4792066c1d9154a3634165840c8147031c461804103b22a946c683e124aa433c103802900a20ea417680a2817301045528363018e081c17282568147028c0b680c503b236341b182e503e609e45ea825680e31f5c05f804100d243240298a25014e031c0148051118631cc60983a905da083410480b9067e0c4456b80c519de0f9c0b680a324aa2c4c08285a50b3e2c8c598852b1f1220c44268845136a21fc44e8b85060631ec06680710bce053a082c3a900a20104063820700a601a43eb80bf2192084463982ed01720cfc18888c315ae33bc0b683e724aa028c5a7810519522d52082c0c5041208345128c47020a1f9c2ed81cb092e0b542f58b3c820b28943a4871505aa33f42b040cd841208345128029182634f416a40b9808202fc06380a700a61f5c03490c9049e076402888c318e6304c1d482ed15ae33bc1a08311018a05b40518f2b01ee13d445c88db049e3cac07b8a2500522c4c02781410b4a167c5918b310a5611dc7c489b480d301040298a25014e031c01480511186311c1d48fc10fca0a4426980b9020a49540f48069049e08447508715018e00a46238fc107521f94269829100a2211405f80410fae0bb418480cd0ac245a473381aa80d3311c7e083a90fca134c0638291005201444248041144a0bb415a806900da1582082c0c70052311c7e083a90fca134c1488051014e014c05c8831117e218c020811b18e60bb41f38ceb056a0d5418885610aa64aca05cc041118631cc1d487d705da0c241ba81690bee05c40608b4707020cfc0ec83e12621014e4618c73188e0ea417688190fca014c2fb817101820e041f0830a80a7311c40c8fc107521f9426980c7052200a402888c305da20c4424884d10fe223c44e80b91fb6093c15a856100a603c4036800703d20dfc1c183eb029d01b60638c471f820a441d487e509a60144014884d113a2124447883110fe230c17682171a7e09b4057814f00e2067c1094053800201b40018a19042e014c69f81048173031c0148c4710323f041d487e509a60a44028883110fe211405388c305da0c2433c81d902f20ad409b85611c7636341f09255219e07a405785b90bfa053c0368e66814f010462383a90fae02e485f81231fb6093c053819517fe28640784195988e0ea402087d7217e1f9441d85511fb6093c7e084d3018e0a440148051118631cc1768a81166e0d446fb8dc91a4220c4424819512d621fc4478d3f04c1029e05c80410fae42fc0918fdb188e0ea43f28fc10e82031c1038c130b66029c36286e508aa071c1b980410fae42fc7ed824f188e3f041d487e509a6031c148802900a2230c63982ed163a29f40ce8e0106a2372469086e9106225ac447887f04c3300c10b8df9027d029e2d98123188e0ea402087d7017242fc3f28fc1018e304c0cb870d014e42b4368819d038f17c464e8a82833b31cc1d48a7d06a237240ca40a7988e01043eb80b9217e3f040cb870d0b66048c7ed824f07521f9426980c7052200a402888c318e60bb42a8917706220304418884d056a218c44e85611776029c0cacc471f820ea43f284d3018e0a440148051118631cc17683511bee20c442685fd1d4221fc44e8d21041609b44b5814f180637e2091cc4700821f5c05c90bf1f820ea43f284d3018e00a405f805105da2a247198b470b66380409182b50ac22b5c0638029188e3f041d487e509a60a44028883110fe0104461830906ea33bc057814f033a069c1ea41238612093c8b440b98082098454480b900820ea462380c7040e08445a78c7305da27241a68311018a2c4c0238dc91bee0824014805111862b5c67782d502462cf42f587e70e821d2416341239646289433c8f3d166246ac07f88b910ea236c0918477032a071a16acb230422083451286790052311c4da8909167a17f479e87e71662349475040b9808209845448ad7068609840208a8918e60ea4176831101a237246fb8a25017219e4063802900a2230c6238ad719de0f9c92a81e905120b543f38307109217f4447882d0b72085c3558560860f311c1d482ed00a2010406380b904c231cc5448df71b920c440688b2311862b5c67783e724aa07a414482d50fce176c062830906ea13042f58b3d060e21f444c814f00e2069c07e8c7b1aea264410d43078a822894014888f105a085c21786c51e610b5655282e5144a081c3a08f61009a09647ee8193051a1d343a48b4f058f0abc5aa428d805220c442482b510fe20b42b08539029d098633c8c73188e0ea440c87e502f245dc0f1c0c1026f0bb402880c70052311c1d487e51f82134c15a85610a520a44426889d0cf2230c63983110aa617f407885b90006283c09b826c82f3031c62388191f820a441d487e509a600a402888c318e60bb49798d4b069e433c18880c11d420c1c2a981e281e3031c6238fc105220ea43f284d30052014403487548173148c0438679018e) (ReplayFast.packedGroup 6 0x2bcc393848c84db3d7c26d8e76845f024c56c4229a2fe2bb2109c73f0a1a3b8a085c771021508360e6810f027500de5df803682cb05942c8412b821a04ea08ec3b523dd036e0fd80db0d7608ba085c0db064501be00082bb18522d8a01dc81d023900e6788832d1e1d00de98b80b080030004509820d18de283c3e0803b006e00e43e787cd14160cfc2d0870113e627dc6ab89ff13f60bac517403da5ea36c2002c22906ae0b94501825f04ae000c84f936b009a04ac493400386ae08a4172825f14060f245e886bb2126036c02640018216285c2998039007a08341098587122e22ec0008a2d0f7e000c4fb87011415000e3e7833f1aae366c4fd4001841a00f401d810b142e14cc01c86410b0e244c49f8c21121e23e4623806f000a000c000899d04da28640498a29103617842df85c1052237443f2874f0e9a05bc4d642918216285c2998039007a19042c38913127e09b450c8093145200ec610890f11f2311c4ce826084db00f401d810b142e14cc01c86410b0e244c49f829104da1bd2148c03d0076042c50b8533007219042c38913127e30845108775051a287437c8a0a851b1ae43a983a70f3a148c796873684db00f401d810b142e14cc01c86410b0e244c49f8c211442245c45d87ab0d4e28743a98a070c6627cc4ff8339067e0d0c1a387cf13f632c44fb426180aa206c2f08dd10fca16fc2e08293098e05bc75042138c8218bc03680cf1431042e085820d944a1bf4505410b821608343198a06841b012c4ff88ed067e3204062803b006e00e401e89f31a7204843d6890d10dd042e025800f145a00ec01e8a190c6e08344898917196624fc45d8991184228840498a290426206c4f98c8707c227fc0078a2d007600e401e8ddf1ffe27ec08580168427169c5d38a06841b003c5168a190c6e00e401e858484131af435d8e7883eb02040ab80c283e7394c55c41e384fe09dc0ad8151095e019a0efc0851865072e0e380930eb62d3a0e3c09311b9048e4d3810119ed03a600b80e91322263c6ba804106c103a65ba89390ffd031e5668a7515962b3c06886411af9030641d8b3319262c945b588e6812b18bc6ef409198562bea012c055004a00dc5c3405580aa29940488a55009602542d181ca812b0154532809114aa012c0608a690dd6071c52880c701d228d452c8123230a24a460189630eea0274522409183be071c52880c70122025429981e314b2048c3428a3c83c7077c08d80c114d2071c528805514ca03a451a80cf14da19040e585a3149a292402685e708fa2e7c65b8a5d01a24e9c51c41cb80aa072c53241df80aa29940748a351462077c18d8a5883bf071c528805514ca28c40ef804b14aa29340608a690bce031c04888d31491077e02a8a650b4e072e0748a35202629120e3ca4501d228d402a8c1514c9031e02a8a65018e015453280e9146a29141b281c714b2206c6f18a6c838f015453280e9146a291480982e506ca033c18d88ed0b3a29b45188a49009a29340258a5104be295437c847d0bce190452e8cb70452034451c40c180aa03020d5c96d12d6311c60187e31a362f2a0cec7651e7e2e5461187ee821307641b1858325163b640848ef2832b0b946474179899228fa0b8c61319c105766d78dc70f162b7a0a7c053186105164048e81063105061dd87b51fa63a043f7413f82aa019a09bc7b30b4a41cc0738e92824718bc31b86ea81e3149476c83ff0cba02c434f84e9247103a63808a48819b18543b29082818f024c53440c18126299205fc15d0ca6174a03ec6b903bd01b6871809316be029c03e80bf164e2c5c0369173063616745468adb166a3a143e7887300962b0c23e8b4101a234bc5ce8efc817f012c16240b98dba1b7c236821d044e263403340a780da168c3e68fd911d9028e10e822710f501b603e806d03e901c61b480e91d363d8c535856f1d9a322a036c06d0b4e013403e8b0506ca0b945fe809d059a0972036cb2700fa2c14051811b0b422cd4053840700e22d7c0368c2b10e62b0a053c0a30b4223fa051c5ad0f8201f46158b04811b11f407f834316f632d47d68d2f08ee4a6473792fc80e3374c58b406d8fae45cc56d82eb00e247ac03682e518560d943a987670be61f045ac86af162e2cd41b282e508fa023404e82cf04b9023659a804b011a38e45b6407195b60bac8b9831b0b46167458b8a8d164e2cd4046834301fe12443ee89e912022dec65a889f0de234ba036c7d708ca47aa034cc950ed24682029c0bf00a20104454405180a201a462383a9008202fc02990990fca31cc18490691c823f6c0bc81e280a3311c1d48041017e014c84c87e518e6093c0289325018101466238041017e014c84c8fc107521f9426980c7052200a402888c305da20c415a887f0ac201c41f58a0701e201b4003813e80e3311c1d487e5018e230c92a90cf03d216e4036406980822c04029c0c70052081c05f804100a2230c6238c1307521f5c176830906ea029c0298069219207640388aa505ca0d8c6c6928907c2428492a90cf03d20a2405180b9169e085c446889104f2095c5ea81bb019a213417d8123015e052c59e8137164617e42ae41378c0230e2091c1d91b1a0b941b1825704f22f540c98879144a2094484814e819b28940b48145028e32544128b3d0dca10bc237860121b902e6461804103b2))) (q (q (ReplayFast.packedGroup 6 0x1f0404c87bf0f6a1ecc3d8807d054632049b485a3017e426c8d9815f03361b0c15482a7053a0e6409c8f651a5202d4852820483371f0404c807d26d20a8c05f909b0b463204074813996c2268a074c17f0f663d947498ec9016902fe03e809b8f8202642d1936905461ec404d87531eca11b465480b909fe25a405f409b8f8202642d1809b063623b41af897a81371f0404c85a326d2026c09e81cf1475026e3e0809926d20a8c3d985a30f6225ec5238e89234a1bdc6dc408992ca020e57d8bf715ed01f603e80830ed2020c03e87b10dbe0a7c4c04083810601f43e080990f7e1ecc3d8903b01121b7c074909b08da11ac033862502ae05640a9856d043a1f2c2248349081a3862044c07d010603b43e080992076024c3d987410136426c236846b0db61b0c03387cb0b4e055c0ac808917ca3a92044c05b0f7e01b400b83e706fa050c3da87b10112447c1428e19040a2c0c4bb8235211a40244b0409b8e8201f404180ed0f82026481d80930f7e1ed43d987b11dd615ac06287cb0b4e1b84242849f141a175c51980b109ba12f40dd81af1ce2007c6088427002e2c0c4bb809b155d03b63e0809920761ecc07681390bae426c26e927282731f0404c903b0f661ec436187cb140604e491b8eeb123e02d47528d230ba104e63da846d0db63d5a076c7c101321ec436f822301d2426c23581571d1503a63d886dc810701f43e080990f6a1ecc3d88753055e020c81d91d503363a94258806701d203ac11181f502ae1a0c92340e98f82026403e87b30ea61ec4041903b03363a9425891d5055e0b1c03387bf045a358c83081591ab6470a041c07d0ea60abc3df87b5044e08ac14c8221054a2e0c0458d6280fb1ec409c807d0f0e03a4032875901da020c39e82970f4d020e09c807d0dee1dd404987bf00da1ed43d987330106057c1d0839f07c206ec1d185d30bb63e6c9914083827201f43998a4709721e1c074806501da1d643c4877501261f0404c805b0f7e01b43d9801716ea263c62382150ad615bc2ed80830066027490740838f8202643da87b100fe087c102824b06be020a10ac7bf0f6a1f2c3d382e1053e0a84190803281d304e403e86f70eea024c3e0809900b61efc03687b5207646942588a470e664a440338923246e039c48d862d002e03a45088ab5156208bc4c8407d82721f0404c87b30f620854129903b04ba3a942e8873700fa32b212ec7b10272094c85487c1013240ec02d87bf00da085400b83e7012605cc5239291246e039c0198d8b0f3a02743168741160644945f442538f621d644b8873902e6444210ac7c101321ed43d987b10966266434490a902b2175c5d6818b252104e610a813926a508563e08a1e8273024c991805500021efc0368637057a1f0404c805b0f6a1ecc0cb89a3049e031c4b28991131e24dc6598c4704a604e4657836925ae1f843f180170bb617dc2fa83a315fa15ac22a8a470da63a941038029051e02244228c3303fa095c170828303ca08545209266845f32cc94c822e84a7169c09cc13914f608be37c8a84827318dc30f8e2a818f404c6b5836505ca398c12e804d19a1016e02d822e813b0274809836505ca1e2412e407d9ae6007c799405ba5a21f04162893915a21efc0368acd0f622b2402d8ad50ea601f49168787159e094c39b8d0f0bc212647d5890e80fb016c56a8753074e031c56482c515a21f0456687bf00da1ed43d88ea905aa04e4072829100fa18e46bd42d5959e259c6878775104504e6063805b15aa0e9c235875319521efc03682c515a2206c3da87b102720a2c81d803312d23b24152808b002d04e6063805b15aa0e9c235846d0ea632a416287c10f663a9409c82c78f6a1ecc30c8227043a1a0c2e7806701c2030a02dc055058a2b443e08acd018e2b2423e87bf00da206c49c89b70f6a1ecc3d886af0eee4b3c4c8898f132a1c04659893d188e251c4978a911e2e041c37a847501ca2b3c555828b00b63804525884d00b222744788e5f0e4a34ac24c84ed1d490b1606387bf00da1f0456687b50f66168c16282c725a232543a980691592185c56a88b308fa15b43578acf04a6062c0c286410d3a1a8c5b68c450a4633ec1be42c7818e1ec456492d101721182027c7b10dba11b423580bf0dbe168c3df87c10f6a1ecc0b382c720463a4c2b6891b030a013a163c7bf0f6a0a9414f8be107320fdc3c940bf8f821ecc3d88d150e720a8c37b80bf1d920c920e7c1cf0ded0b1606385a31a4e2b1a148cc951d15031e56487c1159a1efc036804b159e190456585e7144626dc3da87b108fa2e7c8ec821911ce2b4c4878cb3018a115422f8c4711f226442e0816d05222b1c0638aab056b453c36e876720c90a4602a86410fca1f846c3900c818f012c3e08acd0f7e01b4563881b15a22b2423e8633018d086623e8cb682732de4548404f8a1219dc34e4041a09e073c3e080cf009e142433b8040809f1ec434a818919ce19ec0334041a09e073c3ea80930f62142435080b10f2a0b2436e86df008208647ea848a8083033c579804f0f6a408c2b482a502722f845cd80f706fa005c499833f155e010445a8a5e839f16a43e08093019e1ec40438167039e4e8c14886a10d3a1e5415189a319521b744b48f2d0e790a8e300809885231f142d4804f0c66073c3da8653037606e40da813913e2) (ReplayFast.packedGroup 6 0x104511805b00e62ca454e8ab706ca2c2c23e80f50ed618cc0268a8104b634bc103890f18e63152039c0a30f7e01dc3e0806d0f6201cc55a8ac115622a3c32085e708fa404c8ec8b9f11ce16a44898abb08aa013449f86dd0ea62af45fe8235184101ce05180770082016c3e0807316662a6c1b280f50ed618cc0268a7f04b603441038efd18363152039c05b0f7e01b40398b15152e179c009831b14f501ce3df806d0c82016c17580a300fa01dc3e0804114461ec423e91d91dce41b423f890f0d5e1acc639800d16a22d5c3a986df0c66081c0c3400d9826318447c86410bce014c77e8f890246034c00682c511e221fc03940a3808202e409b80a303ee1f0403e8a2303b6267c4878c1318c2245c45d88f900b63374108870104822c2c58a8a7b0bce3bf42df80ff068e155c06483390866131417a83508423010403b80b9134604dc05181f70f8201f451181db133e243c60987b50f622a745538ca11dfa155c0628455056907de05c87c11701076e3df80b900fa1f040368b810c82390c2c941378c6601da089c91d130626442e085bf14220dca05cc077202601dc2d4804d06b60b945fe825f03ee4dac1268661252d028e3df804100ee01f43e08a2300b601b43da87b11632386c583847d013603944298b1f002e1a9c8c4409b80822e4a046c2a703e901de6a191e7013201dc3e0807d0082288c02d87bf00da1ed43d880e503fe2be453c8af5155e243c320801305d6257c6ae85db14362bfc1d1823880ef0c6c6a1404f84a607d2020c07d0f661ec42d1808d0136013c03b831b00d204dc36e86df1d9211ac14f80dd0f3e01042b64077809e026c04688ed067e024c2d1807d00b61efc03687c10f6a1ecc3d8804d209e02e43a98c950c2e15b4051818b030a1a8c34e85230f3618b433b82591c2208d400b8b7d067643e445a88b900ee236c108404f8136168c03e805b0f7e1f04319901303b60a34120804f156a29cc55882c308fa3412027c7c10f7e016c03e808d013618cc2d19013012649340ed828d11da0cfc03682eb174222d46ba80771322005c027811316122c2c9a78924851b2a6c2c98a8f14e22a5c70f8d672531076e3e087bf00da016c03e809b0c66168c80983e7002e013c0ee81db02262c2458882c30d5e1eba108cab5156e343c55841dd85d618d20edc5a32026026c31a88bb0b46404c31988ed067e016c3e081db161229ec54b80ff11dd076e2d1901300b61efc03683e7002e013c319807d0f82044e1e980bf85861c0423e8a71154603fc35784f2809f026c046807d051a1d4c6548969009d026e04685a30f661ec47448290811b023404d85a31a4e350a04dc35f11d902663e08af6811b023418d86331a8502362d181130b46026c8728977011a408c2ed87bf00b601b43da8099155e29e4320853305d63dac45083e116fa24746c88e6481371f045968af70f82026a046c5a30f8202345968af70137404c81b408d811a0c6c4d1408d80b6168c3d9856d018a0264299849f011a2abc57e897714f20bac35380ff01361eba046c7b30b4615b424f87bf00da01f42b580c5013202348098e8f0a660ca402d82eb017e03fc5388a8504221a9c64840bf80b60bac04d89170f5e161c353847d161d026e02d82eb0f7e01b43da883d11760c4419b84f507460f841cd80168133168c03e8b3915f2404c0ed408d8c5a190434e869915f207640eb85251f3d01f6046809b00fa1f0404c808d1a6a1efc0368e27013a02fc063caa710362a7a05fc07d0f7e01b405f881b183102fe3e08099011a34d48b2408d80fa1f043df8093011a0a8c71380bf2026031c92641399cc62a0a063c07d0f7e01b440d87c1011a0a8c71380bf20264d9a05fc07d0f7e1f0404682a3013240ec71382e30c121f2c2d383db00f60772046c09300fa1efc05f80c7027247aa02ac05501190f8e02a83e288930154750441b80aa39d2000c00100aa1d0a203c00100aa2782202c00100aa242a200c055000212821f8c00100aa0fc21fec00113990026000805500110fd60008dec87ab015400087188793015400089b486ef000402a865086e701544ae436980aa1f7a1b0c0550dd10d5e02a8ba286ab0004520435180023a1a099c00102650d3e02a88cc869b0154000864a85a7000402a82d28693000402a8ef0864b000402a88d686430154820431980aa40fa185c00100aa132a183c0011e810c0e02a8df48573000415c42fb8002399a0d8c05503610b560008d92858f0004277400d80020032162c001105d0b0602a80011c910af6000805510c90abe000882c854f00044124285800201545b7425d8002015442a425380aa0004428423b80020154419422f80020154425422180aa20c210fc0551099016602a8058842b0154424420580aa20aa0fac0551089073e00084f68337015411d417f80aa000442340ed8002015447440e980aa2eca063c7c1013202fc06389a2817f01f43e080990f7e1ecc3d880bf1c4e398c07487cb01da15c484d846d180a05fc64a8bd11c62019a0bfc18102b2054c70c842d05821032076c0e90f9601f43df80bf0f8202647138e630f62159c36e93630dc21d9c64a80ed1ce218940c284851466356c21340e980fa1efc05f87c10132389c73187b30ad615b43ea909b06b6127a05fc7c1013232049b485a3213603a40bf8c9480fb)) (q (ReplayFast.packedGroup 6 0x2ccc3df806d00822cac40d807d17562ca405189cb00122c62051ce630129026e04a83670f82024c0068b330f7e01b40208b2b103601f471c805b0f62263c50888031b0e1ffc00b83e1165e1dd404d905707721d5c6dc809d82e61e7204dc7b50f6235c413b89150736109c70c81cd1b7239cc033409581361f040068095156a01043da87b1161216b431c82910df22cb204dc7c1001a02546938ab4812b1f040068b09012a404c1e940958f7e01b43e0807d001a2ca40208b2b01262ccc02d881b1c72272c5d58a7f161200446c38b2f0b5a02741e9401186860bac40d8991131e26546ba8c47125e03f457287e5060e0fb46fe824712c100363df807d01261f040208e3900b6028c17580a9001a2d24008809b151648f4026924d19b6025204dc5a710762c9491e88e720da030422a86af074e2d5a008c093001a404c926400d8152028c3df807d0f82010471c805b00da003408380770022206c09c40778aa2169c53d8a83135601ba008c7bf00fa02a4299806d114a016c05182eb0f82010471c847f138a1f1c08e80111072040c08080770576097415786b316da02e45cc40779322263c4508c4711f2242435987e10fca16fc15783b1075e131c10a401181461efc3e0807d008238e402d82eb00da02a429989c5023a003404d834100222d1404e8a9e802314cc02d82eb0f7e01b43da8921002e01dc2b088a31142263c4798983002101de29987bf0f8201f40208e3900da01dc487898f146e161a03bc5330f7e01f43e080411c72016c03687b5188e23e43f285c10746050c774839b13220f846ba8cb300ed026e05187bf0f8201f40208e3900b60bac03680a90a66271408e83090f6a048c4908017025e311c63988f90ac238046e887e515ca463c2e085bf098e0e8c0fa81431dd20e6c4c883e1013504be45a890f131e0ce42c386f312c5048e05187bf0f8201f40208e3900b60bac03680a90a66271408e81230d4e158480988b520560ce2091c04113a61efc3e0807d1c72016c175806d0a662714586847d0b0e243c6238c7311f215843f087e514c616fc26383b108910476083800d015201f402087b30f62176c51385e10ada15ac54180e7023a2d0c3a98f6508da345406e827500cd04768099388820f028c054805b05d61efc03e87c1008238e403680ff0686041c051805b068603fc00680a90a660bac3df87c100fa010471c806d10361604487891712be22ec5a28339013a40aa083c5330b0200fc48789170ac222ec377833881cb0bac29989c50686046c6d080b913aa243c3538c4711f20982037c81b0bc201bc4878cb3188e24b44c887e515ca0fd2037c2eb0bc202e440d8533020e11ec78680bb00de263c4ca8c47125e380457285df1cc101be080881b05d6321c15d8013065a09744558861055e07ac72683130762035a006c0a30152016c3df807d01261f04020883b0019004e40d892d00dd003629982eb1c7201b423f801301ca206c8b88bc5161a243c2b0895f0d660032072c533114a039458e9187160e32cc4ad8cbb132230a40cc83ed05a9039606489d3178a002448740c9824614cc45282eb08fe02e41fe8c510d661a9c0e782af18160aec12e401380da046c00985ad20262e4a05cc81b0a663d9c2b088a107de243c495898f1b4201ba054c05b01460bac3df807d01261f040208e3900da2cdc59f881b0152288c41d8b1b138a3abc59d83fd1ac211545858b9f074e2ce2054c07d0082028c3df87c11c72016c585847d1cc62a0402687011bbe336c54e40a380fa1ed43d880a9156e028c31c82911a8a2ce2051c09300fa02a459f8041166e1efc3e08e3900b601b45118b1b0146243c6598c13188e0c2a054c0a906b614cc3df807d01261f040208e3900da1ed405c80c910362c5468c8cb31322039440383e119d20ed46cf87d5229e109c0978c0481cb1efc020809300da032440d8b1521de031c04987c1247a010403e87b50f62027407280c081930104586804101261efc03687b50f620f1c07280c78e02031a05cc7bf00fa1f040208e3900b601b405c8b0d01921ffc4c88cb3253204e45e240c986b61efc03e87c1008238e402d806d0f6a1ec43ba805d019232cc4c88e7b10060ed44cc8e5107c2453c6cf8427030a189405a84af1b7103265869299178a2a0c04e8118817314cc3df807d01261f040208e3900b601b405c87ff1322263c6598d191b422c544e18a7b1cc6000458340b986b614cc3df807d01261f040208e3900b601b43ba80b9162a4d3c2f080c91256263c6668c87002e0f841da8950819317843df807d0f82010471c87b1188e23e42df849918d61cda05cc35b0a661efc03e87c1008238e402d806d0f6a1ec468c8cbb121e0f841f388f9002e2ddc08e8c4b076a050c70c83990b8e07e414c8283093236e2054c5330f7e01f404987c1008238e402d806d0f6a1ec45608ab921a217845588d191976243c65983e711f2264400b85bf0c46258c7748499157a1dd41dc8db881473464585409b996635d435986b1054e040403bc5ff0b0d01ce55a8533156d010604987c100fa016c3df806d014601041278073026e493403b870116122c2c6338a7a80ef1c0455840738082093c04d4041814601dc3e0807d0082288c3df806d00e62c6470d8b2515662a644298b07002e11f40548c7080e7028c03b87c100fa) (ReplayFast.packedGroup 6 0x16fc2e08a6705b71f9424c81430e820e8c41f4133853217c4036881b0c621ffc162870d1bf60aec2968133161e3e247d18557050a116447588fb094e16fc62988f30ea2261c14987e4826737ec31882bb0a5a22c44e186a71f4604ca162d34f1162430215ac9d7089104ce099825c8547034400042a180121f3a14fc00917cd0a76025818685332bec586800918564d5214bc5ad1b550a46049823c851b0abc44c425f82b60e6a12dcbeb09e909568118572847b2c54499800919e107ce0428403182103ce35d84470db9020e17f8f82809303cc04187f70091020e036800904aa020a079c08300122f9c0f980c701060024316825b1c723acc00b845d127622d41768fbd011608f46f280f312720ca43578ba107c220543ba857b1361096e04180091856003c036862d018e022c11e854101e6097c00b87771272090437d90b103e60bac1a0896107c200246de825b198a05ec2358eaa84b71ee412d408b810618b4600808b00d901260248e388117022c00b87f7010600240638be7185600ca045c7f71c720024316808b00950a0e44b828484eb032c069808c84bf031c019425b8d76058493d40f3953e03cc54d423d968a2cbc079c6370c5e01b40078186811701f42a0906106f21bdc3ac8277250e03cc39d808b02e644b2063c083047a096c036881b0fae002461580c71619096e11e800904ab18b44098805101d08f60378239903e037a118c3ff110508263db8208843b1edc2b64215849a07f43c487388423245456242038f46148c2928d51016107de03282e304ee39dc11840b39e9602cc6d141eb80121f320e0c0090381077e0048d5683b7002461541998d7200243a986df0dba0874235817b1989064e35d86bd0f6e325436a80e102aa15c403d839a830f2be4004825482cf1d4c39b85030f390506337817a82730bf47674137868e2e8209ac5c111f2243a097c26704c61002059c0b3128504a6043808505ce007c12641278bee1a02091c00905fa09fc66241038206129a08ec0e30ae1044603f856c820f09a4169410391d60a12075c0091a61032635c8736818303ac41a932900cd02a6073819080fb1504007808502be3a34054807d003e032408880c105fa30440dd8d07248e17642ed860b077a11448f5836f0f7a0a64004854f067e2c0c0838b008183044403e801f02be1504081860b0afe341c1ae84ad01820f1411e41038222032403e801f01523a340af8541001e040c08e862d0246049c4c78c4702520d742b54129a3d64562093c00f00da47ac4b2412380fa007c088815f010a04740dd8c110f72040c08c80870a82169c091857f0ac6121c2294123822201f404385410b922f942b880c100c23e7208ec08502be0444081811901923a340548d070bb62c0c00791eb017225f46018083001e259403641198a82343416d8cf28207003c08880c91d1a47ac054807d003e057c042854102063434683924705b6176c08c87b502ce04741cf8e05052e1e7a08ec1110206003c0af80851a1a059c92382a105521e7a08ccc35021e2c048ad8de0822301f42a0858909721afc2bf903b04ee45141548ec08207003c74680a901922c0487591eb02be064c081862d216e341c2ed8107906e02e2081cb03160243ac8f58bfb160a43ac8f5831d15fe2abc3e4896d188e2bec4df817e81933a340af83f90192341c923860923fa0a7414b83da81fb2d5421a8abc81cb04a4093856e819303241fc8da700fa007c0af8541035e03942bf835d095a15c42b580c120ae47f403082971f3a04d421140e5835e0fe40af903b0c1247f414b851e81930fe403e815f0a8212e42bf9021207609dc8fe40b9832e1f8203ec07d02be02e492382771a0e003c0bd8e6507f2077c03d80c90f621ce43ba860b07463a348f583e10bb630fc58140c982be02e4683817b248e39941fc800f00fa09dc0ef82a100f615042ec87bd0e5e1e7a05cc07d02f615040dd81b9245203942bf407d82f6057c0438541090206ec1d08c9b040602e403e87bc817315040bd8087090206ec0af83a11936080c3de800f0cc61f12054c15f010e150405480c902f602e473283a10f6240ec923857f0372039425e8c9b09ba07e436f40e582be0e6c73284b12386387403340c981921d4c5c191d504ee40ea064c46b0d76007c054815f010a304417e9363248e030600f80850a8240ec141857f0ae23b0425683c50316415c1ef40b99b7a322464d40a982be06ec9238541017202a40af81bb248e06dc2a0911908d61d4c0bd8ec9018502e60af81bb1a0e491c2a085690153021c9b187610d761202051c08102c2175a04cc1cf1005025608880c280e31d2c3a481f480df2d1c59890b30c5e003c59e405b9c762a949988ad68083088c712400d87f60502004c09300122c0c004804115f6025408d800d00821efc049800923d601f43e08e3900b601b44df8af9181214cc0378af50192044c6598f1715e501be03e800915f226fc04a811b001a01043df87c11c72016c036855100e22abc0378af280e302542d3809300821ed43d980710231025602087bf00121f040498b03001a47ac03e8e3900b601b43e3809915f2025457d809b8bc203945574099801229e204ac309001a01043df8093001247ac03e805b00da03fc57c8afb1e1a32cc4c8897e801b0264004c09b012a046c3e08093001a))))) (q (q (q (ReplayFast.packedGroup 6 0xde403e800f07c2431c2058e7d0402341c2eb84b9063603ac03e80b30ccd0806007806d0012150403c823d0bb6180481d91eb250e08041d1807b0fca38d44be85c91806200c02485991f26162a0eec2ab03b90c6e07185a71b090c2e0128aae8613260c6598f1115ed0c1e6e88afa85ff02e414842db8ad603ec2b840d781ae0c52165c01715d90b1e0368b5c858b128c24e808c85833d4c61942b58eea1d4c35c809d813a1cda157c6c11f690a8635d8e9c853b25b44b58c47180605fc3ff400d87760fec0068813102228ac52187971bad0a5e39b81730f410a3e1f68f80807b1d2c1d58dce806f1f0c01e87c31da600da145c81d259d06d66e591c3036a060400d41f3836a07ca08ecf5b08da1b8c111831f0239091e0ad86f683770b3c0dd85150161090e706908283c70bac762413f84fa09dc0f180b10956404409f41ff87ee15320f8c6b3055d061e0c384711679078640c87c912d62684180804e8223038c08841db80fa47540bd8161074228cc13e80b0815725b447c8c470bc237446e080aa838306bc37e8ad6835f2b2423081db158d059e4968983132230a433e87e10fca0b1c266832081ab311c47c8f86814b2c040528b55265a1e3c06a86a50d4e059c5a740d5801e2c0499680a516aa3f941fd8229167a2cc4299806f0ac2243c68c8b12814b003c59e8b0107f62bb4114932d09da0f845a389df177e2cc403785330d5e02946268b5b1c66035448e89490582178c07685bf0b820eac3ed8721093a05240fa877b04a503560078b3d0a660fec11488a0814b003c59e8b310a662c0403783fb15da08a456b932d09da0f845a389df164621042b087af114622845b6905d121e23cc16084310b0202ec05285e301da040406a885f10c6094c153822104860a3c42740d596022b5c598800f167a14cc03783fb04522bb42b0890f0b0204045a388a311e6178c60f867507c2277c42088a1058234dc3fb81af01aa266c1d48820835f21045918b3d166214cc0378b4713be158445188a11a6e243c60f88f30582160433a80a50bc6040411083a501a906663e18bbf1b8e02c46d89046829b14b44af4119835e2f4c0f08063030a06242d38fa0814b12742f285be813725d4497896b18063172035c2e52515015617284211ec100c62fa874914cd0096018813300da1f5c8f58af301722bd4012859915ee11f402485a714f24a6c53c89bf0612245c65988bb13221e043ff8ac712ee0bac7778ddf08fe1bbc074853716d900c605c8af5004a166457b81330092169c5798afb0612002400781870a663c5c02a890f15fa00c400b87cf158e0dac175819902990156007818715ee14cc23e8ee7158d00966a18af301722bd44df813315f60c2400487d71b56070403691eb14f225dc56382eb0136061c2a080a50bb617d42fb80b30ada012457b80c508fa015494c80ff1bbe3e44453886f1966091c1f7806b024226441d787810049029605c8af51b56026c0c3854123ce0294607828b0ad5029605c8af50a822b1c175813315f62bcc0e08a7900da0c244bb87d723d626fc004846b014a012457b81f108fa01546ef8c891f2225f4494824715fe0fbc3f28a4b060d029623585410382013403680090aee02cc4a1817b19120a2c81d8e0b014a1b6417081190596096204dc0b915ea04cc3eb8dab158e01b40e08a7923d62bec18487c70c62026c6378af683bb09fc6e588b71ced04ce07580f595ea02e60998009185a04cc067806d0fae002405c8af315ee1f342d48a790aa200240258187143611f43208cb70e0203444348a94817303d409980cf00da15440048c2b0096061c3e68be70b522e043328641133e243c6098efd017207740efcabd01a22a1a0eec95f0e02077454840f58012077c5f3813303fe03d4067806d0aa2012c0c385e715e62bdc1d3864108fa115447341ff981a04ca0efc0f50ea6154402581870bce1ae409980090f9a1b7436f85a90b3a11548839097120232d43fe80cf00da002461581fe81eb268c0ef813301ea479a125c0b10a46195476d41fb8d721fa413f8d030e720b34125419f89323d7a099c13300122f9c015838f1a8505364af8afe826700ac099814d0fe22aba0a6c02b029a37940998dd5065215440078331002e305c3808b72829b04cc015800f0aa21f5c6d583310b4225dc5c74133826600ac004814d1f7633d462d414d805633d457941338aa20a5c01540c98d721d4c77b40b99562034453d402b8aa20a740648995125e2644482898f0a5a02e414c85f10aae17c40368c4714ce18c429688f90b7e131c40d87e5052617040b787410d8a00ac22a81f504c21b9436e88791b9a07ec35d88a1013e0dec0a68f790001032614c806d0c6214b42d980b9103615442f880090192155c22a83a712ca2f9c15083671b0e1872064c06d0c6214b440d85f11202241446c898314ce1f9414985c102de1d042df84c70932200c3ff82bb033e1dd438784fb0192113205cc353030e4b4414c806d0c6214b440d85f1026626444c78905188e23e453380b90fca16fc2e084c70e1a05bc14982b51162270c10f86a7119e228467682eb076504ce14c806d0c6214b440d85f110061ffc50883e10eea005c0998901120a23644c185bf0b82299c16d80b8826701b414c881b0c62284400b87ff0eea200c1f0852d0be20b14099891d1306) (q (ReplayFast.packedGroup 6 0x27e42d185a7017a2e5c33681bd031206142b84021804201dc243402181221cb43a08021005e0e5c1c5817b0012007c717807d04ee3954337846700ce024c11e80b30ac61f32059c18700121f3400485a30ace022c0c881bf0232205c7138307130e028e4978c7f15f501de03b8021005e05ec17e809104ee007c71780e3014611142b88bcf0615028e048872d004200bc1cb838b0012007c717807d052203ac5cb806d030e1d043368e270a2e0c1c28c8987125e3e5457d4077812602443968021005e05ec004801f1c5e01f411e87410f72061c6dc818d030a028c03b8af68147002433785670f9901de00484730a22141440b820100da389c6f88ddd060d0086048802f072e05ec17e87b90012007c717807d04fa3bec075866d03d6169c05e80211f3a06140de80b1096a01dc39b4021801200bc3dc801f1c5e038c048827700fa05ec07581eb0b4e02f477d866d072e09f4010857101461cdc25784b500ce434c00a40a3801201de3a985ca8043007c717809104ee002403e802f02f60e2c17e80eb03d6169c77d866d087a08f4045806d072e0ba40c3827d035e119c2b18447088a2da40338c2b0322072405885170a321e6c212833f004214cc4cf8077122e32cc45d892d06723e548154021804229bc595402f8012007c717809100fa09f40718a09198a32ac39a80a3073600bc18d8113022215ac2b68f6f09be45ec0598489012622dc77d815b022e427433641178a2e06f400a41138126168c2cc823d0116002400f8e2f012201f40c38cc5141200bc18d80a30d4a038c65581af022e030c19e89f11df601b40898077165a30ac81b40778b4603fc03b8a728227168c2cc823d0116061c08981ae822f168c2cc823d0116002400f8e2f012201f40c38cc5141200bc18d80a30d4a038c65581af01ee045c0dc881723ce2ddc089c1130bc22eac55c82eb02c500be00f80a307360e8c0048e2f198a1a940718cab1412024403e818704ee176c0c78bcf2046019c11e811d005e030c0db80f70d06205c03681131c4e0c243f2411380da08f40458187003e06bc0048b77185605f44d990d1156a01cc488811282fb0bac70b81638a664d642c0402f812209f408e80150012007c717807d04ee2f3c051839b031e019c272902301c6282419e917b01ba15944f88efb02b606f4017866c82b7002420e87d0823b002400f8e2f012201f413b8bcf01460e6c0c780672046331439a80e31412021c0ad833d22f615944f88efb023a14440d6415b81c60c7c06140a38122002400f8e2f198a1cd40718a0900fa09f413b8155016a056c03380b1036e058c81184e10145058e004801f1c5e33140718a09016a024413b815500ce06dc13e815b01621cd403e821d0ae2168c26f80a38912145c6ff866c80fb09f413b807d20c240ec058850d1466028c1cb8d808123007c71780090122048c3dc8e5d02f5048e50481610741024600f8e2f001202440918131941202d41d041238246024400f8e2f01c61ee417e817b0e7e111c2b585a71f3a127c3c841238122007c79a81311c1238bc64f87391eb60f1482b87b90d7e02d44f8409182460244098c4e909b61cea048c01f02463cd40484123803e38bc07180090ae238a4612409180ce266400f80671c5e038c3dc86b91c0e024405bc0eb0c4d02466128570803f02dc00f839500120e4c504809101c6058405a815503660aac704873b024612ec79684db0ae1048e863850d178502de004801f07260244504816101c632ac0aa80b5072a0e240ff914f0f0e30ac7048c2503ee1cec0b185708123002400f839314120e541bc86c10a822e2c0318d15026200241bc853f016e0fec2a0843d00da08f400f8b8b072618e40ff818302fa061c29486c114120e540a183e1035e2f3410984990a06080471c85c7123a23e46ba898f1ca2206c8688be301222a0c59582eb06522e9205bc01f072a00241bc85410726282436081b305563b8c1098cc3218d007e00481bb016e048c1bc827f1d3e007c73b8eed03fe024c45b401f82463a7c00f83b91c11007e0918e9f171a1d041d1800906f214fc13f86c1003e06ec1f0832d0676436c3c7821319850cee11e808b00da47ac5f4432d824606ec13f86c1003e033c86381311dc509b613f807b04d9048e0498123016e0c2e185823c8247038c05b81bb030e0f84004843d03fe0fe41fd823d00da0cb471b81230d4a0e8c82b840f178212ac3e88c43022e168c3368555023a206c2f08e68865b07fc0048a090d7e12d41c887870e7d048e1fd81bb07f207fc071800902f6322471b839f04ee1cac39a87310246030c73184d5022d0c7e07181b7022e169c768831a836f166468b4123801203848bd8067023a141c2888123204615940d6c5450cd9048e00484eb0ace151420b866c823b31b429090aa816f002417e8a09023a0ed48a78e9f016e0cf208ec1bb030e0f0411e800907c206dc3db852901c614fc0918e9f1eb60efc28e877520fa0aac0d6840300da2d944c788f91c1209b47af811d0932135c100808b179216fa100c5a30d3506de00482fd14120de48f98dad067a030c0db820105560c7c13b83871e410c7e1b7873b205e3d6a155cae91cf9080639a836f1eb6136c26c8570837700242a08379040215040ff89ef096e182481d85d920ae09dc0dd839f0f724c6a100c0090a82) (ReplayFast.packedGroup 6 0x206c55a80731975007e00a80870cf2007c03681af030e166401280170012023c049823d1242206c7fe408785fe021c6068b1d0b3200ac0128009011e4d52043c2ff00120a640438d311565021e0c380cf00da0bfc0438015002e0a44029890f1a1e00aa043c015002e0a4402988b5019e01b4012800916322f8c2d18a7f035e1f441f3834306ca241a015c02b05fe2c1a015c02b004200ac584802500da105400a80171562021c586802b1612009462183650522022e40d8fda810f00ac5848025002a005c00482911d7e2f8c0d7837d1562310c53d83e700a60d9445a8137152d00ae0128015002e00240158b0d019e0a445f18c750b4601b40d787d114f60df455883e7067e014c7b4402b804a00245f181af0056005400b82f3152e29ec07f8347010e061c786891711761c72043c015002e003c04980a7047a206c12d407988fa14cc5b64077801e061a024ccb302cd0116390812f0e3d008600f802100122a6c6158af6804326c400fc5991b550056010802b170201dc0128021003e024c11e8049008a02e401581af05d60054004807915462a644d78be3152e29c405f9299001e029c659807d932210144b14079812608f405c8bb1004a00245f180790e0229ea03cc1af048201141a080770042007c049823d009200ac175801501fe377c38083391f7e2c446ba895f13220b0c00780a7269e258a03bc02b003e4d9a012c045004a0a42015c2910056011200fc009052204cc05c801f10a60d945fc401f801234c400f4045801201145578d571a8501160048c2b053e18d201fc1f918c900be141826a805700246158024804331bc010802b05fe214a015cc6f181a024c198823d00562e4a010cc6f012603d411e401b81fe058a00ac01b002a007e14880b91725006e00d829101720054429813280370054049823d0172006c4298a991d46024c11e80b9002a006c42980090d721d4c010806d003e1dd439c82af04ee2f9c1168ca88043006c0048fb0803f024c11e80b9002a2c74025870d083e206c3ff898f188e23e40108093047a02e400a801b10a61d4c0fd80091baa007c0228dbc804302e420f86c5163a271c0c38a2304c1007e049823d0172005400d88530ea61ae436e86df0012152c0fd8cab012208b200dc093047a02e457a801580f201dc00f801501c6470c2a08dcb0302006c0438143036a061c294802f004208f403e803f180238247af806d01161dd424c8f2d0b8e23e44c787ff10360e9c9a9407d80ee00bc11e808b002a15040c3801f01c6470c6e58181028606d413f852900421dd40048139102601b418e898f11f238240cf85c680ef007c00a80e3238615046e58181003606a413681b523ed00fe8e18dcb0302077200ac02100120de400a8247002a007c0048a090d7e0e5c01f873d088e01dc79a844080ef00540048a09072e1afc01f873d088e12bc1bc807d05fa01dc16d80790c4d01de00a800914120e5c35f803f0e7a111c17e85a30ade01dc7ce403f9c12008400a81510ded005600483790042007c05b8a0905fa0054394839d055201ec01f846708d6019c8fe823303161e243cb856d049a1f3c1b68d12807f15c42b5818b01f50056004801f004202dc5048379002a0234051856f0ae201e42d1803e8147119c0488066807f002403e802f141200842b18627095e00fa046c00906f2007c01080b700fa061c00a8a0905fa0ba435f842f005e3e742d3807700f208f404580a3016609dc39980670982119c0a0856b0dba176c3c284730eea00245f1806d035e14cc11e87c7063a389c4c8898f1b2e325c65988a111f20a4c57e85870b821ab441c810102de0232059c6bf073a1cf45ec84470ad501f603e8b82814700bc0048be315ed01de0048be302660a4200ac009003e008405b86bf06f200bc00a818d01ce06140ed80bd01d601da01fc1410a26121a00ac009003e008405b8015088e1ccc79a8570802b00843c28009005e007c01080b70d7e00fc2d380bd0b460de439e807d030e28241c591790eea01b43368e39002a1fcc0c8823d037e1bdc0e4831d1c4e028c4ca40158ac606240a081bd0a26005201fc00906f2007c01080b70d7e1cf403e8061005e15b48118189007e01de3c2866d037a1bda01fc187005e008407b81150f0a1dd400487d100da0d9c713803f15ed00be010801f001214fc1bc802f00ee02cc0aa80b6816714fc2cc89f900c2018c00486bf08d6111c222882922f216442c5813d01ce41cc62b810f0a2a19ca03bc02f001214fc1bc8021003e01dc03381b7016602d405bc17b1b1238da05ac0090a7e00bc03b8067036e282435f846705fa1b740888f9c816702d450486bf095e473a03bc02f001214fc1bc8599003e09dc03b856b1b4604c4048c7b902f6111c8a240778012007c29f8599005e01dc1e1827700ca024473287b902f645145c1880d0896189c2c8854901ca1f42048c009003e14fc2cc802f00ee0f0c13b806506f20e3409180b680ef09dc1cc839d0f7205ec8a28b8308960592017c53f0b32008400f872920c60e7470480611e6a1b0a010c01f1c5e038c0488277005e1ee40bd80210b3201dc059806713f211ac2228829022334b44d140b389d2333a03bc73716d212bc4fc8066804302440178397071605ec3dc8009003e38bc03e827d04ee038c010873716d212bc25a8067002a))) (q (ReplayFast.packedGroup 6 0x1d0404680b702460bac04783b50092020c2ed83d100fe03cc077803e81e71d040068087024602dc175808f0092020c1e8807f05d244ac13f8741001a021c09180b705d6023c024808307a201fc2ed83b5011a1eb4067806509ca09ec91080ef82860a64051806f01dd01fe123823d00ce08ac900827322260a8403f4083809200340438123016e0bac04783b505ee0bd404682e9019e02f405f87411f6e02d40418077035e0b1c08080f3024e17dc03882a7085e04d41cd8187049a14340ff413582b2058435e82231bce09cc90040f3835e18b4126813f02b203cc74586bd02c1049e05e874905d60bcc06780bf0012361c64b8995064224bc0e18126810702dc175808f02461d047db80b5011a1eb406785e1010600dc61e80a300de050c077c1351b41020e05e80b702460bac04787411f6e02d406785e10e920bcc04687ad017e0b1c080863102ce32cc6b280a30532002464b816f0641012604880cf016e0bac04781230e8209b47db80b50be20034043841101b20ed404687ad05d2012404180ef064e00fc0a18299014601bc09a8f008533033c01b82c70202002414c40838122033c175808f0e823edc05a85f1017a1d243a5800d05ee0bd4179808d010e02fc03b82c70202002412082af058618b431e863b1e2609341f680828093024406780b50be202340248091019e02d42f882eb011e0ed404687ad05d203bc76f8327014601bc01f8f01028604d2077c091019e02d42f8808f0f5a02fc06280ef0ab230f448282c7020218c40b3404980ee06d41638101009109b605b800d010e048c175808f082203641da874104da2f7c05a426d8bb6024400682eb011e0bdc17a82f3011a021c06780bd017e1f5c3a5874904da01dc163810100120904157863d0c760b0c78983e107da367c041c11d01de10bc041816085871eb44c8898f120a24f462385590aae30843f2843106ed0abe3a48d87192e2654190892f203d012617580cf017e028c03780491e010a663d686311bd61ffa006c7410d8a044c006820b0595084e1098066807f0dbc6da803e8417375c036400d8d8a003408987410416033c163863105310aae10881c901610a6603682918fde1fb41098c2284171d0405e86c50226003414c82ab058e002414880b70d52086c4c888ab07ce3fe44cb87470e8a02fc047820b05f607d436789a884171aa4134820b048a213a155c06d05da2f7c04742998d8a0a6408942a98efa1c44154851b07060dfc0a381b0820f201c7fc898f0a72230c1c0810706fd0aa63be877f0e1e170c0a48147009d0a7e47c88c30bc6051c16c400d8d8a044c0068299812201ce626806c801b003403980a2801b1b1406780770bba14cc05e81130e8e1aa42ba806f0d9a358482e890111b216fc65c8299001a01b214cc2cb05f20052148cbdf00d903562f3852d01a908de72c808e831708dc54740ab903e14cc4b680ab0e9241d209dc363085a062c09d403b8c6e00ea012c2af0049003601b800c850701843ae427f8b66189a13ac5b30c5109b62d9862084bf16cc25d425b8b6612fa0c3c5d7030d09362e9818682c305840c3415782ae061a123c609030d08f63068186846718440c342298b9a061a0a9c153030d05660ac818682bf057c0c3421d895a061a109c60f030d084633181868403194c0c341fb8c9e061a0fcc64d030d07de303818683d718140c341e38c06061a0eec601030d076e25b81868393197c0c341bb8952061a0dcc4b9030d06de2588186810302040c341b58a8e061a0d7c541030d06ae40c81aa835b0d140f141a9874e210a0d3cbed1c8903ae07591ae83271ee40c9419f90320c02010c54b004106460138274831b18c46e6402980520f22006c61b0019062616b80be81bf037c0674185a66e02da0bed3350595059699c80a282c7495c059415ba28e021a0a8cd330121050687a82c6827f17440c3413d8baa061a09cc5d9030d0086086802080a32844028898e8013002486140a58012029207ec00901f904ce00490ea80b7002402d406f801201ba098c0091f4d04be0048ea682470024114411d80120f8a082c0090209046600481a6822f00246df411580123852011c0090045044e0048dba8223002499641018012432207dc009220903d6004913281d7002489d40e7801242fa072c0091e7503660048aa4819f00245a340bf8012277a05ec00916a902e60048370816f002456b40b580122d6a059c0091625029e00485b0814700245984093801216ba048c0091645023e0048abe811b0024544408b80121f12043c009169d003e007801f9bde0024405400f81161ae43c287530e6e003c3ce85231e5a007c99980b108064c0a00fc08b0f0a1d4c04386b90e6e003c00f87530d721b7c73583a681171ae43c287530e6e05cc2bc40878ea6150a039c009006e2c02036c0091601012e17882c4805705ec12f40258e7204fc39b402181b2030a00fc21102b9005e3c680b0802b00244ef8aed16aa052c0a382c48013009414f802b004a005400b8009003e003c049804b00da08f461580eb26b64d5200fc2ff010e007c1488ab3005600940108de514a5008600a80170cf20094004806d1856022a00fc093010e1f1c00f82c7004a08f40048c2b030e00ac00a801700423c5c48780530c69007e00f8087030e00ac00a8017035e0f9c049823d1242) (q (ReplayFast.packedGroup 6 0x140974003812214ac05181f90a520b2c1f380b5074603dc0a181811fda0e044628d75020e03a42c7808f0b3e000c046813701b1041e048852b014607e429487b1020e078c09f91070db9041e03382a517a103de0fc82cb07ce02d409c824d03c6063c83280ef07ba023c1528053116a03dc3d88bd081ef165407b858a81ff0d0c04640f78b3e03dc0468343066d03be225889281d30b2c0a18fed219e163c462859f1156332c04640cd80da001c3a087ef079a301a060c6b70321010e2968d6911421adc38a871305a6171201fc8c513220e041bf8149028e1c4413381f5100e190c129402980da00fc0038741008603a4014806300ca14943098e930d3213ac7b281af0a1a096a014c0e9017a1d0401f8043000e033405a874900521b941528e7104a900a605b8029011a082436e4029823600a4051853f0ade27e40608c851eee1b72014c0b3017a00a402340e98e8200fc02180b3016e001c05e85970b4a028c04680e91cae02d43a4804701de00a2023c47d0e0234bc06c890f000a415404740299cae02d429487ad0a6614d429b807703ba15c406280290182023a014c0ff01660d0c01488a7115e2dec43a8ba50242047c1f08047037e313c06c40299bee0c4c103802902160362074c5a5011a165c05180e90a6601dc14882c7016a03bc82b90650596023c1f38053209903a607480ef8e02065406c40e98b4a02342cb80a3019a415c83280b50596023c029890f1b49010e01f80b3016e001c05f874108da033405a80ef0b2e1694051808d01fe041c1d1905720ca0b2c091808f00a60d0c45a890f23562e947e88477058e0f9403b853300863c6c07441078166169404685970146158c05b810705ca03ca083c0ff1c421e7c3d38be50d1a1a5c214842d022207fc167833f058e0b2c05891ab036622e46f4813c81df00fc23680070e8203bc08382c7024e317c24d81ef0161049e17182dd2046019c32e81d70d39041e05987f7020e03cc085c06b05ca3d840268793059a0962083c7f708da1b6407982e51ec20f5c3c982cf1bb503ce38080d881df02f4003803f016e03cc35780ee81e711b406680b520ca023c82b82cb00a6263c05e8077035e0774163856d043618b434c8c390a46127c5f2813c81df02cc05b874101de0b1c079865d0f1a1c0408340f388da033405a82bf20ca023c82b82cb00a6243c05980f3011a042c6c180a30a663692085c5270f161062079c6e7147e148c1528111052a2052077c46d019a02d4832808f20ae0b2c029898f116a048c1d180b3016e02fc3a080ef0c5a190405180f301ee163429387010a26041e7b080d881e7023c05b8fff09ea08d419f805b06860b940bc808c81df0f9c3a4874b020e28443ec82a8807f001c3a08f290225001e05e86af000e0b1c03b803f00da00dc03cc06f016601e405140c385ca102436e409f8b7e235434040999dae0232030c0cf017e028c0378098800f001c036400d8f4e1e4c3cf82cf05920e741cc81590f7234041eb40078e82027c1058741001a021c01f8007025e018405e80910fee01cc04f8411011e093c00480cf016a02dc35780bf0186263c7898fa31bf60fb411d8253050a23c40388f8b0762034c4c18985115635a4450894b062a0ae40f48d2a818717c43a4874b017e304c623895f1f1601c41b0820505f623f40618f131f4637ec1f682848187091405f8991132a24f44978c210e16124c247855f0cfa1a1c068863d0835027e03682cb0e820034043803f000e04bc03080bd0d5e00243fb8091019e01cc04f80b50be2001404780f51d620ea44c285310a5e325c7cd894b0c7a18ec041c3e90105027e3a08290810708ec08e88f103a901ce148810080c302f435780090fee0244067852d0c6227147fc810104160b2c02fc3e7016d001e006808700da01cc00382cb0012039c05a812f000a023c008c053131e2dd405b400780e602d4073806d001a021c01f80cf017a00240088007014601bc96789911aea017c8628411011a036405b8241265d017e967898f188e264449e80bf011e38044e2807106c20d5447e805f0e1611f46108245016d001e05a8575025e1abc1ba8551017e1d04002808f01b605ec003800b013e058403f8991131e0184450407f835e1ffc789862d07c209341cd824720ad018635787490e96311c4a38e0100e2088444a853d087e10ec383400b8d7a2e42003c08f0e921d2c2a880bf0e8224ec623895f1c020184038800700162222030c93f13261ffc31e8fa31e2624ec4a386af06ea0184017843f0e4901860d786af06ea02fc49d893f188e251c4c987ff1e263e8c316863d005e1c94695849911e204fc02c807f1c02023a017c2b3005d004607380b5019e188c4c7895f121214a4299853b01460044097405f8e0202ca008c623131e311c04380bf0e8200140478e0100e20a9c0f2805f01b605ec00880b300c2020c04686dd0b360374236856d1d5a030a008c5e10c6202fc08680b7011a004405940db8d7611ac36e40618bc218c405f8011016d017e002808f0bc218c405f806500c2089c1eb80b30542020c086805e810702cc2f08631017e3ddc2cd805f816e004404640418466084a01fc06d024602dc175808f001a021c01f8e2504560d641da82e90646104406d87410082042c4bc805e80930bac05b403f8f5a0ba40068087019e) (ReplayFast.packedGroup 6 0x4ae06d800b01ba04aa09ad28b0fea0b7c5de41278e6e26640db8066823b016c00a8f61026503fe0d780db0016028206bc7ff1ab219f200ac01502b6035c381816281af0054057c0b30df2056a054c1170a1603fc0474015823e005203dcc9503a60ee42134015802a1b143a0811700b604cc19f808f05d60d0c04680a902820b943b28769192a1d9c3a980b503a6047407e80af01ce01ac1d1807b0302035c3f381270c5a28fc0a885e7014a0932093c765016a02a40a0813300b600540478117068632543a9808d03a603f46c681ff0596014c4c7821a81af1d9405a808f002a04cc02d81170686023464a81d3067e1b1417580a902821d9c3a982e5023a03f40578d8d03fe0b2c029898f01ce01ac03d83a302d21da405f898312fa24145fa80fb24aa098c134826701ae201c3be871b114214a415e810500d21a740a881f90a56028a06bc08f00a6263c4878133022e0d0c046805b00d601ec05980bf0c5a1fe451f869d02a2167c0828f89014611ec10283d4815f05a404680bf0e82093c09381ff0596014c1d48fc1211a26244c78be913060684131826904ce200428088ab04a60a1438d885f111a228410b82b9015e035a093c1d3189104460a9824c81531d9409980150222016c19f82e50ece17ca052c76b010100563a0811700b604cc19f82e50eca32543b3875302d203f400a80a50152023c067834304f20232054c05b02660b9408b833f0a160d1413c8ab8814b050407e805b02660b9408b811f0cf2039c19f808f016a0d0c04681d3014a047405481c900123c4c3578cbd131e24642ed8053093204f40ac82ca823b0f841f3842320ae0b2a054c67900de028c4018be9131e0e8c18683a9188e256416587e1012205642ed80a8814b00245eb401589da1d0419f8077046e1e2c1a285f30f4a02fc05a83e107f602cc28c85230596033c05285e11ba22624846898504d2098c133801502960524142811d08ae081200bc2e51ec2388400b411f8dfa058a08bc1c102c5044e014808103b607ec09f4107876e0ee474940f998460f3c1dd8c8d0ab6149488f90811dba090a07bc1ff073502860b0824c812f343c051402983c607dc03340078a46143c97090fe8007000c03680f70052001a01fc1e303ee025a014c411025d001e0368007000600fc3a0802903c607dc82b809780ce0b8c71087a703fe4822014c0b7011e00fc03b82c700da001c00180f719fe02d400480bd0e960dd40148091017e1d0405083e1023e044c0468097115a24fc4a580f903ae1abc62c85290a56028c0fc824d027e041c7058c2108e616543d89107123d03e608b812101f202c482b82dd191d045e0af820103a209340da811682270764090812701620804089869f0a4a415a093c1d902470b7464792a28243148c0fd869e823f00fc03b82c7016e02841f783ed07c2023c0368007000603dc67f80b5017a02fc3a083a3076201c412984ed01f2076477080b10227057c100839b0f76093207cc0f90162010c0e880b9084d03e603b82dd084a003405c40a18e82001c001806d01ee00fc67f80b5018202dc04782eb00ee0b1c00480bd0e9600a404880bf022602841d187db076220044b08071132235d46b48337023e023462a80f903ce0a9a08fc06b025d030604780b700b60d0c172808d1c4207fc2c140a185d633fc05a87490e9601dc16380bf0226025c188808d01a6076403880b310ce0304050852b020a028c0fc869c81430bac1888097113e1ebc4508ff9120222ec4c88335066e20044e081a50fb2064405084591ac1030635a80c0822701dc1638375017e22b4453894b18062dec40383350c5a31dc083c5290f5214c4297813f09321c9472f81ed051903de036803f0006001c3a0811303d63e92077c2ad04d500fe001803f016a186c00340e987da094a01fc03f025d03360698e3c80870b940e88c8f0a3d00fe0cb803f0006001c3a0806d05ca323c3c990571dc2042c0eb820e807f000c0038029032e02dc05e8741007e0bac047815d196204ba01fc6af0122179c296889f120201b40cc80a301220fec0978583000a023468f808e800700a404880b7000e02f43a082cb024601b40668113016a000c03b852d0d5e227c453812f05ca001462f808f0222332c2c1808c800702f406680b50e921d2c09182cb0052024405b80bf058e0f9c00185e70086264401f87db075a2dd4508850100e21dfc32282528007000c16580b7058e0f9c05e80cd016a1d243a5811300da048c0148091000e19e400486af1cfe257c7fc889f11161ebc3ed87d91276263c48088c919de0dfc0d0871704d2099c0748575069a13f437a824101b20014059808f01de11640c8855881df1574221819081d3024405f80a30c8e0f54102816d0ab1000e0038029012214ac05181f90f5214a416580b7058e0f9c06680b5022601b409180bd017e1d0400180e90f620024083813f049a12640a18e1301de05a403882fb04d20e144a6872481df0b2c7f683e700ce03bc1eb858d01b2167c07b81370119041e1f381e303ee019c1eb82e301b203dc5d08137067e4a2404640f7916a014c8cf808e81d314ac05181f90a5203a409c824d03c607dc03380ef05c616542c58cd90b3e1a4c9a89327190503a629580a303f214a405b80e900c6075c0fb869d027e167c077921e81d30b2c1f380e9011e)))) (q (q (ReplayFast.packedGroup 6 0x4f20adc2470eae01ca0abc1db0271054e155813882a320643cc404580d6011482b414b8b2e07740fc8c3902050526020923c82531bdc3ce879f0a4604a20a3c7c9028325b40298adc827b25d4497896b180625b46238dd10bc21d0406b402b805602c2088c201022104d60eb8086825709f400e412985ba02c2078c52d01e1047e0208ad881a70ec42fd80d311ed03361d885fb019900560ac8e090029047657b8cb516f6300c295819f060a19241028285035a2b1a08bc7c9017600044b640878772045a03ecb030083010403e8cff026a021a020c11d00fa255c020411d810e04a4020807d07962fcc8214041823e04f402081cb017901060208077027a023c05b82eb023a01e63578078808304f40e5813d058e023c05b82eb019e04ac16580410c62008e01180bc825705043b2812a828304f4043c1c7010d04f609a807d0eca04a466f8bf318460f3427286dd19ca1b9209ac1292085008e00486af004504ce37f8a928257375c03e401980322472094c07d033a007a08fcc4d00f903b640e80ec823b00dc03e404180fa0a443b68c8d0082338a08bc1ff0851045635c814703b60a0a00ec1b505560072082c5db0499007600e824d02be02c2081c1b5027e09347c9914081fb14b470740f9a2461c82078c90903e21582076c5dd0c6214b44b6896b12ea026c60988f9180624bc07685570b7e0aec6af8433020503be1d18db481db17bc13840e79b0e2d12060c31902e902ee0c489b2815f057c100824c8153055c12640a18102028203ecdb300d901ce0db8187002b00540af86f680b72fec79787ff0c622caa02bc187047e0932022c1d90b4a05c201cc0bf04ba066c47186f50e02120a011c0910a5a1c3400180bf111622847fc894b123a0fac39080450bd203b200ec1db027d00560ac80651b8a0582009c039023e0074011806f002601dc0a080a300b604cc17280a9022e02cc08e8775002a1bdc039847d00ae2642039c80707c2220a00ac01300ee050407e811f026604743ba80b300720074011806f019e028c04780bf002a045c23e805700fa02d46eb80ee80af32cc49e80570b0900e608e80150046004c03b813300e6047c05987a9003a01bc0a080a30eea1ffc4c88cb31a31008e0098077003a047c0518117011e0bac00a80a900b604cc19f81d919a6160c1d180f9016a00e42ed802903ba0a9414d81510a56008c6b0905d120a1a944c187e700061cf488386a70dca021a011c4550dca008a01cc13300b600547b0811f02660cfc02d80a919a6076400980770b0603e405a808f0072415c1658053131e447c1f0801502821dd41678807016218b40d9869d187204f40829107015e1a9435386dd010d02be3ba811f02660cfc02d80a919a6076400980770b0603e405a808f0072415c1658053127602cc00e80a3022e0bac23e84f300af0cbc37a403983c6428409081fe8027016c09982e5023e02a419f8013016a00e40ec8cd30b06308c07880f88073047c00e8013016a072c07e86af022e023c17580788027007402d8133022e047c04780150152046c02b8141015e0b2c07380c1019e17843eb81010146190429980bf002632cc05d8039131e265462388f9031a41d44978e0115ca09843a68e608183047c00a80c10265004e4c880a30c821f5c06781010bc237ec00940e7823e02bc1658133002a045c04782eb003a030403c40af823e0074051813300b602a400a8117011e015c0a0864100a6263c1f38e03100d015e17280358462005a00ec133006e016c099811f002a02a419f8057006a007405740638b3e160c66982e50dee1e1c31f865907f208342c690a11ce204a412b401d8b3e160c0ec82e51ec204ac4c582790dee18fc6bc820d0b1a04ec00e82e6806b047c19f813300b602a400a805703960504172808f022e0404031803480cb06e435f8736806b0b9401a87a080c7072c08080cf016a1dd437b87870296073408782cb03fe108c1d18063037a057c2f086310229018e08080cf016a18b410885e1022900d60e580b505ca023c0b983db00c6019429080e70596052c3ba803481cf0b940ff803511061bda01ac73b1b7207f435c803504ad015e0a080fd023e04cc0018575022e023c17580a900121abc02b82cb01de1f5c0a580530752039c40d898f03b2167c10d862d0d3a176c3f385bb130a25f408cc94b17ea1c7c390811909f2099c1a640ef823e0054054805b026602d407781d9026a03e42c140ef8266047c05a82cb00b60b9400a80a9067e05242168425039a03ba0a4c11f019e04cc05a80fd028200240018117017e00541d1829107ce1abc318821b131e230c4a3829f19de052402240ef8826447c20687f51aa6420202bc11f0266016c172833f00ae1d8c05a40578282016c09982e5002a02a43eb805701ce07642c1859f03fe0fdc284820280af050408f80090266000c07e80b3011e0054054811b022e016c02b80c1019d015e37c808706ea1abc2ba82eb017e2f5c02b8991131e228462389471496380401887e11f321c84110821f02a610dc44e80ef0555015e5eb86af1bf63e8c4008d8706560fb4316828504a623ac44081530fc226144a5871f188e3e8c495893b1842124c23c8687038a015c25241538bb617c407f80908297014c800414784ee45140ff822923f904de0ed81fe8227076c1418f5f0225) (q (ReplayFast.packedGroup 6 0x20401e401d82022fec08080210022214c018801d168a01744e981731572039c5e587c912da25cc623893f1f16350452581f515a20bac147895f0606018e17d824518410076429803113a605cc55c801f0d721d4c3e4896b18062dec56882eb051e19c400e85e70a5a045c6af845b064900762ba81b5002a101c1f0802b0f120aac00e807f007900ae00a91c30e721cdc093806504fa076c1dc802a806315d4172801f0d8a1f244b6897312d624fc6018b7b0062061c0bc8fa300c606043578d871e2618f408f82eb1d8a03042b0823b184214bc47286fd0905018e4ba892f12d6300c38686b90ea603b40da801500c618b401e824d00ff04e426d905680c71ffc06b87750bb604ac39c403192ea24bc4b58c0312e624fc4b68c47182615d41ba82e5027a3e642f88c51036a1d0404d87e504a2035c1d182930c5a00f40288abd15561abc7898031051e03041a7823b184205dc47286fd10ae157a028c96d188e3e642f887e5052625ac6018975125e094404d8c1318a2251c75a826f00b61abc3bb8f13009f257c027805107e214bc1ec82b31a55016e62885f108922b542688f97051e157c06882d4807b005409c81b903b605ec07b402182020084017cab902e6053c573402180220404010802f13662acc0bc8aad157a3b542f8882712da25ac6348167007a1d246238c030c762d9c0d88f12805f0404017814f03021f244b58c0303223c4a017c10115c2065c0af89bb15d63b5404d86af12da25cc4b5829d1826311c49f8c030c7601443f28f1311c2094c13786fd056e118c2b0402180224c2c00f40118042007c047812f00da093c06782c7017e02d408086c500220dd401780a300b202f40018009259e1abc4c8898f127a311c4a38e010062292c0288721040a22544a08e5f184211f4385405981160372017c01106ea033c05f80b50aa215d405b81a505d602f400180090d5e2f5c0178991131e35d44508c47128e38040188a4b00a21c8438f8059112a10fc72f885d015a0ce2017cbd70d5e0bac7d18dfb1e2603a41f6822f00a2260c4c288ab1142252c21b8721005e0a241d7830e80a3380401881be809f25b44b58c4718063804031401185ca033c05a82cb00a6263c00880a3259e258c05380bc80230b2c05a804f00120042027c53f0d721d4c1d3800b01b611b402883d70c5a18c411e80a8804300846d940258c5a2592010c0211d7204040108033009e23d400f87c9026625ac60180250f9225ac60186ff15460a2c54d40258ea600940d7813702b6045411e8066809f00840c580211d7204040108033009e015e37f8162809f037c3e4896d12d6015c6238c0303121d047008dcf0fc23e8c3c183af0bea37ec147804e80af007c099805b0d8a25b44b58975188e300c4978fa30f0637ec1478253129e038402b8dd115ca3e5431184cd0ea1015e4b58c03003e015c35d86bd02c201fc8574063949600c403181f480af007c29f86dd0dbe036c236805712d2415c033839f1d92058202dc15701be007c5fd80258c621d4c35c8c3b0ffe39441f087751332009411682a11bce05ec1dc839a8043016c557805b160a016c03e810100421f244b58c0312da016c00f8053012a022c04480dd8ea60374070c0db02f502560c782b50129027608081991b0e060204ad265031d008602d8aaf00b601f402d8b05003e016c080813101de2bec236846b012a14fc0108741192a015c3189075131e2592010c46d08d602540bd853f00160f6c170806700ae0554318802114c2259204ac17b0a7e1ae43a9809d07ae002c37b815501c20252077c53f074e070c6f0896b18062bec4b2862d0c6203bc64a8159047a0932077c00b01b61b940bd8207044e03ba098c101028d016e72c805b01c71bf40b640a78eea1ae43a9829680b70b9400f81c10262022c053846d08d605ec06e8799038e016c64a81af00ad03763a98cab0016038a053c10102621f244b5801f03820b941d3879900b6318c06e81af07c2029c0e281930ad6091c0e340dd86c60e9c08087c912d6022c0e082e500b6318c0d783e11b7a01ec06d81c701ba091c2b84131803e14fc0d281a90f3204043e4846d03820b940e38c950262015e0ac8056838f0b941ed4131820204c202bc23d00ad06a63cc8101003e070c3e481c1034a0b940e287b90d761af40d48207044e1b5c0778131827a037a077c16101de08f4123806681df04c407f80c5055603bc18b41c58f9225ac601896d18e6311c00f86dd0dc21d0410387e10bb604c4062849f19320c4c5688ad505d204f403fc77700fd070e29f859b041227e46a3405b82021f2409e805d00b507061128101029d06fe52581f4834b1ae43a980c282ff0e7424f875e81d30d2412983ed1001018e6fd817f0ffe200431d80e880a302d402880b68083010403141a1808209d20cfc0411c5906760208cd6830b01040c2417d808205f20b2c04102c9066e0208fee8333010485b4101808204020cbc041234506460208ce8831f01046a740e5808203920c6c0411fad061e02089e2830301045ab40b5808202d20bcc041158105d60208b2482e701045a4416f80822d7a0b6c041162905a60208b3282c70104553415f80822bba0abc53f02be00540ff81c902ad04de0d7801502be04dc0c3415f82b6005482b91fd073609dc0bd8067037208f40c3413d8c62) (ReplayFast.packedGroup 6 0x472017c6ff152900b63a980150d7203940fc81b5049a04e42ed81f7005206e4093827702f61dd416083a107460f847cd807c8043007c0008019004200ae35c8753002a044c0ff802b23861bdc04080af03c604540144021801a009200ec6fd162100360ca800d20ae07dc64a803e803300643cc82c68033001c0008019016a02fc047809105960bb4029890f1276263c03680b3003a028c295847d08f6033401080bd000600243578c2101f2227c158826312020f547c4820480430244051852b016a023c029890f003e02cc8ec862d08f622d41d482ed00421fec017808d012600b42ed869d03a20042017c091016614ac05f80b717420d5c06c86b108b2160c052905d002206cc0824021803e1d4c35c808f016a014c4c7805f10021dd47b087390e6e25a488386e2803b02d404782cb00a6263c45a83a905da024433c801f0aea007405e800300121abc02f8807004202340688311115a0464453402183f207642cf869d016e00a45d08fcd05c6036411a83630991007604881b503f2007c04782cb016602d402988b510e20ea417680bf0d8a1c3402f801d011a034418888a7115e22ac5fa8c1f130603ec0a1824d0bb600a42af87e7050e117c224816b092a049200ec01f0ea602dc5d080d91ec20d8c020401980322abc00c807d01ca051a00cce5901c600640038819003a1f244b680530265007640c8001003e0b940108741192a075c00e87c880430b940008f610f260b3c1668583009a1f2412c896d040e31cc010805306fa35fc53b4019800e032400f4007800e01b40038b05000e000400f802f0032009637f86fd152d00660ee81af01ca1f244b58c03003200c464a8159004a0932018c1dd035e02bc07f862d03f61ffc058877517b900660d781dd003201640ee859703f2040a017c00701ca1f24557814100f90066034800b198d001e000801f0296001c01782cb016a023c16380b30146014c45a898f01e6077400c80b7017a086c8d5862d18720232017c0e302a200ba003c1dd026e0034003402f8002007c0188007005e062a003c14b03ba06bc057800701620b7409a81ff192a022c6de8cc7017210ac212810720ae1a5c347846d09d60874050400783ba06bc29181fb25c204fc64a81bb000d00be01787c8806300040ee801f00321f244b6800d00622bc40298ac2806325ac601802f225e2ab2006c2e5032a415c0068c9503ae0484043402f92da014c112401d9d8e49940d54019832a07740d786b9002204441eb40118ea604a2000c101003e00440008033003a023c163806d0122033c05a85f101b2006405e800300121abc7cc8cbd130626144be8905127a252c60189a70ee63e8c9678d87056618f41f8803905d635a200cc0cf016a17c416580bf0d8a00644c8898f132a24146238eb5125e3e643f283a3075e00ba00cc2cb0ea61ae406780b50be21b147d180b705d637ec06980190062028c030806512c5006629686310ffe0aec3ba87370932027c2df801905a900c60da801500620ee482b8127036e1e240a94031836a013c01e82dd0555007600e8b05003a2bec08080110002007457a803300fa00c456e401d80023ae400088f50002015c0808011000200cc27887c9003e209c00e818b12da311c2f887e507460a4c6098c5112ea24bc3628e01005e25b46098c470be21f941378e01052625ac6018975125e094404d86c500a2053402d403b81a21bfc538401d820200cc09940018022040400e82c700da024406780b50be2023c00f803b06ea000405e800300121abc7cc8cbd17ae260c4c2897d1296300c390871f1f46258c6c382b30932028c316863d07e20a140da8139027e0bac4758159033635a403384c10949000617280cf016a17c405f86c50d721d4c05b82eb00020174051806f00c2073c3ff806587c21dd4015400180ca26444c7890508720002032c6310be21ffc06b877501aa24aa02ec7530d7206d402783a320ae2edc039820709ca1b92027c1b5002a00f474f81c9055608540ff878905a100ee06780b50be2023c00f82cb01ea0bb41d4805313a2260c4c288f7131e081c4a580cb1bf23e8c65480bd00121abc3118f131ad2020a00ec0110202007c362801d164e05bc5a589e7033a2b0c42c8ed508b62bc44b6896b12ea2c146098c47128e3ad45bd892f033e1f9414983a304de00bc5ac86af00e20d844af88d107b20bec078852f15b6091419a8fad03460fcc03a877b04c900be3868449099a134433e85570c5a14a4296803c803b007457d8011003a00bc0808af500fa00c63e4801f0d8a209c557896d188e17c43f283a3052625ac6018975125e094404d8c1318a2251c1ba8eb504de00ec57b803115fe440c35787770c46013a018c975125e25b4609870d01da112400a81b5099a134474f867d0abe18b406280d1027229e40dc817b1d7500be080802f02021f244b68c47155e008403e85f101d500860ba805315c1007600881010042214c00e87c912da304c6608031157205cc5958bed15a21f244b58cb5180619244b68c471f1631cc147834b14c60782018c101002200743e4896b18060084429837505ca007c3628031013a00ec09e8051156900c608087c912da304c6608975125e25ac65a8c03188e1c343a980ed006205a40cc818d023e321c15d833306d100c600a85f10fca035c1d1862d1d3e))) (q (q (ReplayFast.packedGroup 5 0x2d400c80070002007c00180a30c82002404885e70166086406880150119002600680030032000400f80b3001202cc01180f28007000400682c7011e0064003801f016600840488027011a034400180110013010c0794003816a3bf44808bc70a5a02fc05e800300121abc6a6889f0e3e0ebc1d882ef0095009e0598015802a03ca010c01f0002006401380290b2e14fc08380270ebe33542b580b103fe11b416e812d026a47b40bf400d9b661e6472c80190002003400f80430049003600380e300320034015811b01c62064010802d822e13c2006c00d0032000400f80250047065402c82e520ae00b430b81d72546008a016c195192a019c113810a80470b940ca80b10046148c71192e0801b00640038001001a0fe4013802d01c6007c02188190f9225b44ba887510da13c460982a31df900b632c81d10b3e043c76d869d037a14940c181a0804f19640e8859702e21a746aa851e801b038c00c80070002007c00680270057206401088190f9225b460985ab00763bf2013c1d90246092a010c8530bce14b43e48d1112da009c151400d8002007c01080290aea412c2cb810719aa237c05881ff05ba04b400640218aea412c2cb8107008a00a466a8f6511be07fc0bd849f0735006600c806d00320b2c05a808f00a6243c1638021000e000400f80b3012e074405a8053116a0bb41638659005e00ac2cf8edb021e00b434e852505ca04ec0d0402f8cb2074416380850b2e05c434e80b70c2e408c72d82e301b2008e64a83d70d721e4a010c019059601b400f8001000e023c05a83a905da0b1c01080910bce008a016c0d91cb602da015c091013202d2010c007011e02cc05a8053121e0b1c04b8001003e001c04782c70052165c29f80b507520bb43af856b1eca3354062846d04be0c4401088ad114e22ac05e80030012252c4c186af255a1c7c2db87e68047004405e80030012008c35785ba8053165c81182e30c2e325400887a70f3e38843c980290d2a3f74167804d08564d1412c80b88053408c0e18ec901b61e9c710810d0d16149c2c640199cb21e6407180190449008605886b90ea645e200cc819029d00560ca905700d5003605c8424800f001c03680070032000400f802b001a04ba003c0190002007c0038b050056003475c40078032000400f8007155e00ac006818a800f008403e802101ca1f240038021002a2bd4072896b180625944b68c471f162dec4b9893f137e2b1c57f910305d606b46a08a4b12be0c0c03181f4802b000400f8019004200b4072800700fa2bd43e4802f12da311c7c58c13198225ac3a981130d723b0c0588201002a02941268029050e) (ReplayFast.packedGroup 4 0x1c00e8009001706541fd815d0086415c3da8017028a0152004c37d001214cc824400992be22d448786fd16122b241248a7a800f0b9415f80690069000e00a8001046e003c03b800901fa000c08f818102e60bac0b4862f0015000e00f86c5000201dc0078237002a008400480fd000e1abc008811b0036000c05d87c90046003458e401191ea207c0164007803e1b140008077001e08dc01080fd000e004442985e70046207c0c280c7034d008e2f39117022d001e0118006801300540008077001205a40b9862f000208dc08f82eb00ee00540b48533001e0604005c6af02922db2004c01f0d8a000403b800f046e00540108009004a008c00587410d5e006c3e4896d188e374406f400b87f6003c061801700161ee40f9828080470fec1728363046201ec00b401b903e05940c280c715060bac00d401180221f2440f816502fa06140638a830d5e14cc69b4021968a276c59785e1103e18bc29987c912da31a462388f920ea30a457285bf098e112200ccaeb1642077c71f400780ee0b9411880170e8208e40034015806e0002008c96d18e6014c5f88ae715d62b8c006c62f0155002600482390f9100264b6896b00a632d46648ae6800f1f24763896d20ea2b9a001c0fd014605a455a8a7f1632179c88b4001801a01b400682c7011e)) (q (ReplayFast.packedGroup 2 0x36cc0008def000a0092000c013000201b46d98001800208dc00f80150006028c05b800700ee14cc00780bd0012023402380b2801302cc380800d01b1001e03b800f017a012403c400381c600940038003002a000411b800f00ee007c005800d00120062006c2e50211001e0128003003e0054000800f00ee) (ReplayFast.packedGroup 0 0xc0368003003e04bc00280008007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444617 : (runProg 6 (evenMask 217) (s2444617,get4 s2444617 0) p2444617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h91 h100 h120 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u115 := (R u51 Z2594 51)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2444617 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3233 u59 59) u61 61),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z835 65),(R Z3950 u91 91),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1575,Z2356⟩,⟨⟨(R u71 Z309 71),Z3469,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z4023,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u51 Z1763 51),(R Z2458 u44 44)⟩,⟨⟨Z490,Z3707,Z490,Z490⟩,⟨(R u121 Z1252 121),(R Z4099 u32 32),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1978 7),(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨(R u70 Z667 70),Z3875,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R (R Z2193 u44 44) u59 59),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3286 u32 32) u56 56),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3969,Z878,Z878⟩,Z1630,Z2376⟩,⟨⟨(R u1 Z370 1),Z3534,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1866,(R Z2486 u128 128)⟩,⟨⟨(R Z551 u44 44),Z3746,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1317 u122 122),Z4118,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u120 Z2040 120),(R Z2722 u61 61)⟩,⟨⟨(R u7 Z701 7),Z3897,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1480 u125 125),Z2259,(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3351,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u51 Z907 51),Z3987,(R u51 Z907 51),(R u51 Z907 51)⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨(R u65 Z412 65),Z3589,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1144 71),Z4061,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,(R u121 Z2532 121)⟩,⟨⟨Z579,Z3794,Z579,Z579⟩,⟨Z1377,Z4139,Z1377,Z1377⟩,(R u121 Z2096 121),Z2753⟩,⟨⟨Z746,(R Z3914 u32 32),Z746,Z746⟩,Z1514,(R Z2299 u61 61),(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3415,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z4005,Z1004,Z1004⟩,Z1707,Z2420⟩,⟨⟨Z454,Z3642,Z454,Z454⟩,⟨(R u120 Z1202 120),Z4079,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1946 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z625,Z3837,Z625,Z625⟩,Z1417,Z2145,Z2787⟩,⟨⟨Z790,Z3934,Z790,Z790⟩,Z1534,Z2332,(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3254,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,(R Z3954 u32 32),Z847,Z847⟩,(R Z1583 u91 91),Z2360⟩,⟨⟨(R u71 Z313 71),Z3483,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4029,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1796 u100 100) u115 115),Z2462⟩,⟨⟨Z500,Z3713,Z500,Z500⟩,⟨Z1269,(R Z4103 u100 100),Z1269,Z1269⟩,(R u71 Z1994 71),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z674 70),Z3879,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1457,Z2203,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3319,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z886,Z3975,Z886,Z886⟩,(R Z1637 u128 128),Z2380⟩,⟨⟨(R u1 Z379 1),Z3564,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1103 70),Z4047,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1880,(R u57 Z2493 57)⟩,⟨⟨Z563,Z3758,Z563,Z563⟩,⟨(R Z1321 u122 122),Z4123,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2064,Z2730⟩,⟨⟨(R u71 Z714 71),Z3901,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1488,Z2268,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z163,Z3375,Z163,Z163⟩,⟨Z925,(R Z3991 u100 100),Z925,Z925⟩,(R u65 Z1676 65),Z2401⟩,⟨⟨Z425,Z3596,Z425,Z425⟩,⟨(R u71 Z1152 71),(R (R Z4065 u91 91) u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),Z2547⟩,⟨⟨Z596,Z3805,Z596,Z596⟩,⟨Z1384,Z4145,Z1384,Z1384⟩,(R u121 Z2104 121),Z2761⟩,⟨⟨Z768,Z3918,Z768,Z768⟩,Z1519,Z2304,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3424,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1022,Z4011,Z1022,Z1022⟩,Z1725,Z2425⟩,⟨⟨Z463,Z3661,Z463,Z463⟩,⟨Z1216,Z4083,Z1216,Z1216⟩,(R u70 Z1951 70),(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,Z1421,Z2161,(R u120 Z2792 120)⟩,⟨⟨(R u1 Z798 1),Z3938,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1549,Z2336,(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3259 u125 125) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3958,Z860,Z860⟩,Z1615,Z2365⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),(R Z4033 u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1803,Z2470⟩,⟨⟨Z513,Z3719,Z513,Z513⟩,⟨(R Z1292 u58 58),(R Z4108 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2002 71),Z2704⟩,⟨⟨Z682,Z3883,Z682,Z682⟩,Z1465,Z2220,Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3327,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z895,Z3979,Z895,Z895⟩,(R u1 Z1644 1),Z2385⟩,⟨⟨Z391,Z3570,Z391,Z391⟩,⟨(R u7 Z1122 7),(R Z4051 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1886,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z567,Z3763,Z567,Z567⟩,⟨Z1333,Z4129,Z1333,Z1333⟩,(R u57 Z2074 57),Z2739⟩,⟨⟨(R u71 Z723 71),Z3906,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,(R Z2274 u100 100),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3382,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3995,Z972,Z972⟩,(R u65 Z1685 65),Z2411⟩,⟨⟨Z437,Z3606,Z437,Z437⟩,⟨Z1158,(R Z4069 u91 91),Z1158,Z1158⟩,(R u6 Z1924 6),Z2560⟩,⟨⟨Z609,Z3811,Z609,Z609⟩,⟨Z1391,Z4151,Z1391,Z1391⟩,Z2117,(R Z2776 u56 56)⟩,⟨⟨Z775,Z3922,Z775,Z775⟩,Z1525,(R Z2323 u125 125),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3433,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1034,Z4015,Z1034,Z1034⟩,(R Z1742 u100 100),Z2431⟩,⟨⟨Z471,Z3670,Z471,Z471⟩,⟨(R u57 Z1226 57),Z4089,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1965 7),(R u51 Z2610 51)⟩,⟨⟨(R u6 Z642 6),Z3861,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1425 u91 91),(R Z2168 u122 122),Z2797⟩,⟨⟨(R u1 Z809 1),Z3942,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1555 u32 32),Z2341,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3265,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z871,Z3963,Z871,Z871⟩,Z1621,Z2369⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3521,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1089 70),Z4037,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1852,(R Z2482 u128 128)⟩,⟨⟨(R Z526 u91 91),Z3733,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1296,Z4113,Z1296,Z1296⟩,Z2011,Z2712⟩,⟨⟨(R u7 Z694 7),Z3888,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1476 u125 125),Z2252,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3983,Z900,Z900⟩,(R u1 Z1653 1),Z2389⟩,⟨⟨(R u65 Z405 65),Z3578,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1129 7),Z4055,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1895,(R u121 Z2519 121)⟩,⟨⟨Z575,Z3780,Z575,Z575⟩,⟨(R Z1346 u59 59),Z4133,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2081 57),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z730 71),(R Z3910 u91 91),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1510,Z2283,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3388,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1000 u116 116),Z3999,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1695,Z2415⟩,⟨⟨Z448,Z3620,Z448,Z448⟩,⟨(R u120 Z1193 120),(R Z4075 u91 91),(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1938 70),Z2577⟩,⟨⟨Z616,Z3823,Z616,Z616⟩,⟨Z1413,Z4161,Z1413,Z1413⟩,(R (R Z2140 u44 44) u58 58),(R u120 Z2783 120)⟩,⟨⟨Z784,Z3926,Z784,Z784⟩,Z1530,(R Z2328 u125 125),Z3172⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3441,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1041,(R Z4019 u32 32),Z1041,Z1041⟩,(R u51 Z1749 51),Z2435⟩,⟨⟨Z477,Z3697,Z477,Z477⟩,⟨(R u57 Z1234 57),(R Z4093 u32 32),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1973 7),(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,Z2185,(R u51 Z2818 51)⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1563,Z2346,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3234 u59 59) u61 61),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3951,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1576,Z2357⟩,⟨⟨(R u71 Z310 71),Z3470,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z4024,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1768,Z2459⟩,⟨⟨Z493,Z3708,Z493,Z493⟩,⟨(R u121 Z1260 121),(R Z4100 u32 32),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1988 71),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z668 70),Z3876,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1453 u61 61),(R (R Z2194 u44 44) u59 59),(R u51 Z2824 51)⟩⟩,⟨⟨⟨Z35,(R (R Z3289 u32 32) u56 56),Z35,Z35⟩,⟨Z880,Z3970,Z880,Z880⟩,Z1634,Z2377⟩,⟨⟨(R u1 Z373 1),Z3539,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1099 70),Z4043,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1869,(R Z2487 u128 128)⟩,⟨⟨(R Z552 u44 44),Z3749,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1318 u122 122),Z4120,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u120 Z2045 120),(R Z2725 u61 61)⟩,⟨⟨(R u7 Z703 7),Z3898,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1481,Z2261,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3353,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,Z3988,Z909,Z909⟩,Z1661,Z2396⟩,⟨⟨Z417,Z3591,Z417,Z417⟩,⟨(R u71 Z1146 71),Z4062,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1909 6),(R Z2537 u115 115)⟩,⟨⟨Z580,Z3795,Z580,Z580⟩,⟨Z1378,Z4140,Z1378,Z1378⟩,(R u121 Z2098 121),Z2758⟩,⟨⟨Z752,(R Z3915 u100 100),Z752,Z752⟩,Z1516,(R Z2300 u61 61),(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3417,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4006,Z1013,Z1013⟩,Z1710,Z2421⟩,⟨⟨Z457,Z3645,Z457,Z457⟩,⟨(R u120 Z1204 120),Z4080,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1947 70),(R Z2592 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3839,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,Z2154,Z2788⟩,⟨⟨Z791,Z3935,Z791,Z791⟩,Z1545,Z2333,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3255,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,(R Z3955 u100 100),Z854,Z854⟩,(R Z1585 u91 91),Z2361⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3486,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4030,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1797 u100 100) u115 115),Z2463⟩,⟨⟨Z501,Z3715,Z501,Z501⟩,⟨Z1275,(R Z4104 u100 100),Z1275,Z1275⟩,(R u71 Z1997 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨(R u70 Z676 70),Z3880,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1459,Z2217,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3320,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z889,Z3976,Z889,Z889⟩,(R Z1638 u128 128),Z2381⟩,⟨⟨(R u1 Z382 1),Z3566,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1105,(R Z4048 u91 91),Z1105,Z1105⟩,Z1881,(R u57 Z2496 57)⟩,⟨⟨Z564,Z3759,Z564,Z564⟩,⟨Z1327,Z4124,Z1327,Z1327⟩,(R u57 Z2067 57),Z2733⟩,⟨⟨(R u71 Z717 71),Z3903,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1490,(R Z2270 u100 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z164,Z3376,Z164,Z164⟩,⟨(R (R Z949 u91 91) u115 115),(R Z3992 u100 100),(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u65 Z1679 65),Z2404⟩,⟨⟨Z431,Z3599,Z431,Z431⟩,⟨(R u71 Z1153 71),(R Z4066 u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),Z2548⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,⟨Z1385,Z4146,Z1385,Z1385⟩,(R u121 Z2106 121),Z2762⟩,⟨⟨Z769,Z3919,Z769,Z769⟩,Z1520,Z2306,Z3088⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3425,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1025 u5 5),Z4012,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,Z2427⟩,⟨⟨Z466,Z3663,Z466,Z466⟩,⟨(R u57 Z1220 57),Z4085,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1952,(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨(R u6 Z635 6),Z3858,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1422 u91 91),(R Z2164 u122 122),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z802 1),Z3939,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1550,Z2337,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3260 u125 125) u128 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3959,Z863,Z863⟩,Z1616,Z2366⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z4034,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u52 Z1805 52),Z2472⟩,⟨⟨(R Z521 u91 91),Z3721,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R Z1293 u58 58),(R Z4110 u100 100),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2003 71),Z2706⟩,⟨⟨Z686,Z3884,Z686,Z686⟩,Z1466,Z2221,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3328,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z896,Z3980,Z896,Z896⟩,(R u1 Z1647 1),Z2386⟩,⟨⟨(R u65 Z396 65),Z3572,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z4052,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1889,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z568,Z3775,Z568,Z568⟩,⟨Z1334,Z4130,Z1334,Z1334⟩,(R u57 Z2076 57),Z2742⟩,⟨⟨(R u71 Z726 71),Z3907,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1502 u32 32),Z2276,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3384,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z3996,Z988,Z988⟩,Z1687,Z2412⟩,⟨⟨Z440,Z3610,Z440,Z440⟩,⟨Z1163,(R Z4070 u91 91),Z1163,Z1163⟩,(R u6 Z1925 6),(R Z2566 u58 58)⟩,⟨⟨Z610,Z3813,Z610,Z610⟩,⟨Z1395,Z4152,Z1395,Z1395⟩,Z2124,(R u120 Z2780 120)⟩,⟨⟨Z777,Z3923,Z777,Z777⟩,Z1526,(R Z2325 u125 125),(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3434,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,Z1746,Z2432⟩,⟨⟨Z472,Z3675,Z472,Z472⟩,⟨(R u57 Z1229 57),(R (R Z4090 u32 32) u100 100),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1967 7),(R u51 Z2613 51)⟩,⟨⟨(R u6 Z644 6),Z3862,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1426 u91 91),(R Z2169 u122 122),Z2804⟩,⟨⟨(R u1 Z811 1),Z3943,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1558 u32 32),Z2342,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3267,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3964,Z873,Z873⟩,Z1624,Z2371⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3522,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1858,Z2483⟩,⟨⟨Z527,Z3735,Z527,Z527⟩,⟨Z1297,Z4114,Z1297,Z1297⟩,Z2016,Z2713⟩,⟨⟨(R u7 Z695 7),Z3890,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1477 u125 125),Z2253,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3337,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u51 Z902 51),Z3984,(R u51 Z902 51),(R u51 Z902 51)⟩,(R u1 Z1655 1),Z2390⟩,⟨⟨(R u65 Z408 65),Z3579,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1130 7),Z4056,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1900 u69 69),(R u121 Z2522 121)⟩,⟨⟨Z576,Z3786,Z576,Z576⟩,⟨(R Z1347 u59 59),Z4135,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2083 57),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z732 71),Z3911,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1511,Z2287,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3390,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1001 u116 116),Z4000,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1698,Z2416⟩,⟨⟨Z450,Z3627,Z450,Z450⟩,⟨(R u120 Z1196 120),(R Z4076 u91 91),(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1940 70),Z2586⟩,⟨⟨Z618,Z3830,Z618,Z618⟩,⟨Z1414,Z4165,Z1414,Z1414⟩,(R (R Z2141 u44 44) u58 58),Z2784⟩,⟨⟨Z786,Z3929,Z786,Z786⟩,Z1531,Z2329,Z3173⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3443,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1043,(R Z4020 u100 100),Z1043,Z1043⟩,Z1751,Z2439⟩,⟨⟨Z478,Z3701,Z478,Z478⟩,⟨(R u57 Z1235 57),(R Z4094 u32 32),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1974 7),(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨(R u6 Z653 6),Z3868,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1434,Z2188,(R u51 Z2819 51)⟩,⟨⟨(R u65 Z828 65),Z3947,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1564,Z2348,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3236 u59 59),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z840,Z3952,Z840,Z840⟩,(R Z1581 u91 91),Z2358⟩,⟨⟨(R u71 Z311 71),Z3472,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z4025,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1783,(R Z2460 u44 44)⟩,⟨⟨Z495,Z3710,Z495,Z495⟩,⟨(R u121 Z1261 121),(R Z4101 u32 32),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1991 71),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z670 70),Z3877,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1454 u61 61),(R (R Z2195 u44 44) u59 59),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3317,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z882,Z3973,Z882,Z882⟩,(R Z1635 u128 128),Z2378⟩,⟨⟨(R u1 Z376 1),Z3545,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1100 70),Z4045,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1874 u5 5),Z2488⟩,⟨⟨(R Z553 u44 44),Z3756,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1319 u122 122),Z4121,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u120 Z2051 120),(R Z2726 u61 61)⟩,⟨⟨(R u7 Z704 7),Z3899,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,Z2262,(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3372,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u51 Z913 51),(R Z3989 u32 32),(R u51 Z913 51),(R u51 Z913 51)⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z421,Z3593,Z421,Z421⟩,⟨(R u71 Z1148 71),(R Z4063 u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨Z586,Z3801,Z586,Z586⟩,⟨Z1379,Z4142,Z1379,Z1379⟩,(R u121 Z2100 121),Z2759⟩,⟨⟨(R Z760 u32 32),(R Z3916 u100 100),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1517,(R Z2301 u61 61),(R (R Z3050 u91 91) u115 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3420,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1017,Z4009,Z1017,Z1017⟩,Z1716,Z2422⟩,⟨⟨Z459,Z3651,Z459,Z459⟩,⟨(R u120 Z1207 120),Z4081,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u70 Z1949 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3840,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1419,Z2156,(R u120 Z2790 120)⟩,⟨⟨Z792,Z3936,Z792,Z792⟩,Z1546,Z2334,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3257,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,(R Z3956 u100 100),Z856,Z856⟩,(R Z1586 u91 91),Z2362⟩,⟨⟨Z315,Z3488,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4031,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1800,Z2466⟩,⟨⟨Z504,Z3716,Z504,Z504⟩,⟨Z1281,(R Z4105 u100 100),Z1281,Z1281⟩,(R u71 Z1999 71),Z2700⟩,⟨⟨(R u70 Z677 70),Z3881,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1460,Z2218,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3321,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z892,Z3977,Z892,Z892⟩,(R Z1639 u128 128),Z2382⟩,⟨⟨(R u1 Z383 1),Z3568,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1110,Z4049,Z1110,Z1110⟩,Z1883,(R u57 Z2497 57)⟩,⟨⟨Z565,Z3760,Z565,Z565⟩,⟨Z1328,Z4125,Z1328,Z1328⟩,(R u57 Z2070 57),Z2736⟩,⟨⟨(R u71 Z720 71),Z3904,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1491,(R Z2271 u100 100),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3378,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z950 u91 91) u115 115),Z3993,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u65 Z1682 65),Z2409⟩,⟨⟨Z433,Z3602,Z433,Z433⟩,⟨(R u71 Z1155 71),(R Z4067 u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),(R u52 Z2553 52)⟩,⟨⟨(R Z601 u5 5),Z3809,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1389,Z4148,Z1389,Z1389⟩,(R u121 Z2107 121),Z2770⟩,⟨⟨Z771,Z3920,Z771,Z771⟩,Z1522,Z2311,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3427,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1027 u5 5),Z4013,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1736,Z2429⟩,⟨⟨Z468,Z3665,Z468,Z468⟩,⟨(R u57 Z1223 57),Z4087,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1958,(R u51 Z2606 51)⟩,⟨⟨(R u6 Z638 6),Z3859,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1423 u91 91),(R Z2166 u122 122),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z804 1),Z3940,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1552,Z2339,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3261 u125 125) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3960,Z866,Z866⟩,Z1618,Z2367⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3517,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1079,(R Z4035 u32 32),Z1079,Z1079⟩,(R u52 Z1815 52),Z2476⟩,⟨⟨(R Z524 u91 91),Z3722,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R Z1294 u58 58),(R Z4111 u100 100),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2004 71),Z2707⟩,⟨⟨(R u7 Z688 7),Z3885,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1468,Z2222,(R u120 Z2888 120)⟩⟩,⟨⟨⟨Z88,Z3331,Z88,Z88⟩,⟨Z898,Z3981,Z898,Z898⟩,(R u1 Z1649 1),Z2387⟩,⟨⟨(R u65 Z399 65),Z3574,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z4053,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1890,(R u57 Z2505 57)⟩,⟨⟨Z569,Z3776,Z569,Z569⟩,⟨(R Z1344 u59 59),Z4131,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2078 57),Z2745⟩,⟨⟨(R u71 Z727 71),Z3908,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1508,Z2280,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3385,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,Z3997,Z989,Z989⟩,Z1693,Z2413⟩,⟨⟨Z442,Z3611,Z442,Z442⟩,⟨Z1164,(R Z4072 u91 91),Z1164,Z1164⟩,Z1926,Z2573⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,⟨(R Z1400 u32 32),Z4159,(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2135,(R u120 Z2781 120)⟩,⟨⟨Z778,Z3924,Z778,Z778⟩,Z1528,(R Z2326 u125 125),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3437,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1037,(R Z4017 u91 91),Z1037,Z1037⟩,Z1747,Z2433⟩,⟨⟨Z473,Z3690,Z473,Z473⟩,⟨(R u57 Z1231 57),(R Z4091 u32 32),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1968 7),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u6 Z647 6),Z3863,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,Z2170,Z2806⟩,⟨⟨Z814,Z3944,Z814,Z814⟩,(R Z1559 u32 32),Z2343,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3270,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3965,Z875,Z875⟩,Z1625,Z2372⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3524,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1860,(R Z2484 u128 128)⟩,⟨⟨Z528,Z3737,Z528,Z528⟩,⟨Z1307,Z4115,Z1307,Z1307⟩,Z2022,Z2719⟩,⟨⟨(R u7 Z697 7),Z3895,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1478 u125 125),Z2255,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3339,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,(R Z3985 u91 91),Z903,Z903⟩,(R u1 Z1656 1),Z2392⟩,⟨⟨(R u65 Z409 65),Z3583,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1132,Z4058,Z1132,Z1132⟩,(R Z1901 u69 69),(R u121 Z2523 121)⟩,⟨⟨Z577,Z3787,Z577,Z577⟩,⟨(R Z1348 u59 59),Z4137,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2086,(R Z2751 u125 125)⟩,⟨⟨Z735,Z3912,Z735,Z735⟩,Z1512,Z2289,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3408,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1002 u116 116),Z4001,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1701,Z2418⟩,⟨⟨Z451,Z3632,Z451,Z451⟩,⟨(R u120 Z1198 120),(R Z4077 u32 32),(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u70 Z1941 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z619,Z3833,Z619,Z619⟩,⟨Z1415,Z4166,Z1415,Z1415⟩,(R Z2142 u58 58),Z2785⟩,⟨⟨Z787,Z3930,Z787,Z787⟩,Z1532,Z2330,Z3174⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3445,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1045,Z4021,Z1045,Z1045⟩,(R u51 Z1754 51),(R Z2456 u44 44)⟩,⟨⟨Z480,Z3703,Z480,Z480⟩,⟨(R u121 Z1249 121),(R Z4095 u32 32),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1976 7),(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R u70 Z661 70),Z3873,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1445,(R (R Z2191 u44 44) u59 59),Z2820⟩,⟨⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,Z2351,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3237 u59 59) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,(R Z3953 u32 32),Z845,Z845⟩,(R Z1582 u91 91),Z2359⟩,⟨⟨(R u71 Z312 71),Z3473,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,(R (R Z1795 u100 100) u115 115),(R Z2461 u44 44)⟩,⟨⟨Z496,Z3712,Z496,Z496⟩,⟨(R Z1263 u91 91),(R Z4102 u100 100),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u71 Z1993 71),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z673 70),Z3878,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1456,(R Z2196 u59 59),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3318,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3974,Z884,Z884⟩,(R Z1636 u128 128),Z2379⟩,⟨⟨(R u1 Z377 1),Z3563,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1875 u5 5),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z556,Z3757,Z556,Z556⟩,⟨(R Z1320 u122 122),Z4122,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2059 u100 100),Z2729⟩,⟨⟨(R u7 Z706 7),Z3900,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1487,Z2265,(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨Z161,Z3373,Z161,Z161⟩,⟨(R u51 Z916 51),(R Z3990 u32 32),(R u51 Z916 51),(R u51 Z916 51)⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z424,Z3595,Z424,Z424⟩,⟨(R u71 Z1150 71),(R (R Z4064 u32 32) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),(R u52 Z2544 52)⟩,⟨⟨Z590,Z3803,Z590,Z590⟩,⟨Z1383,Z4144,Z1383,Z1383⟩,(R u121 Z2102 121),Z2760⟩,⟨⟨(R Z763 u32 32),Z3917,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1518,(R Z2302 u61 61),Z3052⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3422,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1019,Z4010,Z1019,Z1019⟩,Z1724,Z2424⟩,⟨⟨Z460,Z3654,Z460,Z460⟩,⟨Z1210,Z4082,Z1210,Z1210⟩,(R u70 Z1950 70),(R u52 (R u51 Z2595 51) 52)⟩,⟨⟨(R Z630 u69 69),Z3841,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1420,Z2158,(R u120 Z2791 120)⟩,⟨⟨(R u1 Z795 1),Z3937,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1547,Z2335,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3258 u125 125) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3957,Z858,Z858⟩,Z1614,Z2363⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),Z4032,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u52 Z1802 52),Z2468⟩,⟨⟨Z507,Z3718,Z507,Z507⟩,⟨(R Z1291 u58 58),(R Z4106 u100 100),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2000 71),Z2703⟩,⟨⟨(R u70 Z679 70),Z3882,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2219,Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z894,Z3978,Z894,Z894⟩,Z1640,Z2383⟩,⟨⟨(R u1 Z386 1),Z3569,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1120 7),(R Z4050 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1884,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z566,Z3762,Z566,Z566⟩,⟨Z1330,Z4127,Z1330,Z1330⟩,(R u57 Z2072 57),Z2738⟩,⟨⟨(R u71 Z721 71),Z3905,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,(R Z2273 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3380,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z951,Z3994,Z951,Z951⟩,(R u65 Z1684 65),Z2410⟩,⟨⟨Z434,Z3603,Z434,Z434⟩,⟨(R u71 Z1156 71),(R Z4068 u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),(R u52 Z2554 52)⟩,⟨⟨(R Z602 u5 5),Z3810,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1390,Z4150,Z1390,Z1390⟩,(R u121 Z2109 121),Z2771⟩,⟨⟨Z772,Z3921,Z772,Z772⟩,Z1523,Z2317,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3432,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1032,Z4014,Z1032,Z1032⟩,(R Z1741 u100 100),Z2430⟩,⟨⟨Z469,Z3666,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4088,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1962 7),(R u51 Z2607 51)⟩,⟨⟨(R u6 Z641 6),Z3860,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1424 u91 91),(R Z2167 u122 122),Z2796⟩,⟨⟨(R u1 Z806 1),Z3941,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1553,Z2340,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3263 u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3961,Z868,Z868⟩,Z1619,Z2368⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3519,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1086 70),(R Z4036 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1821 u44 44),Z2479⟩,⟨⟨(R Z525 u91 91),Z3724,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R Z1295 u58 58),(R Z4112 u100 100),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2005,Z2710⟩,⟨⟨(R u7 Z691 7),Z3886,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1471,Z2250,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3333,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z3982,Z899,Z899⟩,(R u1 Z1650 1),Z2388⟩,⟨⟨(R u65 Z403 65),Z3575,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1127 7),Z4054,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1892,(R u57 Z2506 57)⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,⟨(R Z1345 u59 59),Z4132,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2080 57),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z3909 u91 91),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1509,Z2281,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z999 u116 116),Z3998,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1694,Z2414⟩,⟨⟨Z443,Z3613,Z443,Z443⟩,⟨(R (R Z1187 u32 32) u56 56),(R Z4074 u91 91),(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u70 Z1935 70),Z2574⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,⟨Z1412,Z4160,Z1412,Z1412⟩,(R (R Z2138 u44 44) u58 58),(R u120 Z2782 120)⟩,⟨⟨Z781,Z3925,Z781,Z781⟩,Z1529,(R Z2327 u125 125),Z3158⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3439,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1039,Z4018,Z1039,Z1039⟩,Z1748,Z2434⟩,⟨⟨Z474,Z3696,Z474,Z474⟩,⟨(R u57 Z1232 57),(R Z4092 u32 32),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1971 7),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨(R u6 Z650 6),Z3864,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,Z2181,(R u51 Z2817 51)⟩,⟨⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1562,Z2345,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3276,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3966,Z876,Z876⟩,Z1627,Z2374⟩,⟨⟨Z368,Z3531,Z368,Z368⟩,⟨(R u70 Z1095 70),Z4040,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1864,(R Z2485 u128 128)⟩,⟨⟨(R Z550 u44 44),Z3739,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1312,Z4116,Z1312,Z1312⟩,(R Z2034 u56 56),(R Z2721 u61 61)⟩,⟨⟨(R u7 Z700 7),Z3896,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1479 u125 125),Z2256,(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3341,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u51 Z905 51),(R Z3986 u91 91),(R u51 Z905 51),(R u51 Z905 51)⟩,(R u1 Z1658 1),Z2393⟩,⟨⟨(R u65 Z411 65),Z3585,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1139 71),Z4060,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1904 u69 69),(R u121 Z2531 121)⟩,⟨⟨Z578,Z3789,Z578,Z578⟩,⟨Z1375,Z4138,Z1375,Z1375⟩,(R u121 Z2093 121),(R Z2752 u125 125)⟩,⟨⟨Z739,(R Z3913 u32 32),Z739,Z739⟩,Z1513,(R Z2297 u61 61),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3412,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1003 u116 116),Z4002,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1704,Z2419⟩,⟨⟨Z453,Z3641,Z453,Z453⟩,⟨Z1200,(R Z4078 u100 100),Z1200,Z1200⟩,(R u70 Z1944 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z622,Z3835,Z622,Z622⟩,⟨Z1416,Z4167,Z1416,Z1416⟩,(R (R Z2143 u44 44) u58 58),Z2786⟩,⟨⟨Z789,Z3933,Z789,Z789⟩,Z1533,Z2331,Z3178⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3446,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1048,Z4022,Z1048,Z1048⟩,(R u51 Z1760 51),(R Z2457 u44 44)⟩,⟨⟨Z484,Z3706,Z484,Z484⟩,⟨(R u121 Z1251 121),(R Z4097 u32 32),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1977 7),(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨(R u70 Z664 70),Z3874,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R Z2192 u44 44),Z2821⟩,⟨⟨(R u65 Z834 65),(R Z3949 u91 91),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1570,Z2353,(R (R Z3232 u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444617 ok2444617)
